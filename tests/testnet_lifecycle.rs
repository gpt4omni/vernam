#![cfg(all(feature = "testnet-http", not(feature = "mainnet")))]

use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::{atomic::Ordering, mpsc};
use std::thread;
use std::time::Duration;
use vernam_rs::testnet_server::{HttpRequest, TestnetConfig, TestnetServer};

fn config() -> TestnetConfig {
    TestnetConfig {
        bind_addr: "127.0.0.1:0".into(),
        data_dir: None,
        ..TestnetConfig::default()
    }
}

#[test]
fn failed_bind_leaves_storage_untouched() {
    let busy = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = busy.local_addr().unwrap();
    let dir =
        std::env::temp_dir().join(format!("vrnm-busy-{}-{}", std::process::id(), addr.port()));
    assert!(!dir.exists());
    let result = TestnetServer::bind(TestnetConfig {
        bind_addr: addr.to_string(),
        data_dir: Some(dir.clone()),
        ..config()
    });
    assert_eq!(result.err().unwrap().kind(), std::io::ErrorKind::AddrInUse);
    assert!(!dir.exists());
}

#[test]
fn ephemeral_port_and_probe_lifecycle_are_independent_of_shutdown() {
    let server = TestnetServer::bind(config()).unwrap();
    let addr = server.local_addr().unwrap();
    assert_eq!(
        server.state().lock().unwrap().config.bind_addr,
        addr.to_string()
    );
    let state = server.state();
    state.lock().unwrap().wave_engine.local_validator_id = 3;
    let peers = TestnetServer::route_request(&state, &HttpRequest::get("/p2p/peers"));
    assert!(peers.body.starts_with(r#"[{"node_id":3,"#));
    let shutdown = server.shutdown_handle();
    server.start_peer_health_probe_loop();
    server.stop_peer_health_probe_loop();
    assert!(!shutdown.load(Ordering::Acquire));
    shutdown.store(true, Ordering::Release);
    server.start_peer_health_probe_loop();
    assert!(shutdown.load(Ordering::Acquire));
}

fn request(connection: &str) -> String {
    format!("GET /healthz HTTP/1.1\r\nHost: localhost\r\nConnection: {connection}\r\n\r\n")
}

fn exchange(addr: std::net::SocketAddr, requests: &str) -> String {
    let mut socket = TcpStream::connect(addr).unwrap();
    socket
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    socket.write_all(requests.as_bytes()).unwrap();
    socket.shutdown(Shutdown::Write).unwrap();
    let mut response = String::new();
    socket.read_to_string(&mut response).unwrap();
    response
}

#[test]
fn idle_keepalive_does_not_trigger_an_unsolicited_429() {
    let server = TestnetServer::bind(config()).unwrap();
    server.set_rate_limit(1);
    let addr = server.local_addr().unwrap();
    let shutdown = server.shutdown_handle();
    let worker = thread::spawn(move || server.serve_until_shutdown().unwrap());
    let response = exchange(addr, &request("keep-alive"));
    shutdown.store(true, Ordering::Release);
    worker.join().unwrap();
    assert_eq!(response.matches("HTTP/1.1 ").count(), 1, "{response}");
    assert!(response.starts_with("HTTP/1.1 200"));
}

#[test]
fn bounded_server_counts_requests_on_the_same_socket_and_honors_close() {
    for (limit, expected) in [(1, 429), (2, 200)] {
        let server = TestnetServer::bind(config()).unwrap();
        server.set_rate_limit(limit);
        let addr = server.local_addr().unwrap();
        let (done, exit) = mpsc::channel();
        let worker = thread::spawn(move || {
            server.serve_n_requests(0);
            server.serve_n_requests(2);
            done.send(()).unwrap();
        });
        let response = exchange(addr, &request("keep-alive").repeat(2));
        exit.recv_timeout(Duration::from_secs(5)).unwrap();
        worker.join().unwrap();
        let (first, last) = response
            .split_once("HTTP/1.1 ")
            .unwrap()
            .1
            .split_once("HTTP/1.1 ")
            .unwrap();
        assert!(first.starts_with("200 "));
        assert!(last.starts_with(&format!("{expected} ")), "{last}");
        assert!(last.to_lowercase().contains("connection: close"));
    }
}

#[test]
fn connection_close_overrides_keep_alive() {
    let server = TestnetServer::bind(config()).unwrap();
    let addr = server.local_addr().unwrap();
    let shutdown = server.shutdown_handle();
    let worker = thread::spawn(move || server.serve_until_shutdown().unwrap());
    let response = exchange(addr, &request("close, keep-alive"));
    shutdown.store(true, Ordering::Release);
    worker.join().unwrap();
    assert!(response.to_lowercase().contains("connection: close"));
}
