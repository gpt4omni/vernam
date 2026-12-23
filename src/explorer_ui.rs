//! Vernam (`VRNM`) web explorer: one page that shows a live node and can send test payments.
//!
//! The page loads nothing from other sites, so it also works offline and on private networks.
//! Its source files are in `src/explorer/`.
//!
//! Exports [`VERNAM_EXPLORER_HTML`] for serving at `GET /`.

/// Minimal static status landing page compiled into lean `--features mainnet` binaries
/// so the full testnet explorer dashboard HTML is excluded from mainnet nodes.
#[cfg(feature = "mainnet")]
pub const VERNAM_EXPLORER_HTML: &str =
    "<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"UTF-8\"><title>Vernam (VRNM) v6.2 Mainnet Node</title></head><body><h1>Vernam (VRNM) v6.2 Mainnet Node</h1><p>API endpoints: /health, /status, /p2p/peers</p></body></html>";

/// The whole explorer page: markup, styles, code, artwork and font in one document.
///
/// Reads `GET /status`, `/p2p/peers`, `/mine/work` and `/balance/<id>` every three seconds. On a
/// network with payment lanes, balances come from `/lanes/account/<id>` instead.
/// On a local test node it can also claim one-time keys and test coins, send public and private
/// payments, and show the owner's private balance. Payments, private balance reads and key refills
/// are each signed with a one-time Carter-Wegman MAC key that is wiped straight after.
///
/// There must be exactly one `<script>` tag, because the servers add their CSP nonce to the first.
#[cfg(not(feature = "mainnet"))]
pub const VERNAM_EXPLORER_HTML: &str = concat!(
    include_str!("explorer/page.html"),
    "<script>\n",
    include_str!("explorer/app.js"),
    include_str!("explorer/art.js"),
    "const JOST = '",
    include_str!("explorer/jost.b64"),
    "';\n",
    include_str!("explorer/picture.js"),
    "</script>\n</body>\n</html>\n",
);

#[cfg(all(test, not(feature = "mainnet")))]
mod tests {
    use super::VERNAM_EXPLORER_HTML;

    #[test]
    fn test_explorer_html_structure_and_honest_notices() {
        assert!(VERNAM_EXPLORER_HTML.starts_with("<!DOCTYPE html>"));
        assert!(VERNAM_EXPLORER_HTML.trim_end().ends_with("</html>"));
        assert!(VERNAM_EXPLORER_HTML.contains("Vernam (VRNM) Live Testnet Explorer"));
        for notice in [
            "Its coins have no value.",
            "Vernam has had no independent audit.",
            "Don't use it for real value.",
            "VRNM is not for sale.",
            "MIT License",
        ] {
            assert!(
                VERNAM_EXPLORER_HTML.contains(notice),
                "explorer HTML missing notice: {notice}"
            );
        }
    }

    #[test]
    fn test_explorer_has_one_script_tag_for_the_csp_nonce() {
        // The servers put their nonce on the first `<script>` only, so the browser blocks any other.
        assert_eq!(VERNAM_EXPLORER_HTML.matches("<script").count(), 1);
        assert_eq!(VERNAM_EXPLORER_HTML.matches("<script>").count(), 1);
        assert_eq!(VERNAM_EXPLORER_HTML.matches("</script").count(), 1);
    }

    #[test]
    fn test_explorer_contains_all_v62_authenticated_endpoints() {
        let required_endpoints = [
            "/status",
            "/mine/work",
            "/mine/submit",
            "/p2p/peers",
            "/account/register",
            "/faucet",
            "/tx/express",
            "/tx/shielded",
            "/balance/",
            "/balance/private",
            "/lanes/account/",
            "/pop/commit",
            "/pop/submit",
        ];
        for ep in required_endpoints {
            assert!(
                VERNAM_EXPLORER_HTML.contains(ep),
                "explorer HTML missing required v6.2.0 endpoint: {ep}"
            );
        }
        assert!(VERNAM_EXPLORER_HTML.contains("pub-mine-height"));
        assert!(VERNAM_EXPLORER_HTML.contains("pub-mine-diff"));
        assert!(VERNAM_EXPLORER_HTML.contains("pub-mine-reward"));
        assert!(VERNAM_EXPLORER_HTML.contains("pub-mine-status"));
    }

    #[test]
    fn test_explorer_privacy_redaction_and_cw_mac_client_signing() {
        // Must NEVER leak raw validator Shamir shares over unauthenticated GET /balance/<id>
        for leaked_field in [
            "v0_shamir_share",
            "v1_shamir_share",
            "v2_shamir_share",
            "v3_shamir_share",
        ] {
            assert!(
                !VERNAM_EXPLORER_HTML.contains(leaked_field),
                "explorer HTML must not expect unauthenticated raw share leak field: {leaked_field}"
            );
        }

        // The private balance starts hidden, and only a signed request can show it
        assert!(VERNAM_EXPLORER_HTML.contains(r#"<span id="b-sh">Hidden</span>"#));
        assert!(VERNAM_EXPLORER_HTML.contains("signOnce(AUTH_DOMAIN_BALANCE"));

        // Canonical pure-JS BigInt F_(2^127-1) CW-MAC signing + one-time key burn
        assert!(VERNAM_EXPLORER_HTML.contains("const PRIME_P = (1n << 127n) - 1n;"));
        assert!(VERNAM_EXPLORER_HTML.contains("function computeAuthTagHex("));
        assert!(VERNAM_EXPLORER_HTML.contains("AUTH_DOMAIN_EXPRESS = 1"));
        assert!(VERNAM_EXPLORER_HTML.contains("AUTH_DOMAIN_SHIELDED = 2"));
        assert!(VERNAM_EXPLORER_HTML.contains("AUTH_DOMAIN_BALANCE = 3"));
        assert!(VERNAM_EXPLORER_HTML.contains("sessionAuthKeys"));
        assert!(VERNAM_EXPLORER_HTML.contains("burnKeyMaterial"));
    }

    #[test]
    fn test_explorer_pop_remote_mining_and_inspect_first_cli() {
        assert!(VERNAM_EXPLORER_HTML.contains("POST /pop/commit"));
        assert!(VERNAM_EXPLORER_HTML.contains("POST /pop/submit"));
        assert!(VERNAM_EXPLORER_HTML.contains("miner --cores 1 --payout"));
        assert!(VERNAM_EXPLORER_HTML.contains("miner --cores 1 --validator-keystore"));
        assert!(VERNAM_EXPLORER_HTML.contains("window.location.origin"));
        assert!(VERNAM_EXPLORER_HTML.contains("./target/release/vernam-rs"));
        assert!(VERNAM_EXPLORER_HTML.contains("${wallet} create"));
        assert!(VERNAM_EXPLORER_HTML.contains("${wallet} send-private"));
        assert!(VERNAM_EXPLORER_HTML.contains("${bin} node --bind 0.0.0.0:8080 --advertise"));
        assert!(VERNAM_EXPLORER_HTML.contains("setInterval(tick, POLL_MS)"));
        assert!(
            !VERNAM_EXPLORER_HTML.contains("88.216.62.115"),
            "explorer must not hardcode any centralized operator VPS IP"
        );
        assert!(VERNAM_EXPLORER_HTML.contains("seed.vernam.network:8080"));
        assert!(
            !VERNAM_EXPLORER_HTML.contains("| bash"),
            "explorer Quick Join CLI must use inspect-first git clone, not curl | bash"
        );
    }

    #[test]
    fn test_explorer_has_zero_external_cdn_dependencies() {
        let lower = VERNAM_EXPLORER_HTML.to_ascii_lowercase();
        let forbidden = [
            "http://",
            "https://",
            "<script src=",
            "<link rel=\"stylesheet\"",
            "cdn.jsdelivr.net",
            "unpkg.com",
            "cdnjs.cloudflare.com",
            "fonts.googleapis.com",
            "tailwindcss.com",
        ];
        for needle in forbidden {
            assert!(
                !lower.contains(needle),
                "explorer HTML must remain 100% offline/air-gapped (found forbidden external reference: {needle})"
            );
        }
    }
}
