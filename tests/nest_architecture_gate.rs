//! Stable-Rust `nest-lint` Architectural Enforcement Gate (`tests/nest_architecture_gate.rs`).
//!
//! Enforces zero external crates, strict Nest crate DAG sealing (`CRIT-R2-01`),
//! `#![no_std]` / `#![forbid(unsafe_code)]` kernel purity via a pure-Rust
//! comment/string/raw-string/char-literal-stripping lexer, zero `mem::forget`
//! across Ring 0 / Ring 2 crates, zero em/en dashes, and Lean 4 axiom hygiene.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

// ============================================================================
// Zero-Dependency JSON Parser (for `cargo metadata --format-version 1`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum JsonVal {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<JsonVal>),
    Object(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> &BTreeMap<String, JsonVal> {
        match self {
            JsonVal::Object(m) => m,
            other => panic!("expected JSON object, got {:?}", other),
        }
    }

    fn as_arr(&self) -> &[JsonVal] {
        match self {
            JsonVal::Array(v) => v,
            other => panic!("expected JSON array, got {:?}", other),
        }
    }

    fn as_str(&self) -> &str {
        match self {
            JsonVal::Str(s) => s.as_str(),
            other => panic!("expected JSON string, got {:?}", other),
        }
    }

    fn is_null(&self) -> bool {
        matches!(self, JsonVal::Null)
    }

    fn get(&self, key: &str) -> &JsonVal {
        self.as_obj()
            .get(key)
            .unwrap_or_else(|| panic!("missing JSON key '{}'", key))
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            other => Err(format!(
                "expected '{}' at {}, got {:?}",
                expected as char, self.pos, other
            )),
        }
    }

    fn parse_root(&mut self) -> Result<JsonVal, String> {
        let val = self.parse_value()?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(format!("trailing bytes at {}", self.pos));
        }
        Ok(val)
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| format!("unexpected EOF at {}", self.pos))?;
        match b {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string().map(JsonVal::Str),
            b't' => self.parse_literal(b"true", JsonVal::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonVal::Bool(false)),
            b'n' => self.parse_literal(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(format!("unexpected byte 0x{:02x} at {}", other, self.pos)),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes.len() - self.pos >= lit.len()
            && &self.bytes[self.pos..self.pos + lit.len()] == lit
        {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid literal at {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-') {
                self.pos += 1;
            } else {
                break;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| format!("utf8 number error: {}", e))?;
        Ok(JsonVal::Number(s.to_string()))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.bytes.len() - self.pos < 4 {
            return Err(format!("truncated unicode escape at {}", self.pos));
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|e| format!("hex utf8 error: {}", e))?;
        let code = u16::from_str_radix(s, 16).map_err(|e| format!("hex error: {}", e))?;
        self.pos += 4;
        Ok(code)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self.peek().ok_or("unterminated escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code)
                            && self.bytes.len() - self.pos >= 6
                            && &self.bytes[self.pos..self.pos + 2] == b"\\u"
                        {
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            let cp = 0x10000
                                + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                            out.push(char::from_u32(cp).unwrap_or('\u{FFFD}'));
                        } else {
                            out.push(char::from_u32(code as u32).unwrap_or('\u{FFFD}'));
                        }
                    }
                    other => {
                        return Err(format!("invalid escape '\\{}' at {}", other as char, self.pos));
                    }
                }
            } else if b < 0x80 {
                out.push(b as char);
                self.pos += 1;
            } else {
                let tail = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|e| format!("utf8 string error: {}", e))?;
                let ch = tail.chars().next().ok_or("utf8 eof")?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated string".to_string())
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'[')?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Array(items));
                }
                other => return Err(format!("array expected ',' or ']', got {:?}", other)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'{')?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':')?;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Object(map));
                }
                other => return Err(format!("object expected ',' or '}}', got {:?}", other)),
            }
        }
    }
}

fn parse_json(input: &str) -> JsonVal {
    JsonParser::new(input)
        .parse_root()
        .unwrap_or_else(|e| panic!("JSON parse failed: {}", e))
}

// ============================================================================
// Pure-Rust Comment / String / Raw-String / Char-Literal Stripping Lexer
// ============================================================================

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Replace all Rust comments (`//`, nested `/* ... */`), normal/byte/C string literals,
/// raw string literals (`r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`), and char/byte
/// literals (`'a'`, `'\''`, `b'x'`) with ASCII spaces while preserving newlines (`\n`)
/// and exact byte/line structure. Raw identifiers (`r#ident`) are normalized to `ident`.
fn strip_rust_comments_and_literals(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = Vec::with_capacity(len);
    let mut i = 0usize;

    while i < len {
        let b = bytes[i];

        // Line comment: // ... \n
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            out.push(b' ');
            out.push(b' ');
            i += 2;
            while i < len && bytes[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
            continue;
        }

        // Nested block comment: /* ... /* ... */ ... */
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let mut depth = 1usize;
            out.push(b' ');
            out.push(b' ');
            i += 2;
            while i < len && depth > 0 {
                if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                    depth += 1;
                    out.push(b' ');
                    out.push(b' ');
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    depth -= 1;
                    out.push(b' ');
                    out.push(b' ');
                    i += 2;
                } else {
                    out.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
            }
            continue;
        }

        // Raw string literal: r#"..."#, br#"..."#, cr#"..."# (and raw ident r#foo)
        let prev_is_ident = i > 0 && is_ident_continue(bytes[i - 1]);
        if !prev_is_ident {
            let prefix_len = if b == b'r' {
                Some(1usize)
            } else if (b == b'b' || b == b'c') && i + 1 < len && bytes[i + 1] == b'r' {
                Some(2usize)
            } else {
                None
            };

            if let Some(plen) = prefix_len {
                let mut j = i + plen;
                let mut hashes = 0usize;
                while j < len && bytes[j] == b'#' {
                    hashes += 1;
                    j += 1;
                }
                if j < len && bytes[j] == b'"' {
                    // Raw string literal!
                    let start_content = j + 1;
                    for _ in i..start_content {
                        out.push(b' ');
                    }
                    i = start_content;
                    while i < len {
                        if bytes[i] == b'"' {
                            let mut h = 0usize;
                            while h < hashes && i + 1 + h < len && bytes[i + 1 + h] == b'#' {
                                h += 1;
                            }
                            if h == hashes {
                                for _ in 0..=(hashes) {
                                    out.push(b' ');
                                }
                                i += 1 + hashes;
                                break;
                            }
                        }
                        out.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                        i += 1;
                    }
                    continue;
                } else if plen == 1
                    && hashes == 1
                    && j < len
                    && is_ident_start(bytes[j])
                {
                    // Raw identifier `r#ident`: strip `r#` prefix so forbidden identifiers
                    // like `r#unsafe` cannot bypass keyword checks!
                    out.push(b' ');
                    out.push(b' ');
                    i = j;
                    continue;
                }
            }

            // Byte or C string literal: b"..." or c"..."
            if (b == b'b' || b == b'c') && i + 1 < len && bytes[i + 1] == b'"' {
                out.push(b' ');
                out.push(b' ');
                i += 2;
                while i < len {
                    let c = bytes[i];
                    if c == b'\\' && i + 1 < len {
                        out.push(b' ');
                        out.push(if bytes[i + 1] == b'\n' { b'\n' } else { b' ' });
                        i += 2;
                    } else if c == b'"' {
                        out.push(b' ');
                        i += 1;
                        break;
                    } else {
                        out.push(if c == b'\n' { b'\n' } else { b' ' });
                        i += 1;
                    }
                }
                continue;
            }

            // Byte char literal: b'x' or b'\x7f'
            if b == b'b' && i + 1 < len && bytes[i + 1] == b'\'' {
                out.push(b' ');
                out.push(b' ');
                i += 2;
                while i < len {
                    let c = bytes[i];
                    if c == b'\\' && i + 1 < len {
                        out.push(b' ');
                        out.push(b' ');
                        i += 2;
                    } else if c == b'\'' {
                        out.push(b' ');
                        i += 1;
                        break;
                    } else {
                        out.push(if c == b'\n' { b'\n' } else { b' ' });
                        i += 1;
                    }
                }
                continue;
            }
        }

        // Standard string literal: "..."
        if b == b'"' {
            out.push(b' ');
            i += 1;
            while i < len {
                let c = bytes[i];
                if c == b'\\' && i + 1 < len {
                    out.push(b' ');
                    out.push(if bytes[i + 1] == b'\n' { b'\n' } else { b' ' });
                    i += 2;
                } else if c == b'"' {
                    out.push(b' ');
                    i += 1;
                    break;
                } else {
                    out.push(if c == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
            }
            continue;
        }

        // Char literal vs lifetime:
        // Char literals have either `'\...'` or `'<single_char>'`.
        if b == b'\'' && i + 1 < len {
            if bytes[i + 1] == b'\\' {
                out.push(b' ');
                out.push(b' ');
                i += 2;
                while i < len {
                    let c = bytes[i];
                    out.push(if c == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                    if c == b'\'' {
                        break;
                    }
                }
                continue;
            } else if let Ok(tail) = std::str::from_utf8(&bytes[i + 1..]) {
                if let Some(ch) = tail.chars().next() {
                    let after = i + 1 + ch.len_utf8();
                    if ch != '\n' && ch != '\'' && after < len && bytes[after] == b'\'' {
                        for _ in i..=after {
                            out.push(b' ');
                        }
                        i = after + 1;
                        continue;
                    }
                }
            }
        }

        out.push(b);
        i += 1;
    }

    String::from_utf8(out).expect("masked Rust source remains valid UTF-8")
}

/// Remove `#[cfg(test)]` items (modules, functions, impl blocks, etc.) from already
/// comment/literal-stripped Rust code using exact brace/semicolon balancing.
fn strip_cfg_test_items(stripped: &str) -> String {
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut out = Vec::with_capacity(len);
    let mut i = 0usize;

    while i < len {
        if bytes[i] == b'#' && i + 1 < len && bytes[i + 1] == b'[' {
            // Find matching closing `]` of outer attribute.
            let attr_start = i;
            let mut j = i + 2;
            let mut bracket_depth = 1usize;
            while j < len && bracket_depth > 0 {
                if bytes[j] == b'[' {
                    bracket_depth += 1;
                } else if bytes[j] == b']' {
                    bracket_depth -= 1;
                }
                j += 1;
            }
            let attr_compact: String = stripped[attr_start..j]
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect();

            if attr_compact == "#[cfg(test)]" {
                // Skip this attribute, any stacked attributes, and the attached item body.
                let mut k = j;
                // First mask the attribute itself preserving newlines.
                for &b in &bytes[attr_start..j] {
                    out.push(if b == b'\n' { b'\n' } else { b' ' });
                }
                // Advance past whitespace and any additional attributes #[...] on the item.
                loop {
                    while k < len && bytes[k].is_ascii_whitespace() {
                        out.push(if bytes[k] == b'\n' { b'\n' } else { b' ' });
                        k += 1;
                    }
                    if k + 1 < len && bytes[k] == b'#' && bytes[k + 1] == b'[' {
                        let mut bd = 1usize;
                        out.push(b' ');
                        out.push(b' ');
                        k += 2;
                        while k < len && bd > 0 {
                            if bytes[k] == b'[' {
                                bd += 1;
                            } else if bytes[k] == b']' {
                                bd -= 1;
                            }
                            out.push(if bytes[k] == b'\n' { b'\n' } else { b' ' });
                            k += 1;
                        }
                    } else {
                        break;
                    }
                }
                // Now consume until either `{ ... }` finishes or `;` terminates the item.
                let mut brace_depth = 0usize;
                let mut saw_brace = false;
                while k < len {
                    let c = bytes[k];
                    out.push(if c == b'\n' { b'\n' } else { b' ' });
                    k += 1;
                    if c == b'{' {
                        saw_brace = true;
                        brace_depth += 1;
                    } else if c == b'}' && saw_brace {
                        brace_depth -= 1;
                        if brace_depth == 0 {
                            break;
                        }
                    } else if c == b';' && !saw_brace {
                        break;
                    }
                }
                i = k;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }

    String::from_utf8(out).expect("cfg(test)-stripped source remains valid UTF-8")
}

/// Scan comment/literal-stripped Rust code for exact identifier tokens and forbidden patterns.
fn find_forbidden_tokens(
    rel_path: &str,
    code: &str,
    check_no_std_purity: bool,
    check_mem_forget: bool,
) -> Vec<String> {
    let mut violations = Vec::new();
    let bytes = code.as_bytes();
    let len = bytes.len();

    let line_of = |offset: usize| -> usize {
        bytes[..offset].iter().filter(|&&b| b == b'\n').count() + 1
    };

    let mut i = 0usize;
    while i < len {
        if is_ident_start(bytes[i]) {
            let start = i;
            i += 1;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let ident = &code[start..i];

            // Skip whitespace after identifier to inspect following punctuation.
            let mut next = i;
            while next < len && bytes[next].is_ascii_whitespace() {
                next += 1;
            }

            if check_no_std_purity {
                if ident == "unsafe" {
                    violations.push(format!(
                        "{}:{}: forbidden `unsafe` token",
                        rel_path,
                        line_of(start)
                    ));
                }
                if ident == "f32" || ident == "f64" {
                    violations.push(format!(
                        "{}:{}: forbidden floating-point type `{}`",
                        rel_path,
                        line_of(start),
                        ident
                    ));
                }
                if ident == "std" && next + 1 < len && &bytes[next..next + 2] == b"::" {
                    violations.push(format!(
                        "{}:{}: forbidden `std::` path in no_std crate",
                        rel_path,
                        line_of(start)
                    ));
                }
                if ident == "panic" && next < len && bytes[next] == b'!' {
                    violations.push(format!(
                        "{}:{}: forbidden `panic!` macro in kernel crate",
                        rel_path,
                        line_of(start)
                    ));
                }
                if ident == "unwrap" && next < len && bytes[next] == b'(' {
                    // Check preceding non-whitespace byte is `.`
                    let mut prev = start;
                    while prev > 0 && bytes[prev - 1].is_ascii_whitespace() {
                        prev -= 1;
                    }
                    if prev > 0 && bytes[prev - 1] == b'.' {
                        violations.push(format!(
                            "{}:{}: forbidden `.unwrap()` call in kernel crate",
                            rel_path,
                            line_of(start)
                        ));
                    }
                }
                if ident == "expect" && next < len && bytes[next] == b'(' {
                    let mut prev = start;
                    while prev > 0 && bytes[prev - 1].is_ascii_whitespace() {
                        prev -= 1;
                    }
                    if prev > 0 && bytes[prev - 1] == b'.' {
                        violations.push(format!(
                            "{}:{}: forbidden `.expect(...)` call in kernel crate",
                            rel_path,
                            line_of(start)
                        ));
                    }
                }
            }

            if check_mem_forget && ident == "mem" && next + 1 < len && &bytes[next..next + 2] == b"::"
            {
                let mut after_colons = next + 2;
                while after_colons < len && bytes[after_colons].is_ascii_whitespace() {
                    after_colons += 1;
                }
                if code[after_colons..].starts_with("forget") {
                    let end = after_colons + "forget".len();
                    if end == len || !is_ident_continue(bytes[end]) {
                        violations.push(format!(
                            "{}:{}: forbidden `mem::forget` call",
                            rel_path,
                            line_of(start)
                        ));
                    }
                }
            }
            continue;
        }
        i += 1;
    }

    violations
}

fn contains_crate_attribute(stripped: &str, attr_compact_target: &str) -> bool {
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i + 2 < len {
        if bytes[i] == b'#' && bytes[i + 1] == b'!' && bytes[i + 2] == b'[' {
            let start = i;
            let mut j = i + 3;
            let mut depth = 1usize;
            while j < len && depth > 0 {
                if bytes[j] == b'[' {
                    depth += 1;
                } else if bytes[j] == b']' {
                    depth -= 1;
                }
                j += 1;
            }
            let compact: String = stripped[start..j]
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect();
            if compact == attr_compact_target {
                return true;
            }
            i = j;
            continue;
        }
        i += 1;
    }
    false
}

// ============================================================================
// Helpers: Workspace Paths, Cargo Metadata, Directory Walking
// ============================================================================

fn manifest_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn run_cargo_metadata(no_deps: bool) -> JsonVal {
    let mut cmd = Command::new("cargo");
    cmd.arg("metadata").arg("--format-version").arg("1");
    if no_deps {
        cmd.arg("--no-deps");
    }
    let output = cmd
        .current_dir(manifest_dir())
        .output()
        .expect("failed to execute `cargo metadata`");
    assert!(
        output.status.success(),
        "`cargo metadata` failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("cargo metadata utf8");
    parse_json(&stdout)
}

fn collect_files_recursive(root: &Path, skip_dir_names: &[&str], out: &mut Vec<PathBuf>) {
    if !root.exists() {
        return;
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(root)
        .unwrap_or_else(|e| panic!("failed to read_dir {}: {}", root.display(), e))
        .map(|res| res.expect("dir entry").path())
        .collect();
    entries.sort();

    for path in entries {
        if path.is_dir() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                if skip_dir_names.contains(&name) {
                    continue;
                }
            }
            collect_files_recursive(&path, skip_dir_names, out);
        } else if path.is_file() {
            out.push(path);
        }
    }
}

fn rel_display(path: &Path) -> String {
    let root = manifest_dir();
    path.strip_prefix(&root)
        .unwrap_or(path)
        .to_string_lossy()
        .to_string()
}

// ============================================================================
// Architectural Gate Tests
// ============================================================================

#[test]
fn test_zero_external_crates() {
    let full = run_cargo_metadata(false);
    let no_deps = run_cargo_metadata(true);

    let full_pkgs = full.get("packages").as_arr();
    assert!(!full_pkgs.is_empty(), "workspace packages must be non-empty");
    for pkg in full_pkgs {
        let name = pkg.get("name").as_str();
        assert!(
            pkg.get("source").is_null(),
            "forbidden external crate in resolved graph: {} (source={:?})",
            name,
            pkg.get("source")
        );
        for dep in pkg.get("dependencies").as_arr() {
            assert!(
                dep.get("source").is_null(),
                "package '{}' declares external dependency '{}' (source={:?})",
                name,
                dep.get("name").as_str(),
                dep.get("source")
            );
        }
    }

    let ws_pkgs = no_deps.get("packages").as_arr();
    assert_eq!(
        full_pkgs.len(),
        ws_pkgs.len(),
        "resolved package count ({}) exceeds workspace member count ({})",
        full_pkgs.len(),
        ws_pkgs.len()
    );
}

#[test]
fn test_nest_cargo_dag_sealing() {
    let meta = run_cargo_metadata(true);
    let mut deps_by_pkg: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for pkg in meta.get("packages").as_arr() {
        let name = pkg.get("name").as_str().to_string();
        let mut deps = BTreeSet::new();
        for dep in pkg.get("dependencies").as_arr() {
            deps.insert(dep.get("name").as_str().to_string());
        }
        deps_by_pkg.insert(name, deps);
    }

    let get_deps = |pkg: &str| -> &BTreeSet<String> {
        deps_by_pkg
            .get(pkg)
            .unwrap_or_else(|| panic!("expected workspace crate '{}'", pkg))
    };

    // 1. vernam-mem & vernam-rdtsc are pure zero-dependency leaves.
    assert!(
        get_deps("vernam-mem").is_empty(),
        "vernam-mem must have 0 dependencies, got {:?}",
        get_deps("vernam-mem")
    );
    assert!(
        get_deps("vernam-rdtsc").is_empty(),
        "vernam-rdtsc must have 0 dependencies, got {:?}",
        get_deps("vernam-rdtsc")
    );

    // 2. vernam-simd has 0 dependencies on vernam-primitives, vernam-kernel, or vernam-persist.
    let simd_deps = get_deps("vernam-simd");
    for forbidden in ["vernam-primitives", "vernam-kernel", "vernam-persist"] {
        assert!(
            !simd_deps.contains(forbidden),
            "vernam-simd must not depend on {}",
            forbidden
        );
    }

    // 3. vernam-primitives depends ONLY on vernam-mem.
    let expected_prim: BTreeSet<String> = ["vernam-mem".to_string()].into_iter().collect();
    assert_eq!(
        get_deps("vernam-primitives"),
        &expected_prim,
        "vernam-primitives must depend ONLY on vernam-mem"
    );

    // 4. vernam-kernel depends ONLY on vernam-primitives and vernam-mem.
    let expected_kernel: BTreeSet<String> = ["vernam-mem".to_string(), "vernam-primitives".to_string()]
        .into_iter()
        .collect();
    assert_eq!(
        get_deps("vernam-kernel"),
        &expected_kernel,
        "vernam-kernel must depend ONLY on vernam-primitives and vernam-mem"
    );

    // 5. vernam-persist depends ONLY on vernam-kernel, vernam-primitives, and vernam-mem.
    let expected_persist: BTreeSet<String> = [
        "vernam-kernel".to_string(),
        "vernam-mem".to_string(),
        "vernam-primitives".to_string(),
    ]
    .into_iter()
    .collect();
    assert_eq!(
        get_deps("vernam-persist"),
        &expected_persist,
        "vernam-persist must depend ONLY on vernam-kernel, vernam-primitives, and vernam-mem"
    );

    // 5b. vernam-mainnet-node depends ONLY on vernam-primitives, vernam-persist, vernam-mem,
    // and vernam-rdtsc (NEVER vernam-kernel and NEVER vernam-rs).
    let expected_minimal_node: BTreeSet<String> = [
        "vernam-mem".to_string(),
        "vernam-persist".to_string(),
        "vernam-primitives".to_string(),
        "vernam-rdtsc".to_string(),
    ]
    .into_iter()
    .collect();
    assert_eq!(
        get_deps("vernam-mainnet-node"),
        &expected_minimal_node,
        "vernam-mainnet-node must depend ONLY on vernam-primitives, vernam-persist, vernam-mem, and vernam-rdtsc"
    );

    // 6. CRIT-R2-01 sealing check:
    // No non-root workspace crate other than `vernam-persist` may EVER depend on `vernam-kernel`.
    // Once `vernam-rs` wires `vernam-persist` in `[dependencies]`, `vernam-rs` MUST ALSO NOT
    // depend on `vernam-kernel`, automatically enforcing strict global sealing on merge!
    let root_wired_persist = get_deps("vernam-rs").contains("vernam-persist");
    for (pkg, deps) in &deps_by_pkg {
        if pkg == "vernam-persist" {
            continue;
        }
        if pkg == "vernam-rs" && !root_wired_persist {
            // Pre-merge state before `feat/v5.0-nest-wiring` wires `vernam-persist` into root.
            continue;
        }
        assert!(
            !deps.contains("vernam-kernel"),
            "CRIT-R2-01 violation: crate '{}' must NOT depend on `vernam-kernel` (only `vernam-persist` may)",
            pkg
        );
    }

    // 7. Verify `vernam-persist/src/lib.rs` NEVER re-exports private kernel internals.
    let persist_lib_path = manifest_dir().join("vernam-persist/src/lib.rs");
    let persist_lib = fs::read_to_string(&persist_lib_path).expect("read vernam-persist/src/lib.rs");
    let persist_stripped = strip_rust_comments_and_literals(&persist_lib);
    for forbidden_reexport in [
        "pub use vernam_kernel;",
        "KernelEngine",
        "StagedKernelCommit",
        "finalize_staged_infallible",
    ] {
        assert!(
            !persist_stripped.contains(forbidden_reexport),
            "vernam-persist/src/lib.rs must never expose `{}`",
            forbidden_reexport
        );
    }
}

#[test]
fn test_stable_rust_lexer_self_check_and_kernel_purity() {
    // Self-test lexer against tricky Rust comment/string/raw-string/char/lifetime/cfg(test) cases.
    let sample = r###"
        // unsafe f64 std::fs panic!() .unwrap() .expect("x") mem::forget(a)
        /* outer /* nested unsafe f32 */ still comment panic!() */
        pub fn clean<'a>(x: &'a u8) -> char {
            let _s1 = "unsafe f64 std::io panic!() .unwrap() .expect(\"a\")";
            let _s2 = r##" unsafe f32 "nested" std::mem::forget(x) "##;
            let _s3 = br#"panic!() .unwrap()"#;
            let _c1 = '"';
            let _c2 = '\'';
            let _c3 = b'x';
            'a'
        }
        #[cfg(test)]
        mod tests {
            #[test]
            fn ok_in_tests() {
                let x = Some(1).unwrap();
                if x == 0 { panic!("allowed only in cfg(test)"); }
            }
        }
    "###;
    let masked = strip_rust_comments_and_literals(sample);
    let prod_only = strip_cfg_test_items(&masked);
    assert!(
        find_forbidden_tokens("<sample>", &prod_only, true, true).is_empty(),
        "lexer self-test produced false positives: {:?}",
        find_forbidden_tokens("<sample>", &prod_only, true, true)
    );

    // Negative self-tests: real violations MUST be caught (including raw ident `r#unsafe`).
    let bad_sample = "fn bad() { let _ = r#unsafe; let _x: f64 = 0.0; let _ = core::mem::forget(1); }";
    let bad_masked = strip_rust_comments_and_literals(bad_sample);
    let bad_hits = find_forbidden_tokens("<bad>", &bad_masked, true, true);
    assert_eq!(
        bad_hits.len(),
        3,
        "expected 3 caught violations, got {:?}",
        bad_hits
    );

    // 1. Crate-level attributes on Ring 0 & Ring 2 roots.
    for (rel, req_attrs) in [
        (
            "vernam-primitives/src/lib.rs",
            &["#![no_std]", "#![forbid(unsafe_code)]"][..],
        ),
        (
            "vernam-kernel/src/lib.rs",
            &["#![no_std]", "#![forbid(unsafe_code)]"][..],
        ),
        (
            "vernam-persist/src/lib.rs",
            &["#![forbid(unsafe_code)]"][..],
        ),
        (
            "vernam-mainnet-node/src/lib.rs",
            &["#![forbid(unsafe_code)]"][..],
        ),
        (
            "vernam-mainnet-node/src/main.rs",
            &["#![forbid(unsafe_code)]"][..],
        ),
    ] {
        let p = manifest_dir().join(rel);
        let src = fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {}", rel, e));
        let stripped = strip_rust_comments_and_literals(&src);
        for attr in req_attrs {
            assert!(
                contains_crate_attribute(&stripped, attr),
                "{} is missing required crate attribute `{}`",
                rel,
                attr
            );
        }
    }

    // 2. Scan all `.rs` files in `vernam-primitives/src` and `vernam-kernel/src` for
    // zero `unsafe`, `f32`, `f64`, `std::`, `panic!`, `.unwrap()`, `.expect(` outside `#[cfg(test)]`,
    // and zero `mem::forget` anywhere.
    let mut violations = Vec::new();
    for dir_rel in ["vernam-primitives/src", "vernam-kernel/src"] {
        let mut files = Vec::new();
        collect_files_recursive(&manifest_dir().join(dir_rel), &[], &mut files);
        assert!(!files.is_empty(), "{} must contain Rust files", dir_rel);
        for file in files {
            if file.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let rel = rel_display(&file);
            let src = fs::read_to_string(&file).expect("read rs file");
            let stripped = strip_rust_comments_and_literals(&src);
            let prod = strip_cfg_test_items(&stripped);
            violations.extend(find_forbidden_tokens(&rel, &prod, true, false));
            violations.extend(find_forbidden_tokens(&rel, &stripped, false, true));
        }
    }

    // 3. Scan `vernam-persist/src` for zero `mem::forget` anywhere.
    let mut persist_files = Vec::new();
    collect_files_recursive(&manifest_dir().join("vernam-persist/src"), &[], &mut persist_files);
    assert!(!persist_files.is_empty());
    for file in persist_files {
        if file.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let rel = rel_display(&file);
        let src = fs::read_to_string(&file).expect("read persist rs file");
        let stripped = strip_rust_comments_and_literals(&src);
        violations.extend(find_forbidden_tokens(&rel, &stripped, false, true));
    }

    assert!(
        violations.is_empty(),
        "Kernel purity violations detected:\n{}",
        violations.join("\n")
    );
}

#[test]
fn test_zero_em_en_dashes() {
    let root = manifest_dir();
    let strict_dashes = env::var("VRNM_STRICT_DASHES").as_deref() == Ok("1")
        || run_cargo_metadata(true)
            .get("packages")
            .as_arr()
            .iter()
            .find(|p| p.get("name").as_str() == "vernam-rs")
            .map(|p| {
                p.get("dependencies")
                    .as_arr()
                    .iter()
                    .any(|d| d.get("name").as_str() == "vernam-persist")
            })
            .unwrap_or(false);

    let scan_dirs = [
        "vernam-primitives",
        "vernam-kernel",
        "vernam-persist",
        "vernam-mainnet-node",
        "vernam-mem",
        "vernam-rdtsc",
        "vernam-simd",
        "vernam-subnet-kit",
        "vernam-bench",
        "formal",
    ];
    let mut files = Vec::new();
    for dir in scan_dirs {
        collect_files_recursive(&root.join(dir), &[".lake", "target"], &mut files);
    }
    files.push(root.join("tests/lean_conformance.rs"));
    files.push(root.join("tests/nest_architecture_gate.rs"));

    let mut bad = Vec::new();
    for file in files {
        let Ok(text) = fs::read_to_string(&file) else {
            continue;
        };
        let rel = rel_display(&file);
        for (line_idx, line) in text.lines().enumerate() {
            if line.contains('\u{2014}') || line.contains('\u{2013}') {
                let line_no = line_idx + 1;
                // Track the single pre-existing legacy doc-comment line in `state_transition.rs:4`
                // until the wiring/cleanup branch edits `vernam-kernel/`.
                if !strict_dashes
                    && rel == "vernam-kernel/src/state_transition.rs"
                    && line_no == 4
                    && line.trim_start().starts_with("//!")
                {
                    eprintln!(
                        "[nest-lint] KNOWN LEGACY EM-DASH pending cleanup: {}:{}",
                        rel, line_no
                    );
                    continue;
                }
                bad.push(format!("{}:{}: contains em-dash or en-dash", rel, line_no));
            }
        }
    }

    assert!(
        bad.is_empty(),
        "Forbidden em-dash (U+2014) or en-dash (U+2013) found:\n{}",
        bad.join("\n")
    );
}

#[test]
fn test_lean_axiom_audit_gate() {
    // Skip cleanly only if `lake` is not installed on PATH.
    let lake_ok = Command::new("lake")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !lake_ok {
        eprintln!("[nest-lint] `lake` not found on PATH; skipping Lean 4 axiom audit.");
        return;
    }

    let formal_dir = manifest_dir().join("formal");
    let build = Command::new("lake")
        .args(["build", "VernamKernel"])
        .current_dir(&formal_dir)
        .output()
        .expect("failed to invoke `lake build VernamKernel`");
    assert!(
        build.status.success(),
        "`lake build VernamKernel` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let script = formal_dir.join("scripts/verify_axioms.sh");
    let audit = Command::new("bash")
        .arg(&script)
        .current_dir(&formal_dir)
        .output()
        .unwrap_or_else(|e| panic!("failed to run {}: {}", script.display(), e));

    let stdout = String::from_utf8_lossy(&audit.stdout);
    let stderr = String::from_utf8_lossy(&audit.stderr);
    assert!(
        audit.status.success(),
        "Lean 4 axiom audit failed (status={}):\nstdout:\n{}\nstderr:\n{}",
        audit.status,
        stdout,
        stderr
    );
    assert!(
        stdout.contains("0 sorryAx")
            && stdout.contains("0 Lean.ofReduceBool")
            && stdout.contains("0 Lean.trustCompiler")
            && stdout.contains("PASS:"),
        "Lean 4 axiom audit output missing expected PASS markers:\n{}",
        stdout
    );
}
