//! Speed-of-Light RTT Geo-Triangulation & Uncompressible Pad-Vault Audits for Vernam (VRNM).
//!
//! Pure information-theoretic cryptography over the Mersenne prime field `F_(2^127 - 1)`:
//! - Zero external crates, zero computational cryptography (no SHA-256, RSA, ECDSA, AES).
//! - Unconditional 1-instruction distance-bounding probe response `y = x * r + s mod (2^127 - 1)`
//!   using strictly single-use non-`Copy`/non-`Clone` [`DistanceProbeKey`]s with volatile
//!   memory zeroization on `Drop` and redacted `Debug`.
//! - Physical speed-of-light RTT verification combining:
//!   1. Tight local Voronoi cell anchor RTT bound (`<= local_cell_max_rtt_us`), defeating
//!      artificial delay spoofing from remote datacenters.
//!   2. Global vacuum light-speed lower bound (`d_geodesic <= (c_vac / 2) * RTT_min`),
//!      rejecting superluminal location spoofing.
//!   3. Silica-fiber routing-stretch upper bound (`RTT_min <= base_overhead + stretch * RTT_fiber`),
//!      rejecting VPN, Tor, and multi-hop tunneling relays.
//!   4. Constant-time (`ct_eq_16`) Carter-Wegman MAC verification on every anchor attestation.
//! - Tight-deadline random-offset Carter-Wegman [`PadVaultStorageAudit`] proving local storage
//!   of uncompressible high-entropy pad pages within `rtt_min + 10ms`.

use std::collections::BTreeSet;
use std::error::Error;
use std::fmt;

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, mul_mod, random_field_elem, random_nonzero_field_elem, reduce,
    zeroize_slice, zeroize_u128,
};

/// Mean Earth radius in kilometers (IUGG WGS84 mean radius).
pub const EARTH_RADIUS_KM: f64 = 6_371.0088;

/// Speed of light in vacuum in kilometers per second (`299,792.458 km/s`).
pub const SPEED_OF_LIGHT_VACUUM_KM_PER_S: f64 = 299_792.458;

/// Refractive index of standard single-mode silica optical fiber (`n ~= 1.468`).
pub const SILICA_FIBER_REFRACTIVE_INDEX: f64 = 1.468;

/// Default maximum RTT to a local Voronoi cell anchor (`1.5 ms = 1,500 us`), giving a physical
/// vacuum light-speed radius of `224.8 km < 250 km = DEFAULT_MIN_ANCHOR_SEPARATION_KM / 2` so
/// neighboring Voronoi local RTT balls are strictly disjoint even under vacuum propagation (`H-08`).
pub const DEFAULT_LOCAL_CELL_MAX_RTT_US: u64 = 1_500;

/// Default maximum silica-fiber routing stretch multiplier (`2.5x` great-circle fiber RTT).
pub const DEFAULT_MAX_FIBER_STRETCH: f64 = 2.5;

/// Default fixed packet/router processing overhead allowance (`2 ms = 2,000 us`)
/// added on top of stretched silica-fiber propagation RTT (tightened from 8 ms for `H-08`).
pub const DEFAULT_BASE_PROCESSING_OVERHEAD_US: u64 = 2_000;

/// Maximum physically possible one-way radius (km) reachable within `rtt_us` at vacuum speed of
/// light `c_vac`: `r_max = (c_vac / 2) * (rtt_us / 1e6)` (`H-08`).
#[inline]
pub fn max_local_radius_km(local_cell_max_rtt_us: u64) -> f64 {
    (SPEED_OF_LIGHT_VACUUM_KM_PER_S * 0.5) * (local_cell_max_rtt_us as f64 / 1_000_000.0)
}

/// Default minimum number of distinct triangulation anchors required (`>= 3` for 2D trilateration).
pub const DEFAULT_MIN_TOTAL_ANCHORS: usize = 3;

/// Default minimum number of local Voronoi cell anchors required (`>= 1`).
pub const DEFAULT_MIN_LOCAL_ANCHORS: usize = 1;

/// Default minimum pairwise separation in kilometers between distinct-cell triangulation anchors.
pub const DEFAULT_MIN_ANCHOR_SEPARATION_KM: u64 = 500;

/// Default tight deadline slack for uncompressible Pad-Vault storage audits (`10 ms = 10,000 us`).
pub const DEFAULT_PAD_VAULT_DEADLINE_SLACK_US: u64 = 10_000;

/// Mean Earth radius in meters for deterministic integer geodesic consensus math.
const EARTH_RADIUS_METERS: u128 = 6_371_009;
/// Speed of light in vacuum in meters per second.
const SPEED_OF_LIGHT_VACUUM_M_PER_S: u128 = 299_792_458;
/// Silica fiber refractive index scaled by 1,000 (`1.468 * 1000`).
const SILICA_FIBER_INDEX_MILLI: u128 = 1_468;
const Q30: i128 = 1i128 << 30;
const Q30_U: u128 = 1u128 << 30;
const PI_Q30: i128 = 3_373_259_426;
const HALF_PI_Q30_U: u128 = 1_686_629_713;

// Domain separators in F_(2^127 - 1) for Carter-Wegman universal polynomial MACs.
const DOMAIN_ANCHOR_ATTESTATION: u128 = 0x5652_4E4D_0101;
const DOMAIN_PAD_VAULT_AUDIT: u128 = 0x5652_4E4D_0102;

// ============================================================================
// Errors
// ============================================================================

/// Error type for speed-of-light RTT geo-triangulation and pad-vault storage audits.
#[derive(Debug, Clone, PartialEq)]
pub enum TriangulationError {
    /// Non-canonical field element (`>= PRIME_P`) or zero multiplicative key supplied.
    NonCanonicalFieldElement(u128),
    /// Invalid latitude/longitude or configuration parameter.
    InvalidCoordinates(&'static str),
    /// Invalid verifier configuration.
    InvalidConfig(&'static str),
    /// Fewer distinct anchors than required for triangulation.
    InsufficientAnchors { provided: usize, required: usize },
    /// Duplicate anchor ID detected within a single attestation.
    DuplicateAnchor(u64),
    /// Anchor list length did not match supplied key list length.
    KeyCountMismatch { expected: usize, actual: usize },
    /// Anchor Carter-Wegman MAC tag failed constant-time verification.
    InvalidAnchorMac { anchor_id: u64 },
    /// Distance-bounding probe response failed constant-time verification.
    InvalidProbeResponse { anchor_id: u64 },
    /// Measured RTT violates the vacuum speed-of-light physical lower bound (superluminal claim).
    SuperluminalRtt {
        anchor_id: u64,
        geodesic_km: f64,
        measured_rtt_us: u64,
        min_vacuum_rtt_us: f64,
    },
    /// Measured RTT exceeds the silica-fiber routing-stretch upper bound (VPN/Tor/tunneling relay).
    FiberStretchExceeded {
        anchor_id: u64,
        geodesic_km: f64,
        measured_rtt_us: u64,
        max_allowed_rtt_us: f64,
    },
    /// No local Voronoi cell anchor satisfied the tight local RTT ceiling (remote DC spoofing).
    LocalVoronoiRttExceeded {
        claimed_cell_id: u16,
        best_local_rtt_us: Option<u64>,
        max_local_rtt_us: u64,
    },
    /// Claimed coordinates lie outside the claimed Voronoi cell (closer to another cell's anchor).
    VoronoiCellViolation {
        claimed_cell_id: u16,
        nearest_other_cell_id: u16,
        claimed_cell_dist_m: u64,
        other_cell_dist_m: u64,
    },
    /// Anchors lack required geographic diversity (need >= 3 distinct cells separated by >= min km).
    InsufficientAnchorDiversity {
        distinct_cells: usize,
        required_separation_km: u64,
    },
    /// Pad-vault audit request exceeded vault page/offset bounds.
    InvalidAuditOffset(&'static str),
    /// Pad-vault audit response arrived after the tight `rtt_min + slack` deadline.
    AuditDeadlineExceeded {
        audit_id: u64,
        observed_rtt_us: u64,
        max_deadline_us: u64,
    },
    /// Pad-vault audit Carter-Wegman MAC failed constant-time verification (stale/wrong page).
    PadVaultMacMismatch { audit_id: u64 },
}

impl fmt::Display for TriangulationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonCanonicalFieldElement(v) => {
                write!(f, "non-canonical field element {v} (>= PRIME_P)")
            }
            Self::InvalidCoordinates(msg) => write!(f, "invalid geo coordinates: {msg}"),
            Self::InvalidConfig(msg) => write!(f, "invalid triangulation config: {msg}"),
            Self::InsufficientAnchors { provided, required } => {
                write!(f, "insufficient anchors: provided {provided}, required {required}")
            }
            Self::DuplicateAnchor(id) => write!(f, "duplicate anchor id {id}"),
            Self::KeyCountMismatch { expected, actual } => {
                write!(f, "key count mismatch: expected {expected}, actual {actual}")
            }
            Self::InvalidAnchorMac { anchor_id } => {
                write!(f, "invalid Carter-Wegman MAC from anchor {anchor_id}")
            }
            Self::InvalidProbeResponse { anchor_id } => {
                write!(f, "invalid distance-bounding probe response for anchor {anchor_id}")
            }
            Self::SuperluminalRtt {
                anchor_id,
                geodesic_km,
                measured_rtt_us,
                min_vacuum_rtt_us,
            } => write!(
                f,
                "superluminal RTT from anchor {anchor_id}: {measured_rtt_us} us < vacuum min {min_vacuum_rtt_us:.1} us for {geodesic_km:.1} km"
            ),
            Self::FiberStretchExceeded {
                anchor_id,
                geodesic_km,
                measured_rtt_us,
                max_allowed_rtt_us,
            } => write!(
                f,
                "fiber stretch exceeded for anchor {anchor_id}: {measured_rtt_us} us > max {max_allowed_rtt_us:.1} us for {geodesic_km:.1} km"
            ),
            Self::LocalVoronoiRttExceeded {
                claimed_cell_id,
                best_local_rtt_us,
                max_local_rtt_us,
            } => write!(
                f,
                "local Voronoi cell {claimed_cell_id} RTT check failed: best={best_local_rtt_us:?} us, max={max_local_rtt_us} us"
            ),
            Self::VoronoiCellViolation {
                claimed_cell_id,
                nearest_other_cell_id,
                claimed_cell_dist_m,
                other_cell_dist_m,
            } => write!(
                f,
                "Voronoi cell violation: claimed cell {claimed_cell_id} ({claimed_cell_dist_m} m) is farther than cell {nearest_other_cell_id} ({other_cell_dist_m} m)"
            ),
            Self::InsufficientAnchorDiversity {
                distinct_cells,
                required_separation_km,
            } => write!(
                f,
                "insufficient anchor geographic diversity: {distinct_cells} distinct cells, require >= 3 cells separated by >= {required_separation_km} km"
            ),
            Self::InvalidAuditOffset(msg) => write!(f, "invalid pad-vault audit offset: {msg}"),
            Self::AuditDeadlineExceeded {
                audit_id,
                observed_rtt_us,
                max_deadline_us,
            } => write!(
                f,
                "pad-vault audit {audit_id} missed deadline: {observed_rtt_us} us > {max_deadline_us} us"
            ),
            Self::PadVaultMacMismatch { audit_id } => {
                write!(f, "pad-vault audit {audit_id} failed Carter-Wegman MAC verification")
            }
        }
    }
}

impl Error for TriangulationError {}

// ============================================================================
// Universal Polynomial Hash Helpers (Pure F_(2^127 - 1) IT Crypto)
// ============================================================================

#[inline]
fn poly_universal_hash_elems(r: u128, domain: u128, elems: &[u128]) -> u128 {
    let r = reduce(r);
    let mut acc = reduce(domain);
    acc = add_mod(mul_mod(acc, r), reduce(elems.len() as u128));
    for &e in elems {
        acc = add_mod(mul_mod(acc, r), reduce(e));
    }
    mul_mod(acc, r)
}

fn poly_universal_hash_bytes(r: u128, domain: u128, header: &[u128], bytes: &[u8]) -> u128 {
    let r = reduce(r);
    let mut acc = reduce(domain);
    acc = add_mod(mul_mod(acc, r), reduce(header.len() as u128));
    for &h in header {
        acc = add_mod(mul_mod(acc, r), reduce(h));
    }
    acc = add_mod(mul_mod(acc, r), reduce(bytes.len() as u128));
    for chunk in bytes.chunks(15) {
        let mut limb = [0u8; 16];
        limb[..chunk.len()].copy_from_slice(chunk);
        acc = add_mod(mul_mod(acc, r), u128::from_le_bytes(limb));
        zeroize_slice(&mut limb);
    }
    mul_mod(acc, r)
}

// ============================================================================
// 1. Single-Use Distance-Bounding Probe Key & 1-Instruction Responder
// ============================================================================

/// Strictly single-use distance-bounding probe key `(r, s)` in `F_(2^127 - 1)`.
///
/// Non-`Clone` and non-`Copy` by design so every rapid distance-bounding probe consumes a
/// fresh pair `(r, s)` and volatile-zeroizes it on `Drop`.
pub struct DistanceProbeKey {
    r: u128,
    s: u128,
}

impl DistanceProbeKey {
    /// Generate a matching `(prover_key, verifier_key)` pair from OS entropy.
    pub fn generate_pair() -> (Self, Self) {
        let r = random_nonzero_field_elem();
        let s = random_field_elem();
        (Self { r, s }, Self { r, s })
    }

    /// Construct a matching `(prover_key, verifier_key)` pair from validated canonical field elements.
    pub fn from_raw_pair(r: u128, s: u128) -> Result<(Self, Self), TriangulationError> {
        if r == 0 || r >= PRIME_P {
            return Err(TriangulationError::NonCanonicalFieldElement(r));
        }
        if s >= PRIME_P {
            return Err(TriangulationError::NonCanonicalFieldElement(s));
        }
        Ok((Self { r, s }, Self { r, s }))
    }
}

impl Drop for DistanceProbeKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

impl fmt::Debug for DistanceProbeKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DistanceProbeKey")
            .field("r", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

/// 1-instruction unconditional distance-bounding probe response in `F_(2^127 - 1)`:
///
/// `response = challenge_x * r + s (mod 2^127 - 1)`
///
/// Consumes and volatile-zeroizes `key` immediately upon completion. Because the response
/// requires only a single fused field multiply-add with zero branches or hashing, processing
/// jitter is sub-microsecond, tightening the physical speed-of-light RTT envelope.
#[inline]
pub fn respond_probe(challenge_x: u128, key: DistanceProbeKey) -> u128 {
    add_mod(mul_mod(reduce(challenge_x), key.r), key.s)
    // `key` drops here and volatile-zeroizes `(r, s)`.
}

/// Verify a distance-bounding probe response in constant time (`ct_eq_16`), consuming `key`.
pub fn verify_probe_response(
    anchor_id: u64,
    challenge_x: u128,
    response: u128,
    key: DistanceProbeKey,
) -> Result<(), TriangulationError> {
    if challenge_x >= PRIME_P {
        return Err(TriangulationError::NonCanonicalFieldElement(challenge_x));
    }
    if response >= PRIME_P {
        return Err(TriangulationError::NonCanonicalFieldElement(response));
    }
    let expected = add_mod(mul_mod(challenge_x, key.r), key.s);
    if ct_eq_16(&expected.to_le_bytes(), &response.to_le_bytes()) {
        Ok(())
    } else {
        Err(TriangulationError::InvalidProbeResponse { anchor_id })
    }
}

/// Strictly single-use Carter-Wegman MAC key `(r, s)` authenticating an anchor's RTT attestation
/// or a pad-vault audit challenge. Non-`Clone`, non-`Copy`, redacted `Debug`, volatile-zeroized.
pub struct AnchorMacKey {
    r: u128,
    s: u128,
}

impl AnchorMacKey {
    /// Generate a matching `(signer_key, verifier_key)` pair from OS entropy.
    pub fn generate_pair() -> (Self, Self) {
        let r = random_nonzero_field_elem();
        let s = random_field_elem();
        (Self { r, s }, Self { r, s })
    }

    /// Authenticate field elements, consuming and zeroizing this one-time key.
    pub fn mac_elems(self, domain: u128, elems: &[u128]) -> [u8; 16] {
        let tag = add_mod(poly_universal_hash_elems(self.r, domain, elems), self.s);
        tag.to_le_bytes()
    }

    /// Verify a 16-byte Carter-Wegman MAC tag over field elements in constant time (`ct_eq_16`).
    pub fn verify_elems(
        self,
        domain: u128,
        elems: &[u128],
        tag: &[u8; 16],
    ) -> Result<bool, TriangulationError> {
        let tag_u128 = u128::from_le_bytes(*tag);
        if tag_u128 >= PRIME_P {
            return Err(TriangulationError::NonCanonicalFieldElement(tag_u128));
        }
        let expected = add_mod(poly_universal_hash_elems(self.r, domain, elems), self.s);
        Ok(ct_eq_16(&expected.to_le_bytes(), tag))
    }

    /// Authenticate a structured header + raw byte slice, consuming and zeroizing this key.
    pub fn mac_bytes(self, domain: u128, header: &[u128], bytes: &[u8]) -> [u8; 16] {
        let tag = add_mod(
            poly_universal_hash_bytes(self.r, domain, header, bytes),
            self.s,
        );
        tag.to_le_bytes()
    }

    /// Verify a 16-byte Carter-Wegman MAC tag over header + bytes in constant time (`ct_eq_16`).
    pub fn verify_bytes(
        self,
        domain: u128,
        header: &[u128],
        bytes: &[u8],
        tag: &[u8; 16],
    ) -> Result<bool, TriangulationError> {
        let tag_u128 = u128::from_le_bytes(*tag);
        if tag_u128 >= PRIME_P {
            return Err(TriangulationError::NonCanonicalFieldElement(tag_u128));
        }
        let expected = add_mod(
            poly_universal_hash_bytes(self.r, domain, header, bytes),
            self.s,
        );
        Ok(ct_eq_16(&expected.to_le_bytes(), tag))
    }
}

impl Drop for AnchorMacKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

impl fmt::Debug for AnchorMacKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AnchorMacKey")
            .field("r", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

// ============================================================================
// 2. Geodesic Physics & Speed-of-Light RTT Triangulation
// ============================================================================

/// Validate WGS84 geographic latitude `[-90, 90]` and longitude `[-180, 180]`.
pub fn validate_geo_coords(lat_deg: f64, lon_deg: f64) -> Result<(), TriangulationError> {
    if !lat_deg.is_finite() || !(-90.0..=90.0).contains(&lat_deg) {
        return Err(TriangulationError::InvalidCoordinates(
            "latitude must be finite and within [-90, 90]",
        ));
    }
    if !lon_deg.is_finite() || !(-180.0..=180.0).contains(&lon_deg) {
        return Err(TriangulationError::InvalidCoordinates(
            "longitude must be finite and within [-180, 180]",
        ));
    }
    Ok(())
}

/// Convert a validated finite coordinate in degrees into deterministic integer microdegrees.
#[inline]
fn deg_to_microdeg(deg: f64) -> i64 {
    let scaled = deg * 1_000_000.0;
    if scaled >= 0.0 {
        (scaled + 0.5) as i64
    } else {
        (scaled - 0.5) as i64
    }
}

/// Exact integer floor square root of `n` (100% deterministic across all ISAs).
#[inline]
fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros()).div_ceil(2));
    loop {
        let next = (x + n / x) >> 1;
        if next >= x {
            return x;
        }
        x = next;
    }
}

/// Pure-integer Q30 polynomial `sin(r)` for `0 <= r <= pi/4` (in Q30).
#[inline]
fn sin_poly_q30(r: i128) -> i128 {
    let r2 = (r * r) >> 30;
    let r3 = (r2 * r) >> 30;
    let r5 = (r3 * r2) >> 30;
    let r7 = (r5 * r2) >> 30;
    let r9 = (r7 * r2) >> 30;
    r - (r3 / 6) + (r5 / 120) - (r7 / 5_040) + (r9 / 362_880)
}

/// Pure-integer Q30 polynomial `cos(r)` for `0 <= r <= pi/4` (in Q30).
#[inline]
fn cos_poly_q30(r: i128) -> i128 {
    let r2 = (r * r) >> 30;
    let r4 = (r2 * r2) >> 30;
    let r6 = (r4 * r2) >> 30;
    let r8 = (r6 * r2) >> 30;
    let r10 = (r8 * r2) >> 30;
    Q30 - (r2 / 2) + (r4 / 24) - (r6 / 720) + (r8 / 40_320) - (r10 / 3_628_800)
}

/// Pure-integer deterministic `sin(microdeg)` in Q30 fixed-point (`[-2^30, 2^30]`).
fn sin_microdeg_q30(microdeg: i64) -> i128 {
    let mut x = (microdeg as i128).rem_euclid(360_000_000);
    if x > 180_000_000 {
        x -= 360_000_000;
    }
    if x > 90_000_000 {
        x = 180_000_000 - x;
    } else if x < -90_000_000 {
        x = -180_000_000 - x;
    }
    let sign = if x < 0 { -1i128 } else { 1i128 };
    let a = x.abs();
    let mag = if a <= 45_000_000 {
        let rad = (a * PI_Q30) / 180_000_000;
        sin_poly_q30(rad)
    } else {
        let b = 90_000_000 - a;
        let rad = (b * PI_Q30) / 180_000_000;
        cos_poly_q30(rad)
    };
    sign * mag
}

/// Pure-integer deterministic `cos(microdeg)` in Q30 fixed-point (`[-2^30, 2^30]`).
#[inline]
fn cos_microdeg_q30(microdeg: i64) -> i128 {
    sin_microdeg_q30(90_000_000i64.saturating_sub(microdeg))
}

/// Pure-integer deterministic `asin(x_q30)` in Q30 radians for `0 <= x_q30 <= 2^30`.
fn asin_q30_small(x: u128) -> u128 {
    // Series: sum_{k=0..=11} ((2k)! / (4^k (k!)^2 (2k+1))) * x^(2k+1)
    // Iterative ratio: term_k = term_{k-1} * x^2 * (2k - 1)^2 / (2k * (2k + 1))
    // For x <= 0.5, term_11 < 1e-8 rad (< 10 cm on Earth).
    let x2 = (x * x) >> 30;
    let mut sum = x;
    let mut pow_term = x; // holds ((2k-1)!! / (2k)!!) * x^(2k+1)
    for k in 1u128..=11 {
        let num = 2 * k - 1;
        let den = 2 * k;
        pow_term = (((pow_term * x2) >> 30) * num) / den;
        sum += pow_term / (2 * k + 1);
    }
    sum
}

/// Pure-integer deterministic `asin(x_q30)` across the full `[0, 1]` range in Q30 radians.
fn asin_q30(x_q30: u128) -> u128 {
    let x = x_q30.min(Q30_U);
    if x <= (Q30_U >> 1) {
        asin_q30_small(x)
    } else {
        // Identity: asin(x) = pi/2 - 2 * asin(sqrt((1 - x) / 2))
        // Here 1 - x < 0.5 => (1 - x) / 2 < 0.25 => sqrt(...) < 0.5!
        let diff = Q30_U - x;
        let half_diff_q60 = diff << 29; // ((1 - x) / 2) in Q60
        let root_q30 = isqrt_u128(half_diff_q60);
        let sub = 2 * asin_q30_small(root_q30);
        HALF_PI_Q30_U.saturating_sub(sub)
    }
}

/// Pure-integer deterministic Haversine great-circle distance in meters (zero `libm` calls,
/// bit-for-bit identical across x86_64, aarch64, and RISC-V; overflow-safe via `i128` deltas, M-06).
pub fn geodesic_distance_meters_deterministic(
    lat1_microdeg: i64,
    lon1_microdeg: i64,
    lat2_microdeg: i64,
    lon2_microdeg: i64,
) -> u64 {
    let dlat_half = (((lat2_microdeg as i128) - (lat1_microdeg as i128)) / 2) as i64;
    let dlon_half = (((lon2_microdeg as i128) - (lon1_microdeg as i128)) / 2) as i64;

    let sin_dlat = sin_microdeg_q30(dlat_half);
    let sin_dlon = sin_microdeg_q30(dlon_half);
    let cos_lat1 = cos_microdeg_q30(lat1_microdeg);
    let cos_lat2 = cos_microdeg_q30(lat2_microdeg);

    let term1_q60 = (sin_dlat * sin_dlat) as u128;
    let cos_prod_q30 = ((cos_lat1 * cos_lat2) >> 30).max(0) as u128;
    let sin_dlon_sq_q60 = (sin_dlon * sin_dlon) as u128;
    let term2_q60 = ((sin_dlon_sq_q60 >> 30) * cos_prod_q30)
        + (((sin_dlon_sq_q60 & (Q30_U - 1)) * cos_prod_q30) >> 30);

    let a_q60 = (term1_q60 + term2_q60).min(1u128 << 60);
    let sqrt_a_q30 = isqrt_u128(a_q60);
    let central_angle_q30 = 2 * asin_q30(sqrt_a_q30);
    ((EARTH_RADIUS_METERS * central_angle_q30) >> 30) as u64
}

/// Deterministic integer vacuum speed-of-light minimum RTT in microseconds for `distance_m` meters.
#[inline]
pub const fn vacuum_min_rtt_us_deterministic(distance_m: u64) -> u64 {
    (((distance_m as u128) * 2_000_000) / SPEED_OF_LIGHT_VACUUM_M_PER_S) as u64
}

/// Deterministic integer ideal silica-fiber RTT in microseconds for `distance_m` meters.
#[inline]
pub const fn silica_fiber_rtt_us_deterministic(distance_m: u64) -> u64 {
    (((distance_m as u128) * 2_000 * SILICA_FIBER_INDEX_MILLI) / SPEED_OF_LIGHT_VACUUM_M_PER_S)
        as u64
}

/// Compute great-circle geodesic distance in kilometers using deterministic integer Haversine math.
pub fn geodesic_distance_km(lat1_deg: f64, lon1_deg: f64, lat2_deg: f64, lon2_deg: f64) -> f64 {
    let meters = geodesic_distance_meters_deterministic(
        deg_to_microdeg(lat1_deg),
        deg_to_microdeg(lon1_deg),
        deg_to_microdeg(lat2_deg),
        deg_to_microdeg(lon2_deg),
    );
    (meters as f64) / 1_000.0
}

/// Physical vacuum speed-of-light minimum round-trip time in microseconds for `distance_km`:
///
/// `RTT_vac_min = (2 * d_geodesic / c_vac) * 1e6`
#[inline]
pub fn vacuum_min_rtt_us(distance_km: f64) -> f64 {
    (2.0 * distance_km / SPEED_OF_LIGHT_VACUUM_KM_PER_S) * 1_000_000.0
}

/// Ideal straight-line silica optical fiber round-trip time in microseconds for `distance_km`:
///
/// `RTT_fiber = (2 * d_geodesic * n_silica / c_vac) * 1e6`
#[inline]
pub fn silica_fiber_rtt_us(distance_km: f64) -> f64 {
    vacuum_min_rtt_us(distance_km) * SILICA_FIBER_REFRACTIVE_INDEX
}

/// A single anchor's authenticated speed-of-light RTT measurement for a candidate validator.
#[derive(Debug, Clone, PartialEq)]
pub struct AnchorProbeMeasurement {
    pub anchor_id: u64,
    pub anchor_cell_id: u16,
    pub anchor_lat_deg: f64,
    pub anchor_lon_deg: f64,
    pub challenge_x: u128,
    pub candidate_response: u128,
    /// Minimum observed round-trip time across probe bursts, in microseconds.
    pub measured_rtt_us: u64,
    /// Single-use Carter-Wegman MAC produced by the anchor over this measurement record.
    pub anchor_cw_tag: [u8; 16],
}

impl AnchorProbeMeasurement {
    /// Canonical field-element encoding of this measurement for Carter-Wegman MAC authentication.
    pub fn mac_elements(&self, epoch: u64, candidate_id: u64) -> [u128; 10] {
        [
            epoch as u128,
            candidate_id as u128,
            self.anchor_id as u128,
            self.anchor_cell_id as u128,
            self.anchor_lat_deg.to_bits() as u128,
            self.anchor_lon_deg.to_bits() as u128,
            reduce(self.challenge_x),
            reduce(self.candidate_response),
            self.measured_rtt_us as u128,
            0x01,
        ]
    }

    /// Construct and Carter-Wegman authenticate an anchor RTT measurement, consuming `anchor_key`.
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        epoch: u64,
        candidate_id: u64,
        anchor_id: u64,
        anchor_cell_id: u16,
        anchor_lat_deg: f64,
        anchor_lon_deg: f64,
        challenge_x: u128,
        candidate_response: u128,
        measured_rtt_us: u64,
        anchor_key: AnchorMacKey,
    ) -> Self {
        let mut rec = Self {
            anchor_id,
            anchor_cell_id,
            anchor_lat_deg,
            anchor_lon_deg,
            challenge_x: reduce(challenge_x),
            candidate_response: reduce(candidate_response),
            measured_rtt_us,
            anchor_cw_tag: [0u8; 16],
        };
        let elems = rec.mac_elements(epoch, candidate_id);
        rec.anchor_cw_tag = anchor_key.mac_elems(DOMAIN_ANCHOR_ATTESTATION, &elems);
        rec
    }
}

/// Complete multi-anchor geo-triangulation attestation submitted for a candidate validator.
#[derive(Debug, Clone, PartialEq)]
pub struct TriangulationAttestation {
    pub epoch: u64,
    pub candidate_id: u64,
    pub claimed_cell_id: u16,
    pub claimed_lat_deg: f64,
    pub claimed_lon_deg: f64,
    pub measurements: Vec<AnchorProbeMeasurement>,
}

/// Summary report returned after an attestation passes all physics and MAC checks.
#[derive(Debug, Clone, PartialEq)]
pub struct TriangulationVerdict {
    pub candidate_id: u64,
    pub verified_cell_id: u16,
    pub verified_anchors: usize,
    pub local_anchors_passed: usize,
    pub min_observed_rtt_us: u64,
    pub max_geodesic_km: f64,
}

/// Speed-of-light RTT geo-triangulation verifier enforcing:
/// - Tight local Voronoi cell anchor RTT (`<= local_cell_max_rtt_us`)
/// - Global vacuum light-speed lower bound (`d_geodesic <= (c_vac / 2) * RTT_min`)
/// - Silica-fiber routing-stretch upper bound (`RTT_min <= base_overhead + stretch * RTT_fiber`)
/// - Constant-time Carter-Wegman MAC verification (`ct_eq_16`) on anchor attestations and probes
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct GeoTriangulationVerifier {
    /// Maximum allowed RTT (microseconds) to at least `min_local_anchors` anchor(s)
    /// residing in the candidate's claimed Voronoi cell.
    pub local_cell_max_rtt_us: u64,
    /// Maximum silica-fiber routing stretch factor (e.g. `2.5x` great-circle fiber RTT).
    pub max_fiber_stretch: f64,
    /// Fixed router/NIC processing overhead allowance in microseconds.
    pub base_processing_overhead_us: u64,
    /// Minimum total distinct anchors required (`>= 3`).
    pub min_total_anchors: usize,
    /// Minimum local Voronoi cell anchors required (`>= 1`).
    pub min_local_anchors: usize,
    /// Minimum pairwise geodesic separation (km) required among >= 3 distinct-cell anchors.
    pub min_anchor_separation_km: u64,
}

impl Default for GeoTriangulationVerifier {
    fn default() -> Self {
        Self {
            local_cell_max_rtt_us: DEFAULT_LOCAL_CELL_MAX_RTT_US,
            max_fiber_stretch: DEFAULT_MAX_FIBER_STRETCH,
            base_processing_overhead_us: DEFAULT_BASE_PROCESSING_OVERHEAD_US,
            min_total_anchors: DEFAULT_MIN_TOTAL_ANCHORS,
            min_local_anchors: DEFAULT_MIN_LOCAL_ANCHORS,
            min_anchor_separation_km: DEFAULT_MIN_ANCHOR_SEPARATION_KM,
        }
    }
}

/// Hard upper bound on `GeoTriangulationVerifier::max_fiber_stretch` (closing M-06 overflow/DoS).
pub const MAX_ALLOWED_FIBER_STRETCH: f64 = 10.0;

/// Canonical registered triangulation anchor used to enforce global Voronoi cell membership
/// against ALL deployed cells (preventing self-selected anchor omission spoofing, M-06).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct RegisteredGeoAnchor {
    pub anchor_id: u64,
    pub cell_id: u16,
    pub lat_deg: f64,
    pub lon_deg: f64,
}

impl GeoTriangulationVerifier {
    /// Validate verifier configuration parameters.
    pub fn validate_config(&self) -> Result<(), TriangulationError> {
        if self.local_cell_max_rtt_us == 0 {
            return Err(TriangulationError::InvalidConfig(
                "local_cell_max_rtt_us must be > 0",
            ));
        }
        if !self.max_fiber_stretch.is_finite()
            || self.max_fiber_stretch < 1.0
            || self.max_fiber_stretch > MAX_ALLOWED_FIBER_STRETCH
        {
            return Err(TriangulationError::InvalidConfig(
                "max_fiber_stretch must be finite and in 1.0..=10.0",
            ));
        }
        if self.min_total_anchors < 3 {
            return Err(TriangulationError::InvalidConfig(
                "min_total_anchors must be >= 3 for 2D triangulation",
            ));
        }
        if self.min_local_anchors == 0 || self.min_local_anchors > self.min_total_anchors {
            return Err(TriangulationError::InvalidConfig(
                "min_local_anchors must be in 1..=min_total_anchors",
            ));
        }
        if self.min_anchor_separation_km == 0 {
            return Err(TriangulationError::InvalidConfig(
                "min_anchor_separation_km must be > 0",
            ));
        }
        // H-08: Enforce strictly disjoint physical local RTT balls so NO single physical rack can
        // simultaneously satisfy `local_cell_max_rtt_us` for two distinct Voronoi cells!
        let max_radius = max_local_radius_km(self.local_cell_max_rtt_us);
        let half_sep = (self.min_anchor_separation_km as f64) * 0.5;
        if max_radius >= half_sep {
            return Err(TriangulationError::InvalidConfig(
                "local_cell_max_rtt_us physical radius must be strictly < min_anchor_separation_km / 2 (H-08)",
            ));
        }
        Ok(())
    }

    /// Internal single-attestation verification invoked after canonical registry checks (HIGH-17:
    /// external callers MUST use [`Self::verify_attestation_against_registry`] so pairwise
    /// distinct-cell separation and mandatory neighbor challenges cannot be bypassed).
    pub(crate) fn verify_attestation(
        &self,
        attestation: &TriangulationAttestation,
        probe_verifier_keys: Vec<DistanceProbeKey>,
        anchor_mac_verifier_keys: Vec<AnchorMacKey>,
    ) -> Result<TriangulationVerdict, TriangulationError> {
        self.validate_config()?;
        validate_geo_coords(attestation.claimed_lat_deg, attestation.claimed_lon_deg)?;

        let n = attestation.measurements.len();
        if n < self.min_total_anchors {
            return Err(TriangulationError::InsufficientAnchors {
                provided: n,
                required: self.min_total_anchors,
            });
        }
        if probe_verifier_keys.len() != n {
            return Err(TriangulationError::KeyCountMismatch {
                expected: n,
                actual: probe_verifier_keys.len(),
            });
        }
        if anchor_mac_verifier_keys.len() != n {
            return Err(TriangulationError::KeyCountMismatch {
                expected: n,
                actual: anchor_mac_verifier_keys.len(),
            });
        }

        let cand_lat_u = deg_to_microdeg(attestation.claimed_lat_deg);
        let cand_lon_u = deg_to_microdeg(attestation.claimed_lon_deg);
        let stretch_bps = ((self.max_fiber_stretch * 10_000.0) + 0.5) as u128;

        let mut seen_anchors = BTreeSet::new();
        let mut seen_cells = BTreeSet::new();
        let mut anchor_positions: Vec<(u16, i64, i64)> = Vec::with_capacity(n);
        let mut local_anchors_passed = 0usize;
        let mut best_local_rtt_us: Option<u64> = None;
        let mut min_claimed_cell_dist_m: Option<u64> = None;
        let mut nearest_other_cell: Option<(u16, u64)> = None;
        let mut min_observed_rtt_us = u64::MAX;
        let mut max_geodesic_m = 0u64;

        for ((m, probe_key), mac_key) in attestation
            .measurements
            .iter()
            .zip(probe_verifier_keys.into_iter())
            .zip(anchor_mac_verifier_keys.into_iter())
        {
            if !seen_anchors.insert(m.anchor_id) {
                return Err(TriangulationError::DuplicateAnchor(m.anchor_id));
            }
            validate_geo_coords(m.anchor_lat_deg, m.anchor_lon_deg)?;

            if m.challenge_x >= PRIME_P {
                return Err(TriangulationError::NonCanonicalFieldElement(m.challenge_x));
            }
            if m.candidate_response >= PRIME_P {
                return Err(TriangulationError::NonCanonicalFieldElement(
                    m.candidate_response,
                ));
            }

            // 1. Constant-time Carter-Wegman MAC verification on the anchor's attestation.
            let elems = m.mac_elements(attestation.epoch, attestation.candidate_id);
            let mac_ok = mac_key.verify_elems(DOMAIN_ANCHOR_ATTESTATION, &elems, &m.anchor_cw_tag)?;
            if !mac_ok {
                return Err(TriangulationError::InvalidAnchorMac {
                    anchor_id: m.anchor_id,
                });
            }

            // 2. Constant-time 1-instruction distance-bounding probe verification.
            verify_probe_response(m.anchor_id, m.challenge_x, m.candidate_response, probe_key)?;

            // 3. Deterministic integer geodesic physics bounds (zero libm non-determinism).
            let anchor_lat_u = deg_to_microdeg(m.anchor_lat_deg);
            let anchor_lon_u = deg_to_microdeg(m.anchor_lon_deg);
            seen_cells.insert(m.anchor_cell_id);
            anchor_positions.push((m.anchor_cell_id, anchor_lat_u, anchor_lon_u));

            let dist_m = geodesic_distance_meters_deterministic(
                cand_lat_u,
                cand_lon_u,
                anchor_lat_u,
                anchor_lon_u,
            );
            let dist_km = (dist_m as f64) / 1_000.0;
            if dist_m > max_geodesic_m {
                max_geodesic_m = dist_m;
            }

            // Global vacuum light-speed lower bound: d_geodesic <= (c_vac / 2) * RTT_min
            let min_vac_rtt_us = vacuum_min_rtt_us_deterministic(dist_m);
            if m.measured_rtt_us < min_vac_rtt_us {
                return Err(TriangulationError::SuperluminalRtt {
                    anchor_id: m.anchor_id,
                    geodesic_km: dist_km,
                    measured_rtt_us: m.measured_rtt_us,
                    min_vacuum_rtt_us: min_vac_rtt_us as f64,
                });
            }

            // Silica-fiber routing-stretch upper bound (rejects VPN/Tor/tunneling relays; M-06
            // saturating arithmetic + u64::try_from prevents overflow panics and silent truncation).
            let fiber_rtt_us = silica_fiber_rtt_us_deterministic(dist_m) as u128;
            let stretched_us = u64::try_from(fiber_rtt_us.saturating_mul(stretch_bps) / 10_000)
                .unwrap_or(u64::MAX);
            let max_fiber_rtt_us = self
                .base_processing_overhead_us
                .saturating_add(stretched_us);
            if m.measured_rtt_us > max_fiber_rtt_us {
                return Err(TriangulationError::FiberStretchExceeded {
                    anchor_id: m.anchor_id,
                    geodesic_km: dist_km,
                    measured_rtt_us: m.measured_rtt_us,
                    max_allowed_rtt_us: max_fiber_rtt_us as f64,
                });
            }

            // 4. Local Voronoi cell anchor RTT + Voronoi membership tracking.
            if m.anchor_cell_id == attestation.claimed_cell_id {
                min_claimed_cell_dist_m = Some(
                    min_claimed_cell_dist_m.map_or(dist_m, |best| best.min(dist_m)),
                );
                best_local_rtt_us = Some(
                    best_local_rtt_us.map_or(m.measured_rtt_us, |best| best.min(m.measured_rtt_us)),
                );
                if m.measured_rtt_us <= self.local_cell_max_rtt_us {
                    local_anchors_passed += 1;
                }
            } else {
                match nearest_other_cell {
                    Some((_, best_other)) if best_other <= dist_m => {}
                    _ => nearest_other_cell = Some((m.anchor_cell_id, dist_m)),
                }
            }

            if m.measured_rtt_us < min_observed_rtt_us {
                min_observed_rtt_us = m.measured_rtt_us;
            }
        }

        // 5. Enforce Voronoi cell membership: claimed coordinates MUST be at least as close
        //    to an anchor in claimed_cell_id as to any anchor in another Voronoi cell.
        let Some(claimed_dist_m) = min_claimed_cell_dist_m else {
            return Err(TriangulationError::LocalVoronoiRttExceeded {
                claimed_cell_id: attestation.claimed_cell_id,
                best_local_rtt_us,
                max_local_rtt_us: self.local_cell_max_rtt_us,
            });
        };
        if let Some((other_cell_id, other_dist_m)) = nearest_other_cell {
            if other_dist_m < claimed_dist_m {
                return Err(TriangulationError::VoronoiCellViolation {
                    claimed_cell_id: attestation.claimed_cell_id,
                    nearest_other_cell_id: other_cell_id,
                    claimed_cell_dist_m: claimed_dist_m,
                    other_cell_dist_m: other_dist_m,
                });
            }
        }

        // 6. Enforce anchor geographic diversity: >= 3 distinct anchor cells with a triple
        //    whose pairwise geodesic distances are all >= min_anchor_separation_km.
        let min_sep_m = self.min_anchor_separation_km.saturating_mul(1_000);
        let mut diverse_triple_found = false;
        if seen_cells.len() >= 3 {
            'triple_search: for i in 0..anchor_positions.len() {
                for j in (i + 1)..anchor_positions.len() {
                    if anchor_positions[i].0 == anchor_positions[j].0 {
                        continue;
                    }
                    let d_ij = geodesic_distance_meters_deterministic(
                        anchor_positions[i].1,
                        anchor_positions[i].2,
                        anchor_positions[j].1,
                        anchor_positions[j].2,
                    );
                    if d_ij < min_sep_m {
                        continue;
                    }
                    for k in (j + 1)..anchor_positions.len() {
                        if anchor_positions[k].0 == anchor_positions[i].0
                            || anchor_positions[k].0 == anchor_positions[j].0
                        {
                            continue;
                        }
                        let d_ik = geodesic_distance_meters_deterministic(
                            anchor_positions[i].1,
                            anchor_positions[i].2,
                            anchor_positions[k].1,
                            anchor_positions[k].2,
                        );
                        let d_jk = geodesic_distance_meters_deterministic(
                            anchor_positions[j].1,
                            anchor_positions[j].2,
                            anchor_positions[k].1,
                            anchor_positions[k].2,
                        );
                        if d_ik >= min_sep_m && d_jk >= min_sep_m {
                            diverse_triple_found = true;
                            break 'triple_search;
                        }
                    }
                }
            }
        }
        if !diverse_triple_found {
            return Err(TriangulationError::InsufficientAnchorDiversity {
                distinct_cells: seen_cells.len(),
                required_separation_km: self.min_anchor_separation_km,
            });
        }

        if local_anchors_passed < self.min_local_anchors {
            return Err(TriangulationError::LocalVoronoiRttExceeded {
                claimed_cell_id: attestation.claimed_cell_id,
                best_local_rtt_us,
                max_local_rtt_us: self.local_cell_max_rtt_us,
            });
        }

        Ok(TriangulationVerdict {
            candidate_id: attestation.candidate_id,
            verified_cell_id: attestation.claimed_cell_id,
            verified_anchors: n,
            local_anchors_passed,
            min_observed_rtt_us,
            max_geodesic_km: (max_geodesic_m as f64) / 1_000.0,
        })
    }

    /// H-14 / H-08: Deterministically select ALL mandatory challenge anchor IDs from
    /// `anchor_registry` for a candidate claiming `claimed_cell_id`:
    /// - The primary anchor in `claimed_cell_id`, PLUS
    /// - EVERY neighboring-cell anchor within `2 * max_local_radius_km + min_anchor_separation_km`
    ///   (and always at least the nearest neighboring-cell anchor if all peers are farther),
    ///   eliminating single-neighbor omission & multi-cell delay spoofing (`H-08`).
    pub fn required_challenge_anchor_ids(
        &self,
        claimed_cell_id: u16,
        anchor_registry: &[RegisteredGeoAnchor],
    ) -> Result<Vec<u64>, TriangulationError> {
        let local_anchors: Vec<&RegisteredGeoAnchor> = anchor_registry
            .iter()
            .filter(|a| a.cell_id == claimed_cell_id)
            .collect();
        if local_anchors.is_empty() {
            return Err(TriangulationError::LocalVoronoiRttExceeded {
                claimed_cell_id,
                best_local_rtt_us: None,
                max_local_rtt_us: self.local_cell_max_rtt_us,
            });
        }
        // HIGH-17: Include ALL anchors in `claimed_cell_id` and compute neighbor distances against
        // EVERY local cell anchor (not only `local_anchors.first()`).
        let local_coords: Vec<(i64, i64)> = local_anchors
            .iter()
            .map(|a| (deg_to_microdeg(a.lat_deg), deg_to_microdeg(a.lon_deg)))
            .collect();
        let mut required: Vec<u64> = local_anchors.iter().map(|a| a.anchor_id).collect();
        let initial_local_count = required.len();

        let neighbor_horizon_m = ((2.0 * max_local_radius_km(self.local_cell_max_rtt_us)
            + (self.min_anchor_separation_km as f64))
            * 1_000.0) as u64;

        let mut nearest_neighbor: Option<(u64, u64)> = None;
        let mut nearby_neighbors: Vec<(u64, u64)> = Vec::new();
        for a in anchor_registry {
            if a.cell_id == claimed_cell_id {
                continue;
            }
            let a_lat = deg_to_microdeg(a.lat_deg);
            let a_lon = deg_to_microdeg(a.lon_deg);
            let d = local_coords
                .iter()
                .map(|&(l_lat, l_lon)| {
                    geodesic_distance_meters_deterministic(l_lat, l_lon, a_lat, a_lon)
                })
                .min()
                .unwrap_or(u64::MAX);
            if d <= neighbor_horizon_m {
                nearby_neighbors.push((d, a.anchor_id));
            }
            match nearest_neighbor {
                Some((_, best)) if best <= d => {}
                _ => nearest_neighbor = Some((a.anchor_id, d)),
            }
        }
        nearby_neighbors.sort_unstable();
        for (_, aid) in nearby_neighbors {
            if !required.contains(&aid) {
                required.push(aid);
            }
        }
        if required.len() == initial_local_count
            && let Some((neighbor_id, _)) = nearest_neighbor
        {
            required.push(neighbor_id);
        }
        Ok(required)
    }

    /// M-06 / H-14: Verify a candidate's [`TriangulationAttestation`] against the FULL canonical
    /// `anchor_registry` across ALL deployed Voronoi cells, enforcing:
    /// 1. All submitted anchor IDs, cells, and coordinates match `anchor_registry`,
    /// 2. Mandatory inclusion of the nearest neighboring cell's anchor from `anchor_registry`
    ///    (no self-selected anchor omission!),
    /// 3. Both coordinate-based global Voronoi membership AND RTT-based Voronoi dominance
    ///    (`best_local_rtt_us <= best_neighbor_rtt_us`, defeating single-datacenter multi-cell Sybils!).
    pub fn verify_attestation_against_registry(
        &self,
        attestation: &TriangulationAttestation,
        anchor_registry: &[RegisteredGeoAnchor],
        probe_verifier_keys: Vec<DistanceProbeKey>,
        anchor_mac_verifier_keys: Vec<AnchorMacKey>,
    ) -> Result<TriangulationVerdict, TriangulationError> {
        self.validate_config()?;
        validate_geo_coords(attestation.claimed_lat_deg, attestation.claimed_lon_deg)?;
        if anchor_registry.is_empty() {
            return Err(TriangulationError::InvalidConfig(
                "anchor_registry cannot be empty",
            ));
        }

        // Validate every submitted measurement against its canonical registry entry first,
        // AND enforce HIGH-17 pairwise geodesic separation > 2 * max_local_radius_km across
        // EVERY pair of distinct-cell anchors in `anchor_registry` so no single midpoint rack
        // can simultaneously satisfy two Voronoi cells!
        let mut reg_map = std::collections::BTreeMap::new();
        for a in anchor_registry {
            validate_geo_coords(a.lat_deg, a.lon_deg)?;
            reg_map.insert(a.anchor_id, *a);
        }
        let min_disjoint_ball_sep_m =
            ((2.0 * max_local_radius_km(self.local_cell_max_rtt_us)) * 1_000.0).ceil() as u64;
        for i in 0..anchor_registry.len() {
            let a = &anchor_registry[i];
            let a_lat = deg_to_microdeg(a.lat_deg);
            let a_lon = deg_to_microdeg(a.lon_deg);
            for b in &anchor_registry[(i + 1)..] {
                if a.cell_id == b.cell_id {
                    continue;
                }
                let d_ab = geodesic_distance_meters_deterministic(
                    a_lat,
                    a_lon,
                    deg_to_microdeg(b.lat_deg),
                    deg_to_microdeg(b.lon_deg),
                );
                if d_ab <= min_disjoint_ball_sep_m {
                    return Err(TriangulationError::InvalidConfig(
                        "HIGH-17: distinct-cell anchors in registry have overlapping local RTT balls (<= 2 * max_local_radius_km)",
                    ));
                }
            }
        }
        let mut submitted_ids = std::collections::BTreeSet::new();
        let mut best_local_rtt_us: Option<u64> = None;
        let mut best_other_rtt: Option<(u16, u64)> = None;
        for m in &attestation.measurements {
            let Some(reg) = reg_map.get(&m.anchor_id) else {
                return Err(TriangulationError::InvalidConfig(
                    "attestation references unregistered anchor_id",
                ));
            };
            if reg.cell_id != m.anchor_cell_id
                || deg_to_microdeg(reg.lat_deg) != deg_to_microdeg(m.anchor_lat_deg)
                || deg_to_microdeg(reg.lon_deg) != deg_to_microdeg(m.anchor_lon_deg)
            {
                return Err(TriangulationError::InvalidConfig(
                    "attestation anchor metadata disagrees with canonical anchor registry",
                ));
            }
            submitted_ids.insert(m.anchor_id);
            if reg.cell_id == attestation.claimed_cell_id {
                best_local_rtt_us = Some(
                    best_local_rtt_us.map_or(m.measured_rtt_us, |b| b.min(m.measured_rtt_us)),
                );
            } else {
                match best_other_rtt {
                    Some((_, best)) if best <= m.measured_rtt_us => {}
                    _ => best_other_rtt = Some((reg.cell_id, m.measured_rtt_us)),
                }
            }
        }

        // Verify global Voronoi cell membership across EVERY anchor in the canonical registry!
        let cand_lat_u = deg_to_microdeg(attestation.claimed_lat_deg);
        let cand_lon_u = deg_to_microdeg(attestation.claimed_lon_deg);
        let mut min_claimed_dist_m: Option<u64> = None;
        let mut nearest_other: Option<(u16, u64)> = None;
        for a in anchor_registry {
            let d = geodesic_distance_meters_deterministic(
                cand_lat_u,
                cand_lon_u,
                deg_to_microdeg(a.lat_deg),
                deg_to_microdeg(a.lon_deg),
            );
            if a.cell_id == attestation.claimed_cell_id {
                min_claimed_dist_m = Some(min_claimed_dist_m.map_or(d, |best| best.min(d)));
            } else {
                match nearest_other {
                    Some((_, best)) if best <= d => {}
                    _ => nearest_other = Some((a.cell_id, d)),
                }
            }
        }
        let Some(claimed_dist_m) = min_claimed_dist_m else {
            return Err(TriangulationError::LocalVoronoiRttExceeded {
                claimed_cell_id: attestation.claimed_cell_id,
                best_local_rtt_us: None,
                max_local_rtt_us: self.local_cell_max_rtt_us,
            });
        };
        if let Some((other_cell_id, other_dist_m)) = nearest_other
            && other_dist_m < claimed_dist_m
        {
            return Err(TriangulationError::VoronoiCellViolation {
                claimed_cell_id: attestation.claimed_cell_id,
                nearest_other_cell_id: other_cell_id,
                claimed_cell_dist_m: claimed_dist_m,
                other_cell_dist_m: other_dist_m,
            });
        }

        // H-14: Enforce verifier-selected mandatory challenge anchors (local cell + nearest
        // neighboring cell in `anchor_registry`) so a datacenter in London cannot omit London's
        // anchor and submit forged coordinates on Frankfurt's side of the Voronoi boundary!
        let required_ids =
            self.required_challenge_anchor_ids(attestation.claimed_cell_id, anchor_registry)?;
        for req_id in required_ids {
            if !submitted_ids.contains(&req_id) {
                return Err(TriangulationError::InvalidConfig(
                    "attestation omitted mandatory verifier-selected registry challenge anchor",
                ));
            }
        }

        // H-14: Enforce RTT-based Voronoi dominance: measured RTT to `claimed_cell_id` MUST NOT
        // be slower than measured RTT to a neighboring cell's anchor!
        if let (Some(local_rtt), Some((other_cell_id, other_rtt))) =
            (best_local_rtt_us, best_other_rtt)
            && other_rtt < local_rtt
        {
            return Err(TriangulationError::VoronoiCellViolation {
                claimed_cell_id: attestation.claimed_cell_id,
                nearest_other_cell_id: other_cell_id,
                claimed_cell_dist_m: local_rtt,
                other_cell_dist_m: other_rtt,
            });
        }

        self.verify_attestation(attestation, probe_verifier_keys, anchor_mac_verifier_keys)
    }
}

// ============================================================================
// 3. Uncompressible Pad-Vault Tight-Deadline Storage Audits
// ============================================================================

/// A random-offset challenge issued to prove local custody of an uncompressible OTP pad vault
/// within `rtt_min_us + max_deadline_slack_us` (default `rtt_min + 10ms`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PadVaultChallenge {
    pub audit_id: u64,
    pub validator_id: u64,
    pub page_index: usize,
    pub byte_offset: usize,
    pub slice_len: usize,
    /// Baseline physical minimum RTT to this validator, in microseconds.
    pub rtt_min_us: u64,
    /// Maximum allowed storage read + CW-MAC compute slack above `rtt_min_us` (default 10,000 us).
    pub max_deadline_slack_us: u64,
}

impl PadVaultChallenge {
    /// Effective hard deadline in microseconds (`rtt_min_us + max_deadline_slack_us`).
    #[inline]
    pub const fn max_deadline_us(&self) -> u64 {
        self.rtt_min_us.saturating_add(self.max_deadline_slack_us)
    }

    #[inline]
    fn mac_header(&self) -> [u128; 5] {
        [
            self.audit_id as u128,
            self.validator_id as u128,
            self.page_index as u128,
            self.byte_offset as u128,
            self.slice_len as u128,
        ]
    }
}

/// Prover's tight-deadline Carter-Wegman MAC response to a [`PadVaultChallenge`].
///
/// RTT is strictly measured by the verifier's local monotonic clock and NEVER accepted from the prover.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PadVaultAuditResponse {
    pub audit_id: u64,
    pub cw_tag: [u8; 16],
}

/// Uncompressible pad-vault random-offset Carter-Wegman storage auditor.
///
/// Proves that a validator stores its unique, incompressible random pad pages locally on fast
/// storage (rather than fetching them over WAN from a centralized pool or regenerating them)
/// by requiring an exact one-time Carter-Wegman MAC over a random `(page_index, byte_offset, slice_len)`
/// window within `rtt_min + 10ms`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PadVaultStorageAudit {
    /// Allowed local I/O + CW-MAC slack above baseline `rtt_min_us` (default `10_000 us` = 10 ms).
    pub deadline_slack_us: u64,
}

impl Default for PadVaultStorageAudit {
    fn default() -> Self {
        Self {
            deadline_slack_us: DEFAULT_PAD_VAULT_DEADLINE_SLACK_US,
        }
    }
}

impl PadVaultStorageAudit {
    /// Construct a new random-offset challenge for a pad vault with `page_count` pages of `page_size` bytes.
    pub fn issue_challenge(
        &self,
        audit_id: u64,
        validator_id: u64,
        page_count: usize,
        page_size: usize,
        slice_len: usize,
        rtt_min_us: u64,
    ) -> Result<(PadVaultChallenge, AnchorMacKey, AnchorMacKey), TriangulationError> {
        if page_count == 0 || page_size == 0 || slice_len == 0 || slice_len > page_size {
            return Err(TriangulationError::InvalidAuditOffset(
                "invalid page_count, page_size, or slice_len",
            ));
        }
        let max_offset = page_size - slice_len;
        let rand_page = (random_field_elem() as usize) % page_count;
        let rand_offset = if max_offset == 0 {
            0
        } else {
            (random_field_elem() as usize) % (max_offset + 1)
        };
        let (prover_key, verifier_key) = AnchorMacKey::generate_pair();
        let challenge = PadVaultChallenge {
            audit_id,
            validator_id,
            page_index: rand_page,
            byte_offset: rand_offset,
            slice_len,
            rtt_min_us,
            max_deadline_slack_us: self.deadline_slack_us,
        };
        Ok((challenge, prover_key, verifier_key))
    }

    /// Answer a [`PadVaultChallenge`] directly from the prover's local uncompressible pad pages,
    /// consuming and zeroizing `prover_key`.
    pub fn answer_challenge(
        challenge: &PadVaultChallenge,
        local_pages: &[Vec<u8>],
        prover_key: AnchorMacKey,
    ) -> Result<PadVaultAuditResponse, TriangulationError> {
        let slice = extract_vault_slice(challenge, local_pages)?;
        let header = challenge.mac_header();
        let cw_tag = prover_key.mac_bytes(DOMAIN_PAD_VAULT_AUDIT, &header, slice);
        Ok(PadVaultAuditResponse {
            audit_id: challenge.audit_id,
            cw_tag,
        })
    }

    /// Verify a prover's [`PadVaultAuditResponse`] against the reference pad pages in constant time
    /// (`ct_eq_16`) AND enforce the tight `rtt_min_us + max_deadline_slack_us` deadline using the
    /// verifier's own monotonic-clock `verifier_measured_rtt_us` measurement.
    pub fn verify_response(
        &self,
        challenge: &PadVaultChallenge,
        response: &PadVaultAuditResponse,
        reference_pages: &[Vec<u8>],
        verifier_key: AnchorMacKey,
        verifier_measured_rtt_us: u64,
    ) -> Result<(), TriangulationError> {
        if response.audit_id != challenge.audit_id {
            return Err(TriangulationError::PadVaultMacMismatch {
                audit_id: response.audit_id,
            });
        }
        // M-14: Enforce the tighter of challenge slack and verifier's own policy `self.deadline_slack_us`!
        let effective_slack = challenge.max_deadline_slack_us.min(self.deadline_slack_us);
        let max_deadline = challenge.rtt_min_us.saturating_add(effective_slack);
        if verifier_measured_rtt_us > max_deadline {
            return Err(TriangulationError::AuditDeadlineExceeded {
                audit_id: challenge.audit_id,
                observed_rtt_us: verifier_measured_rtt_us,
                max_deadline_us: max_deadline,
            });
        }
        let slice = extract_vault_slice(challenge, reference_pages)?;
        let header = challenge.mac_header();
        let ok = verifier_key.verify_bytes(
            DOMAIN_PAD_VAULT_AUDIT,
            &header,
            slice,
            &response.cw_tag,
        )?;
        if ok {
            Ok(())
        } else {
            Err(TriangulationError::PadVaultMacMismatch {
                audit_id: challenge.audit_id,
            })
        }
    }
}

fn extract_vault_slice<'a>(
    challenge: &PadVaultChallenge,
    pages: &'a [Vec<u8>],
) -> Result<&'a [u8], TriangulationError> {
    let page = pages.get(challenge.page_index).ok_or(
        TriangulationError::InvalidAuditOffset("page_index out of bounds"),
    )?;
    let end = challenge
        .byte_offset
        .checked_add(challenge.slice_len)
        .ok_or(TriangulationError::InvalidAuditOffset("byte_offset overflow"))?;
    if challenge.slice_len == 0 || end > page.len() {
        return Err(TriangulationError::InvalidAuditOffset(
            "byte_offset + slice_len exceeds page length",
        ));
    }
    Ok(&page[challenge.byte_offset..end])
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::fill_os_random;

    // Reference anchor coordinates:
    // Cell 10: Frankfurt (50.1109, 8.6821)
    // Cell 20: London    (51.5072, -0.1276)
    // Cell 30: New York  (40.7128, -74.0060)
    // Cell 40: Tokyo     (35.6762, 139.6503)
    const FRANKFURT: (u16, f64, f64) = (10, 50.1109, 8.6821);
    const LONDON: (u16, f64, f64) = (20, 51.5072, -0.1276);
    const NEW_YORK: (u16, f64, f64) = (30, 40.7128, -74.0060);
    const TOKYO: (u16, f64, f64) = (40, 35.6762, 139.6503);

    fn build_honest_measurement(
        epoch: u64,
        candidate_id: u64,
        anchor_id: u64,
        anchor_geo: (u16, f64, f64),
        rtt_us: u64,
    ) -> (AnchorProbeMeasurement, DistanceProbeKey, AnchorMacKey) {
        let (probe_p, probe_v) = DistanceProbeKey::generate_pair();
        let (mac_s, mac_v) = AnchorMacKey::generate_pair();
        let challenge_x = random_field_elem();
        let response = respond_probe(challenge_x, probe_p);
        let measurement = AnchorProbeMeasurement::sign(
            epoch,
            candidate_id,
            anchor_id,
            anchor_geo.0,
            anchor_geo.1,
            anchor_geo.2,
            challenge_x,
            response,
            rtt_us,
            mac_s,
        );
        (measurement, probe_v, mac_v)
    }

    #[test]
    fn test_distance_probe_key_redacted_debug_and_1_instruction_response() {
        let (pk, vk) = DistanceProbeKey::from_raw_pair(123_456_789, 987_654_321).unwrap();
        let dbg_str = format!("{pk:?}");
        assert!(dbg_str.contains("[REDACTED]"));
        assert!(!dbg_str.contains("123456789"));
        assert!(!dbg_str.contains("987654321"));

        let x = 42u128;
        let resp = respond_probe(x, pk);
        assert_eq!(resp, add_mod(mul_mod(42, 123_456_789), 987_654_321));
        assert!(verify_probe_response(1, x, resp, vk).is_ok());
    }

    #[test]
    fn test_honest_multi_region_candidate_passes() {
        let verifier = GeoTriangulationVerifier::default();
        // Honest candidate located in Frankfurt (cell 10), ~20 km from Frankfurt anchor.
        let cand_lat = 50.25;
        let cand_lon = 8.80;

        // Realistic silica-fiber RTTs (~1.4x ideal silica fiber + processing).
        let rtt_fra = 1_200u64; // 1.2 ms local Voronoi anchor (<= 1.5 ms disjoint ball!)
        let d_lon = geodesic_distance_km(cand_lat, cand_lon, LONDON.1, LONDON.2);
        let rtt_lon = (silica_fiber_rtt_us(d_lon) * 1.4 + 1_500.0) as u64;
        let d_nyc = geodesic_distance_km(cand_lat, cand_lon, NEW_YORK.1, NEW_YORK.2);
        let rtt_nyc = (silica_fiber_rtt_us(d_nyc) * 1.35 + 1_500.0) as u64;
        let d_tok = geodesic_distance_km(cand_lat, cand_lon, TOKYO.1, TOKYO.2);
        let rtt_tok = (silica_fiber_rtt_us(d_tok) * 1.45 + 1_500.0) as u64;

        let (m1, p1, k1) = build_honest_measurement(7, 42, 1, FRANKFURT, rtt_fra);
        let (m2, p2, k2) = build_honest_measurement(7, 42, 2, LONDON, rtt_lon);
        let (m3, p3, k3) = build_honest_measurement(7, 42, 3, NEW_YORK, rtt_nyc);
        let (m4, p4, k4) = build_honest_measurement(7, 42, 4, TOKYO, rtt_tok);

        let att = TriangulationAttestation {
            epoch: 7,
            candidate_id: 42,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: cand_lat,
            claimed_lon_deg: cand_lon,
            measurements: vec![m1, m2, m3, m4],
        };

        let verdict = verifier
            .verify_attestation(&att, vec![p1, p2, p3, p4], vec![k1, k2, k3, k4])
            .expect("honest multi-region candidate must pass");
        assert_eq!(verdict.candidate_id, 42);
        assert_eq!(verdict.verified_cell_id, FRANKFURT.0);
        assert_eq!(verdict.verified_anchors, 4);
        assert_eq!(verdict.local_anchors_passed, 1);
        assert_eq!(verdict.min_observed_rtt_us, rtt_fra);
    }

    #[test]
    fn test_remote_dc_delay_spoofing_fails_local_voronoi_check() {
        // Remote datacenter physically far from Frankfurt tries to claim Frankfurt (cell 10).
        // It artificially delays remote probes to match Frankfurt, but cannot beat the
        // speed-of-light physical RTT to the local Frankfurt Voronoi anchor!
        let cand_lat = FRANKFURT.1;
        let cand_lon = FRANKFURT.2;

        let strict_local_verifier = GeoTriangulationVerifier {
            local_cell_max_rtt_us: 1_500, // 1.5 ms disjoint Voronoi cell ceiling
            base_processing_overhead_us: 25_000,
            ..GeoTriangulationVerifier::default()
        };

        // Remote DC ~1,500 km away cannot get below 22 ms to the Frankfurt local anchor.
        let spoofed_local_rtt = 22_000u64;
        let d_lon = geodesic_distance_km(cand_lat, cand_lon, LONDON.1, LONDON.2);
        let d_nyc = geodesic_distance_km(cand_lat, cand_lon, NEW_YORK.1, NEW_YORK.2);

        let (m1, p1, k1) = build_honest_measurement(1, 77, 1, FRANKFURT, spoofed_local_rtt);
        let (m2, p2, k2) = build_honest_measurement(
            1,
            77,
            2,
            LONDON,
            (silica_fiber_rtt_us(d_lon) * 1.4 + 2_000.0) as u64,
        );
        let (m3, p3, k3) = build_honest_measurement(
            1,
            77,
            3,
            NEW_YORK,
            (silica_fiber_rtt_us(d_nyc) * 1.3 + 2_000.0) as u64,
        );

        let att = TriangulationAttestation {
            epoch: 1,
            candidate_id: 77,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: cand_lat,
            claimed_lon_deg: cand_lon,
            measurements: vec![m1, m2, m3],
        };

        let err = strict_local_verifier
            .verify_attestation(&att, vec![p1, p2, p3], vec![k1, k2, k3])
            .unwrap_err();
        assert!(
            matches!(
                err,
                TriangulationError::LocalVoronoiRttExceeded {
                    claimed_cell_id: 10,
                    best_local_rtt_us: Some(22_000),
                    max_local_rtt_us: 1_500
                }
            ),
            "expected LocalVoronoiRttExceeded, got {err:?}"
        );
    }

    #[test]
    fn test_superluminal_spoof_fails_physics_check() {
        let verifier = GeoTriangulationVerifier::default();
        // Candidate claims Frankfurt, but reports an impossible 15 ms RTT to New York (~6,200 km -> vac min ~41.3 ms)!
        let d_lon = geodesic_distance_km(FRANKFURT.1, FRANKFURT.2, LONDON.1, LONDON.2);
        let (m1, p1, k1) = build_honest_measurement(2, 88, 1, FRANKFURT, 2_000);
        let (m2, p2, k2) = build_honest_measurement(
            2,
            88,
            2,
            LONDON,
            (silica_fiber_rtt_us(d_lon) * 1.3 + 1_500.0) as u64,
        );
        let (m3, p3, k3) = build_honest_measurement(2, 88, 3, NEW_YORK, 15_000); // Faster than light!

        let att = TriangulationAttestation {
            epoch: 2,
            candidate_id: 88,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: FRANKFURT.1,
            claimed_lon_deg: FRANKFURT.2,
            measurements: vec![m1, m2, m3],
        };

        let err = verifier
            .verify_attestation(&att, vec![p1, p2, p3], vec![k1, k2, k3])
            .unwrap_err();
        assert!(
            matches!(err, TriangulationError::SuperluminalRtt { anchor_id: 3, .. }),
            "expected SuperluminalRtt, got {err:?}"
        );
    }

    #[test]
    fn test_vpn_tunnel_fails_fiber_stretch_check() {
        let verifier = GeoTriangulationVerifier::default();
        // Candidate claims Frankfurt, passes local anchor, but routes London traffic through a
        // Tor/VPN relay adding 120 ms (way beyond 2.5x silica fiber stretch for ~640 km!).
        let d_nyc = geodesic_distance_km(FRANKFURT.1, FRANKFURT.2, NEW_YORK.1, NEW_YORK.2);
        let (m1, p1, k1) = build_honest_measurement(3, 99, 1, FRANKFURT, 1_200);
        let (m2, p2, k2) = build_honest_measurement(3, 99, 2, LONDON, 130_000); // VPN/Tor detour!
        let (m3, p3, k3) = build_honest_measurement(
            3,
            99,
            3,
            NEW_YORK,
            (silica_fiber_rtt_us(d_nyc) * 1.3 + 2_000.0) as u64,
        );

        let att = TriangulationAttestation {
            epoch: 3,
            candidate_id: 99,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: FRANKFURT.1,
            claimed_lon_deg: FRANKFURT.2,
            measurements: vec![m1, m2, m3],
        };

        let err = verifier
            .verify_attestation(&att, vec![p1, p2, p3], vec![k1, k2, k3])
            .unwrap_err();
        assert!(
            matches!(err, TriangulationError::FiberStretchExceeded { anchor_id: 2, .. }),
            "expected FiberStretchExceeded, got {err:?}"
        );
    }

    #[test]
    fn test_forged_probe_response_and_forged_anchor_mac_fail() {
        let verifier = GeoTriangulationVerifier::default();
        let d_lon = geodesic_distance_km(FRANKFURT.1, FRANKFURT.2, LONDON.1, LONDON.2);
        let d_nyc = geodesic_distance_km(FRANKFURT.1, FRANKFURT.2, NEW_YORK.1, NEW_YORK.2);

        // Case A: Forged probe response (even with valid anchor MAC over the forged response).
        let (m1, p1, k1) = build_honest_measurement(4, 101, 1, FRANKFURT, 2_000);
        let (probe_p2, p2) = DistanceProbeKey::generate_pair();
        let (mac_s2, k2) = AnchorMacKey::generate_pair();
        let x2 = random_field_elem();
        let forged_resp = add_mod(respond_probe(x2, probe_p2), 1); // Off by 1!
        let m2 = AnchorProbeMeasurement::sign(
            4,
            101,
            2,
            LONDON.0,
            LONDON.1,
            LONDON.2,
            x2,
            forged_resp,
            (silica_fiber_rtt_us(d_lon) * 1.4 + 2_000.0) as u64,
            mac_s2,
        );
        let (m3, p3, k3) = build_honest_measurement(
            4,
            101,
            3,
            NEW_YORK,
            (silica_fiber_rtt_us(d_nyc) * 1.4 + 2_000.0) as u64,
        );

        let att_bad_probe = TriangulationAttestation {
            epoch: 4,
            candidate_id: 101,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: FRANKFURT.1,
            claimed_lon_deg: FRANKFURT.2,
            measurements: vec![m1, m2, m3],
        };
        let err_probe = verifier
            .verify_attestation(&att_bad_probe, vec![p1, p2, p3], vec![k1, k2, k3])
            .unwrap_err();
        assert_eq!(err_probe, TriangulationError::InvalidProbeResponse { anchor_id: 2 });

        // Case B: Forged anchor CW-MAC tag (bit flip in tag).
        let (m1, p1, k1) = build_honest_measurement(4, 102, 1, FRANKFURT, 2_000);
        let (mut m2, p2, k2) = build_honest_measurement(
            4,
            102,
            2,
            LONDON,
            (silica_fiber_rtt_us(d_lon) * 1.4 + 2_000.0) as u64,
        );
        m2.anchor_cw_tag[0] ^= 0x01;
        let (m3, p3, k3) = build_honest_measurement(
            4,
            102,
            3,
            NEW_YORK,
            (silica_fiber_rtt_us(d_nyc) * 1.4 + 2_000.0) as u64,
        );
        let att_bad_mac = TriangulationAttestation {
            epoch: 4,
            candidate_id: 102,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: FRANKFURT.1,
            claimed_lon_deg: FRANKFURT.2,
            measurements: vec![m1, m2, m3],
        };
        let err_mac = verifier
            .verify_attestation(&att_bad_mac, vec![p1, p2, p3], vec![k1, k2, k3])
            .unwrap_err();
        assert_eq!(err_mac, TriangulationError::InvalidAnchorMac { anchor_id: 2 });
    }

    #[test]
    fn test_pad_vault_storage_audit_passes_and_catches_stale_pages_and_late_responses() {
        let auditor = PadVaultStorageAudit::default();
        assert_eq!(auditor.deadline_slack_us, 10_000);

        // Generate 16 unique uncompressible 4 KiB random pages.
        let mut honest_vault: Vec<Vec<u8>> = (0..16)
            .map(|_| {
                let mut page = vec![0u8; 4096];
                fill_os_random(&mut page);
                page
            })
            .collect();

        let rtt_min_us = 12_000u64; // 12 ms physical baseline RTT -> deadline = 22 ms.

        // 1. Honest local vault responds in rtt_min + 3.5 ms (15,500 us <= 22,000 us) -> PASS.
        let (challenge, pk, vk) = auditor
            .issue_challenge(1, 55, honest_vault.len(), 4096, 256, rtt_min_us)
            .unwrap();
        let resp = PadVaultStorageAudit::answer_challenge(&challenge, &honest_vault, pk).unwrap();
        auditor
            .verify_response(&challenge, &resp, &honest_vault, vk, 15_500)
            .expect("honest local pad-vault audit must pass");

        // 2. Stale / corrupted page (1 byte flipped in challenged slice) -> REJECTED!
        let (challenge2, pk2, vk2) = auditor
            .issue_challenge(2, 55, honest_vault.len(), 4096, 256, rtt_min_us)
            .unwrap();
        let mut stale_vault = honest_vault.clone();
        stale_vault[challenge2.page_index][challenge2.byte_offset] ^= 0xFF;
        let stale_resp =
            PadVaultStorageAudit::answer_challenge(&challenge2, &stale_vault, pk2).unwrap();
        assert_eq!(
            auditor.verify_response(&challenge2, &stale_resp, &honest_vault, vk2, 14_000),
            Err(TriangulationError::PadVaultMacMismatch { audit_id: 2 })
        );

        // 3. Remote storage fetch misses tight rtt_min + 10ms deadline (25,000 us > 22,000 us) -> REJECTED!
        let (challenge3, pk3, vk3) = auditor
            .issue_challenge(3, 55, honest_vault.len(), 4096, 256, rtt_min_us)
            .unwrap();
        let late_resp =
            PadVaultStorageAudit::answer_challenge(&challenge3, &honest_vault, pk3).unwrap();
        assert_eq!(
            auditor.verify_response(&challenge3, &late_resp, &honest_vault, vk3, 25_000),
            Err(TriangulationError::AuditDeadlineExceeded {
                audit_id: 3,
                observed_rtt_us: 25_000,
                max_deadline_us: 22_000,
            })
        );

        // Zeroize test pad bytes before exiting.
        for page in &mut honest_vault {
            zeroize_slice(page);
        }
    }

    #[test]
    fn test_h04_voronoi_cell_spoofing_and_colocated_anchors_rejected() {
        let verifier = GeoTriangulationVerifier::default();

        // Case 1: London node claims Frankfurt (cell 10) while reporting London GPS coordinates
        // (12 ms RTT to Frankfurt passes local RTT ceiling, but Voronoi membership rejects it!).
        let d_fra = geodesic_distance_km(LONDON.1, LONDON.2, FRANKFURT.1, FRANKFURT.2);
        let d_nyc = geodesic_distance_km(LONDON.1, LONDON.2, NEW_YORK.1, NEW_YORK.2);
        let (m1, p1, k1) = build_honest_measurement(
            10,
            501,
            1,
            FRANKFURT,
            (silica_fiber_rtt_us(d_fra) * 1.2 + 1_000.0) as u64,
        );
        let (m2, p2, k2) = build_honest_measurement(10, 501, 2, LONDON, 1_500);
        let (m3, p3, k3) = build_honest_measurement(
            10,
            501,
            3,
            NEW_YORK,
            (silica_fiber_rtt_us(d_nyc) * 1.3 + 2_000.0) as u64,
        );
        let spoofed_cell_att = TriangulationAttestation {
            epoch: 10,
            candidate_id: 501,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: LONDON.1,
            claimed_lon_deg: LONDON.2,
            measurements: vec![m1, m2, m3],
        };
        let err = verifier
            .verify_attestation(&spoofed_cell_att, vec![p1, p2, p3], vec![k1, k2, k3])
            .unwrap_err();
        assert!(
            matches!(
                err,
                TriangulationError::VoronoiCellViolation {
                    claimed_cell_id: 10,
                    nearest_other_cell_id: 20,
                    ..
                }
            ),
            "expected VoronoiCellViolation, got {err:?}"
        );

        // Case 2: 3 colocated anchors in the same cell (zero geographic diversity) -> REJECTED!
        let (c1, cp1, ck1) = build_honest_measurement(11, 502, 1, FRANKFURT, 1_000);
        let (c2, cp2, ck2) = build_honest_measurement(11, 502, 2, FRANKFURT, 1_100);
        let (c3, cp3, ck3) = build_honest_measurement(11, 502, 3, FRANKFURT, 1_200);
        let colocated_att = TriangulationAttestation {
            epoch: 11,
            candidate_id: 502,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: FRANKFURT.1,
            claimed_lon_deg: FRANKFURT.2,
            measurements: vec![c1, c2, c3],
        };
        let err_div = verifier
            .verify_attestation(&colocated_att, vec![cp1, cp2, cp3], vec![ck1, ck2, ck3])
            .unwrap_err();
        assert!(
            matches!(
                err_div,
                TriangulationError::InsufficientAnchorDiversity {
                    distinct_cells: 1,
                    ..
                }
            ),
            "expected InsufficientAnchorDiversity, got {err_div:?}"
        );

        // M-06 #1: Extreme i64 microdegree inputs MUST NOT overflow/panic!
        let _ = geodesic_distance_meters_deterministic(i64::MIN, i64::MIN, i64::MAX, i64::MAX);

        // M-06 #2: Arbitrarily huge max_fiber_stretch (> 10.0) MUST be rejected!
        let mut bad_stretch = GeoTriangulationVerifier::default();
        bad_stretch.max_fiber_stretch = 1e18;
        assert!(bad_stretch.validate_config().is_err());

        // M-06 #3: Node in London omitting London's anchor to spoof Frankfurt's Voronoi cell MUST
        // be rejected by `verify_attestation_against_registry`!
        let registry = vec![
            RegisteredGeoAnchor {
                anchor_id: 1,
                cell_id: FRANKFURT.0,
                lat_deg: FRANKFURT.1,
                lon_deg: FRANKFURT.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 2,
                cell_id: LONDON.0,
                lat_deg: LONDON.1,
                lon_deg: LONDON.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 3,
                cell_id: NEW_YORK.0,
                lat_deg: NEW_YORK.1,
                lon_deg: NEW_YORK.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 4,
                cell_id: TOKYO.0,
                lat_deg: TOKYO.1,
                lon_deg: TOKYO.2,
            },
        ];
        let d_ldn_fra = geodesic_distance_km(LONDON.1, LONDON.2, FRANKFURT.1, FRANKFURT.2);
        let d_ldn_nyc = geodesic_distance_km(LONDON.1, LONDON.2, NEW_YORK.1, NEW_YORK.2);
        let d_ldn_tyo = geodesic_distance_km(LONDON.1, LONDON.2, TOKYO.1, TOKYO.2);
        let (om1, op1, ok1) = build_honest_measurement(
            12,
            503,
            1,
            FRANKFURT,
            (silica_fiber_rtt_us(d_ldn_fra) * 1.15 + 1_000.0) as u64,
        );
        let (om2, op2, ok2) = build_honest_measurement(
            12,
            503,
            3,
            NEW_YORK,
            (silica_fiber_rtt_us(d_ldn_nyc) * 1.15 + 1_000.0) as u64,
        );
        let (om3, op3, ok3) = build_honest_measurement(
            12,
            503,
            4,
            TOKYO,
            (silica_fiber_rtt_us(d_ldn_tyo) * 1.15 + 1_000.0) as u64,
        );
        let omitted_london_att = TriangulationAttestation {
            epoch: 12,
            candidate_id: 503,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: LONDON.1,
            claimed_lon_deg: LONDON.2,
            measurements: vec![om1, om2, om3],
        };
        assert!(matches!(
            verifier.verify_attestation_against_registry(
                &omitted_london_att,
                &registry,
                vec![op1, op2, op3],
                vec![ok1, ok2, ok3],
            ),
            Err(TriangulationError::VoronoiCellViolation {
                claimed_cell_id: 10,
                nearest_other_cell_id: 20,
                ..
            })
        ));

        // H-14 regression: Datacenter in London claiming coordinates ON Frankfurt's side of the
        // Voronoi boundary while omitting London's anchor MUST be rejected!
        let (om1_b, op1_b, ok1_b) = build_honest_measurement(13, 504, 1, FRANKFURT, 4_000);
        let (om2_b, op2_b, ok2_b) = build_honest_measurement(
            13,
            504,
            3,
            NEW_YORK,
            (silica_fiber_rtt_us(geodesic_distance_km(FRANKFURT.1, FRANKFURT.2, NEW_YORK.1, NEW_YORK.2))
                * 1.15
                + 1_000.0) as u64,
        );
        let (om3_b, op3_b, ok3_b) = build_honest_measurement(
            13,
            504,
            4,
            TOKYO,
            (silica_fiber_rtt_us(geodesic_distance_km(FRANKFURT.1, FRANKFURT.2, TOKYO.1, TOKYO.2))
                * 1.15
                + 1_000.0) as u64,
        );
        let spoofed_coords_omitted_neighbor = TriangulationAttestation {
            epoch: 13,
            candidate_id: 504,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: FRANKFURT.1,
            claimed_lon_deg: FRANKFURT.2,
            measurements: vec![om1_b, om2_b, om3_b],
        };
        assert!(
            verifier
                .verify_attestation_against_registry(
                    &spoofed_coords_omitted_neighbor,
                    &registry,
                    vec![op1_b, op2_b, op3_b],
                    vec![ok1_b, ok2_b, ok3_b],
                )
                .is_err(),
            "H-14: omitting mandatory nearest neighboring registry anchor must fail closed"
        );

        // M-14 regression: PadVaultStorageAudit::verify_response enforces verifier's tighter
        // deadline_slack_us even when challenge.max_deadline_slack_us is larger!
        let strict_audit = PadVaultStorageAudit {
            deadline_slack_us: 2_000,
        };
        let pages = vec![vec![0x5Au8; 256]];
        let stale_challenge = PadVaultChallenge {
            audit_id: 99,
            validator_id: 1,
            page_index: 0,
            byte_offset: 0,
            slice_len: 32,
            rtt_min_us: 1_000,
            max_deadline_slack_us: 50_000, // stale overly generous slack
        };
        let (signer_k, verifier_k) = AnchorMacKey::generate_pair();
        let resp = PadVaultStorageAudit::answer_challenge(
            &stale_challenge,
            &pages,
            signer_k,
        )
        .unwrap();
        assert!(matches!(
            strict_audit.verify_response(
                &stale_challenge,
                &resp,
                &pages,
                verifier_k,
                5_000, // exceeds rtt_min(1000) + verifier_slack(2000) = 3000!
            ),
            Err(TriangulationError::AuditDeadlineExceeded { .. })
        ));
    }

    #[test]
    fn test_r7_h08_disjoint_voronoi_balls_and_multi_neighbor_challenge_enforcement() {
        // 1. Overlapping RTT ball config (5,000 us -> 749 km vacuum radius >= 250 km half-sep)
        //    MUST be rejected by validate_config()!
        let mut overlapping = GeoTriangulationVerifier::default();
        overlapping.local_cell_max_rtt_us = 5_000;
        overlapping.min_anchor_separation_km = 500;
        assert!(overlapping.validate_config().is_err());

        // 2. Default config has strictly disjoint local balls (< 250 km) and requires ALL nearby
        //    neighbors within `2 * max_local_radius + min_anchor_separation_km` (~950 km)!
        let verifier = GeoTriangulationVerifier::default();
        assert!(verifier.validate_config().is_ok());

        const ZURICH: (u16, f64, f64) = (50, 47.3769, 8.5417); // ~305 km from Frankfurt (< 450 km disjoint bound!)
        const MILAN: (u16, f64, f64) = (51, 45.4642, 9.1900); // ~518 km from Frankfurt (> 450 km!)
        const PARIS: (u16, f64, f64) = (60, 48.8566, 2.3522); // ~479 km from Frankfurt (> 450 km!)
        const WARSAW: (u16, f64, f64) = (61, 52.2297, 21.0122); // ~890 km from Frankfurt (> 450 km!)

        // HIGH-17 regression: A registry containing Frankfurt and Zurich (~305 km apart <= 449.7 km
        // = 2 * max_local_radius_km(1500 us)) MUST be rejected so a midpoint rack cannot spoof both!
        let overlapping_registry = vec![
            RegisteredGeoAnchor {
                anchor_id: 1,
                cell_id: FRANKFURT.0,
                lat_deg: FRANKFURT.1,
                lon_deg: FRANKFURT.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 5,
                cell_id: ZURICH.0,
                lat_deg: ZURICH.1,
                lon_deg: ZURICH.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 3,
                cell_id: NEW_YORK.0,
                lat_deg: NEW_YORK.1,
                lon_deg: NEW_YORK.2,
            },
        ];
        let (mo1, po1, ko1) = build_honest_measurement(19, 776, 1, FRANKFURT, 1_490);
        let (mo2, po2, ko2) = build_honest_measurement(19, 776, 5, ZURICH, 1_550);
        let (mo3, po3, ko3) = build_honest_measurement(19, 776, 3, NEW_YORK, 80_000);
        let overlap_att = TriangulationAttestation {
            epoch: 19,
            candidate_id: 776,
            claimed_cell_id: FRANKFURT.0,
            claimed_lat_deg: FRANKFURT.1,
            claimed_lon_deg: FRANKFURT.2,
            measurements: vec![mo1, mo2, mo3],
        };
        assert!(matches!(
            verifier.verify_attestation_against_registry(
                &overlap_att,
                &overlapping_registry,
                vec![po1, po2, po3],
                vec![ko1, ko2, ko3],
            ),
            Err(TriangulationError::InvalidConfig(_))
        ));

        // Valid strictly disjoint registry (every distinct cell pair > 449.7 km apart!):
        // Frankfurt <-> Milan (~518 km), Frankfurt <-> Paris (~479 km), Frankfurt <-> Warsaw (~890 km).
        let registry = vec![
            RegisteredGeoAnchor {
                anchor_id: 1,
                cell_id: FRANKFURT.0,
                lat_deg: FRANKFURT.1,
                lon_deg: FRANKFURT.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 2,
                cell_id: WARSAW.0,
                lat_deg: WARSAW.1,
                lon_deg: WARSAW.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 3,
                cell_id: NEW_YORK.0,
                lat_deg: NEW_YORK.1,
                lon_deg: NEW_YORK.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 5,
                cell_id: MILAN.0,
                lat_deg: MILAN.1,
                lon_deg: MILAN.2,
            },
            RegisteredGeoAnchor {
                anchor_id: 6,
                cell_id: PARIS.0,
                lat_deg: PARIS.1,
                lon_deg: PARIS.2,
            },
        ];

        // Frankfurt's mandatory challenge set must include ALL nearby European neighbors
        // (Milan, Paris, Warsaw), not just 1 nearest neighbor!
        let req_ids = verifier
            .required_challenge_anchor_ids(FRANKFURT.0, &registry)
            .unwrap();
        assert!(req_ids.contains(&1));
        assert!(req_ids.contains(&5)); // Milan
        assert!(req_ids.contains(&6)); // Paris
        assert!(req_ids.contains(&2)); // Warsaw (~890 km <= 950 km horizon)

        // 3. Single datacenter physically in Frankfurt attempting to spoof Milan (518 km away):
        //    Physical fiber RTT from Frankfurt to Milan is > 5,000 us (> 1,500 us max!), even if
        //    attacker artificially sleeps 6,000 us on Frankfurt!
        let (m_mil, p_mil, k_mil) = build_honest_measurement(20, 777, 5, MILAN, 5_500);
        let (m_fra, p_fra, k_fra) = build_honest_measurement(20, 777, 1, FRANKFURT, 6_100);
        let (m_par, p_par, k_par) = build_honest_measurement(20, 777, 6, PARIS, 6_500);
        let (m_waw, p_waw, k_waw) = build_honest_measurement(20, 777, 2, WARSAW, 9_500);
        let (m_nyc, p_nyc, k_nyc) = build_honest_measurement(20, 777, 3, NEW_YORK, 80_000);
        let spoof_att = TriangulationAttestation {
            epoch: 20,
            candidate_id: 777,
            claimed_cell_id: MILAN.0,
            claimed_lat_deg: MILAN.1,
            claimed_lon_deg: MILAN.2,
            measurements: vec![m_mil, m_fra, m_par, m_waw, m_nyc],
        };
        assert!(
            matches!(
                verifier.verify_attestation_against_registry(
                    &spoof_att,
                    &registry,
                    vec![p_mil, p_fra, p_par, p_waw, p_nyc],
                    vec![k_mil, k_fra, k_par, k_waw, k_nyc],
                ),
                Err(
                    TriangulationError::LocalVoronoiRttExceeded { .. }
                        | TriangulationError::FiberStretchExceeded { .. }
                )
            ),
            "H-08: Frankfurt rack spoofing Milan with 5.5 ms RTT must be rejected under default tight bounds"
        );

        // Also verify LocalVoronoiRttExceeded triggers explicitly even if processing overhead is raised.
        let mut verifier_high_proc = GeoTriangulationVerifier::default();
        verifier_high_proc.base_processing_overhead_us = 6_000;
        let (m_mil2, p_mil2, k_mil2) = build_honest_measurement(21, 778, 5, MILAN, 5_500);
        let (m_fra2, p_fra2, k_fra2) = build_honest_measurement(21, 778, 1, FRANKFURT, 6_100);
        let (m_par2, p_par2, k_par2) = build_honest_measurement(21, 778, 6, PARIS, 6_500);
        let (m_waw2, p_waw2, k_waw2) = build_honest_measurement(21, 778, 2, WARSAW, 9_500);
        let (m_nyc2, p_nyc2, k_nyc2) = build_honest_measurement(21, 778, 3, NEW_YORK, 80_000);
        let spoof_att2 = TriangulationAttestation {
            epoch: 21,
            candidate_id: 778,
            claimed_cell_id: MILAN.0,
            claimed_lat_deg: MILAN.1,
            claimed_lon_deg: MILAN.2,
            measurements: vec![m_mil2, m_fra2, m_par2, m_waw2, m_nyc2],
        };
        assert!(
            matches!(
                verifier_high_proc.verify_attestation_against_registry(
                    &spoof_att2,
                    &registry,
                    vec![p_mil2, p_fra2, p_par2, p_waw2, p_nyc2],
                    vec![k_mil2, k_fra2, k_par2, k_waw2, k_nyc2],
                ),
                Err(TriangulationError::LocalVoronoiRttExceeded { .. })
            ),
            "H-08: Frankfurt rack spoofing Milan with 5.5 ms RTT must fail disjoint local RTT ball"
        );
    }
}
