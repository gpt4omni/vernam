#![forbid(unsafe_code)]

//! ASI-Gap-2 Exhaustive Compiled-Rust Verification Suite for `vernam-primitives`:
//! 1. Exhaustive Cartesian boundary + 20,000-triple randomized field verification (`field.rs`).
//! 2. Exhaustive `2^5 = 32` `AssetPolicyFlags` matrix + `state_root()` permutation invariance.
//! 3. Exhaustive 10,000-transition differential model checker on `SubnetAssetTurnstile`
//!    (`Active` vs `DrainOnly`, `HashNullifier` vs `Sequenced`, watermark pruning, failing-call
//!    immutability with `u64::MAX` probes, cross-prune replay immunity, and strict conservation).
//! 4. Exhaustive `CryptoSuiteId` cross-mode & cross-suite collision-resistance matrix +
//!    `OtsWindow` sliding window boundary & differential checks.
//! 5. Clean `#[cfg(kani)]` bounded symbolic proof harnesses for `field` and `SubnetAssetTurnstile`.

use std::collections::{BTreeMap, BTreeSet};

use vernam_primitives::crypto_suite::{
    CRYPTO_SUITE_MODE_BARE, CRYPTO_SUITE_MODE_CONTEXT, CRYPTO_SUITE_PROTOCOL_VERSION,
    CryptoSuiteError, CryptoSuiteId, CryptoSuitePolicy, ModeTag, decode_suite_context_header,
    decode_suite_domain_header, encode_suite_context_header, encode_suite_domain_header,
    suite_domain_digest, suite_domain_digest_checked, suite_domain_digest_with_context,
    suite_domain_digest_with_context_checked,
};
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{
    FieldError, NonZeroPublicField, NonZeroSecretField, PRIME_P, PublicField, SecretField, add_mod,
    ct_pow_mod, ifma_model, inv_mod, is_canonical, mul_mod, pow_mod, reduce, sub_mod,
};
use vernam_primitives::multi_asset_turnstile::{
    AssetId, AssetPolicyFlags, AssetPolicyRegistry, MultiAssetTurnstileError,
    MultiSubnetTurnstileRouter, PendingExit, SubnetAssetTurnstile, TeleportNullifier,
    TurnstileReplayMode, TurnstileStatus,
};
use vernam_primitives::ots_window::{MAX_OTS_JUMP, OtsWindowError, check_and_mark_ots_leaf};

// ============================================================================
// Deterministic Zero-Dependency SplitMix64 PRNG
// ============================================================================

#[derive(Clone, Copy)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_u128(&mut self) -> u128 {
        let lo = self.next_u64() as u128;
        let hi = self.next_u64() as u128;
        (hi << 64) | lo
    }

    fn next_range(&mut self, upper: u64) -> u64 {
        if upper == 0 {
            0
        } else {
            self.next_u64() % upper
        }
    }
}

// ============================================================================
// 1. Exhaustive Cartesian Boundary & 20,000-Triple Field Verification
// ============================================================================

const FIELD_BOUNDARIES: [u128; 16] = [
    0,
    1,
    2,
    (1u128 << 52) - 1,
    1u128 << 52,
    (1u128 << 63) - 1,
    1u128 << 63,
    (1u128 << 64) - 1,
    1u128 << 64,
    (1u128 << 104) - 1,
    1u128 << 104,
    PRIME_P - 2,
    PRIME_P - 1,
    PRIME_P,
    PRIME_P + 1,
    u128::MAX,
];

#[test]
fn test_exhaustive_field_cartesian_boundaries_and_20k_triples() {
    // 1a. Unary boundary checks: canonicality, typed wrappers, and Fermat inverse.
    for &a in &FIELD_BOUNDARIES {
        let ra = reduce(a);
        assert!(is_canonical(ra), "reduce({a}) must be < PRIME_P");
        assert_eq!(reduce(ra), ra, "reduce must be idempotent");
        assert_eq!(PublicField::reduce_from(a).as_u128(), ra);
        assert_eq!(
            ifma_model::from_limbs_52_52_23(ifma_model::to_limbs_52_52_23(a)),
            ra
        );

        if a < PRIME_P {
            assert_eq!(PublicField::new(a).unwrap().as_u128(), a);
            assert!(SecretField::new(a).is_ok());
            if a == 0 {
                assert_eq!(NonZeroPublicField::new(a), Err(FieldError::ZeroValue));
                assert!(NonZeroSecretField::new(a).is_err());
            } else {
                let nz_pub = NonZeroPublicField::new(a).unwrap();
                let nz_inv = nz_pub.inv();
                assert_eq!(nz_pub.mul(nz_inv), NonZeroPublicField::ONE);
                let nz_sec = NonZeroSecretField::new(a).unwrap();
                let nz_sec_inv = nz_sec.ct_inv();
                assert!(
                    nz_sec
                        .to_secret()
                        .mul(&nz_sec_inv.to_secret())
                        .ct_eq_public(PublicField::ONE)
                );
            }
        } else {
            assert_eq!(PublicField::new(a), Err(FieldError::NonCanonical));
            assert_eq!(NonZeroPublicField::new(a), Err(FieldError::NonCanonical));
            assert!(SecretField::new(a).is_err());
            assert!(NonZeroSecretField::new(a).is_err());
        }

        match inv_mod(a) {
            None => assert_eq!(ra, 0, "inv_mod returns None iff reduce(a) == 0"),
            Some(inv) => {
                assert!(is_canonical(inv), "inv_mod must produce canonical output");
                assert_ne!(ra, 0);
                assert_eq!(mul_mod(a, inv), 1, "a * inv_mod(a) == 1 mod PRIME_P");
                assert_eq!(mul_mod(inv, a), 1, "inv_mod(a) * a == 1 mod PRIME_P");
                assert_eq!(inv, pow_mod(a, PRIME_P - 2));
                assert_eq!(inv, ct_pow_mod(a, PRIME_P - 2));
                assert_eq!(inv_mod(inv), Some(ra), "inv_mod is an involution");
            }
        }
    }

    // 1b. Exhaustive Cartesian pair checks (16 x 16 = 256 pairs).
    for &a in &FIELD_BOUNDARIES {
        let ra = reduce(a);
        for &b in &FIELD_BOUNDARIES {
            let rb = reduce(b);

            let sum_ab = add_mod(a, b);
            let sum_ba = add_mod(b, a);
            let diff_ab = sub_mod(a, b);
            let prod_ab = mul_mod(a, b);
            let prod_ba = mul_mod(b, a);

            assert!(is_canonical(sum_ab));
            assert!(is_canonical(diff_ab));
            assert!(is_canonical(prod_ab));

            // Commutativity
            assert_eq!(sum_ab, sum_ba, "add_mod commutativity failed for ({a}, {b})");
            assert_eq!(prod_ab, prod_ba, "mul_mod commutativity failed for ({a}, {b})");

            // Reduction invariance
            assert_eq!(sum_ab, add_mod(ra, rb));
            assert_eq!(diff_ab, sub_mod(ra, rb));
            assert_eq!(prod_ab, mul_mod(ra, rb));

            // Additive inverse / subtraction identities
            assert_eq!(add_mod(diff_ab, b), ra);
            assert_eq!(sub_mod(sum_ab, b), ra);
            assert_eq!(add_mod(a, sub_mod(0, a)), 0);

            // Exact parity with portable (52, 52, 23) IFMA model
            assert_eq!(ifma_model::add_mod_ifma_model(a, b), sum_ab);
            assert_eq!(ifma_model::sub_mod_ifma_model(a, b), diff_ab);
            assert_eq!(ifma_model::mul_mod_ifma_model(a, b), prod_ab);

            // Typed PublicField & SecretField exact parity
            let pa = PublicField::reduce_from(a);
            let pb = PublicField::reduce_from(b);
            assert_eq!(pa.add(pb).as_u128(), sum_ab);
            assert_eq!(pa.sub(pb).as_u128(), diff_ab);
            assert_eq!(pa.mul(pb).as_u128(), prod_ab);
            let sa = SecretField::reduce_from(a);
            let sb = SecretField::reduce_from(b);
            assert!(sa.add(&sb).ct_eq_public(PublicField::new(sum_ab).unwrap()));
            assert!(sa.sub(&sb).ct_eq_public(PublicField::new(diff_ab).unwrap()));
            assert!(sa.mul(&sb).ct_eq_public(PublicField::new(prod_ab).unwrap()));
        }
    }

    // 1c. Exhaustive Cartesian boundary triples (16^3 = 4,096 triples):
    // associativity, distributivity, and FMA IFMA parity.
    for &a in &FIELD_BOUNDARIES {
        let la = ifma_model::to_limbs_52_52_23(a);
        for &b in &FIELD_BOUNDARIES {
            let lb = ifma_model::to_limbs_52_52_23(b);
            for &c in &FIELD_BOUNDARIES {
                let lc = ifma_model::to_limbs_52_52_23(c);

                // Additive associativity
                assert_eq!(add_mod(add_mod(a, b), c), add_mod(a, add_mod(b, c)));
                // Multiplicative associativity
                assert_eq!(mul_mod(mul_mod(a, b), c), mul_mod(a, mul_mod(b, c)));
                // Left and right distributivity
                assert_eq!(
                    mul_mod(a, add_mod(b, c)),
                    add_mod(mul_mod(a, b), mul_mod(a, c))
                );
                assert_eq!(
                    mul_mod(add_mod(a, b), c),
                    add_mod(mul_mod(a, c), mul_mod(b, c))
                );
                // FMA (c + a * b) mod PRIME_P IFMA model parity
                let fma_ifma = ifma_model::from_limbs_52_52_23(
                    ifma_model::fma_mod_ifma_model(lc, la, lb),
                );
                assert_eq!(fma_ifma, add_mod(c, mul_mod(a, b)));
            }
        }
    }

    // 1d. 20,000 deterministic randomized triples covering full u128 domain.
    let mut rng = SplitMix64::new(0x5652_4E4D_4649_454C);
    for i in 0..20_000usize {
        let a = rng.next_u128();
        let b = rng.next_u128();
        let c = rng.next_u128();

        let ra = reduce(a);
        let rb = reduce(b);
        let rc = reduce(c);
        assert!(is_canonical(ra) && is_canonical(rb) && is_canonical(rc));

        let ab_add = add_mod(a, b);
        let ab_sub = sub_mod(a, b);
        let ab_mul = mul_mod(a, b);
        assert!(is_canonical(ab_add) && is_canonical(ab_sub) && is_canonical(ab_mul));

        // Commutativity
        assert_eq!(ab_add, add_mod(b, a));
        assert_eq!(ab_mul, mul_mod(b, a));

        // Associativity
        assert_eq!(add_mod(ab_add, c), add_mod(a, add_mod(b, c)));
        assert_eq!(mul_mod(ab_mul, c), mul_mod(a, mul_mod(b, c)));

        // Distributivity (left & right)
        assert_eq!(
            mul_mod(a, add_mod(b, c)),
            add_mod(ab_mul, mul_mod(a, c))
        );
        assert_eq!(
            mul_mod(add_mod(a, b), c),
            add_mod(mul_mod(a, c), mul_mod(b, c))
        );

        // Subtraction & IFMA parity
        assert_eq!(add_mod(ab_sub, b), ra);
        assert_eq!(ifma_model::add_mod_ifma_model(a, b), ab_add);
        assert_eq!(ifma_model::sub_mod_ifma_model(a, b), ab_sub);
        assert_eq!(ifma_model::mul_mod_ifma_model(a, b), ab_mul);
        let fma_ifma = ifma_model::from_limbs_52_52_23(ifma_model::fma_mod_ifma_model(
            ifma_model::to_limbs_52_52_23(c),
            ifma_model::to_limbs_52_52_23(a),
            ifma_model::to_limbs_52_52_23(b),
        ));
        assert_eq!(fma_ifma, add_mod(c, ab_mul));

        // Fermat inverse check on every triple (a) and periodic ct_pow_mod cross-check
        if ra == 0 {
            assert_eq!(inv_mod(a), None);
        } else {
            let inv = inv_mod(a).expect("non-zero canonical element must be invertible");
            assert!(is_canonical(inv));
            assert_eq!(mul_mod(a, inv), 1);
            if i % 16 == 0 {
                assert_eq!(inv, ct_pow_mod(a, PRIME_P - 2));
            }
        }
    }
}

// ============================================================================
// 2. Exhaustive 2^5 = 32 AssetPolicyFlags Matrix + state_root() Order Invariance
// ============================================================================

fn make_asset_id(tag: u8) -> AssetId {
    let mut id = [0u8; 32];
    id[0] = 0xA5;
    id[1] = tag;
    id[31] = tag.wrapping_mul(37).wrapping_add(11);
    id
}

fn make_acct(tag: u8) -> [u8; 32] {
    let mut a = [0u8; 32];
    a[0] = 0x55;
    a[1] = tag;
    a[31] = tag.wrapping_mul(19).wrapping_add(7);
    a
}

#[test]
fn test_exhaustive_32_asset_policy_flags_matrix_and_state_root_order_invariance() {
    // 2a. Every reserved bit above bit 4 MUST be rejected.
    for bit in 5u32..32u32 {
        let bad = 1u32 << bit;
        assert_eq!(
            AssetPolicyFlags::from_bits(bad),
            Err(MultiAssetTurnstileError::InvalidPolicyFlags(bad))
        );
    }
    assert_eq!(
        AssetPolicyFlags::from_bits(u32::MAX),
        Err(MultiAssetTurnstileError::InvalidPolicyFlags(u32::MAX))
    );

    let alice = make_acct(1);
    let bob = make_acct(2);
    let carol = make_acct(3);

    // 2b. Exhaustive 2^5 = 32 flag combinations.
    let mut all_32_registry = AssetPolicyRegistry::<32>::new();
    for bits in 0u32..32u32 {
        let flags = AssetPolicyFlags::from_bits(bits).unwrap();
        let is_fixed_cap = (bits & AssetPolicyFlags::FIXED_CAP) != 0;
        let is_mintable = (bits & AssetPolicyFlags::MINTABLE) != 0;
        let is_burnable = (bits & AssetPolicyFlags::BURN_ENABLED) != 0;
        let is_allowlist = (bits & AssetPolicyFlags::ALLOWLIST_ONLY) != 0;
        let is_pausable = (bits & AssetPolicyFlags::PAUSABLE) != 0;

        assert_eq!(flags.is_fixed_cap(), is_fixed_cap);
        assert_eq!(flags.is_mintable(), is_mintable);
        assert_eq!(flags.is_burn_enabled(), is_burnable);
        assert_eq!(flags.is_allowlist_only(), is_allowlist);
        assert_eq!(flags.is_pausable(), is_pausable);

        let asset = make_asset_id(bits as u8);

        // Registration cap check: initial_supply > max_supply fails iff FIXED_CAP.
        let mut reg_probe = AssetPolicyRegistry::<4>::new();
        let over_init_res = reg_probe.register(asset, flags, 1_000, 1_001);
        if is_fixed_cap {
            assert_eq!(over_init_res, Err(MultiAssetTurnstileError::FixedCapExceeded));
        } else {
            assert!(over_init_res.is_ok());
        }

        // Register canonical asset with max_supply = 1_000, initial_supply = 500.
        let rec = all_32_registry.register(asset, flags, 1_000, 500).unwrap();
        assert_eq!(rec.flags(), flags);
        assert_eq!(rec.minted(), 500);
        assert_eq!(rec.circulating(), 500);
        assert_eq!(rec.burned(), 0);
        assert!(all_32_registry.check_all_invariants());

        // Policy immutability: re-registration ALWAYS fails.
        let flipped = AssetPolicyFlags::from_bits(bits ^ AssetPolicyFlags::ALL_KNOWN_MASK).unwrap();
        assert_eq!(
            all_32_registry.register(asset, flipped, 9_999, 1),
            Err(MultiAssetTurnstileError::AssetAlreadyRegistered)
        );
        assert_eq!(all_32_registry.get(&asset).unwrap().flags(), flags);

        // Allowlist management enforcement.
        if is_allowlist {
            assert_eq!(all_32_registry.allowlist_add(&asset, alice), Ok(()));
            assert_eq!(all_32_registry.allowlist_add(&asset, bob), Ok(()));
            assert_eq!(all_32_registry.is_allowlisted(&asset, &alice), Ok(true));
            assert_eq!(all_32_registry.is_allowlisted(&asset, &carol), Ok(false));
        } else {
            assert_eq!(
                all_32_registry.allowlist_add(&asset, alice),
                Err(MultiAssetTurnstileError::AllowlistDisabled)
            );
            assert_eq!(
                all_32_registry.allowlist_remove(&asset, &alice),
                Err(MultiAssetTurnstileError::AllowlistDisabled)
            );
        }

        // Pause enforcement.
        if is_pausable {
            assert_eq!(all_32_registry.set_paused(&asset, true), Ok(()));
            assert!(all_32_registry.get(&asset).unwrap().is_paused());
            // While paused, mint, mint_to, burn, and authorize_transfer MUST all fail with AssetPaused.
            assert_eq!(
                all_32_registry.mint(&asset, 10),
                Err(MultiAssetTurnstileError::AssetPaused)
            );
            assert_eq!(
                all_32_registry.mint_to(&asset, &alice, 10),
                Err(MultiAssetTurnstileError::AssetPaused)
            );
            assert_eq!(
                all_32_registry.burn(&asset, 10),
                Err(MultiAssetTurnstileError::AssetPaused)
            );
            assert_eq!(
                all_32_registry.authorize_transfer(&asset, &alice, &bob, 10),
                Err(MultiAssetTurnstileError::AssetPaused)
            );
            assert_eq!(all_32_registry.set_paused(&asset, false), Ok(()));
            assert!(!all_32_registry.get(&asset).unwrap().is_paused());
        } else {
            assert_eq!(
                all_32_registry.set_paused(&asset, true),
                Err(MultiAssetTurnstileError::PauseDisabled)
            );
        }

        // Transfer authorization enforcement.
        assert_eq!(
            all_32_registry.authorize_transfer(&asset, &alice, &bob, 0),
            Err(MultiAssetTurnstileError::ZeroAmount)
        );
        assert_eq!(
            all_32_registry.authorize_transfer(&asset, &alice, &bob, 500),
            Ok(())
        );
        assert_eq!(
            all_32_registry.authorize_transfer(&asset, &alice, &bob, 501),
            Err(MultiAssetTurnstileError::InsufficientCirculatingSupply)
        );
        if is_allowlist {
            assert_eq!(
                all_32_registry.authorize_transfer(&asset, &alice, &carol, 10),
                Err(MultiAssetTurnstileError::AllowlistRequired)
            );
            assert_eq!(
                all_32_registry.authorize_transfer(&asset, &carol, &bob, 10),
                Err(MultiAssetTurnstileError::AllowlistRequired)
            );
        } else {
            assert_eq!(
                all_32_registry.authorize_transfer(&asset, &alice, &carol, 10),
                Ok(())
            );
        }

        // Mint enforcement (MINTABLE x ALLOWLIST_ONLY x FIXED_CAP).
        if !is_mintable {
            assert_eq!(
                all_32_registry.mint(&asset, 10),
                Err(MultiAssetTurnstileError::MintDisabled)
            );
            assert_eq!(
                all_32_registry.mint_to(&asset, &alice, 10),
                Err(MultiAssetTurnstileError::MintDisabled)
            );
        } else {
            if is_allowlist {
                assert_eq!(
                    all_32_registry.mint(&asset, 10),
                    Err(MultiAssetTurnstileError::AllowlistRequired)
                );
                assert_eq!(
                    all_32_registry.mint_to(&asset, &carol, 10),
                    Err(MultiAssetTurnstileError::AllowlistRequired)
                );
            }
            // Mint 500 -> reaches exact max_supply (1_000).
            assert_eq!(all_32_registry.mint_to(&asset, &alice, 500), Ok(()));
            assert_eq!(all_32_registry.get(&asset).unwrap().minted(), 1_000);
            assert_eq!(all_32_registry.get(&asset).unwrap().circulating(), 1_000);

            // Mint 1 more: fails iff FIXED_CAP.
            let extra_mint = all_32_registry.mint_to(&asset, &alice, 1);
            if is_fixed_cap {
                assert_eq!(extra_mint, Err(MultiAssetTurnstileError::FixedCapExceeded));
            } else {
                assert_eq!(extra_mint, Ok(()));
            }
        }

        // Burn enforcement (BURN_ENABLED x circulating bound).
        let cur_circ = all_32_registry.get(&asset).unwrap().circulating();
        if !is_burnable {
            assert_eq!(
                all_32_registry.burn(&asset, 10),
                Err(MultiAssetTurnstileError::BurnDisabled)
            );
        } else {
            assert_eq!(
                all_32_registry.burn(&asset, cur_circ + 1),
                Err(MultiAssetTurnstileError::InsufficientCirculatingSupply)
            );
            assert_eq!(all_32_registry.burn(&asset, 100), Ok(()));
            let after = all_32_registry.get(&asset).unwrap();
            assert_eq!(after.burned(), 100);
            assert_eq!(after.circulating(), cur_circ - 100);
            assert_eq!(after.circulating() + after.burned(), after.minted());
        }

        assert!(all_32_registry.check_all_invariants());
    }
    assert_eq!(all_32_registry.len(), 32);

    // 2c. Canonical state_root() permutation invariance across ALL 4! = 24 asset permutations
    //     and varied allowlist add/remove histories!
    let four_assets = [
        (make_asset_id(10), AssetPolicyFlags::from_bits(0b11111).unwrap(), 10_000u64, 500u64),
        (make_asset_id(20), AssetPolicyFlags::from_bits(0b01011).unwrap(), 20_000u64, 1_200u64),
        (make_asset_id(30), AssetPolicyFlags::from_bits(0b10110).unwrap(), 30_000u64, 3_000u64),
        (make_asset_id(40), AssetPolicyFlags::from_bits(0b01100).unwrap(), 40_000u64, 4_000u64),
    ];
    let perms: [[usize; 4]; 24] = [
        [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
        [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
        [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
        [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0],
    ];
    let al_accounts = [make_acct(1), make_acct(9), make_acct(4), make_acct(15), make_acct(2)];
    let mut baseline_root: Option<[u8; 32]> = None;

    for (p_idx, perm) in perms.iter().enumerate() {
        let mut reg = AssetPolicyRegistry::<8>::new();
        for &slot in perm {
            let (id, flags, max_s, init_s) = four_assets[slot];
            reg.register(id, flags, max_s, init_s).unwrap();
            if flags.is_allowlist_only() {
                // Insert allowlist entries in permutation-dependent order, plus add & remove a decoy!
                let decoy = make_acct(99);
                reg.allowlist_add(&id, decoy).unwrap();
                for k in 0..al_accounts.len() {
                    let idx = (k + p_idx) % al_accounts.len();
                    reg.allowlist_add(&id, al_accounts[idx]).unwrap();
                }
                reg.allowlist_remove(&id, &decoy).unwrap();
            }
        }
        assert!(reg.check_all_invariants());
        let root = reg.state_root();
        match baseline_root {
            None => baseline_root = Some(root),
            Some(expected) => assert_eq!(
                root, expected,
                "AssetPolicyRegistry::state_root() must be 100% order-invariant (perm #{p_idx})"
            ),
        }
    }

    // 2d. MultiSubnetTurnstileRouter::state_root() order-invariance & subnet isolation check.
    let mut r_a = MultiSubnetTurnstileRouter::<8, 4, 8>::new();
    let mut r_b = MultiSubnetTurnstileRouter::<8, 4, 8>::new();
    let specs = [
        (1u32, make_asset_id(1), 60u64),
        (2u32, make_asset_id(2), 120u64),
        (3u32, make_asset_id(1), 180u64),
    ];
    for &(s, a, m) in &specs {
        r_a.register_turnstile(s, a, m).unwrap();
    }
    for &(s, a, m) in specs.iter().rev() {
        r_b.register_turnstile(s, a, m).unwrap();
    }
    assert_eq!(r_a.state_root(), r_b.state_root());
    // Freezing subnet 2 affects ONLY subnet 2; L1 stays active and subnets 1 & 3 accept deposits!
    assert_eq!(r_a.freeze_subnet(2), 1);
    assert_eq!(r_b.freeze_subnet(2), 1);
    assert!(!r_a.is_l1_frozen());
    assert!(r_a.get(2, &make_asset_id(2)).unwrap().is_drain_only());
    assert!(!r_a.get(1, &make_asset_id(1)).unwrap().is_drain_only());
    assert!(!r_a.get(3, &make_asset_id(1)).unwrap().is_drain_only());
    assert_eq!(r_a.state_root(), r_b.state_root());
}

// ============================================================================
// 3. Exhaustive 10,000-Transition Differential Model Checker on SubnetAssetTurnstile
// ============================================================================

#[derive(Clone, Debug)]
struct RefTurnstileModel {
    subnet_id: u32,
    asset_id: AssetId,
    max_pending: usize,
    max_nullifiers: usize,
    maturity_secs: u64,
    retention_secs: u64,
    min_accepted_secs: u64,
    escrowed_balance: u64,
    gross_deposited: u64,
    gross_withdrawn: u64,
    cum_refunded: u64,
    status: TurnstileStatus,
    replay_mode: TurnstileReplayMode,
    pending_exits: BTreeMap<[u8; 32], PendingExit>,
    pending_reserved: u64,
    spent_nullifiers: BTreeMap<[u8; 32], (TeleportNullifier, u64)>,
    ever_spent_nullifiers: Vec<(TeleportNullifier, u64)>,
    exit_seq_hwm: u64,
    exit_seq_window: u64,
    ever_spent_seqs: BTreeSet<u64>,
}

impl RefTurnstileModel {
    fn new(
        subnet_id: u32,
        asset_id: AssetId,
        maturity_secs: u64,
        retention_secs: u64,
        max_pending: usize,
        max_nullifiers: usize,
    ) -> Self {
        let eff_ret = retention_secs.max(maturity_secs.saturating_add(1));
        Self {
            subnet_id,
            asset_id,
            max_pending,
            max_nullifiers,
            maturity_secs,
            retention_secs: eff_ret,
            min_accepted_secs: 0,
            escrowed_balance: 0,
            gross_deposited: 0,
            gross_withdrawn: 0,
            cum_refunded: 0,
            status: TurnstileStatus::Active,
            replay_mode: TurnstileReplayMode::Unset,
            pending_exits: BTreeMap::new(),
            pending_reserved: 0,
            spent_nullifiers: BTreeMap::new(),
            ever_spent_nullifiers: Vec::new(),
            exit_seq_hwm: 0,
            exit_seq_window: 0,
            ever_spent_seqs: BTreeSet::new(),
        }
    }

    fn assert_matches<const MP: usize, const MN: usize>(
        &self,
        sut: &SubnetAssetTurnstile<MP, MN>,
        step: usize,
    ) {
        assert!(
            sut.check_invariants(),
            "step {step}: SUT check_invariants() failed"
        );
        assert!(
            sut.gross_withdrawn() <= sut.gross_deposited(),
            "step {step}: gross_withdrawn > gross_deposited"
        );
        assert_eq!(
            sut.escrowed_balance(),
            sut.gross_deposited() - sut.gross_withdrawn(),
            "step {step}: escrow conservation violated"
        );
        assert!(sut.pending_reserved() <= sut.escrowed_balance());
        assert!(sut.cum_refunded() <= sut.gross_withdrawn());

        assert_eq!(sut.subnet_id(), self.subnet_id, "step {step}: subnet_id");
        assert_eq!(sut.asset_id(), self.asset_id, "step {step}: asset_id");
        assert_eq!(
            sut.escrowed_balance(),
            self.escrowed_balance,
            "step {step}: escrowed_balance"
        );
        assert_eq!(
            sut.gross_deposited(),
            self.gross_deposited,
            "step {step}: gross_deposited"
        );
        assert_eq!(
            sut.gross_withdrawn(),
            self.gross_withdrawn,
            "step {step}: gross_withdrawn"
        );
        assert_eq!(
            sut.cum_refunded(),
            self.cum_refunded,
            "step {step}: cum_refunded"
        );
        assert_eq!(
            sut.min_accepted_secs(),
            self.min_accepted_secs,
            "step {step}: min_accepted_secs"
        );
        assert_eq!(sut.status(), self.status, "step {step}: status");
        assert_eq!(
            sut.replay_mode(),
            self.replay_mode,
            "step {step}: replay_mode"
        );
        assert_eq!(
            sut.pending_count(),
            self.pending_exits.len(),
            "step {step}: pending_count"
        );
        assert_eq!(
            sut.pending_reserved(),
            self.pending_reserved,
            "step {step}: pending_reserved"
        );
        assert_eq!(
            sut.spent_nullifier_count(),
            self.spent_nullifiers.len(),
            "step {step}: spent_nullifier_count"
        );
        assert_eq!(
            sut.exit_seq_hwm(),
            self.exit_seq_hwm,
            "step {step}: exit_seq_hwm"
        );
        assert_eq!(
            sut.exit_seq_window(),
            self.exit_seq_window,
            "step {step}: exit_seq_window"
        );
    }

    fn projected_min(&self, now_secs: u64) -> u64 {
        now_secs
            .saturating_sub(self.retention_secs)
            .max(self.min_accepted_secs)
    }

    fn is_evictable(nf: TeleportNullifier, rec: u64, new_min: u64) -> bool {
        rec < new_min && matches!(nf.issued_secs(), Some(ts) if ts < new_min)
    }

    fn projected_spent_count(&self, now_secs: u64) -> usize {
        let new_min = self.projected_min(now_secs);
        if new_min <= self.min_accepted_secs {
            return self.spent_nullifiers.len();
        }
        self.spent_nullifiers
            .values()
            .filter(|&&(nf, rec)| !Self::is_evictable(nf, rec, new_min))
            .count()
    }

    fn is_spent_after_prune(&self, nf: &TeleportNullifier, now_secs: u64) -> bool {
        let new_min = self.projected_min(now_secs);
        match self.spent_nullifiers.get(nf.as_bytes()) {
            Some(&(stored, rec)) => {
                !(new_min > self.min_accepted_secs && Self::is_evictable(stored, rec, new_min))
            }
            None => false,
        }
    }

    fn prune(&mut self, now_secs: u64) -> usize {
        let cutoff = now_secs.saturating_sub(self.retention_secs);
        if cutoff <= self.min_accepted_secs {
            return 0;
        }
        self.min_accepted_secs = cutoff;
        let before = self.spent_nullifiers.len();
        self.spent_nullifiers
            .retain(|_, &mut (nf, rec)| !Self::is_evictable(nf, rec, cutoff));
        before - self.spent_nullifiers.len()
    }
}

#[test]
fn test_exhaustive_turnstile_differential_model_10k_transitions() {
    const MAX_P: usize = 4;
    const MAX_N: usize = 8;

    let mut rng = SplitMix64::new(0x5455_524E_5354_494C);
    let mut total_transitions = 0usize;
    let mut cross_prune_replays_blocked = 0usize;
    let mut failing_immutability_checks = 0usize;

    // Run 25 independent campaigns x 450 transitions = 11,250 transitions covering:
    // - HashNullifier Active -> DrainOnly
    // - Sequenced Active -> DrainOnly
    // - Unset -> DrainOnly -> HashNullifier / Sequenced
    for campaign in 0..25usize {
        let asset = make_asset_id((campaign as u8).wrapping_add(1));
        let subnet_id = (campaign as u32) + 1;
        let maturity = 30 + (rng.next_u64() % 90);
        let retention = maturity + 20 + (rng.next_u64() % 120);

        let mut sut =
            SubnetAssetTurnstile::<MAX_P, MAX_N>::new_with_retention(subnet_id, asset, maturity, retention);
        let mut model =
            RefTurnstileModel::new(subnet_id, asset, maturity, retention, MAX_P, MAX_N);
        let mut now_secs: u64 = 1_000;
        let mut seq_counter: u64 = 1;
        let mut seq_cursor: u64 = 0;
        let prefer_sequenced = (campaign % 3) == 1;
        let freeze_step = 260 + (campaign * 7) % 120;

        model.assert_matches(&sut, total_transitions);

        for local_step in 0..450usize {
            let before_sut = sut.clone();
            let prev_cum_refunded = sut.cum_refunded();
            let prev_min_accepted = sut.min_accepted_secs();

            // Periodically advance simulated clock (small or large jumps to trigger pruning).
            if local_step % 7 == 0 {
                now_secs = now_secs.saturating_add(5 + rng.next_range(retention + 40));
            } else {
                now_secs = now_secs.saturating_add(rng.next_range(25));
            }

            // Trigger irreversible DrainOnly freeze partway through each campaign.
            if local_step == freeze_step {
                sut.freeze_subnet();
                model.status = TurnstileStatus::DrainOnly;
                model.assert_matches(&sut, total_transitions);
                total_transitions += 1;
                continue;
            }

            let op = rng.next_range(16);
            match op {
                // 0: deposit / deposit_at (including 0 and u64::MAX probes)
                0 | 1 => {
                    let use_at = op == 1;
                    let amount = match rng.next_range(10) {
                        0 => 0,
                        1 => u64::MAX,
                        _ => 10 + rng.next_range(500),
                    };
                    let ts = if rng.next_range(12) == 0 {
                        u64::MAX
                    } else if rng.next_range(12) == 1 {
                        model.min_accepted_secs.saturating_sub(1)
                    } else {
                        now_secs
                    };
                    let res = if use_at {
                        sut.deposit_at(amount, ts)
                    } else {
                        sut.deposit(amount)
                    };
                    let expected_ok = model.status == TurnstileStatus::Active
                        && amount > 0
                        && (!use_at || ts >= model.min_accepted_secs)
                        && (if use_at {
                            model.projected_spent_count(ts)
                        } else {
                            model.spent_nullifiers.len()
                        }) + model.pending_exits.len()
                            < model.max_nullifiers
                        && model.gross_deposited.checked_add(amount).is_some()
                        && model.escrowed_balance.checked_add(amount).is_some();

                    assert_eq!(res.is_ok(), expected_ok, "campaign {campaign} step {local_step} deposit mismatch: {res:?}");
                    if res.is_ok() {
                        if use_at {
                            model.prune(ts);
                        }
                        model.gross_deposited += amount;
                        model.escrowed_balance += amount;
                        assert_eq!(res.unwrap(), model.escrowed_balance);
                    } else {
                        assert_eq!(sut, before_sut, "failing deposit must leave SUT completely unmodified");
                        failing_immutability_checks += 1;
                    }
                }

                // 2..=4: initiate_exit / initiate_exit_timestamped
                2 | 3 | 4 if !prefer_sequenced || op == 4 => {
                    let strict_ts = op == 3;
                    let init_ts = match rng.next_range(12) {
                        0 => u64::MAX,
                        1 => model.min_accepted_secs.saturating_sub(1),
                        _ => now_secs,
                    };
                    let amount = match rng.next_range(10) {
                        0 => 0,
                        1 => model.escrowed_balance.saturating_add(1),
                        _ => 1 + rng.next_range(200),
                    };
                    let nf = match rng.next_range(8) {
                        0 => TeleportNullifier::derive(1, subnet_id, &asset, seq_counter, &[0x11; 32], amount),
                        1 => TeleportNullifier::derive_timestamped(
                            1,
                            subnet_id,
                            &asset,
                            seq_counter,
                            &[0x11; 32],
                            amount,
                            init_ts.wrapping_add(1),
                        ),
                        2 if !model.pending_exits.is_empty() => {
                            let existing = *model.pending_exits.values().next().unwrap();
                            existing.nullifier
                        }
                        _ => TeleportNullifier::derive_timestamped(
                            1,
                            subnet_id,
                            &asset,
                            seq_counter,
                            &[0x11; 32],
                            amount,
                            init_ts,
                        ),
                    };
                    seq_counter += 1;

                    let res = if strict_ts {
                        sut.initiate_exit_timestamped(nf, amount, init_ts)
                    } else {
                        sut.initiate_exit(nf, amount, init_ts)
                    };

                    let bound_ok = match nf.issued_secs() {
                        Some(b) => b == init_ts,
                        None => !strict_ts,
                    };
                    let stored_nf = if nf.issued_secs().is_some() {
                        nf
                    } else {
                        // Legacy unbound nullifier gets bound to init_ts without changing digest.
                        nf
                    };
                    let expected_ok = model.status == TurnstileStatus::Active
                        && model.replay_mode != TurnstileReplayMode::Sequenced
                        && amount > 0
                        && bound_ok
                        && init_ts >= model.min_accepted_secs
                        && init_ts.checked_add(model.maturity_secs).is_some()
                        && !model.is_spent_after_prune(&stored_nf, init_ts)
                        && !model.pending_exits.contains_key(stored_nf.as_bytes())
                        && model.projected_spent_count(init_ts) + model.pending_exits.len() < model.max_nullifiers
                        && model.pending_reserved.checked_add(amount).is_some_and(|v| v <= model.escrowed_balance)
                        && model.pending_exits.len() < model.max_pending;

                    assert_eq!(
                        res.is_ok(),
                        expected_ok,
                        "campaign {campaign} step {local_step} initiate_exit mismatch: {res:?}"
                    );
                    if let Ok(exit) = res {
                        model.prune(init_ts);
                        model.replay_mode = TurnstileReplayMode::HashNullifier;
                        model.pending_exits.insert(*exit.nullifier.as_bytes(), exit);
                        model.pending_reserved += amount;
                    } else {
                        assert_eq!(sut, before_sut, "failing initiate_exit must leave SUT unmodified");
                        failing_immutability_checks += 1;
                    }
                }

                // 5..=6: finalize_exit (mature, premature, and u64::MAX probes)
                5 | 6 => {
                    let chosen = model.pending_exits.values().next().copied();
                    let nf = match chosen {
                        Some(p) => p.nullifier,
                        None => TeleportNullifier::derive_timestamped(
                            1,
                            subnet_id,
                            &asset,
                            seq_counter,
                            &[0x22; 32],
                            10,
                            now_secs,
                        ),
                    };
                    let fin_ts = match rng.next_range(8) {
                        0 => u64::MAX,
                        1 => model.min_accepted_secs.saturating_sub(1),
                        2 => chosen
                            .and_then(|p| p.ready_at_secs())
                            .map(|r| r.saturating_sub(1))
                            .unwrap_or(now_secs),
                        _ => chosen
                            .and_then(|p| p.ready_at_secs())
                            .map(|r| r.max(now_secs))
                            .unwrap_or(now_secs),
                    };
                    let res = sut.finalize_exit(nf, fin_ts);
                    let expected_ok = model.status == TurnstileStatus::Active
                        && model.replay_mode != TurnstileReplayMode::Sequenced
                        && fin_ts >= model.min_accepted_secs
                        && !model.is_spent_after_prune(&nf, fin_ts)
                        && chosen.is_some_and(|p| {
                            p.ready_at_secs().is_some_and(|r| fin_ts >= r)
                                && model.projected_spent_count(fin_ts) < model.max_nullifiers
                                && model.gross_withdrawn.checked_add(p.amount).is_some_and(|w| w <= model.gross_deposited)
                        });
                    assert_eq!(
                        res.is_ok(),
                        expected_ok,
                        "campaign {campaign} step {local_step} finalize_exit mismatch: {res:?}"
                    );
                    if let Ok(paid) = res {
                        let p = chosen.unwrap();
                        assert_eq!(paid, p.amount);
                        let new_min = model.projected_min(fin_ts);
                        let rec_secs = if p.initiated_secs < new_min {
                            fin_ts
                        } else {
                            p.initiated_secs
                        };
                        model.prune(fin_ts);
                        model.pending_exits.remove(p.nullifier.as_bytes());
                        model.pending_reserved -= p.amount;
                        model.spent_nullifiers.insert(*p.nullifier.as_bytes(), (p.nullifier, rec_secs));
                        model.ever_spent_nullifiers.push((p.nullifier, p.initiated_secs));
                        model.gross_withdrawn += p.amount;
                        model.escrowed_balance -= p.amount;
                    } else {
                        assert_eq!(sut, before_sut, "failing finalize_exit must leave SUT unmodified");
                        failing_immutability_checks += 1;
                    }
                }

                // 7: cancel_pending_exit (active and DrainOnly, with/without burning nullifier)
                7 => {
                    let chosen = model.pending_exits.values().next().copied();
                    let nf = match chosen {
                        Some(p) => p.nullifier,
                        None => TeleportNullifier::derive_timestamped(
                            1,
                            subnet_id,
                            &asset,
                            seq_counter,
                            &[0x33; 32],
                            10,
                            now_secs,
                        ),
                    };
                    let burn = (rng.next_u64() & 1) == 1;
                    let res = sut.cancel_pending_exit(nf, burn);
                    let expected_ok = chosen.is_some()
                        && (!burn
                            || (!model.spent_nullifiers.contains_key(nf.as_bytes())
                                && model.spent_nullifiers.len() < model.max_nullifiers));
                    assert_eq!(res.is_ok(), expected_ok);
                    if res.is_ok() {
                        let p = chosen.unwrap();
                        model.pending_exits.remove(p.nullifier.as_bytes());
                        model.pending_reserved -= p.amount;
                        if burn {
                            let rec_secs = if p.initiated_secs < model.min_accepted_secs {
                                model.min_accepted_secs.saturating_add(model.retention_secs)
                            } else {
                                p.initiated_secs
                            };
                            model.spent_nullifiers.insert(*p.nullifier.as_bytes(), (p.nullifier, rec_secs));
                            model.ever_spent_nullifiers.push((p.nullifier, p.initiated_secs));
                        }
                    } else {
                        assert_eq!(sut, before_sut, "failing cancel_pending_exit must leave SUT unmodified");
                        failing_immutability_checks += 1;
                    }
                }

                // 8..=9: record_refund / record_refund_at (allowed in Active AND DrainOnly)
                8 | 9 => {
                    let use_at = op == 9;
                    let ref_ts = match rng.next_range(10) {
                        0 => u64::MAX,
                        1 => model.min_accepted_secs.saturating_sub(1),
                        _ => now_secs,
                    };
                    let amount = match rng.next_range(10) {
                        0 => 0,
                        1 => model.escrowed_balance.saturating_add(1),
                        _ => 1 + rng.next_range(150),
                    };
                    let nf = match rng.next_range(8) {
                        0 => TeleportNullifier::derive(1, subnet_id, &asset, seq_counter, &[0x44; 32], amount),
                        1 => TeleportNullifier::derive_refund_timestamped(
                            1,
                            subnet_id,
                            &asset,
                            seq_counter,
                            &[0x44; 32],
                            amount,
                            ref_ts.wrapping_add(1),
                        ),
                        _ => TeleportNullifier::derive_refund_timestamped(
                            1,
                            subnet_id,
                            &asset,
                            seq_counter,
                            &[0x44; 32],
                            amount,
                            ref_ts,
                        ),
                    };
                    seq_counter += 1;
                    let res = if use_at {
                        sut.record_refund_at(nf, amount, ref_ts)
                    } else {
                        sut.record_refund(nf, amount, ref_ts)
                    };
                    let unreserved = model.escrowed_balance - model.pending_reserved;
                    let spent_hit = if use_at {
                        model.is_spent_after_prune(&nf, ref_ts)
                    } else {
                        model.spent_nullifiers.contains_key(nf.as_bytes())
                    };
                    let proj_spent = if use_at {
                        model.projected_spent_count(ref_ts)
                    } else {
                        model.spent_nullifiers.len()
                    };
                    let expected_ok = model.replay_mode != TurnstileReplayMode::Sequenced
                        && amount > 0
                        && nf.issued_secs() == Some(ref_ts)
                        && ref_ts >= model.min_accepted_secs
                        && !spent_hit
                        && !model.pending_exits.contains_key(nf.as_bytes())
                        && proj_spent + model.pending_exits.len() < model.max_nullifiers
                        && amount <= unreserved
                        && model.gross_withdrawn.checked_add(amount).is_some_and(|w| w <= model.gross_deposited)
                        && model.cum_refunded.checked_add(amount).is_some();
                    assert_eq!(res.is_ok(), expected_ok);
                    if let Ok(new_cum) = res {
                        if use_at {
                            model.prune(ref_ts);
                        }
                        model.replay_mode = TurnstileReplayMode::HashNullifier;
                        model.spent_nullifiers.insert(*nf.as_bytes(), (nf, ref_ts));
                        model.ever_spent_nullifiers.push((nf, ref_ts));
                        model.gross_withdrawn += amount;
                        model.escrowed_balance -= amount;
                        model.cum_refunded += amount;
                        assert_eq!(new_cum, model.cum_refunded);
                    } else {
                        assert_eq!(sut, before_sut, "failing record_refund must leave SUT unmodified");
                        failing_immutability_checks += 1;
                    }
                }

                // 10..=12: Sequenced exit & sequenced refund (testing cross-mode rejection too!)
                10 | 11 | 12 => {
                    let is_refund = op == 12;
                    let amount = match rng.next_range(10) {
                        0 => 0,
                        1 => model.escrowed_balance.saturating_add(1),
                        _ => 1 + rng.next_range(120),
                    };
                    let exit_seq = match rng.next_range(6) {
                        0 => seq_cursor, // sequential
                        1 => seq_cursor.saturating_add(1 + rng.next_range(5)),
                        2 => seq_cursor.saturating_sub(1 + rng.next_range(4)), // backfill or replay
                        3 => u64::MAX,
                        _ => seq_cursor.saturating_add(rng.next_range(2)),
                    };
                    let init_ts = now_secs.saturating_sub(model.maturity_secs + 1);
                    let fin_ts = if rng.next_range(10) == 0 {
                        init_ts + model.maturity_secs.saturating_sub(1)
                    } else {
                        now_secs
                    };

                    let mut sim_hwm = model.exit_seq_hwm;
                    let mut sim_win = model.exit_seq_window;
                    let seq_ok = check_and_mark_ots_leaf(&mut sim_hwm, &mut sim_win, exit_seq).is_ok();
                    let unreserved = model.escrowed_balance - model.pending_reserved;

                    let res = if is_refund {
                        sut.record_refund_sequenced(exit_seq, amount)
                    } else {
                        sut.finalize_exit_sequenced(exit_seq, amount, init_ts, fin_ts)
                    };

                    let expected_ok = if is_refund {
                        model.replay_mode != TurnstileReplayMode::HashNullifier
                            && amount > 0
                            && seq_ok
                            && amount <= unreserved
                            && model.gross_withdrawn.checked_add(amount).is_some_and(|w| w <= model.gross_deposited)
                            && model.cum_refunded.checked_add(amount).is_some()
                    } else {
                        model.status == TurnstileStatus::Active
                            && model.replay_mode != TurnstileReplayMode::HashNullifier
                            && amount > 0
                            && init_ts >= model.min_accepted_secs
                            && fin_ts >= model.min_accepted_secs
                            && init_ts.checked_add(model.maturity_secs).is_some_and(|r| fin_ts >= r)
                            && seq_ok
                            && amount <= unreserved
                            && model.gross_withdrawn.checked_add(amount).is_some_and(|w| w <= model.gross_deposited)
                    };
                    assert_eq!(res.is_ok(), expected_ok);
                    if res.is_ok() {
                        assert!(
                            model.ever_spent_seqs.insert(exit_seq),
                            "SEQUENCED EXIT REPLAY DETECTED for seq={exit_seq}"
                        );
                        model.replay_mode = TurnstileReplayMode::Sequenced;
                        model.exit_seq_hwm = sim_hwm;
                        model.exit_seq_window = sim_win;
                        model.gross_withdrawn += amount;
                        model.escrowed_balance -= amount;
                        if is_refund {
                            model.cum_refunded += amount;
                        }
                        if exit_seq >= seq_cursor {
                            seq_cursor = exit_seq.saturating_add(1);
                        }
                    } else {
                        assert_eq!(sut, before_sut, "failing sequenced op must leave SUT unmodified");
                        failing_immutability_checks += 1;
                    }
                }

                // 13: explicit prune_expired_nullifiers
                13 => {
                    let pruned_sut = sut.prune_expired_nullifiers(now_secs);
                    let pruned_mod = model.prune(now_secs);
                    assert_eq!(pruned_sut, pruned_mod);
                }

                // 14..=15: Cross-prune replay attack probe against previously spent/evicted nullifiers!
                _ => {
                    if !model.ever_spent_nullifiers.is_empty() {
                        let pick = (rng.next_u64() as usize) % model.ever_spent_nullifiers.len();
                        let (old_nf, orig_ts) = model.ever_spent_nullifiers[pick];

                        // Attempt 1: replay with original timestamp (either DuplicateNullifier or ExpiredExitWindow or Frozen)
                        let r1 = sut.initiate_exit(old_nf, 1, orig_ts);
                        assert!(r1.is_err(), "cross-prune initiate_exit replay MUST be rejected!");
                        assert_eq!(sut, before_sut);

                        // Attempt 2: replay with forged current timestamp now_secs
                        let r2 = sut.initiate_exit(old_nf, 1, now_secs);
                        assert!(r2.is_err(), "forged-timestamp initiate_exit replay MUST be rejected!");
                        assert_eq!(sut, before_sut);

                        // Attempt 3: replay via record_refund and record_refund_at
                        let r3 = sut.record_refund(old_nf, 1, orig_ts);
                        assert!(r3.is_err(), "cross-prune record_refund replay MUST be rejected!");
                        assert_eq!(sut, before_sut);

                        let r4 = sut.record_refund_at(old_nf, 1, now_secs);
                        assert!(r4.is_err(), "forged-timestamp record_refund_at replay MUST be rejected!");
                        assert_eq!(sut, before_sut);

                        cross_prune_replays_blocked += 4;
                        failing_immutability_checks += 4;
                    }
                }
            }

            // Monotonicity invariants across every transition.
            assert!(sut.cum_refunded() >= prev_cum_refunded);
            assert!(sut.min_accepted_secs() >= prev_min_accepted);
            model.assert_matches(&sut, total_transitions);
            total_transitions += 1;
        }
    }

    assert!(total_transitions >= 10_000);
    assert!(cross_prune_replays_blocked > 1_000);
    assert!(failing_immutability_checks > 1_000);
}

// ============================================================================
// 4. Exhaustive CryptoSuiteId Cross-Mode/Cross-Suite Matrix & OtsWindow Checks
// ============================================================================

#[test]
fn test_exhaustive_crypto_suite_collision_matrix_and_policy_enforcement() {
    let all_suites = [CryptoSuiteId::WotsSha3_256, CryptoSuiteId::HybridWotsUss];
    let all_domains: Vec<DomainTag> = (1u64..=23u64)
        .map(|raw| DomainTag::from_u64(raw).unwrap())
        .collect();
    assert_eq!(all_domains.len(), 23);

    // Exhaustive DomainTag validation outside 1..=23.
    assert!(DomainTag::from_u64(0).is_err());
    assert!(DomainTag::from_u64(24).is_err());
    assert!(DomainTag::from_u64(u64::MAX).is_err());

    // Exhaustive CryptoSuiteId::from_u16 check on boundaries.
    assert_eq!(CryptoSuiteId::from_u16(0), Err(CryptoSuiteError::ZeroSuiteId));
    assert_eq!(CryptoSuiteId::from_u16(1), Ok(CryptoSuiteId::WotsSha3_256));
    assert_eq!(CryptoSuiteId::from_u16(2), Ok(CryptoSuiteId::HybridWotsUss));
    for bad in [3u16, 4, 16, 255, u16::MAX] {
        assert_eq!(
            CryptoSuiteId::from_u16(bad),
            Err(CryptoSuiteError::UnknownSuiteId(bad))
        );
    }

    // Exhaustive ModeTag check (0..=255).
    for raw in 0u8..=255u8 {
        match raw {
            CRYPTO_SUITE_MODE_BARE => assert_eq!(ModeTag::from_u8(raw), Ok(ModeTag::Bare)),
            CRYPTO_SUITE_MODE_CONTEXT => {
                assert_eq!(ModeTag::from_u8(raw), Ok(ModeTag::ContextBound))
            }
            other => assert_eq!(
                ModeTag::from_u8(raw),
                Err(CryptoSuiteError::InvalidModeTag(other))
            ),
        }
    }

    // Exhaustive collision-resistance matrix across (Suite x DomainTag x Mode x Payload).
    let payloads: [&[u8]; 4] = [b"", b"\x00", b"vernam-payload", b"vernam-payload!"];
    let mut seen_digests: BTreeSet<[u8; 32]> = BTreeSet::new();

    for &suite in &all_suites {
        for &dom in &all_domains {
            let ctx = ReplayContext::new(dom.as_u64(), 0, 0, 0, dom);
            for &payload in &payloads {
                let d_bare = suite_domain_digest(suite, dom, payload);
                assert!(
                    seen_digests.insert(d_bare),
                    "bare digest collision for ({suite:?}, {dom:?}, len={})",
                    payload.len()
                );

                let d_ctx = suite_domain_digest_with_context(suite, &ctx, payload);
                assert!(
                    seen_digests.insert(d_ctx),
                    "context digest collision for ({suite:?}, {dom:?}, len={})",
                    payload.len()
                );

                // Injective header roundtrip + cross-mode rejection.
                let bh = encode_suite_domain_header(
                    CRYPTO_SUITE_PROTOCOL_VERSION,
                    suite,
                    dom,
                    payload.len() as u64,
                );
                let dec_bh = decode_suite_domain_header(&bh).unwrap();
                assert_eq!(dec_bh.suite, suite);
                assert_eq!(dec_bh.domain_tag, dom);
                assert_eq!(dec_bh.mode, ModeTag::Bare);
                assert_eq!(dec_bh.payload_len, payload.len() as u64);

                let mut flipped_bh = bh;
                flipped_bh[20] = CRYPTO_SUITE_MODE_CONTEXT;
                assert_eq!(
                    decode_suite_domain_header(&flipped_bh),
                    Err(CryptoSuiteError::InvalidModeTag(CRYPTO_SUITE_MODE_CONTEXT))
                );

                let ch = encode_suite_context_header(
                    CRYPTO_SUITE_PROTOCOL_VERSION,
                    suite,
                    &ctx,
                    payload.len() as u64,
                );
                let dec_ch = decode_suite_context_header(&ch).unwrap();
                assert_eq!(dec_ch.suite, suite);
                assert_eq!(dec_ch.context, ctx);
                assert_eq!(dec_ch.mode, ModeTag::ContextBound);
                assert_eq!(dec_ch.payload_len, payload.len() as u64);

                let mut flipped_ch = ch;
                flipped_ch[20] = CRYPTO_SUITE_MODE_BARE;
                assert_eq!(
                    decode_suite_context_header(&flipped_ch),
                    Err(CryptoSuiteError::InvalidModeTag(CRYPTO_SUITE_MODE_BARE))
                );
            }

            // Adversarial F-01 cross-mode splicing payload for EVERY (suite, dom)!
            let payload_b = [0xABu8; 32];
            let splice_ctx = ReplayContext::new(dom.as_u64(), 58, 0, 0xDEAD_BEEF, dom);
            let ctx_bytes = splice_ctx.to_canonical_bytes();
            let mut payload_a = [0u8; 58];
            payload_a[0..2].copy_from_slice(&ctx_bytes[16..18]);
            payload_a[2..10].copy_from_slice(&ctx_bytes[18..26]);
            payload_a[10..18].copy_from_slice(&ctx_bytes[26..34]);
            payload_a[18..26].copy_from_slice(&(payload_b.len() as u64).to_le_bytes());
            payload_a[26..58].copy_from_slice(&payload_b);

            let bare_splice = suite_domain_digest(suite, dom, &payload_a);
            let ctx_splice = suite_domain_digest_with_context(suite, &splice_ctx, &payload_b);
            assert_ne!(
                bare_splice, ctx_splice,
                "F-01 cross-mode splice MUST NEVER collide for ({suite:?}, {dom:?})"
            );
        }
    }
    assert_eq!(seen_digests.len(), 2 * 23 * 4 * 2);

    // Policy matrix: default_v6, strict_hybrid_v6, and canonical serialization roundtrip.
    for pol in [CryptoSuitePolicy::default_v6(), CryptoSuitePolicy::strict_hybrid_v6()] {
        let bytes = pol.to_canonical_bytes();
        assert_eq!(CryptoSuitePolicy::from_verified_bytes(&bytes), Ok(pol));
        for &suite in &all_suites {
            let ctx = ReplayContext::new(1, 0, 1, 0, DomainTag::BftHeaderFinality);
            let bare_res = suite_domain_digest_checked(
                &pol,
                CRYPTO_SUITE_PROTOCOL_VERSION,
                suite.as_u16(),
                DomainTag::BftHeaderFinality,
                b"abc",
            );
            let ctx_res = suite_domain_digest_with_context_checked(
                &pol,
                CRYPTO_SUITE_PROTOCOL_VERSION,
                suite.as_u16(),
                &ctx,
                b"abc",
            );
            let allowed = (pol.allowed_suites_mask() & suite.policy_bit()) != 0
                && suite.security_rank() >= pol.min_suite().security_rank();
            assert_eq!(bare_res.is_ok(), allowed);
            assert_eq!(ctx_res.is_ok(), allowed);
        }
    }
}

#[test]
fn test_exhaustive_ots_window_boundaries_and_5k_differential_model() {
    // 4a. Exact boundary proofs mirroring CommitGate.lean::ots_sliding_window_sound.
    {
        let (mut hwm, mut win) = (0u64, 0u64);
        assert_eq!(check_and_mark_ots_leaf(&mut hwm, &mut win, 0), Ok(()));
        assert_eq!((hwm, win), (0, 1));
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, 0),
            Err(OtsWindowError::DuplicateNullifier)
        );
        assert_eq!(check_and_mark_ots_leaf(&mut hwm, &mut win, 63), Ok(()));
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, 0),
            Err(OtsWindowError::DuplicateNullifier)
        );
        // Backfill all 1..63 in reverse order!
        for leaf in (1u64..63u64).rev() {
            assert_eq!(check_and_mark_ots_leaf(&mut hwm, &mut win, leaf), Ok(()));
        }
        assert_eq!(win, u64::MAX);
        // Now every leaf in 0..=63 MUST fail as DuplicateNullifier!
        for leaf in 0u64..=63u64 {
            assert_eq!(
                check_and_mark_ots_leaf(&mut hwm, &mut win, leaf),
                Err(OtsWindowError::DuplicateNullifier)
            );
        }
    }

    // 0 -> 64 drops leaf 0 out of the 64-bit window -> ExpiredOrReplayed.
    {
        let (mut hwm, mut win) = (0u64, 0u64);
        assert_eq!(check_and_mark_ots_leaf(&mut hwm, &mut win, 0), Ok(()));
        assert_eq!(check_and_mark_ots_leaf(&mut hwm, &mut win, 64), Ok(()));
        assert_eq!((hwm, win), (64, 1));
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, 0),
            Err(OtsWindowError::ExpiredOrReplayed)
        );
        assert_eq!(check_and_mark_ots_leaf(&mut hwm, &mut win, 1), Ok(()));
    }

    // Fresh leaf = 64 succeeds; leaf = 65 and u64::MAX fail with JumpTooLarge (state untouched).
    {
        let (mut hwm, mut win) = (0u64, 0u64);
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, MAX_OTS_JUMP + 1),
            Err(OtsWindowError::JumpTooLarge)
        );
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, u64::MAX),
            Err(OtsWindowError::JumpTooLarge)
        );
        assert_eq!((hwm, win), (0, 0));
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, MAX_OTS_JUMP),
            Ok(())
        );
        assert_eq!((hwm, win), (64, 1));
    }

    // Overflow-free u64::MAX boundary checks.
    {
        let (mut hwm, mut win) = (u64::MAX - 1, 1u64);
        assert_eq!(check_and_mark_ots_leaf(&mut hwm, &mut win, u64::MAX), Ok(()));
        assert_eq!((hwm, win), (u64::MAX, 3));
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, u64::MAX),
            Err(OtsWindowError::DuplicateNullifier)
        );
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, u64::MAX - 1),
            Err(OtsWindowError::DuplicateNullifier)
        );
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, u64::MAX - 63),
            Ok(())
        );
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, u64::MAX - 64),
            Err(OtsWindowError::ExpiredOrReplayed)
        );
    }

    // 4b. 5,000-step randomized differential model against exact BTreeSet<u64> spent history.
    let mut rng = SplitMix64::new(0x4F54_5357_494E_444F);
    let (mut hwm, mut win) = (0u64, 0u64);
    let mut spent: BTreeSet<u64> = BTreeSet::new();

    for _ in 0..5_000usize {
        let leaf = match rng.next_range(8) {
            0 => hwm.saturating_add(1),
            1 => hwm.saturating_add(1 + rng.next_range(MAX_OTS_JUMP + 10)),
            2 => hwm.saturating_sub(rng.next_range(75)),
            3 if !spent.is_empty() => *spent.iter().next_back().unwrap(),
            4 => 0,
            5 => u64::MAX,
            _ => hwm.saturating_add(rng.next_range(8)).saturating_sub(rng.next_range(8)),
        };

        let before = (hwm, win);
        let res = check_and_mark_ots_leaf(&mut hwm, &mut win, leaf);

        let expected = if before.1 == 0 {
            if leaf > MAX_OTS_JUMP {
                Err(OtsWindowError::JumpTooLarge)
            } else {
                Ok(())
            }
        } else if leaf > before.0 {
            if leaf - before.0 > MAX_OTS_JUMP {
                Err(OtsWindowError::JumpTooLarge)
            } else {
                Ok(())
            }
        } else if before.0 - leaf >= 64 {
            Err(OtsWindowError::ExpiredOrReplayed)
        } else if spent.contains(&leaf) {
            Err(OtsWindowError::DuplicateNullifier)
        } else {
            Ok(())
        };

        assert_eq!(res, expected);
        if res.is_ok() {
            assert!(spent.insert(leaf), "OTS REPLAY ALLOWED for leaf {leaf}");
            assert_eq!(win & 1, 1, "bit 0 must always track hwm once non-empty");
        } else {
            assert_eq!((hwm, win), before, "failing OTS check must not mutate state");
        }
    }
}

// ============================================================================
// 5. Kani Bounded Symbolic Proof Harnesses (Zero Overhead Under `cargo test`)
// ============================================================================

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    fn kani_proof_field_arithmetic_canonical_and_algebraic() {
        let a: u128 = kani::any();
        let b: u128 = kani::any();

        let ra = reduce(a);
        let rb = reduce(b);
        kani::assert(is_canonical(ra), "reduce(a) < PRIME_P");
        kani::assert(is_canonical(rb), "reduce(b) < PRIME_P");

        let s_ab = add_mod(a, b);
        let s_ba = add_mod(b, a);
        let d_ab = sub_mod(a, b);
        let p_ab = mul_mod(a, b);
        let p_ba = mul_mod(b, a);

        kani::assert(is_canonical(s_ab), "add_mod canonical");
        kani::assert(is_canonical(d_ab), "sub_mod canonical");
        kani::assert(is_canonical(p_ab), "mul_mod canonical");
        kani::assert(s_ab == s_ba, "add_mod commutative");
        kani::assert(p_ab == p_ba, "mul_mod commutative");
        kani::assert(add_mod(d_ab, b) == ra, "(a - b) + b == a mod PRIME_P");
        kani::assert(sub_mod(s_ab, b) == ra, "(a + b) - b == a mod PRIME_P");
    }

    #[kani::proof]
    fn kani_proof_field_ifma_equivalence() {
        let a: u128 = kani::any();
        let b: u128 = kani::any();
        kani::assert(
            ifma_model::add_mod_ifma_model(a, b) == add_mod(a, b),
            "IFMA add_mod matches scalar",
        );
        kani::assert(
            ifma_model::sub_mod_ifma_model(a, b) == sub_mod(a, b),
            "IFMA sub_mod matches scalar",
        );
        kani::assert(
            ifma_model::mul_mod_ifma_model(a, b) == mul_mod(a, b),
            "IFMA mul_mod matches scalar",
        );
    }

    #[kani::proof]
    fn kani_proof_turnstile_conservation_bounded() {
        let maturity: u64 = kani::any();
        kani::assume(maturity <= 1_000);
        let mut t = SubnetAssetTurnstile::<2, 4>::new_with_retention(1, [0xAA; 32], maturity, maturity + 10);

        let dep: u64 = kani::any();
        let _ = t.deposit(dep);
        kani::assert(t.gross_withdrawn() <= t.gross_deposited(), "conservation after deposit");
        kani::assert(t.check_invariants(), "invariants after deposit");

        let exit_amt: u64 = kani::any();
        let seq1: u64 = kani::any();
        let init_ts: u64 = kani::any();
        let now_ts: u64 = kani::any();
        let _ = t.finalize_exit_sequenced(seq1, exit_amt, init_ts, now_ts);
        kani::assert(t.gross_withdrawn() <= t.gross_deposited(), "conservation after sequenced exit");
        kani::assert(t.check_invariants(), "invariants after sequenced exit");

        let freeze_flag: bool = kani::any();
        if freeze_flag {
            t.freeze_subnet();
        }
        let ref_amt: u64 = kani::any();
        let seq2: u64 = kani::any();
        let _ = t.record_refund_sequenced(seq2, ref_amt);
        kani::assert(t.gross_withdrawn() <= t.gross_deposited(), "conservation after sequenced refund");
        kani::assert(
            t.escrowed_balance() == t.gross_deposited() - t.gross_withdrawn(),
            "exact escrow accounting",
        );
        kani::assert(t.check_invariants(), "invariants after sequenced refund");
    }

    #[kani::proof]
    fn kani_proof_ots_window_no_replay() {
        let mut hwm = 0u64;
        let mut win = 0u64;
        let leaf1: u64 = kani::any();
        let leaf2: u64 = kani::any();
        if check_and_mark_ots_leaf(&mut hwm, &mut win, leaf1).is_ok() {
            let replay_same = check_and_mark_ots_leaf(&mut hwm, &mut win, leaf1);
            kani::assert(replay_same.is_err(), "immediate replay must fail");
            if check_and_mark_ots_leaf(&mut hwm, &mut win, leaf2).is_ok() {
                kani::assert(leaf1 != leaf2, "distinct leaves only");
                let replay_first = check_and_mark_ots_leaf(&mut hwm, &mut win, leaf1);
                kani::assert(replay_first.is_err(), "delayed replay must fail");
            }
        }
    }
}
