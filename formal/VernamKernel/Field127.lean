import VernamKernel.Constants

/-!
# VernamKernel.Field127

Machine-checked specification and proofs for the Mersenne prime field `F_(2^127 - 1)`:
- Exact `u128` branchless field ops (`reduceRaw`, `addModRaw`, `subModRaw`, `mulModRaw`,
  `powModRaw`, `invModRaw`) aligned bit-for-bit with `vernam-kernel/src/field.rs`.
- Portable `(52, 52, 23)` IFMA limb reduction model (`ifmaMulModel`) aligned with
  `src/simd_field.rs::fma_weak_zmm` and `canonicalize_zmm`.
- Pure-kernel Pratt primality certificate for `M_127 = 2^127 - 1` using primitive root
  `g = 43` (ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO Mathlib).
- Fermat's Little Theorem and multiplicative inverse correctness (`inv_mod_correct`).
-/

namespace VernamKernel.Field127

open VernamKernel

def P : Nat := PRIME_P
def POW127 : Nat := 2 ^ 127
def POW128 : Nat := 2 ^ 128
def POW64 : Nat := 2 ^ 64
def POW63 : Nat := 2 ^ 63
def POW52 : Nat := 2 ^ 52
def POW29 : Nat := 2 ^ 29
def POW23 : Nat := 2 ^ 23

def isCanonical (x : Nat) : Bool := x < P

private theorem fold_carry_exact (r : Nat) (hr : r ≤ 2 * P - 1) :
    (r + (r + 1) / POW127) % POW127 = r % P ∧ (r + (r + 1) / POW127) % POW127 < P := by
  unfold P PRIME_P POW127 at *
  by_cases h1 : r < 2 ^ 127 - 1
  · have hc : (r + 1) / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hc, Nat.add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, h1⟩
  · have hc : (r + 1) / 2 ^ 127 = 1 := by omega
    rw [hc]
    have hm1 : (r + 1) % 2 ^ 127 = r + 1 - 2 ^ 127 := by omega
    have hm2 : r % (2 ^ 127 - 1) = r - (2 ^ 127 - 1) := by omega
    omega

/-- Branchless reduction of any `u128` modulo `PRIME_P = 2^127 - 1`. -/
def reduceRaw (x : Nat) : Nat :=
  let r := (x % POW127) + (x / POW127)
  let carry := (r + 1) / POW127
  (r + carry) % POW127

/-- Bitwise form matching Rust `(x & PRIME_P) + (x >> 127)`. -/
def reduceRawBitwise (x : Nat) : Nat :=
  let r := (x &&& P) + (x >>> 127)
  let carry := (r + 1) >>> 127
  (r + carry) &&& P

theorem reduce_raw_eq_bitwise (x : Nat) : reduceRawBitwise x = reduceRaw x := by
  unfold reduceRawBitwise reduceRaw P PRIME_P POW127
  dsimp only
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]

theorem reduce_exact (x : Nat) (hx : x < POW128) :
    reduceRaw x = x % P ∧ reduceRaw x < P := by
  unfold reduceRaw
  dsimp only
  have hr_le : x % POW127 + x / POW127 ≤ 2 * P - 1 := by
    unfold P PRIME_P POW127 POW128 at *; omega
  have hfc := fold_carry_exact (x % POW127 + x / POW127) hr_le
  have hmod : (x % POW127 + x / POW127) % P = x % P := by
    have h1 : x = (x / POW127) * POW127 + x % POW127 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod x POW127).symm
    have hp : POW127 = P + 1 := by unfold P PRIME_P POW127; omega
    have hsplit : x = (x / POW127) * P + (x % POW127 + x / POW127) := by
      calc
        x = (x / POW127) * POW127 + x % POW127 := h1
        _ = (x / POW127) * (P + 1) + x % POW127 := by rw [hp]
        _ = (x / POW127) * P + (x % POW127 + x / POW127) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
    have hm := congrArg (· % P) hsplit
    rw [Nat.mul_add_mod_self_right] at hm
    exact hm.symm
  exact ⟨hfc.1.trans hmod, hfc.2⟩

/-- Branchless `(a + b) mod PRIME_P` for all `u128` inputs. -/
def addModRaw (a b : Nat) : Nat :=
  let s := (a + b) % POW128
  let c := (a + b) / POW128
  let r := (s % POW127) + (s / POW127) + 2 * c
  let carry := (r + 1) / POW127
  (r + carry) % POW127

theorem add_mod_exact (a b : Nat) (ha : a < POW128) (hb : b < POW128) :
    addModRaw a b = (a + b) % P ∧ addModRaw a b < P := by
  unfold addModRaw
  dsimp only
  let s := (a + b) % POW128
  let c := (a + b) / POW128
  let r := s % POW127 + s / POW127 + 2 * c
  have hr_le : r ≤ 2 * P - 1 := by
    dsimp only [r, s, c]
    unfold P PRIME_P POW127 POW128 at *
    omega
  have hfc := fold_carry_exact r hr_le
  have hmod : r % P = (a + b) % P := by
    have h1 : a + b = c * POW128 + s := by
      dsimp only [c, s]; rw [Nat.mul_comm]; exact (Nat.div_add_mod (a + b) POW128).symm
    have h2 : s = (s / POW127) * POW127 + s % POW127 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod s POW127).symm
    have hp127 : POW127 = P + 1 := by unfold P PRIME_P POW127; omega
    have hp128 : POW128 = 2 * P + 2 := by unfold P PRIME_P POW128; omega
    have h2' : s = (s / POW127) * (P + 1) + s % POW127 := by
      have hm := congrArg ((s / POW127) * ·) hp127
      omega
    have h1' : a + b = c * (2 * P + 2) + s := by
      have hm := congrArg (c * ·) hp128
      omega
    have hsplit : a + b = (2 * c + s / POW127) * P + r := by
      calc
        a + b = c * (2 * P + 2) + s := h1'
        _ = c * (2 * P + 2) + ((s / POW127) * (P + 1) + s % POW127) :=
          congrArg (c * (2 * P + 2) + ·) h2'
        _ = (2 * c + s / POW127) * P + r := by
          dsimp only [r]
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have : c * (2 * P) = 2 * c * P := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          omega
    have hm := congrArg (· % P) hsplit
    rw [Nat.mul_add_mod_self_right] at hm
    exact hm.symm
  exact ⟨hfc.1.trans hmod, hfc.2⟩

/-- Branchless `(a - b) mod PRIME_P` for all `u128` inputs. -/
def subModRaw (a b : Nat) : Nat :=
  let ra := reduceRaw a
  let rb := reduceRaw b
  let r := ra + (P - rb)
  let carry := (r + 1) / POW127
  (r + carry) % POW127

theorem sub_mod_exact (a b : Nat) (ha : a < POW128) (hb : b < POW128) :
    subModRaw a b = (a % P + P - b % P) % P ∧ subModRaw a b < P := by
  have hra := reduce_exact a ha
  have hrb := reduce_exact b hb
  unfold subModRaw
  dsimp only
  rw [hra.1, hrb.1]
  have h1 : a % P < P := hra.1 ▸ hra.2
  have h2 : b % P < P := hrb.1 ▸ hrb.2
  have hr_eq : a % P + (P - b % P) = a % P + P - b % P := by omega
  have hr_le : a % P + (P - b % P) ≤ 2 * P - 1 := by omega
  have hfc := fold_carry_exact (a % P + (P - b % P)) hr_le
  rw [hr_eq] at hfc
  rw [hr_eq]
  exact hfc

/-- Helper computing intermediate `u` in `mulModRaw` to state the exact no-overflow bound. -/
def mulModIntermediateU (a b : Nat) : Nat :=
  let ra := reduceRaw a
  let rb := reduceRaw b
  let a0 := ra % POW64
  let a1 := ra / POW64
  let b0 := rb % POW64
  let b1 := rb / POW64
  let lo := a0 * b0
  let hi := a1 * b1
  let mid := a1 * b0 + a0 * b1
  let s1 := (lo % POW127) + hi * 2
  let s2 := ((mid % POW63) * POW64) + (mid / POW63) + (lo / POW127)
  (s1 % POW127) + (s2 % POW127) + (s1 / POW127) + (s2 / POW127)

/-- Branchless `(a * b) mod PRIME_P` matching `vernam-kernel/src/field.rs::mul_mod`. -/
def mulModRaw (a b : Nat) : Nat :=
  reduceRaw (mulModIntermediateU a b)

private theorem mul_mod_u_bound (s1 s2 : Nat)
    (hs1 : s1 ≤ POW128 - 2) (hs2 : s2 ≤ POW128 - 2) :
    (s1 % POW127) + (s2 % POW127) + (s1 / POW127) + (s2 / POW127) ≤ POW128 - 2 := by
  have h1 : s1 = POW127 * (s1 / POW127) + s1 % POW127 := (Nat.div_add_mod s1 POW127).symm
  have h2 : s2 = POW127 * (s2 / POW127) + s2 % POW127 := (Nat.div_add_mod s2 POW127).symm
  unfold POW127 POW128 at *
  omega

private theorem mul_mod_core (ra rb : Nat) (hra_lt : ra < P) (hrb_lt : rb < P) :
    let a0 := ra % POW64
    let a1 := ra / POW64
    let b0 := rb % POW64
    let b1 := rb / POW64
    let lo := a0 * b0
    let hi := a1 * b1
    let mid := a1 * b0 + a0 * b1
    let s1 := (lo % POW127) + hi * 2
    let s2 := ((mid % POW63) * POW64) + (mid / POW63) + (lo / POW127)
    let u := (s1 % POW127) + (s2 % POW127) + (s1 / POW127) + (s2 / POW127)
    u ≤ POW128 - 2 ∧ u % P = (ra * rb) % P := by
  dsimp only
  have ha0 : ra % POW64 < POW64 := Nat.mod_lt ra (by decide)
  have hb0 : rb % POW64 < POW64 := Nat.mod_lt rb (by decide)
  have ha1 : ra / POW64 < POW63 := by
    have : ra < POW64 * POW63 := by unfold P PRIME_P POW63 POW64 at *; omega
    exact Nat.div_lt_of_lt_mul this
  have hb1 : rb / POW64 < POW63 := by
    have : rb < POW64 * POW63 := by unfold P PRIME_P POW63 POW64 at *; omega
    exact Nat.div_lt_of_lt_mul this
  have hlo_le : (ra % POW64) * (rb % POW64) ≤ (POW64 - 1) * (POW64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hhi_le : (ra / POW64) * (rb / POW64) ≤ (POW63 - 1) * (POW63 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmid_le : (ra / POW64) * (rb % POW64) + (ra % POW64) * (rb / POW64) ≤
      (POW63 - 1) * (POW64 - 1) + (POW64 - 1) * (POW63 - 1) :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))
  have hhi_cap : (POW63 - 1) * (POW63 - 1) * 2 ≤ POW127 - 2 := by decide
  have hs1_le : ((ra % POW64) * (rb % POW64)) % POW127 + ((ra / POW64) * (rb / POW64)) * 2 ≤ POW128 - 2 := by
    have h1 : ((ra % POW64) * (rb % POW64)) % POW127 < POW127 := Nat.mod_lt _ (by decide)
    have h2 : ((ra / POW64) * (rb / POW64)) * 2 ≤ POW127 - 2 := Nat.le_trans (Nat.mul_le_mul_right 2 hhi_le) hhi_cap
    unfold POW127 POW128 at *; omega
  have hmid_div_cap : ((POW63 - 1) * (POW64 - 1) + (POW64 - 1) * (POW63 - 1)) / POW63 ≤ POW64 * 2 := by decide
  have hlo_div_cap : ((POW64 - 1) * (POW64 - 1)) / POW127 ≤ 2 := by decide
  have hs2_le :
      (((ra / POW64) * (rb % POW64) + (ra % POW64) * (rb / POW64)) % POW63) * POW64 +
      ((ra / POW64) * (rb % POW64) + (ra % POW64) * (rb / POW64)) / POW63 +
      ((ra % POW64) * (rb % POW64)) / POW127 ≤ POW128 - 2 := by
    have h1 : ((ra / POW64) * (rb % POW64) + (ra % POW64) * (rb / POW64)) % POW63 ≤ POW63 - 1 := by
      have := Nat.mod_lt ((ra / POW64) * (rb % POW64) + (ra % POW64) * (rb / POW64)) (by decide : 0 < POW63)
      omega
    have h1m : (((ra / POW64) * (rb % POW64) + (ra % POW64) * (rb / POW64)) % POW63) * POW64 ≤ (POW63 - 1) * POW64 :=
      Nat.mul_le_mul_right POW64 h1
    have h2 : ((ra / POW64) * (rb % POW64) + (ra % POW64) * (rb / POW64)) / POW63 ≤ POW64 * 2 :=
      Nat.le_trans (Nat.div_le_div_right hmid_le) hmid_div_cap
    have h3 : ((ra % POW64) * (rb % POW64)) / POW127 ≤ 2 :=
      Nat.le_trans (Nat.div_le_div_right hlo_le) hlo_div_cap
    have hcap : (POW63 - 1) * POW64 + POW64 * 2 + 2 ≤ POW128 - 2 := by decide
    omega
  refine ⟨mul_mod_u_bound _ _ hs1_le hs2_le, ?_⟩
  -- Factor out opaque a0, a1, b0, b1 for fast algebraic proof
  have halg : ∀ (a0 a1 b0 b1 : Nat),
      let lo := a0 * b0
      let hi := a1 * b1
      let mid := a1 * b0 + a0 * b1
      let s1 := lo % POW127 + hi * 2
      let s2 := mid % POW63 * POW64 + mid / POW63 + lo / POW127
      let u := s1 % POW127 + s2 % POW127 + s1 / POW127 + s2 / POW127
      u % P = ((a1 * POW64 + a0) * (b1 * POW64 + b0)) % P := by
    intro a0 a1 b0 b1
    dsimp only
    have hp128 : POW64 * POW64 = POW128 := by decide
    have hp127 : POW63 * POW64 = POW127 := by decide
    have hP127 : POW127 = P + 1 := by unfold P PRIME_P POW127; omega
    have hP128 : POW128 = 2 * P + 2 := by unfold P PRIME_P POW128; omega
    -- Generalize lo, hi, mid, s1, s2 via helper
    have hstep : ∀ (lo hi mid : Nat),
        let s1 := lo % POW127 + hi * 2
        let s2 := mid % POW63 * POW64 + mid / POW63 + lo / POW127
        let u := s1 % POW127 + s2 % POW127 + s1 / POW127 + s2 / POW127
        u % P = (lo + mid * POW64 + hi * POW128) % P := by
      intro lo hi mid
      dsimp only
      have hlo : lo = (lo / POW127) * (P + 1) + lo % POW127 := by
        have h1 : lo = (lo / POW127) * POW127 + lo % POW127 := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod lo POW127).symm
        have hm := congrArg ((lo / POW127) * ·) hP127
        omega
      have hmid : mid * POW64 = (mid / POW63) * (P + 1) + mid % POW63 * POW64 := by
        have hm := (Nat.div_add_mod mid POW63).symm
        calc
          mid * POW64 = (POW63 * (mid / POW63) + mid % POW63) * POW64 := by rw [← hm]
          _ = (mid / POW63) * (POW63 * POW64) + mid % POW63 * POW64 := by
            rw [Nat.add_mul, Nat.mul_comm POW63 (mid / POW63), Nat.mul_assoc]
          _ = (mid / POW63) * (P + 1) + mid % POW63 * POW64 := by rw [hp127, hP127]
      have hhi : hi * POW128 = (hi * 2) * P + hi * 2 := by
        rw [hP128, Nat.mul_add, Nat.mul_assoc]
      have hs12 : lo + mid * POW64 + hi * POW128 =
          (lo / POW127 + mid / POW63 + hi * 2) * P +
          ((lo % POW127 + hi * 2) + (mid % POW63 * POW64 + mid / POW63 + lo / POW127)) := by
        rw [Nat.mul_add, Nat.mul_one] at hlo hmid
        simp only [Nat.add_mul]
        omega
      have hu_rel : ∀ s1 s2 : Nat,
          (s1 % POW127 + s2 % POW127 + s1 / POW127 + s2 / POW127) % P = (s1 + s2) % P := by
        intro s1 s2
        have h1 : s1 = (s1 / POW127) * (P + 1) + s1 % POW127 := by
          have ha : s1 = (s1 / POW127) * POW127 + s1 % POW127 := by
            rw [Nat.mul_comm]; exact (Nat.div_add_mod s1 POW127).symm
          have hm := congrArg ((s1 / POW127) * ·) hP127
          omega
        have h2 : s2 = (s2 / POW127) * (P + 1) + s2 % POW127 := by
          have ha : s2 = (s2 / POW127) * POW127 + s2 % POW127 := by
            rw [Nat.mul_comm]; exact (Nat.div_add_mod s2 POW127).symm
          have hm := congrArg ((s2 / POW127) * ·) hP127
          omega
        have heq : s1 + s2 = (s1 / POW127 + s2 / POW127) * P +
            (s1 % POW127 + s2 % POW127 + s1 / POW127 + s2 / POW127) := by
          rw [Nat.mul_add, Nat.mul_one] at h1 h2
          rw [Nat.add_mul]
          omega
        rw [heq, Nat.mul_add_mod_self_right]
      rw [hu_rel, hs12, Nat.mul_add_mod_self_right]
    have hexpand : (a1 * POW64 + a0) * (b1 * POW64 + b0) =
        a0 * b0 + (a1 * b0 + a0 * b1) * POW64 + a1 * b1 * POW128 := by
      rw [← hp128]
      simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm]
    rw [hexpand]
    exact hstep (a0 * b0) (a1 * b1) (a1 * b0 + a0 * b1)
  have hspec := halg (ra % POW64) (ra / POW64) (rb % POW64) (rb / POW64)
  have hda : (ra / POW64) * POW64 + ra % POW64 = ra := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod ra POW64
  have hdb : (rb / POW64) * POW64 + rb % POW64 = rb := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod rb POW64
  rw [hda, hdb] at hspec
  exact hspec

theorem mul_mod_no_overflow_and_exact (a b : Nat) (ha : a < POW128) (hb : b < POW128) :
    mulModIntermediateU a b ≤ POW128 - 2 ∧
    mulModRaw a b = (a * b) % P ∧
    mulModRaw a b < P := by
  have hra := reduce_exact a ha
  have hrb := reduce_exact b hb
  have hcore := mul_mod_core (reduceRaw a) (reduceRaw b) hra.2 hrb.2
  have hu_le : mulModIntermediateU a b ≤ POW128 - 2 := hcore.1
  have hu_lt : mulModIntermediateU a b < POW128 := by unfold POW128 at *; omega
  have hred := reduce_exact (mulModIntermediateU a b) hu_lt
  have hmul_ab : (reduceRaw a * reduceRaw b) % P = (a * b) % P := by
    rw [hra.1, hrb.1, ← Nat.mul_mod]
  refine ⟨hu_le, ?_, hred.2⟩
  unfold mulModRaw
  rw [hred.1]
  exact hcore.2.trans hmul_ab

-- ============================================================================
-- Portable (52, 52, 23) IFMA Limb Model (aligned with src/simd_field.rs)
-- ============================================================================

/-- Canonical or weak-canonical `(52, 52, 23)` limb representation of `F_(2^127 - 1)`. -/
structure Limb3 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  deriving Repr, DecidableEq

def Limb3.val (x : Limb3) : Nat :=
  x.l0 + x.l1 * POW52 + x.l2 * (POW52 * POW52)

def Limb3.isBounded (x : Limb3) : Prop :=
  x.l0 < POW52 ∧ x.l1 < POW52 ∧ x.l2 < POW23

def Limb3.isCanonical (x : Limb3) : Prop :=
  x.isBounded ∧ ¬(x.l0 = MASK_52 ∧ x.l1 = MASK_52 ∧ x.l2 = MASK_23)

def toLimbs (v : Nat) : Limb3 :=
  let r := reduceRaw v
  { l0 := r % POW52
    l1 := (r / POW52) % POW52
    l2 := (r / (POW52 * POW52)) % POW23 }

def fromLimbs (x : Limb3) : Nat :=
  reduceRaw x.val

/-- Exact portable semantics of AVX-512IFMA `vpmadd52luq`. -/
def ifmaLo52 (acc a b : Nat) : Nat :=
  acc + (a * b) % POW52

/-- Exact portable semantics of AVX-512IFMA `vpmadd52huq`. -/
def ifmaHi52 (acc a b : Nat) : Nat :=
  acc + (a * b) / POW52

/-- Canonicalize weak-canonical `(52, 52, 23)` limbs (mapping `PRIME_P` to `0`). -/
def ifmaCanonicalize (x : Limb3) : Limb3 :=
  if x.l0 == MASK_52 && x.l1 == MASK_52 && x.l2 == MASK_23 then
    { l0 := 0, l1 := 0, l2 := 0 }
  else
    x

/-- Portable `(52, 52, 23)` carry-propagation chain extracted cleanly for proof modularity. -/
def ifmaCarryChain (t0 t1 t2 t3 : Nat) : Limb3 :=
  let t0f := t0 + (t3 % POW23) * POW29
  let t1f := t1 + (t3 / POW23)
  let c0 := t0f / POW52
  let r0 := t0f % POW52
  let t1c := t1f + c0
  let c1 := t1c / POW52
  let r1 := t1c % POW52
  let t2c := t2 + c1
  let c2 := t2c / POW23
  let r2 := t2c % POW23
  let r0a := r0 + c2
  let c0b := r0a / POW52
  let r0b := r0a % POW52
  let r1a := r1 + c0b
  let c1b := r1a / POW52
  let r1b := r1a % POW52
  let r2a := r2 + c1b
  let c2b := r2a / POW23
  let r2b := r2a % POW23
  let r0c := r0b + c2b
  { l0 := r0c, l1 := r1b, l2 := r2b }

/-- Portable `(52, 52, 23)` FMA `(x * y + acc) mod P` matching `fma_weak_zmm`. -/
def ifmaFmaWeak (acc x y : Limb3) : Limb3 :=
  let x2s := x.l2 * POW29
  let y2s := y.l2 * POW29
  let t0 := ifmaLo52 (ifmaLo52 (ifmaLo52 acc.l0 x.l0 y.l0) x.l1 y2s) x2s y.l1
  let t1 := ifmaLo52 (ifmaLo52 (ifmaLo52
    (ifmaHi52 (ifmaHi52 (ifmaHi52 acc.l1 x.l0 y.l0) x.l1 y2s) x2s y.l1)
    x.l0 y.l1) x.l1 y.l0) x2s y.l2
  let t2 := ifmaLo52 (ifmaLo52 (ifmaLo52
    (ifmaHi52 (ifmaHi52 (ifmaHi52 acc.l2 x.l0 y.l1) x.l1 y.l0) x2s y.l2)
    x.l0 y.l2) x.l1 y.l1) x.l2 y.l0
  let t3 := ifmaHi52 (ifmaHi52 (ifmaHi52 0 x.l0 y.l2) x.l1 y.l1) x.l2 y.l0
  ifmaCarryChain t0 t1 t2 t3

/-- Portable `(52, 52, 23)` IFMA modular multiplication. -/
def ifmaMulModel (x y : Limb3) : Limb3 :=
  ifmaCanonicalize (ifmaFmaWeak { l0 := 0, l1 := 0, l2 := 0 } x y)

theorem toLimbs_val_and_bounded (v : Nat) (hv : v < POW128) :
    (toLimbs v).isBounded ∧ (toLimbs v).val = reduceRaw v := by
  have hred := reduce_exact v hv
  let r := reduceRaw v
  have hr : r < P := hred.2
  unfold toLimbs Limb3.isBounded Limb3.val
  dsimp only
  have h0 : r % POW52 < POW52 := Nat.mod_lt r (by decide)
  have h1 : (r / POW52) % POW52 < POW52 := Nat.mod_lt _ (by decide)
  have h2 : (r / (POW52 * POW52)) % POW23 < POW23 := Nat.mod_lt _ (by decide)
  refine ⟨⟨h0, h1, h2⟩, ?_⟩
  have hdiv2 : r / (POW52 * POW52) < POW23 := by
    have : r < (POW52 * POW52) * POW23 := by
      unfold P PRIME_P POW23 POW52 at *; omega
    exact Nat.div_lt_of_lt_mul this
  rw [Nat.mod_eq_of_lt hdiv2]
  have hs1 : r = (r / POW52) * POW52 + r % POW52 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod r POW52).symm
  have hs2 : r / POW52 = ((r / POW52) / POW52) * POW52 + (r / POW52) % POW52 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (r / POW52) POW52).symm
  rw [Nat.div_div_eq_div_mul] at hs2
  calc
    r % POW52 + (r / POW52) % POW52 * POW52 + r / (POW52 * POW52) * (POW52 * POW52)
        = r % POW52 + (r / (POW52 * POW52) * POW52 + (r / POW52) % POW52) * POW52 := by
          rw [Nat.add_mul, Nat.mul_assoc]; omega
    _ = r % POW52 + (r / POW52) * POW52 := by rw [← hs2]
    _ = r := by omega

private theorem limb_lo_hi_pair (a b : Nat) :
    (a * b) % POW52 + ((a * b) / POW52) * POW52 = a * b := by
  rw [Nat.add_comm, Nat.mul_comm]
  exact Nat.div_add_mod (a * b) POW52

private theorem mul_pow52_hi_lt (a b : Nat) (ha : a < POW52) (hb : b < POW52) :
    (a * b) / POW52 < POW52 :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)

/-- Opaque-variable proof of `ifmaCarryChain` bounds (no 64-bit overflow) and mod-P exactness. -/
private theorem ifma_carry_chain_exact (t0 t1 t2 t3 : Nat)
    (ht0 : t0 < 4 * POW52) (ht1 : t1 < 7 * POW52) (ht2 : t2 < 7 * POW52) (ht3 : t3 < 3 * POW52) :
    let out := ifmaCarryChain t0 t1 t2 t3
    out.isBounded ∧
    out.val % P = (t0 + t1 * POW52 + t2 * (POW52 * POW52) + t3 * (POW52 * POW52 * POW52)) % P := by
  unfold ifmaCarryChain Limb3.isBounded Limb3.val
  dsimp only
  -- Bound the carry chain cleanly using small intermediate bounds
  have ht0f_lt : t0 + t3 % POW23 * POW29 < 5 * POW52 := by
    have htm : t3 % POW23 < POW23 := Nat.mod_lt t3 (by decide)
    unfold POW52 POW29 POW23 at *; omega
  have hc0_lt : (t0 + t3 % POW23 * POW29) / POW52 < 5 := by
    have : t0 + t3 % POW23 * POW29 < POW52 * 5 := by omega
    exact Nat.div_lt_of_lt_mul this
  have ht1c_lt : t1 + t3 / POW23 + (t0 + t3 % POW23 * POW29) / POW52 < 8 * POW52 := by
    unfold POW52 POW23 at *; omega
  have hc1_lt : (t1 + t3 / POW23 + (t0 + t3 % POW23 * POW29) / POW52) / POW52 < 8 := by
    have : t1 + t3 / POW23 + (t0 + t3 % POW23 * POW29) / POW52 < POW52 * 8 := by omega
    exact Nat.div_lt_of_lt_mul this
  have ht2c_lt : t2 + (t1 + t3 / POW23 + (t0 + t3 % POW23 * POW29) / POW52) / POW52 < 8 * POW52 := by
    unfold POW52 at *; omega
  have hc2_lt : (t2 + (t1 + t3 / POW23 + (t0 + t3 % POW23 * POW29) / POW52) / POW52) / POW23 < 8 * POW29 := by
    have h1 : POW23 * (8 * POW29) = 8 * POW52 := by decide
    have : t2 + (t1 + t3 / POW23 + (t0 + t3 % POW23 * POW29) / POW52) / POW52 < POW23 * (8 * POW29) := by
      rw [h1]; exact ht2c_lt
    exact Nat.div_lt_of_lt_mul this
  -- Now prove the final carry step with opaque r0, r1, r2, c2
  have hfinal_bound : ∀ (r0 r1 r2 c2 : Nat),
      r0 < POW52 → r1 < POW52 → r2 < POW23 → c2 < 8 * POW29 →
      let r0a := r0 + c2
      let c0b := r0a / POW52
      let r0b := r0a % POW52
      let r1a := r1 + c0b
      let c1b := r1a / POW52
      let r2a := r2 + c1b
      let c2b := r2a / POW23
      r0b + c2b < POW52 := by
    intro r0 r1 r2 c2 hr0 hr1 hr2 hc2
    dsimp only
    unfold POW52 POW29 POW23 at *
    omega
  have hr0_lt : (t0 + t3 % POW23 * POW29) % POW52 < POW52 := Nat.mod_lt _ (by decide)
  have hr1_lt : (t1 + t3 / POW23 + (t0 + t3 % POW23 * POW29) / POW52) % POW52 < POW52 :=
    Nat.mod_lt _ (by decide)
  have hr2_lt : (t2 + (t1 + t3 / POW23 + (t0 + t3 % POW23 * POW29) / POW52) / POW52) % POW23 < POW23 :=
    Nat.mod_lt _ (by decide)
  refine ⟨⟨hfinal_bound _ _ _ _ hr0_lt hr1_lt hr2_lt hc2_lt, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩, ?_⟩
  -- Algebraic proof with opaque t0f, t1f, t2
  have hcarry_mod : ∀ (t0f t1f t2' : Nat),
      let c0 := t0f / POW52
      let r0 := t0f % POW52
      let t1c := t1f + c0
      let c1 := t1c / POW52
      let r1 := t1c % POW52
      let t2c := t2' + c1
      let c2 := t2c / POW23
      let r2 := t2c % POW23
      let r0a := r0 + c2
      let c0b := r0a / POW52
      let r0b := r0a % POW52
      let r1a := r1 + c0b
      let c1b := r1a / POW52
      let r1b := r1a % POW52
      let r2a := r2 + c1b
      let c2b := r2a / POW23
      let r2b := r2a % POW23
      let r0c := r0b + c2b
      (r0c + r1b * POW52 + r2b * (POW52 * POW52)) % P =
      (t0f + t1f * POW52 + t2' * (POW52 * POW52)) % P := by
    intro t0f t1f t2'
    dsimp only
    have hp_val : POW23 * (POW52 * POW52) = P + 1 := by unfold P PRIME_P POW23 POW52; omega
    -- Single round of carry propagation preserves value mod P
    have hround : ∀ (a0 a1 a2 : Nat),
        let c0 := a0 / POW52
        let r0 := a0 % POW52
        let b1 := a1 + c0
        let c1 := b1 / POW52
        let r1 := b1 % POW52
        let b2 := a2 + c1
        let c2 := b2 / POW23
        let r2 := b2 % POW23
        ((r0 + c2) + r1 * POW52 + r2 * (POW52 * POW52)) + c2 * P =
        a0 + a1 * POW52 + a2 * (POW52 * POW52) := by
      intro a0 a1 a2
      dsimp only
      have h0 : a0 % POW52 + (a0 / POW52) * POW52 = a0 := by
        rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod a0 POW52
      have h1 : (a1 + a0 / POW52) % POW52 + ((a1 + a0 / POW52) / POW52) * POW52 = a1 + a0 / POW52 := by
        rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod (a1 + a0 / POW52) POW52
      have h2 : (a2 + (a1 + a0 / POW52) / POW52) % POW23 +
          ((a2 + (a1 + a0 / POW52) / POW52) / POW23) * POW23 = a2 + (a1 + a0 / POW52) / POW52 := by
        rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod _ POW23
      have hc2 : ((a2 + (a1 + a0 / POW52) / POW52) / POW23) * (POW23 * (POW52 * POW52)) =
          ((a2 + (a1 + a0 / POW52) / POW52) / POW23) * P + (a2 + (a1 + a0 / POW52) / POW52) / POW23 := by
        rw [hp_val, Nat.mul_add, Nat.mul_one]
      calc
        (a0 % POW52 + (a2 + (a1 + a0 / POW52) / POW52) / POW23)
            + (a1 + a0 / POW52) % POW52 * POW52
            + (a2 + (a1 + a0 / POW52) / POW52) % POW23 * (POW52 * POW52)
            + (a2 + (a1 + a0 / POW52) / POW52) / POW23 * P
            = a0 % POW52 + (a1 + a0 / POW52) % POW52 * POW52
              + ((a2 + (a1 + a0 / POW52) / POW52) % POW23
                + (a2 + (a1 + a0 / POW52) / POW52) / POW23 * POW23) * (POW52 * POW52) := by
              rw [Nat.add_mul, Nat.mul_assoc, hc2]; omega
        _ = a0 % POW52 + ((a1 + a0 / POW52) % POW52 + (a1 + a0 / POW52) / POW52 * POW52) * POW52
              + a2 * (POW52 * POW52) := by
              rw [h2, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
        _ = (a0 % POW52 + a0 / POW52 * POW52) + a1 * POW52 + a2 * (POW52 * POW52) := by
              rw [h1, Nat.add_mul]; omega
        _ = a0 + a1 * POW52 + a2 * (POW52 * POW52) := by rw [h0]
    have hr1 := hround t0f t1f t2'
    have hr2 := hround (t0f % POW52 + (t2' + (t1f + t0f / POW52) / POW52) / POW23)
      ((t1f + t0f / POW52) % POW52)
      ((t2' + (t1f + t0f / POW52) / POW52) % POW23)
    have hm1 : ((t0f % POW52 + (t2' + (t1f + t0f / POW52) / POW52) / POW23) +
        (t1f + t0f / POW52) % POW52 * POW52 +
        (t2' + (t1f + t0f / POW52) / POW52) % POW23 * (POW52 * POW52)) % P =
        (t0f + t1f * POW52 + t2' * (POW52 * POW52)) % P := by
      rw [← hr1, Nat.add_mul_mod_self_right]
    rw [← hm1, ← hr2, Nat.add_mul_mod_self_right]
  rw [hcarry_mod (t0 + t3 % POW23 * POW29) (t1 + t3 / POW23) t2]
  have h23_29 : POW23 * POW29 = POW52 := by decide
  have h156_mod : POW52 * POW52 * POW52 = POW29 * POW127 := by decide
  have hp127_eq : POW127 = P + 1 := by unfold P PRIME_P POW127; omega
  have ht3_split : t3 % POW23 * POW29 + t3 / POW23 * POW52 = t3 * POW29 := by
    have hs : t3 = t3 / POW23 * POW23 + t3 % POW23 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod t3 POW23).symm
    calc
      t3 % POW23 * POW29 + t3 / POW23 * POW52
          = t3 % POW23 * POW29 + t3 / POW23 * (POW23 * POW29) := by rw [h23_29]
      _ = (t3 / POW23 * POW23 + t3 % POW23) * POW29 := by rw [Nat.add_mul, Nat.mul_assoc]; omega
      _ = t3 * POW29 := by rw [← hs]
  have hfold : t0 + t3 % POW23 * POW29 + (t1 + t3 / POW23) * POW52 + t2 * (POW52 * POW52) =
      t0 + t1 * POW52 + t2 * (POW52 * POW52) + t3 * POW29 := by
    rw [Nat.add_mul]; omega
  rw [hfold]
  have hdiff : t0 + t1 * POW52 + t2 * (POW52 * POW52) + t3 * (POW52 * POW52 * POW52) =
      (t3 * POW29) * P + (t0 + t1 * POW52 + t2 * (POW52 * POW52) + t3 * POW29) := by
    have ht3p : t3 * (POW52 * POW52 * POW52) = (t3 * POW29) * P + t3 * POW29 := by
      rw [h156_mod, hp127_eq, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    omega
  rw [hdiff, Nat.mul_add_mod_self_right]

/-- Main IFMA theorem: `ifmaFmaWeak` never overflows 64-bit limbs, produces bounded `(52,52,23)`
    limbs, and is exact modulo `PRIME_P`. -/
theorem ifma_fma_weak_exact (acc x y : Limb3)
    (hacc : acc.isBounded) (hx : x.isBounded) (hy : y.isBounded) :
    let out := ifmaFmaWeak acc x y
    out.isBounded ∧ out.val % P = (acc.val + x.val * y.val) % P := by
  rcases hacc with ⟨ha0, ha1, ha2⟩
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  let x2s := x.l2 * POW29
  let y2s := y.l2 * POW29
  have hx2s : x2s < POW52 := by dsimp only [x2s]; unfold POW52 POW29 POW23 at *; omega
  have hy2s : y2s < POW52 := by dsimp only [y2s]; unfold POW52 POW29 POW23 at *; omega
  have hx2_52 : x.l2 < POW52 := by unfold POW52 POW23 at *; omega
  have hy2_52 : y.l2 < POW52 := by unfold POW52 POW23 at *; omega
  let t0 := ifmaLo52 (ifmaLo52 (ifmaLo52 acc.l0 x.l0 y.l0) x.l1 y2s) x2s y.l1
  let t1 := ifmaLo52 (ifmaLo52 (ifmaLo52
    (ifmaHi52 (ifmaHi52 (ifmaHi52 acc.l1 x.l0 y.l0) x.l1 y2s) x2s y.l1)
    x.l0 y.l1) x.l1 y.l0) x2s y.l2
  let t2 := ifmaLo52 (ifmaLo52 (ifmaLo52
    (ifmaHi52 (ifmaHi52 (ifmaHi52 acc.l2 x.l0 y.l1) x.l1 y.l0) x2s y.l2)
    x.l0 y.l2) x.l1 y.l1) x.l2 y.l0
  let t3 := ifmaHi52 (ifmaHi52 (ifmaHi52 0 x.l0 y.l2) x.l1 y.l1) x.l2 y.l0
  have ht0_lt : t0 < 4 * POW52 := by
    dsimp only [t0, ifmaLo52]
    have := Nat.mod_lt (x.l0 * y.l0) (by decide : 0 < POW52)
    have := Nat.mod_lt (x.l1 * y2s) (by decide : 0 < POW52)
    have := Nat.mod_lt (x2s * y.l1) (by decide : 0 < POW52)
    omega
  have ht1_lt : t1 < 7 * POW52 := by
    dsimp only [t1, ifmaLo52, ifmaHi52]
    have := mul_pow52_hi_lt x.l0 y.l0 hx0 hy0
    have := mul_pow52_hi_lt x.l1 y2s hx1 hy2s
    have := mul_pow52_hi_lt x2s y.l1 hx2s hy1
    have := Nat.mod_lt (x.l0 * y.l1) (by decide : 0 < POW52)
    have := Nat.mod_lt (x.l1 * y.l0) (by decide : 0 < POW52)
    have := Nat.mod_lt (x2s * y.l2) (by decide : 0 < POW52)
    omega
  have ht2_lt : t2 < 7 * POW52 := by
    dsimp only [t2, ifmaLo52, ifmaHi52]
    have := mul_pow52_hi_lt x.l0 y.l1 hx0 hy1
    have := mul_pow52_hi_lt x.l1 y.l0 hx1 hy0
    have := mul_pow52_hi_lt x2s y.l2 hx2s hy2_52
    have := Nat.mod_lt (x.l0 * y.l2) (by decide : 0 < POW52)
    have := Nat.mod_lt (x.l1 * y.l1) (by decide : 0 < POW52)
    have := Nat.mod_lt (x.l2 * y.l0) (by decide : 0 < POW52)
    unfold POW52 POW23 at *
    omega
  have ht3_lt : t3 < 3 * POW52 := by
    dsimp only [t3, ifmaHi52]
    have := mul_pow52_hi_lt x.l0 y.l2 hx0 hy2_52
    have := mul_pow52_hi_lt x.l1 y.l1 hx1 hy1
    have := mul_pow52_hi_lt x.l2 y.l0 hx2_52 hy0
    omega
  have hcc := ifma_carry_chain_exact t0 t1 t2 t3 ht0_lt ht1_lt ht2_lt ht3_lt
  refine ⟨hcc.1, ?_⟩
  change (ifmaCarryChain t0 t1 t2 t3).val % P = (acc.val + x.val * y.val) % P
  rw [hcc.2]
  have h156_mod : POW52 * POW52 * POW52 = POW29 * POW127 := by decide
  have h208_mod : (POW52 * POW52) * (POW52 * POW52) = (POW29 * POW52) * POW127 := by decide
  have hp127_eq : POW127 = P + 1 := by unfold P PRIME_P POW127; omega
  have hweighted_t :
      t0 + t1 * POW52 + t2 * (POW52 * POW52) + t3 * (POW52 * POW52 * POW52) =
      acc.val + x.l0 * y.l0
        + (x.l1 * y2s + x2s * y.l1)
        + (x.l0 * y.l1 + x.l1 * y.l0 + x2s * y.l2) * POW52
        + (x.l0 * y.l2 + x.l1 * y.l1 + x.l2 * y.l0) * (POW52 * POW52) := by
    have hp1 := limb_lo_hi_pair x.l0 y.l0
    have hp2 := limb_lo_hi_pair x.l1 y2s
    have hp3 := limb_lo_hi_pair x2s y.l1
    have hp4 := limb_lo_hi_pair x.l0 y.l1
    have hp5 := limb_lo_hi_pair x.l1 y.l0
    have hp6 := limb_lo_hi_pair x2s y.l2
    have hp7 := limb_lo_hi_pair x.l0 y.l2
    have hp8 := limb_lo_hi_pair x.l1 y.l1
    have hp9 := limb_lo_hi_pair x.l2 y.l0
    have h9 :
        ((x.l0 * y.l2) % POW52 + (x.l1 * y.l1) % POW52 + (x.l2 * y.l0) % POW52) * (POW52 * POW52)
        + t3 * (POW52 * POW52 * POW52) =
        (x.l0 * y.l2 + x.l1 * y.l1 + x.l2 * y.l0) * (POW52 * POW52) := by
      have : ((x.l0 * y.l2) % POW52 + (x.l1 * y.l1) % POW52 + (x.l2 * y.l0) % POW52)
          + ((x.l0 * y.l2) / POW52 + (x.l1 * y.l1) / POW52 + (x.l2 * y.l0) / POW52) * POW52 =
          x.l0 * y.l2 + x.l1 * y.l1 + x.l2 * y.l0 := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      dsimp only [t3, ifmaHi52]
      calc
        ((x.l0 * y.l2) % POW52 + (x.l1 * y.l1) % POW52 + (x.l2 * y.l0) % POW52) * (POW52 * POW52)
            + (0 + (x.l0 * y.l2) / POW52 + (x.l1 * y.l1) / POW52 + (x.l2 * y.l0) / POW52) *
              (POW52 * POW52 * POW52)
            = (((x.l0 * y.l2) % POW52 + (x.l1 * y.l1) % POW52 + (x.l2 * y.l0) % POW52)
              + ((x.l0 * y.l2) / POW52 + (x.l1 * y.l1) / POW52 + (x.l2 * y.l0) / POW52) * POW52)
              * (POW52 * POW52) := by
              simp only [Nat.zero_add, Nat.add_mul, Nat.mul_assoc]
        _ = (x.l0 * y.l2 + x.l1 * y.l1 + x.l2 * y.l0) * (POW52 * POW52) := by rw [this]
    have h6 :
        ((x.l0 * y.l1) % POW52 + (x.l1 * y.l0) % POW52 + (x2s * y.l2) % POW52) * POW52
        + ((x.l0 * y.l1) / POW52 + (x.l1 * y.l0) / POW52 + (x2s * y.l2) / POW52) * (POW52 * POW52) =
        (x.l0 * y.l1 + x.l1 * y.l0 + x2s * y.l2) * POW52 := by
      have : ((x.l0 * y.l1) % POW52 + (x.l1 * y.l0) % POW52 + (x2s * y.l2) % POW52)
          + ((x.l0 * y.l1) / POW52 + (x.l1 * y.l0) / POW52 + (x2s * y.l2) / POW52) * POW52 =
          x.l0 * y.l1 + x.l1 * y.l0 + x2s * y.l2 := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      calc
        _ = (((x.l0 * y.l1) % POW52 + (x.l1 * y.l0) % POW52 + (x2s * y.l2) % POW52)
            + ((x.l0 * y.l1) / POW52 + (x.l1 * y.l0) / POW52 + (x2s * y.l2) / POW52) * POW52) * POW52 := by
            simp only [Nat.add_mul, Nat.mul_assoc]
        _ = _ := by rw [this]
    have h3 :
        ((x.l0 * y.l0) % POW52 + (x.l1 * y2s) % POW52 + (x2s * y.l1) % POW52)
        + ((x.l0 * y.l0) / POW52 + (x.l1 * y2s) / POW52 + (x2s * y.l1) / POW52) * POW52 =
        x.l0 * y.l0 + (x.l1 * y2s + x2s * y.l1) := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    unfold Limb3.val
    calc
      t0 + t1 * POW52 + t2 * (POW52 * POW52) + t3 * (POW52 * POW52 * POW52)
          = (acc.l0 + acc.l1 * POW52 + acc.l2 * (POW52 * POW52))
            + (((x.l0 * y.l0) % POW52 + (x.l1 * y2s) % POW52 + (x2s * y.l1) % POW52)
              + ((x.l0 * y.l0) / POW52 + (x.l1 * y2s) / POW52 + (x2s * y.l1) / POW52) * POW52)
            + (((x.l0 * y.l1) % POW52 + (x.l1 * y.l0) % POW52 + (x2s * y.l2) % POW52) * POW52
              + ((x.l0 * y.l1) / POW52 + (x.l1 * y.l0) / POW52 + (x2s * y.l2) / POW52) * (POW52 * POW52))
            + (((x.l0 * y.l2) % POW52 + (x.l1 * y.l1) % POW52 + (x.l2 * y.l0) % POW52) * (POW52 * POW52)
              + t3 * (POW52 * POW52 * POW52)) := by
            dsimp only [t0, t1, t2, ifmaLo52, ifmaHi52]
            simp only [Nat.add_mul]
            omega
      _ = _ := by rw [h3, h6, h9]; omega
  have hxy_expand :
      acc.val + x.val * y.val =
      acc.val + x.l0 * y.l0
        + (x.l0 * y.l1 + x.l1 * y.l0) * POW52
        + (x.l0 * y.l2 + x.l1 * y.l1 + x.l2 * y.l0) * (POW52 * POW52)
        + (x.l1 * y.l2 + x.l2 * y.l1) * (POW52 * POW52 * POW52)
        + (x.l2 * y.l2) * ((POW52 * POW52) * (POW52 * POW52)) := by
    have hpoly : ∀ (a0 a1 a2 b0 b1 b2 B : Nat),
        (a0 + a1 * B + a2 * (B * B)) * (b0 + b1 * B + b2 * (B * B)) =
        a0 * b0 + (a0 * b1 + a1 * b0) * B + (a0 * b2 + a1 * b1 + a2 * b0) * (B * B)
        + (a1 * b2 + a2 * b1) * (B * B * B) + (a2 * b2) * ((B * B) * (B * B)) := by
      intro a0 a1 a2 b0 b1 b2 B
      simp only [Nat.add_mul, Nat.mul_add]
      have e1 : a0 * (b1 * B) = a0 * b1 * B := (Nat.mul_assoc ..).symm
      have e2 : a1 * B * b0 = a1 * b0 * B := Nat.mul_right_comm a1 B b0
      have e3 : a0 * (b2 * (B * B)) = a0 * b2 * (B * B) := (Nat.mul_assoc ..).symm
      have e4 : a1 * B * (b1 * B) = a1 * b1 * (B * B) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm B b1 B, ← Nat.mul_assoc]
      have e5 : a2 * (B * B) * b0 = a2 * b0 * (B * B) := Nat.mul_right_comm a2 (B * B) b0
      have e6 : a1 * B * (b2 * (B * B)) = a1 * b2 * (B * B * B) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm B b2 (B * B), ← Nat.mul_assoc, ← Nat.mul_assoc B B B]
      have e7 : a2 * (B * B) * (b1 * B) = a2 * b1 * (B * B * B) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (B * B) b1 B, ← Nat.mul_assoc]
      have e8 : a2 * (B * B) * (b2 * (B * B)) = a2 * b2 * ((B * B) * (B * B)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (B * B) b2 (B * B), ← Nat.mul_assoc]
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
      omega
    unfold Limb3.val
    rw [hpoly x.l0 x.l1 x.l2 y.l0 y.l1 y.l2 POW52]
    omega
  have hdiff_high :
      acc.val + x.val * y.val =
      ((x.l1 * y.l2 + x.l2 * y.l1) * POW29 + (x.l2 * y.l2) * (POW29 * POW52)) * P
      + (acc.val + x.l0 * y.l0
          + (x.l1 * y2s + x2s * y.l1)
          + (x.l0 * y.l1 + x.l1 * y.l0 + x2s * y.l2) * POW52
          + (x.l0 * y.l2 + x.l1 * y.l1 + x.l2 * y.l0) * (POW52 * POW52)) := by
    have hterm1 : (x.l1 * y.l2 + x.l2 * y.l1) * (POW52 * POW52 * POW52) =
        ((x.l1 * y.l2 + x.l2 * y.l1) * POW29) * P + (x.l1 * y2s + x2s * y.l1) := by
      have ha : (x.l1 * y.l2 + x.l2 * y.l1) * POW29 = x.l1 * y2s + x2s * y.l1 := by
        dsimp only [x2s, y2s]
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_right_comm x.l2 y.l1 POW29]
      calc
        (x.l1 * y.l2 + x.l2 * y.l1) * (POW52 * POW52 * POW52)
            = ((x.l1 * y.l2 + x.l2 * y.l1) * POW29) * (P + 1) := by
              rw [h156_mod, hp127_eq, ← Nat.mul_assoc]
        _ = ((x.l1 * y.l2 + x.l2 * y.l1) * POW29) * P + (x.l1 * y.l2 + x.l2 * y.l1) * POW29 := by
              rw [Nat.mul_add, Nat.mul_one]
        _ = ((x.l1 * y.l2 + x.l2 * y.l1) * POW29) * P + (x.l1 * y2s + x2s * y.l1) := by rw [ha]
    have hterm2 : (x.l2 * y.l2) * ((POW52 * POW52) * (POW52 * POW52)) =
        ((x.l2 * y.l2) * (POW29 * POW52)) * P + (x2s * y.l2) * POW52 := by
      have hb : (x.l2 * y.l2) * (POW29 * POW52) = (x2s * y.l2) * POW52 := by
        dsimp only [x2s]
        rw [← Nat.mul_assoc, Nat.mul_right_comm x.l2 y.l2 POW29]
      calc
        (x.l2 * y.l2) * ((POW52 * POW52) * (POW52 * POW52))
            = ((x.l2 * y.l2) * (POW29 * POW52)) * (P + 1) := by
              rw [h208_mod, hp127_eq, ← Nat.mul_assoc]
        _ = ((x.l2 * y.l2) * (POW29 * POW52)) * P + (x.l2 * y.l2) * (POW29 * POW52) := by
              rw [Nat.mul_add, Nat.mul_one]
        _ = ((x.l2 * y.l2) * (POW29 * POW52)) * P + (x2s * y.l2) * POW52 := by rw [hb]
    rw [hxy_expand, hterm1, hterm2]
    simp only [Nat.add_mul]
    omega
  rw [hdiff_high, Nat.mul_add_mod_self_right, hweighted_t]

theorem ifma_canonicalize_exact (x : Limb3) (hx : x.isBounded) :
    (ifmaCanonicalize x).isCanonical ∧
    (ifmaCanonicalize x).val = x.val % P ∧
    (ifmaCanonicalize x).val < P := by
  rcases hx with ⟨h0, h1, h2⟩
  unfold ifmaCanonicalize Limb3.isCanonical Limb3.isBounded Limb3.val
  by_cases hmax : x.l0 = MASK_52 ∧ x.l1 = MASK_52 ∧ x.l2 = MASK_23
  · rcases hmax with ⟨e0, e1, e2⟩
    simp only [e0, e1, e2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine ⟨⟨⟨by decide, by decide, by decide⟩, by decide⟩, ?_, by decide⟩
    decide
  · have hcond : (x.l0 == MASK_52 && x.l1 == MASK_52 && x.l2 == MASK_23) = false := by
      cases hc0 : (x.l0 == MASK_52) <;> cases hc1 : (x.l1 == MASK_52) <;> cases hc2 : (x.l2 == MASK_23) <;> simp_all
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : x.l0 + x.l1 * POW52 + x.l2 * (POW52 * POW52) < P := by
      unfold MASK_52 MASK_23 POW52 POW23 P PRIME_P at *
      omega
    exact ⟨⟨⟨h0, h1, h2⟩, hmax⟩, (Nat.mod_eq_of_lt hlt).symm, hlt⟩

/-- Universal portable IFMA `(52, 52, 23)` exactness theorem (Blueprint v3 Section 3.2). -/
theorem ifma_mul_model_exact (a b : Nat) (ha : a < POW128) (hb : b < POW128) :
    let out := ifmaMulModel (toLimbs a) (toLimbs b)
    out.isCanonical ∧ out.val = mulModRaw a b ∧ fromLimbs out = mulModRaw a b := by
  have hla := toLimbs_val_and_bounded a ha
  have hlb := toLimbs_val_and_bounded b hb
  have hzero : ({ l0 := 0, l1 := 0, l2 := 0 } : Limb3).isBounded :=
    ⟨by decide, by decide, by decide⟩
  have hweak := ifma_fma_weak_exact { l0 := 0, l1 := 0, l2 := 0 } (toLimbs a) (toLimbs b)
    hzero hla.1 hlb.1
  have hcan := ifma_canonicalize_exact _ hweak.1
  have hmul := mul_mod_no_overflow_and_exact a b ha hb
  have hval_eq : (ifmaMulModel (toLimbs a) (toLimbs b)).val = mulModRaw a b := by
    dsimp only [ifmaMulModel]
    rw [hcan.2.1, hweak.2]
    change (0 + (toLimbs a).val * (toLimbs b).val) % P = mulModRaw a b
    rw [Nat.zero_add, hla.2, hlb.2, (reduce_exact a ha).1, (reduce_exact b hb).1,
        ← Nat.mul_mod, hmul.2.1]
  have hfrom : fromLimbs (ifmaMulModel (toLimbs a) (toLimbs b)) =
      (ifmaMulModel (toLimbs a) (toLimbs b)).val := by
    unfold fromLimbs
    have hltP : (ifmaMulModel (toLimbs a) (toLimbs b)).val < P := hcan.2.2
    have hlt128 : (ifmaMulModel (toLimbs a) (toLimbs b)).val < POW128 := by
      unfold P PRIME_P POW128 at *; omega
    rw [(reduce_exact _ hlt128).1, Nat.mod_eq_of_lt hltP]
  exact ⟨hcan.1, hval_eq, by rw [hfrom, hval_eq]⟩

/-- Alias matching Blueprint v3 Section 3.2 theorem name. -/
theorem ifma_52_52_23_mul_exact (a b : Nat) (ha : a < POW128) (hb : b < POW128) :
    (ifmaMulModel (toLimbs a) (toLimbs b)).val = mulModRaw a b :=
  (ifma_mul_model_exact a b ha hb).2.1

-- ============================================================================
-- Pure-Kernel Pratt Primality Certificate for M_127 = 2^127 - 1 (g = 43)
-- ZERO native_decide, ZERO Lean.ofReduceBool, ZERO Mathlib!
-- ============================================================================

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Tail-recursive binary modular exponentiation `acc * b ^ e % m` with explicit fuel. -/
def powModAcc (acc b e m : Nat) : Nat → Nat
  | 0 => acc % m
  | fuel + 1 =>
    if e == 0 then acc % m
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModAcc acc' ((b * b) % m) (e / 2) m fuel

def powModAux (b e m fuel : Nat) : Nat :=
  powModAcc (1 % m) (b % m) e m fuel

private theorem powModAcc_eq (fuel : Nat) : ∀ (acc b e m : Nat), e < 2 ^ fuel →
    powModAcc acc b e m fuel = (acc * b ^ e) % m := by
  induction fuel with
  | zero =>
    intro acc b e m he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAcc]
  | succ k ih =>
    intro acc b e m he
    unfold powModAcc
    by_cases he0 : e = 0
    · subst he0; simp
    · have hb : (e == 0) = false := beq_false_of_ne he0
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [ih ((acc * b) % m) ((b * b) % m) (e / 2) m hhalf_lt]
        have he_split : e = 1 + 2 * (e / 2) := by omega
        calc
          ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m
              = ((acc * b) % m * (((b * b) % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod_mod]
          _ = ((acc * b) % m * ((b * b) ^ (e / 2) % m)) % m := by rw [← Nat.pow_mod]
          _ = (acc * b * (b * b) ^ (e / 2)) % m := (Nat.mul_mod ..).symm
          _ = (acc * b * b ^ (2 * (e / 2))) % m := by rw [← Nat.pow_two, ← Nat.pow_mul]
          _ = (acc * b ^ (1 + 2 * (e / 2))) % m := by rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
          _ = (acc * b ^ e) % m := by rw [← he_split]
      · have heven : e % 2 = 0 := by omega
        have hbf : (e % 2 == 1) = false := by rw [heven]; decide
        rw [hbf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih acc ((b * b) % m) (e / 2) m hhalf_lt]
        have he_split : 2 * (e / 2) = e := by omega
        calc
          (acc * ((b * b) % m) ^ (e / 2)) % m
              = (acc * (((b * b) % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod_mod]
          _ = (acc * ((b * b) ^ (e / 2) % m)) % m := by rw [← Nat.pow_mod]
          _ = (acc * (b * b) ^ (e / 2)) % m := by rw [Nat.mul_mod_mod]
          _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← Nat.pow_two, ← Nat.pow_mul]
          _ = (acc * b ^ e) % m := by rw [he_split]

theorem powModAux_eq (fuel b e m : Nat) (he : e < 2 ^ fuel) :
    powModAux b e m fuel = b ^ e % m := by
  unfold powModAux
  rw [powModAcc_eq fuel (1 % m) (b % m) e m he]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.one_mul]

/-- Product of prime-power factorization list `[(q_1, e_1), ...]`. -/
def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: rest => q ^ e * prodPow rest

/-- Euclid's lemma via `Nat.gcd_mul_right` (zero Mathlib). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg_dvd with hg1 | hgp
  · right
    have h1 : p ∣ p * b := Nat.dvd_mul_right p b
    have h2 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd h1 hdvd
    rw [Nat.gcd_mul_right, hg1, Nat.one_mul] at h2
    exact h2
  · left
    rw [← hgp]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_pow {p q e : Nat} (hp : IsPrime p) (hdvd : p ∣ q ^ e) : p ∣ q := by
  induction e with
  | zero =>
    have h1 : p ∣ 1 := hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h1
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hdvd
    rcases prime_dvd_mul hp hdvd with h | h
    · exact ih h
    · exact h

theorem prime_dvd_prodPow {p : Nat} (hp : IsPrime p) :
    ∀ facs : List (Nat × Nat),
      (∀ pair ∈ facs, IsPrime pair.1) →
      p ∣ prodPow facs →
      ∃ pair ∈ facs, 1 ≤ pair.2 ∧ p = pair.1 := by
  intro facs
  induction facs with
  | nil =>
    intro _ hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    have := hp.1; omega
  | cons hd tl ih =>
    intro hall hdvd
    rcases hd with ⟨q, e⟩
    simp only [prodPow] at hdvd
    rcases prime_dvd_mul hp hdvd with hqe | htl
    · have hq_prime : IsPrime q := hall (q, e) (List.mem_cons_self ..)
      have hpq : p ∣ q := prime_dvd_pow hp hqe
      rcases hq_prime.2 p hpq with hp1 | hpq_eq
      · have := hp.1; omega
      · have he1 : 1 ≤ e := by
          cases e with
          | zero =>
            simp only [Nat.pow_zero] at hqe
            have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hqe
            have := hp.1; omega
          | succ _ => omega
        exact ⟨(q, e), List.mem_cons_self .., he1, hpq_eq⟩
    · have htl_all : ∀ pair ∈ tl, IsPrime pair.1 :=
        fun pair hmem => hall pair (List.mem_cons_of_mem _ hmem)
      rcases ih htl_all htl with ⟨pair, hmem, he1, hpq⟩
      exact ⟨pair, List.mem_cons_of_mem _ hmem, he1, hpq⟩

/-- Every natural number `m ≥ 2` has a prime divisor. -/
theorem exists_prime_factor (m : Nat) (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hprime : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hm, hprime⟩, Nat.dvd_refl n⟩
    · have hnot : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
        Classical.byContradiction fun hall => hprime fun d hd =>
          if h1 : d = 1 then Or.inl h1
          else if h2 : d = n then Or.inr h2
          else False.elim (hall ⟨d, hd, h1, h2⟩)
      rcases hnot with ⟨d, hdn, hd1, hdn_ne⟩
      have hd_pos : 0 < d := by
        cases d with
        | zero => rcases hdn with ⟨k, hk⟩; omega
        | succ _ => omega
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hd_lt : d < n := by omega
      have hd_ge2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

private theorem pow_mod_sub_eq_one {g n a b : Nat} (hab : a ≤ b)
    (ha : g ^ a % n = 1) (hb : g ^ b % n = 1) : g ^ (b - a) % n = 1 := by
  have hsplit : g ^ a * g ^ (b - a) = g ^ b := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hab]
  calc
    g ^ (b - a) % n = (1 * (g ^ (b - a) % n)) % n := by
      rw [Nat.one_mul, Nat.mod_mod]
    _ = ((g ^ a % n) * (g ^ (b - a) % n)) % n := by rw [ha]
    _ = (g ^ a * g ^ (b - a)) % n := (Nat.mul_mod ..).symm
    _ = g ^ b % n := by rw [hsplit]
    _ = 1 := hb

private theorem pow_mod_gcd_eq_one (g n : Nat) :
    ∀ s a b : Nat, a + b ≤ s → g ^ a % n = 1 → g ^ b % n = 1 →
      g ^ (Nat.gcd a b) % n = 1 := by
  intro s
  induction s with
  | zero =>
    intro a b hab ha _
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simpa using ha
  | succ k ih =>
    intro a b hab ha hb
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    · by_cases hb0 : b = 0
      · subst hb0; simpa using ha
      · by_cases hle : a ≤ b
        · have hsub : g ^ (b - a) % n = 1 := pow_mod_sub_eq_one hle ha hb
          have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := by
            rw [Nat.gcd_comm a b, Nat.gcd_comm a (b - a)]
            exact (Nat.gcd_sub_self_left hle).symm
          rw [hgcd]
          exact ih a (b - a) (by omega) ha hsub
        · have hle' : b ≤ a := by omega
          have hsub : g ^ (a - b) % n = 1 := pow_mod_sub_eq_one hle' hb ha
          have hgcd : Nat.gcd a b = Nat.gcd (a - b) b :=
            (Nat.gcd_sub_self_left hle').symm
          rw [hgcd]
          exact ih (a - b) b (by omega) hsub hb

private theorem pow_mod_dvd_eq_one {g n k m : Nat} (hn : 2 ≤ n)
    (hk : g ^ k % n = 1) (hdvd : k ∣ m) : g ^ m % n = 1 := by
  rcases hdvd with ⟨c, rfl⟩
  rw [Nat.pow_mul, Nat.pow_mod, hk, Nat.one_pow]
  exact Nat.mod_eq_of_lt (by omega)

/-- Finite pigeonhole principle: an injective map `Fin m → Fin m` is surjective. -/
private theorem fin_inj_surj : ∀ {m : Nat} (f : Fin m → Fin m),
    (∀ i j, f i = f j → i = j) → ∀ y, ∃ x, f x = y := by
  intro m
  induction m with
  | zero => intro f _ y; exact Fin.elim0 y
  | succ k ih =>
    intro f hinj y
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    by_cases hy : f last = y
    · exact ⟨last, hy⟩
    · let g : Fin k → Fin k := fun i =>
        let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : fi.val < k then ⟨fi.val, hlt⟩
        else
          ⟨(f last).val, by
            have hne : fi ≠ f last := fun heq => by
              have h1 := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last heq
              have hv := congrArg Fin.val h1
              dsimp only [last] at hv
              omega
            have hfi_eq : fi = last := Fin.ext (by
              have := fi.isLt; dsimp only [last]; omega)
            have hfl_ne : f last ≠ last := fun h => hne (hfi_eq.trans h.symm)
            have hfl_vk : (f last).val ≠ k := fun h => hfl_ne (Fin.ext h)
            have := (f last).isLt
            omega⟩
      have hg_inj : ∀ i j : Fin k, g i = g j → i = j := by
        intro i j hij
        dsimp only [g] at hij
        split at hij <;> split at hij
        · have hv := congrArg Fin.val hij
          dsimp only at hv
          have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hv)
          have hveq := congrArg Fin.val heq
          dsimp only at hveq
          exact Fin.ext hveq
        · have hv := congrArg Fin.val hij
          dsimp only at hv
          have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (Fin.ext hv)
          have hveq := congrArg Fin.val heq
          dsimp only [last] at hveq
          omega
        · have hv := congrArg Fin.val hij
          dsimp only at hv
          have heq := hinj last ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hv)
          have hveq := congrArg Fin.val heq
          dsimp only [last] at hveq
          omega
        · rename_i h1 h2
          have hv1 : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = k := by
            have := (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt; omega
          have hv2 : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val = k := by
            have := (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt; omega
          have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
            (Fin.ext (hv1.trans hv2.symm))
          have hveq := congrArg Fin.val heq
          dsimp only at hveq
          exact Fin.ext hveq
      by_cases hylt : y.val < k
      · rcases ih g hg_inj ⟨y.val, hylt⟩ with ⟨x, hx⟩
        dsimp only [g] at hx
        split at hx
        · have hv := congrArg Fin.val hx
          dsimp only at hv
          exact ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, Fin.ext hv⟩
        · have hv := congrArg Fin.val hx
          dsimp only at hv
          exact False.elim (hy (Fin.ext hv))
      · have hfl_lt : (f last).val < k := by
          have hy_eq : y = last := Fin.ext (by have := y.isLt; dsimp only [last]; omega)
          have hfl_ne : (f last).val ≠ k := fun h => hy ((Fin.ext h).trans hy_eq.symm)
          have := (f last).isLt; omega
        rcases ih g hg_inj ⟨(f last).val, hfl_lt⟩ with ⟨x, hx⟩
        dsimp only [g] at hx
        split at hx
        · have hv := congrArg Fin.val hx
          dsimp only at hv
          have heq := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last (Fin.ext hv)
          have hveq := congrArg Fin.val heq
          dsimp only [last] at hveq
          omega
        · have hval : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = k := by
            have := (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt; omega
          have hyval : y.val = k := by have := y.isLt; omega
          exact ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, Fin.ext (hval.trans hyval.symm)⟩

/-- Unified Pratt Primality + Fermat's Little Theorem (pure elementary proof, zero Mathlib). -/
theorem pratt_primality_and_fermat (n g : Nat) (facs : List (Nat × Nat))
    (hn : 2 ≤ n)
    (hprod : prodPow facs = n - 1)
    (hprimes : ∀ pair ∈ facs, IsPrime pair.1)
    (hfermat : g ^ (n - 1) % n = 1)
    (horder : ∀ pair ∈ facs, 1 ≤ pair.2 → g ^ ((n - 1) / pair.1) % n ≠ 1) :
    IsPrime n ∧ (∀ a, 0 < a → a < n → a ^ (n - 1) % n = 1) := by
  have hord : ∀ k, 0 < k → k < n - 1 → g ^ k % n ≠ 1 := by
    intro k hk_pos hk_lt hgk
    let d := Nat.gcd k (n - 1)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (n - 1) hk_pos
    have hd_dvd : d ∣ (n - 1) := Nat.gcd_dvd_right k (n - 1)
    have hd_le_k : d ≤ k := Nat.le_of_dvd hk_pos (Nat.gcd_dvd_left k (n - 1))
    have hd_lt : d < n - 1 := Nat.lt_of_le_of_lt hd_le_k hk_lt
    have hgd : g ^ d % n = 1 :=
      pow_mod_gcd_eq_one g n (k + (n - 1)) k (n - 1) (Nat.le_refl _) hgk hfermat
    let m := (n - 1) / d
    have hdm : d * m = n - 1 := Nat.mul_div_cancel' hd_dvd
    have hm_ge2 : 2 ≤ m := by
      have : d * 1 < d * m := by rw [Nat.mul_one, hdm]; exact hd_lt
      have : 1 < m := Nat.lt_of_mul_lt_mul_left this
      omega
    rcases exists_prime_factor m hm_ge2 with ⟨p, hp, hpm⟩
    have hp_dvd_nm1 : p ∣ n - 1 := by
      rw [← hdm]
      exact Nat.dvd_trans hpm (Nat.dvd_mul_left m d)
    rw [← hprod] at hp_dvd_nm1
    rcases prime_dvd_prodPow hp facs hprimes hp_dvd_nm1 with ⟨pair, hmem, he1, rfl⟩
    have hd_dvd_quot : d ∣ (n - 1) / pair.1 := by
      rcases hpm with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have h1 : n - 1 = (d * c) * pair.1 := by
        calc
          n - 1 = d * m := hdm.symm
          _ = d * (pair.1 * c) := by rw [hc]
          _ = (d * c) * pair.1 := by rw [Nat.mul_left_comm, Nat.mul_comm pair.1]
      rw [h1, Nat.mul_div_cancel _ (by have := hp.1; omega)]
    exact horder pair hmem he1 (pow_mod_dvd_eq_one hn hgd hd_dvd_quot)
  have hnonzero : ∀ i, i < n - 1 → 0 < g ^ i % n := by
    intro i hi
    exact Classical.byContradiction fun h0 => by
      have hgi0 : g ^ i % n = 0 := by omega
      have hsplit : g ^ (n - 1) = g ^ i * g ^ (n - 1 - i) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have h1 : g ^ (n - 1) % n = 0 := by
        rw [hsplit, Nat.mul_mod, hgi0, Nat.zero_mul, Nat.zero_mod]
      omega
  have hpow_inj : ∀ i j, i < n - 1 → j < n - 1 → g ^ i % n = g ^ j % n → i = j := by
    intro i j hi hj heq
    exact Classical.byContradiction fun hne => by
      have haux : ∀ u v, u < v → v < n - 1 → g ^ u % n = g ^ v % n → False := by
        intro u v huv hv hequv
        have hmul : (g ^ (n - 1 - u) * g ^ u) % n = (g ^ (n - 1 - u) * g ^ v) % n := by
          rw [Nat.mul_mod, hequv, ← Nat.mul_mod]
        have hlhs : (g ^ (n - 1 - u) * g ^ u) % n = 1 := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          exact hfermat
        have hrhs : (g ^ (n - 1 - u) * g ^ v) % n = g ^ (v - u) % n := by
          have hexp : n - 1 - u + v = (n - 1) + (v - u) := by omega
          rw [← Nat.pow_add, hexp, Nat.pow_add, Nat.mul_mod, hfermat, Nat.one_mul, Nat.mod_mod]
        have h1 : g ^ (v - u) % n = 1 := hrhs.symm.trans (hmul.symm.trans hlhs)
        exact hord (v - u) (by omega) (by omega) h1
      by_cases hlt : i < j
      · exact haux i j hlt hj heq
      · exact haux j i (by omega) hi heq.symm
  let f : Fin (n - 1) → Fin (n - 1) := fun i =>
    ⟨g ^ i.val % n - 1, by
      have hlt := Nat.mod_lt (g ^ i.val) (by omega : 0 < n)
      have hpos := hnonzero i.val i.isLt
      omega⟩
  have hf_inj : ∀ i j, f i = f j → i = j := by
    intro i j hij
    have hv : g ^ i.val % n - 1 = g ^ j.val % n - 1 := congrArg Fin.val hij
    have hpos1 := hnonzero i.val i.isLt
    have hpos2 := hnonzero j.val j.isLt
    have heq : g ^ i.val % n = g ^ j.val % n := by omega
    exact Fin.ext (hpow_inj i.val j.val i.isLt j.isLt heq)
  have hsurj : ∀ a, 0 < a → a < n → ∃ k, k < n - 1 ∧ g ^ k % n = a := by
    intro a ha_pos ha_lt
    rcases fin_inj_surj f hf_inj ⟨a - 1, by omega⟩ with ⟨k, hk⟩
    have hv : g ^ k.val % n - 1 = a - 1 := congrArg Fin.val hk
    have hpos := hnonzero k.val k.isLt
    exact ⟨k.val, k.isLt, by omega⟩
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · intro d hdvd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hn_eq : d = n
      · exact Or.inr hn_eq
      · have hd_pos : 0 < d := by
          cases d with
          | zero => rcases hdvd with ⟨c, hc⟩; omega
          | succ _ => omega
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
        rcases hsurj d hd_pos (by omega) with ⟨k, hk_lt, hgk⟩
        have hd_dvd_gk : d ∣ g ^ k := by
          have hdiv := Nat.div_add_mod (g ^ k) n
          rw [hgk] at hdiv
          rw [← hdiv]
          exact Nat.dvd_add (Nat.dvd_trans hdvd (Nat.dvd_mul_right n _)) (Nat.dvd_refl d)
        have hd_dvd_gnm1 : d ∣ g ^ (n - 1) := by
          have hsplit : g ^ (n - 1) = g ^ k * g ^ (n - 1 - k) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          rw [hsplit]
          exact Nat.dvd_trans hd_dvd_gk (Nat.dvd_mul_right _ _)
        have hd_dvd_one : d ∣ 1 := by
          have hdiv := Nat.div_add_mod (g ^ (n - 1)) n
          rw [hfermat] at hdiv
          have hsub : 1 = g ^ (n - 1) - n * (g ^ (n - 1) / n) := by omega
          rw [hsub]
          exact Nat.dvd_sub hd_dvd_gnm1 (Nat.dvd_trans hdvd (Nat.dvd_mul_right n _))
        have hd_le1 : d ≤ 1 := Nat.le_of_dvd (by decide) hd_dvd_one
        omega
  · intro a ha_pos ha_lt
    rcases hsurj a ha_pos ha_lt with ⟨k, _, hgk⟩
    calc
      a ^ (n - 1) % n = (g ^ k % n) ^ (n - 1) % n := by rw [hgk]
      _ = (g ^ k) ^ (n - 1) % n := by rw [← Nat.pow_mod]
      _ = (g ^ (n - 1)) ^ k % n := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ = (g ^ (n - 1) % n) ^ k % n := by rw [Nat.pow_mod]
      _ = 1 ^ k % n := by rw [hfermat]
      _ = 1 := by rw [Nat.one_pow]; exact Nat.mod_eq_of_lt (by omega)

/-- Decidable certificate checker for Pratt exponentiation conditions (pure kernel `rfl`). -/
def checkPrattFactors (n g fuel : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (q, _) :: rest =>
    (powModAux g ((n - 1) / q) n fuel != 1) && checkPrattFactors n g fuel rest

theorem checkPrattFactors_sound (n g fuel : Nat) (hfuel : n - 1 < 2 ^ fuel) :
    ∀ facs : List (Nat × Nat),
      checkPrattFactors n g fuel facs = true →
      ∀ pair ∈ facs, 1 ≤ pair.2 → g ^ ((n - 1) / pair.1) % n ≠ 1 := by
  intro facs
  induction facs with
  | nil => intro _ pair hmem; cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    intro hchk pair hmem he1
    simp only [checkPrattFactors, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hdiv_lt : (n - 1) / q < 2 ^ fuel := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
      have hpow := powModAux_eq fuel g ((n - 1) / q) n hdiv_lt
      have hne : powModAux g ((n - 1) / q) n fuel ≠ 1 := by
        simpa [bne_iff_ne] using hchk.1
      rw [hpow] at hne
      exact hne
    · exact ih hchk.2 pair htl he1

/-- Construct a Pratt proof from `rfl`-verifiable certificate checks. -/
theorem pratt_from_cert (n g fuel : Nat) (facs : List (Nat × Nat))
    (hn : 2 ≤ n)
    (hfuel : n - 1 < 2 ^ fuel)
    (hprod : prodPow facs = n - 1)
    (hprimes : ∀ pair ∈ facs, IsPrime pair.1)
    (hfermat : powModAux g (n - 1) n fuel = 1)
    (hchk : checkPrattFactors n g fuel facs = true) :
    IsPrime n ∧ (∀ a, 0 < a → a < n → a ^ (n - 1) % n = 1) := by
  have hferm' : g ^ (n - 1) % n = 1 := by
    rw [← powModAux_eq fuel g (n - 1) n hfuel]; exact hfermat
  exact pratt_primality_and_fermat n g facs hn hprod hprimes hferm'
    (checkPrattFactors_sound n g fuel hfuel facs hchk)

theorem prime_2 : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := by cases d with | zero => rcases hd with ⟨k, hk⟩; omega | succ _ => omega
  omega

private theorem prime_3 : IsPrime 3 :=
  (pratt_from_cert 3 2 4 [(2, 1)] (by decide) (by decide) rfl
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact prime_2)
    rfl rfl).1

private theorem prime_5 : IsPrime 5 :=
  (pratt_from_cert 5 2 4 [(2, 2)] (by decide) (by decide) rfl
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact prime_2)
    rfl rfl).1

private theorem prime_7 : IsPrime 7 :=
  (pratt_from_cert 7 3 4 [(2, 1), (3, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact prime_2
      · exact prime_3)
    rfl rfl).1

private theorem prime_11 : IsPrime 11 :=
  (pratt_from_cert 11 2 5 [(2, 1), (5, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact prime_2
      · exact prime_5)
    rfl rfl).1

private theorem prime_19 : IsPrime 19 :=
  (pratt_from_cert 19 2 6 [(2, 1), (3, 2)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact prime_2
      · exact prime_3)
    rfl rfl).1

private theorem prime_23 : IsPrime 23 :=
  (pratt_from_cert 23 5 6 [(2, 1), (11, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact prime_2
      · exact prime_11)
    rfl rfl).1

private theorem prime_43 : IsPrime 43 :=
  (pratt_from_cert 43 3 7 [(2, 1), (3, 1), (7, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7)
    rfl rfl).1

private theorem prime_73 : IsPrime 73 :=
  (pratt_from_cert 73 5 8 [(2, 3), (3, 2)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact prime_2
      · exact prime_3)
    rfl rfl).1

private theorem prime_127 : IsPrime 127 :=
  (pratt_from_cert 127 3 8 [(2, 1), (3, 2), (7, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7)
    rfl rfl).1

private theorem prime_337 : IsPrime 337 :=
  (pratt_from_cert 337 10 10 [(2, 4), (3, 1), (7, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7)
    rfl rfl).1

private theorem prime_1289 : IsPrime 1289 :=
  (pratt_from_cert 1289 6 12 [(2, 3), (7, 1), (23, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_23)
    rfl rfl).1

private theorem prime_5419 : IsPrime 5419 :=
  (pratt_from_cert 5419 3 14 [(2, 1), (3, 2), (7, 1), (43, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_43)
    rfl rfl).1

private theorem prime_92737 : IsPrime 92737 :=
  (pratt_from_cert 92737 5 18 [(2, 6), (3, 2), (7, 1), (23, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_23)
    rfl rfl).1

private theorem prime_174763 : IsPrime 174763 :=
  (pratt_from_cert 174763 17 19 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_19
      · exact prime_73)
    rfl rfl).1

private theorem prime_649657 : IsPrime 649657 :=
  (pratt_from_cert 649657 5 21 [(2, 3), (3, 2), (7, 1), (1289, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_1289)
    rfl rfl).1

private theorem prime_699053 : IsPrime 699053 :=
  (pratt_from_cert 699053 2 21 [(2, 2), (174763, 1)] (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact prime_2
      · exact prime_174763)
    rfl rfl).1

private theorem prime_77158673929 : IsPrime 77158673929 :=
  (pratt_from_cert 77158673929 11 38
    [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]
    (by decide) (by decide) rfl
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_73
      · exact prime_699053)
    rfl rfl).1

/-- Verified factorization of `M_127 - 1 = 2^127 - 2`. -/
def m127PredFactors : List (Nat × Nat) :=
  [ (2, 1), (3, 3), (7, 2), (19, 1), (43, 1), (73, 1),
    (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1) ]

set_option maxRecDepth 4096 in
/-- Pure-kernel Pratt Primality + Fermat's Little Theorem for `M_127 = 2^127 - 1` (`g = 43`). -/
theorem m127_pratt_and_fermat :
    IsPrime P ∧ (∀ a, 0 < a → a < P → a ^ (P - 1) % P = 1) :=
  pratt_from_cert P PRATT_PRIMITIVE_ROOT 128 m127PredFactors
    (by decide) (by decide) rfl
    (fun p hp => by
      simp only [m127PredFactors, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_19
      · exact prime_43
      · exact prime_73
      · exact prime_127
      · exact prime_337
      · exact prime_5419
      · exact prime_92737
      · exact prime_649657
      · exact prime_77158673929)
    rfl rfl

/-- `M_127 = 2^127 - 1` is prime (pure kernel Pratt certificate, ZERO `native_decide`). -/
theorem m127_is_prime : IsPrime PRIME_P := m127_pratt_and_fermat.1

/-- Fermat's Little Theorem for `PRIME_P = 2^127 - 1`. -/
theorem m127_fermat (a : Nat) (ha0 : 0 < a) (hap : a < P) :
    a ^ (P - 1) % P = 1 :=
  m127_pratt_and_fermat.2 a ha0 hap

-- ============================================================================
-- Exact 128-step Modular Exponentiation & Fermat Inverse (`powModRaw`, `invModRaw`)
-- ============================================================================

/-- Fixed 128-step binary ladder matching `vernam-kernel/src/field.rs::pow_mod`. -/
def powModStep : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | n + 1, acc, base, exp =>
    let acc' := if exp % 2 == 1 then mulModRaw acc base else acc
    let base' := mulModRaw base base
    powModStep n acc' base' (exp / 2)

def powModRaw (base exp : Nat) : Nat :=
  powModStep 128 1 (reduceRaw base) exp

/-- Panic-free multiplicative inverse via Fermat's Little Theorem (`a^(P - 2) mod P`). -/
def invModRaw (a : Nat) : Option Nat :=
  let r := reduceRaw a
  if r == 0 then none else some (powModRaw r (P - 2))

private theorem powModStep_correct : ∀ (k acc base exp : Nat),
    acc < P → base < P → exp < 2 ^ k →
    powModStep k acc base exp = (acc * base ^ exp) % P ∧ powModStep k acc base exp < P := by
  intro k
  induction k with
  | zero =>
    intro acc base exp hacc _ hexp
    have he0 : exp = 0 := by omega
    subst he0
    simp only [powModStep, Nat.pow_zero, Nat.mul_one]
    exact ⟨(Nat.mod_eq_of_lt hacc).symm, hacc⟩
  | succ n ih =>
    intro acc base exp hacc hbase hexp
    unfold powModStep
    have hacc128 : acc < POW128 := by unfold P PRIME_P POW128 at *; omega
    have hbase128 : base < POW128 := by unfold P PRIME_P POW128 at *; omega
    have hbb := mul_mod_no_overflow_and_exact base base hbase128 hbase128
    have hdiv_lt : exp / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    by_cases hodd : exp % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte]
      have hab := mul_mod_no_overflow_and_exact acc base hacc128 hbase128
      have hrec := ih (mulModRaw acc base) (mulModRaw base base) (exp / 2) hab.2.2 hbb.2.2 hdiv_lt
      refine ⟨?_, hrec.2⟩
      rw [hrec.1, hab.2.1, hbb.2.1]
      have hexp_eq : exp = 1 + 2 * (exp / 2) := by omega
      calc
        ((acc * base) % P * ((base * base) % P) ^ (exp / 2)) % P
            = ((acc * base) % P * (((base * base) % P) ^ (exp / 2) % P)) % P := by
              rw [Nat.mul_mod_mod]
        _ = ((acc * base) % P * ((base * base) ^ (exp / 2) % P)) % P := by
              rw [← Nat.pow_mod]
        _ = (acc * base * (base * base) ^ (exp / 2)) % P := (Nat.mul_mod ..).symm
        _ = (acc * base * base ^ (2 * (exp / 2))) % P := by
              rw [← Nat.pow_two, ← Nat.pow_mul]
        _ = (acc * base ^ (1 + 2 * (exp / 2))) % P := by
              rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
        _ = (acc * base ^ exp) % P := by rw [← hexp_eq]
    · have heven : exp % 2 = 0 := by omega
      have hbf : (exp % 2 == 1) = false := by rw [heven]; decide
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih acc (mulModRaw base base) (exp / 2) hacc hbb.2.2 hdiv_lt
      refine ⟨?_, hrec.2⟩
      rw [hrec.1, hbb.2.1]
      have hexp_eq : 2 * (exp / 2) = exp := by omega
      calc
        (acc * ((base * base) % P) ^ (exp / 2)) % P
            = (acc * (((base * base) % P) ^ (exp / 2) % P)) % P := by rw [Nat.mul_mod_mod]
        _ = (acc * ((base * base) ^ (exp / 2) % P)) % P := by rw [← Nat.pow_mod]
        _ = (acc * (base * base) ^ (exp / 2)) % P := by rw [Nat.mul_mod_mod]
        _ = (acc * base ^ (2 * (exp / 2))) % P := by rw [← Nat.pow_two, ← Nat.pow_mul]
        _ = (acc * base ^ exp) % P := by rw [hexp_eq]

theorem pow_mod_exact (base exp : Nat) (hb : base < POW128) (he : exp < POW128) :
    powModRaw base exp = base ^ exp % P ∧ powModRaw base exp < P := by
  unfold powModRaw
  have hred := reduce_exact base hb
  have h1 : 1 < P := by decide
  have hstep := powModStep_correct 128 1 (reduceRaw base) exp h1 hred.2 he
  refine ⟨?_, hstep.2⟩
  rw [hstep.1, Nat.one_mul, hred.1, ← Nat.pow_mod]

/-- Exact multiplicative inverse theorem over `F_(2^127 - 1)`. -/
theorem inv_mod_correct (a : Nat) (ha0 : 0 < a) (hap : a < P) :
    ∃ inv, invModRaw a = some inv ∧ inv < P ∧
      mulModRaw a inv = 1 ∧ (a * inv) % P = 1 := by
  have ha128 : a < POW128 := by unfold P PRIME_P POW128 at *; omega
  have hred : reduceRaw a = a := by
    rw [(reduce_exact a ha128).1, Nat.mod_eq_of_lt hap]
  have hpm2_lt : P - 2 < POW128 := by decide
  have hpow := pow_mod_exact a (P - 2) ha128 hpm2_lt
  refine ⟨powModRaw a (P - 2), ?_, hpow.2, ?_, ?_⟩
  · unfold invModRaw
    dsimp only
    rw [hred]
    have hne : (a == 0) = false := beq_false_of_ne (by omega)
    rw [hne]
    rfl
  · have hinv128 : powModRaw a (P - 2) < POW128 := by
      have := hpow.2; unfold P PRIME_P POW128 at *; omega
    rw [(mul_mod_no_overflow_and_exact a (powModRaw a (P - 2)) ha128 hinv128).2.1]
    rw [hpow.1, Nat.mul_mod_mod]
    have hexp : a * a ^ (P - 2) = a ^ (P - 1) := by
      have hp2 : P - 1 = (P - 2) + 1 := by decide
      rw [hp2, Nat.pow_succ, Nat.mul_comm]
    rw [hexp]
    exact m127_fermat a ha0 hap
  · rw [hpow.1, Nat.mul_mod_mod]
    have hexp : a * a ^ (P - 2) = a ^ (P - 1) := by
      have hp2 : P - 1 = (P - 2) + 1 := by decide
      rw [hp2, Nat.pow_succ, Nat.mul_comm]
    rw [hexp]
    exact m127_fermat a ha0 hap

/-- Non-zero elements in `F_(2^127 - 1)` form an integral domain: `a * b ≡ 0 (mod P)` implies
    `a ≡ 0` or `b ≡ 0`. -/
theorem mul_mod_eq_zero_iff (a b : Nat) (ha : a < P) (hb : b < P) :
    (a * b) % P = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h0
    have hdvd : P ∣ a * b := Nat.dvd_of_mod_eq_zero h0
    rcases prime_dvd_mul m127_is_prime hdvd with hda | hdb
    · left
      cases a with
      | zero => rfl
      | succ k =>
        have hle : PRIME_P ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hda
        unfold P at ha
        omega
    · right
      cases b with
      | zero => rfl
      | succ k =>
        have hle : PRIME_P ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hdb
        unfold P at hb
        omega
  · intro hor
    rcases hor with rfl | rfl <;> simp

end VernamKernel.Field127
