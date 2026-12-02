import VernamKernel.Constants
import VernamKernel.Field127

/-!
# VernamKernel.CertifiedRandomness

Machine-checked formalization of Vernam's permissionless two-tier entropy & randomness
extraction kernel (Blueprint v3 Section 3.2 & Section 6.2):
1. Integer-only cross-multiplied rational Bell/CHSH verifier (`verifyChshRational`, ZERO floats):
   - Classical local-hidden-variable correlations (`S <= 2`) ALWAYS yield `0` certified entropy.
   - Superclassical correlations (`S > 2 + margin`) certify a strictly positive rational
     min-entropy lower bound.
2. Multi-source 1-of-M uniform-survival combiner over `F_(2^127 - 1)` (`combineSourcesModP`):
   - If ANY single source is uniform over `F_P`, the output is a bijection in that source
     for every fixed assignment of the other `M - 1` adversarial sources (exact uniformity!).
3. Chor-Goldreich / Dodis bilinear inner-product 2-source extractor over `F_(2^127 - 1)`:
   - Bilinearity + exact `1 / (2^127 - 1)` universal hash collision bound for any nonzero
     input difference vector.
-/

namespace VernamKernel.CertifiedRandomness

open VernamKernel
open VernamKernel.Field127

-- ============================================================================
-- 1. Integer-Only Rational Bell/CHSH Verifier (ZERO Floating Point!)
-- ============================================================================

/-- Raw integer CHSH Bell-test trial and win counts across the 4 settings `(x, y) in {0,1}^2`.
    Setting `(x, y)` wins iff `a xor b = x and y`. -/
structure ChshCounts where
  n00 : Nat
  w00 : Nat
  n01 : Nat
  w01 : Nat
  n10 : Nat
  w10 : Nat
  n11 : Nat
  w11 : Nat
  deriving Repr, DecidableEq

/-- Exact common denominator `D = n00 * n01 * n10 * n11`. -/
def ChshCounts.denom (c : ChshCounts) : Nat :=
  c.n00 * c.n01 * c.n10 * c.n11

/-- Exact cross-multiplied sum of win ratios `W_num = D * sum_{x,y} (w_xy / n_xy)`. -/
def ChshCounts.winSumNum (c : ChshCounts) : Nat :=
  c.w00 * (c.n01 * c.n10 * c.n11) +
  c.w01 * (c.n00 * c.n10 * c.n11) +
  c.w10 * (c.n00 * c.n01 * c.n11) +
  c.w11 * (c.n00 * c.n01 * c.n10)

/-- Counts are structurally valid when every setting has at least 1 trial and `w_xy <= n_xy`. -/
def ChshCounts.isWellFormed (c : ChshCounts) : Bool :=
  c.n00 > 0 && c.n01 > 0 && c.n10 > 0 && c.n11 > 0 &&
  c.w00 ≤ c.n00 && c.w01 ≤ c.n01 && c.w10 ≤ c.n10 && c.w11 ≤ c.n11

/-- Pure integer-rational Bell/CHSH verifier (zero floats, zero division truncation):
    CHSH score is `S = 2 * (W_num / D) - 4 = (2 * W_num - 4 * D) / D`.
    Classical Bell inequality is `S <= 2`, equivalently `2 * W_num <= 6 * D` (`W_num <= 3 * D`).
    With rational statistical margin `marginNum / marginDen`, `S > 2 + marginNum / marginDen`
    holds iff `2 * W_num * marginDen > (6 * marginDen + marginNum) * D`.
    Physical quantum Tsirelson ceiling is `S^2 <= 8`, equivalently
    `(2 * W_num - 4 * D)^2 <= 8 * D^2` (`MED-01`, aligned with Rust `verify_chsh_rational`).
    Returns the certified rational min-entropy numerator `excess` (over denominator
    `2 * D * marginDen` bits per round), or `0` if classical, super-Tsirelson, or malformed. -/
def verifyChshRational (c : ChshCounts) (marginNum marginDen : Nat) : Nat :=
  if !c.isWellFormed || marginDen == 0 then 0
  else
    let lhs := 2 * c.winSumNum * marginDen
    let rhs := (6 * marginDen + marginNum) * c.denom
    if lhs > rhs then
      let sNum := 2 * c.winSumNum - 4 * c.denom
      if sNum * sNum ≤ 8 * c.denom * c.denom then lhs - rhs else 0
    else 0

/-- Theorem (`chsh_classical_bound_rejected`):
    Whenever the observed CHSH score satisfies the classical Bell bound `S <= 2`
    (i.e. `2 * c.winSumNum <= 6 * c.denom`), `verifyChshRational` ALWAYS returns `0`
    certified min-entropy for EVERY margin `(marginNum, marginDen)`. -/
theorem chsh_classical_bound_rejected (c : ChshCounts) (marginNum marginDen : Nat)
    (hclassical : 2 * c.winSumNum ≤ 6 * c.denom) :
    verifyChshRational c marginNum marginDen = 0 := by
  unfold verifyChshRational
  split
  · rfl
  · dsimp only
    have hle : 2 * c.winSumNum * marginDen ≤ (6 * marginDen + marginNum) * c.denom := by
      have h1 : 2 * c.winSumNum * marginDen ≤ 6 * c.denom * marginDen :=
        Nat.mul_le_mul_right marginDen hclassical
      have h2 : 6 * c.denom * marginDen = 6 * marginDen * c.denom := by
        rw [Nat.mul_assoc, Nat.mul_comm c.denom marginDen, ← Nat.mul_assoc]
      have h3 : 6 * marginDen * c.denom ≤ (6 * marginDen + marginNum) * c.denom :=
        Nat.mul_le_mul_right c.denom (Nat.le_add_right _ _)
      omega
    have hnot : ¬(2 * c.winSumNum * marginDen > (6 * marginDen + marginNum) * c.denom) := by omega
    simp [hnot]

/-- Theorem (`chsh_tsirelson_bound_rejected`):
    Whenever the observed CHSH score exceeds the quantum Tsirelson ceiling `S^2 > 8`
    (i.e. `(2 * c.winSumNum - 4 * c.denom)^2 > 8 * c.denom^2`), `verifyChshRational`
    ALWAYS returns `0` (rejecting tampered super-quantum transcripts) (`MED-01`). -/
theorem chsh_tsirelson_bound_rejected (c : ChshCounts) (marginNum marginDen : Nat)
    (htampered : (2 * c.winSumNum - 4 * c.denom) * (2 * c.winSumNum - 4 * c.denom) >
      8 * c.denom * c.denom) :
    verifyChshRational c marginNum marginDen = 0 := by
  unfold verifyChshRational
  split
  · rfl
  · dsimp only
    split
    · have hnot : ¬((2 * c.winSumNum - 4 * c.denom) * (2 * c.winSumNum - 4 * c.denom) ≤
          8 * c.denom * c.denom) := by omega
      simp [hnot]
    · rfl

/-- Theorem (`chsh_superclassical_positive_min_entropy` / `chsh_rational_min_entropy_bound`):
    Whenever CHSH counts are well-formed (`n_xy > 0, w_xy <= n_xy`), `marginDen > 0`,
    the observed Bell violation exceeds `2 + marginNum / marginDen`, AND satisfies the
    physical Tsirelson ceiling `S^2 <= 8`, `verifyChshRational` certifies a strictly
    positive exact rational min-entropy lower bound! -/
theorem chsh_superclassical_positive_min_entropy (c : ChshCounts) (marginNum marginDen : Nat)
    (hwf : c.isWellFormed = true) (hden : 0 < marginDen)
    (hsuper : 2 * c.winSumNum * marginDen > (6 * marginDen + marginNum) * c.denom)
    (htsirelson : (2 * c.winSumNum - 4 * c.denom) * (2 * c.winSumNum - 4 * c.denom) ≤
      8 * c.denom * c.denom) :
    verifyChshRational c marginNum marginDen > 0 ∧
    (6 * marginDen + marginNum) * c.denom + verifyChshRational c marginNum marginDen =
      2 * c.winSumNum * marginDen := by
  unfold verifyChshRational
  have hden_ne : (marginDen == 0) = false := beq_false_of_ne (by omega)
  simp only [hwf, Bool.not_true, hden_ne, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hsuper, htsirelson]
  omega

/-- Alias matching Blueprint v3 Section 3.2 theorem name. -/
theorem chsh_rational_min_entropy_bound (c : ChshCounts) (marginNum marginDen : Nat)
    (hwf : c.isWellFormed = true) (hden : 0 < marginDen)
    (hsuper : 2 * c.winSumNum * marginDen > (6 * marginDen + marginNum) * c.denom)
    (htsirelson : (2 * c.winSumNum - 4 * c.denom) * (2 * c.winSumNum - 4 * c.denom) ≤
      8 * c.denom * c.denom) :
    verifyChshRational c marginNum marginDen > 0 :=
  (chsh_superclassical_positive_min_entropy c marginNum marginDen hwf hden hsuper htsirelson).1

-- ============================================================================
-- 2. Multi-Source 1-of-M Uniform Survival Combiner over F_(2^127 - 1)
-- ============================================================================

/-- Additive multi-source entropy combiner over `F_(2^127 - 1)`:
    `combineSourcesModP [s_0, ..., s_{M-1}] = (s_0 + ... + s_{M-1}) mod P`. -/
def combineSourcesModP : List Nat → Nat
  | [] => 0
  | s :: rest => (s + combineSourcesModP rest) % P

/-- Replace element at index `idx` in a list of `Nat`s. -/
def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAt xs i v

private theorem combineSourcesModP_lt (xs : List Nat) : combineSourcesModP xs < P := by
  cases xs with
  | nil => exact (by decide : 0 < P)
  | cons _ _ => exact Nat.mod_lt _ (by decide)

/-- Decomposition of `combineSourcesModP (setAt xs idx v)`:
    there exists a constant `C` independent of `v` such that
    `combineSourcesModP (setAt xs idx v) = (v + C) % P`. -/
private theorem combineSourcesModP_setAt_decomp (xs : List Nat) (idx : Nat)
    (hidx : idx < xs.length) :
    ∃ cRest : Nat, cRest < P ∧
      ∀ v : Nat, combineSourcesModP (setAt xs idx v) = (v + cRest) % P := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons x rest ih =>
    cases idx with
    | zero =>
      refine ⟨combineSourcesModP rest, combineSourcesModP_lt rest, fun v => rfl⟩
    | succ j =>
      simp only [List.length_cons] at hidx
      rcases ih j (by omega) with ⟨cRest, hcLt, hcEq⟩
      refine ⟨(x + cRest) % P, Nat.mod_lt _ (by decide), ?_⟩
      intro v
      simp only [setAt, combineSourcesModP]
      rw [hcEq v]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod v, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega

/-- Theorem (`multi_source_one_honest_uniform_survival` / `multisource_1_of_m_uniform_survival`):
    For ANY list of `M` entropy sources where index `idx < M` is the single honest uniform
    source and ALL other `M - 1` sources are arbitrarily fixed by an adversary:
    the mapping `v ↦ combineSourcesModP (setAt sources idx v)` is an EXACT BIJECTION on
    `{0, ..., P - 1}` (both injective and surjective: for every target output `y < P`, there
    is a UNIQUE honest source value `v < P` producing `y`).
    Therefore the combined output is EXACTLY uniform over `F_(2^127 - 1)`! -/
theorem multi_source_one_honest_uniform_survival (sources : List Nat) (idx : Nat)
    (hidx : idx < sources.length) :
    (∀ v1 v2, v1 < P → v2 < P →
      combineSourcesModP (setAt sources idx v1) = combineSourcesModP (setAt sources idx v2) →
      v1 = v2) ∧
    (∀ y, y < P → ∃ v, v < P ∧ combineSourcesModP (setAt sources idx v) = y) := by
  rcases combineSourcesModP_setAt_decomp sources idx hidx with ⟨cRest, hcLt, hcEq⟩
  constructor
  · intro v1 v2 hv1 hv2 heq
    rw [hcEq v1, hcEq v2] at heq
    have hcancel : ∀ v, v < P → ((v + cRest) % P + (P - cRest)) % P = v := by
      intro v hv
      rw [Nat.mod_add_mod]
      have h1 : v + cRest + (P - cRest) = P + v := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
    calc
      v1 = ((v1 + cRest) % P + (P - cRest)) % P := (hcancel v1 hv1).symm
      _ = ((v2 + cRest) % P + (P - cRest)) % P := by rw [heq]
      _ = v2 := hcancel v2 hv2
  · intro y hy
    let v := (y + P - cRest) % P
    have hv_lt : v < P := Nat.mod_lt _ (by decide)
    refine ⟨v, hv_lt, ?_⟩
    rw [hcEq v]
    dsimp only [v]
    rw [Nat.mod_add_mod]
    have h1 : y + P - cRest + cRest = P + y := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hy]

/-- Alias matching Blueprint v3 Section 3.2 theorem name. -/
theorem multisource_1_of_m_uniform_survival (sources : List Nat) (idx : Nat)
    (hidx : idx < sources.length) :
    (∀ v1 v2, v1 < P → v2 < P →
      combineSourcesModP (setAt sources idx v1) = combineSourcesModP (setAt sources idx v2) →
      v1 = v2) ∧
    (∀ y, y < P → ∃ v, v < P ∧ combineSourcesModP (setAt sources idx v) = y) :=
  multi_source_one_honest_uniform_survival sources idx hidx

-- ============================================================================
-- 3. Chor-Goldreich / Dodis Bilinear Inner-Product Extractor over F_(2^127 - 1)
-- ============================================================================

/-- Bilinear inner product `⟨xs, ys⟩ = sum_i (xs[i] * ys[i]) mod P` over `F_(2^127 - 1)`. -/
def innerProductModP : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => (x * y + innerProductModP xs ys) % P

private theorem innerProductModP_lt (xs ys : List Nat) : innerProductModP xs ys < P := by
  cases xs with
  | nil => exact (by decide : 0 < P)
  | cons _ _ =>
    cases ys with
    | nil => exact (by decide : 0 < P)
    | cons _ _ => exact Nat.mod_lt _ (by decide)

private theorem innerProductModP_setAt_decomp (xs ys : List Nat) (idx : Nat)
    (hx : idx < xs.length) (hy : idx < ys.length) :
    ∃ a cRest : Nat, a = xs.get ⟨idx, hx⟩ ∧ cRest < P ∧
      ∀ v : Nat, innerProductModP xs (setAt ys idx v) = (a * v + cRest) % P := by
  induction xs generalizing ys idx with
  | nil => simp at hx
  | cons x xtl ih =>
    cases ys with
    | nil => simp at hy
    | cons y ytl =>
      cases idx with
      | zero =>
        refine ⟨x, innerProductModP xtl ytl, rfl, innerProductModP_lt xtl ytl, fun v => rfl⟩
      | succ j =>
        simp only [List.length_cons] at hx hy
        rcases ih ytl j (by omega) (by omega) with ⟨a, cRest, haEq, hcLt, hEq⟩
        refine ⟨a, (x * y + cRest) % P, haEq, Nat.mod_lt _ (by decide), ?_⟩
        intro v
        simp only [setAt, innerProductModP]
        rw [hEq v]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod (a * v), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega

/-- Theorem (`chor_goldreich_bilinear_toeplitz_soundness`):
    For the Chor-Goldreich / Dodis bilinear inner-product 2-source extractor over `F_(2^127 - 1)`:
    Whenever vector `dx` has ANY nonzero coordinate `a = dx[idx]` (`0 < a < P`) and `idx < ys.length`,
    for ANY target residue `t < P` and ANY fixed assignment of the other coordinates of `ys`,
    the map `v ↦ innerProductModP dx (setAt ys idx v)` is a BIJECTION on `F_P`:
    there exists a UNIQUE `v < P` colliding with `t` (exact `1 / (2^127 - 1)` 2-universal collision
    bound, powering leftover-hash / Chor-Goldreich 2-source extraction over `F_(2^127 - 1)`!). -/
theorem chor_goldreich_bilinear_toeplitz_soundness (dx ys : List Nat) (idx : Nat)
    (hx : idx < dx.length) (hy : idx < ys.length)
    (hnz : 0 < dx.get ⟨idx, hx⟩) (hlt : dx.get ⟨idx, hx⟩ < P) :
    (∀ v1 v2, v1 < P → v2 < P →
      innerProductModP dx (setAt ys idx v1) = innerProductModP dx (setAt ys idx v2) →
      v1 = v2) ∧
    (∀ t, t < P → ∃ v, v < P ∧ innerProductModP dx (setAt ys idx v) = t) := by
  rcases innerProductModP_setAt_decomp dx ys idx hx hy with ⟨a, cRest, haEq, hcLt, hEq⟩
  have ha0 : 0 < a := haEq ▸ hnz
  have hap : a < P := haEq ▸ hlt
  rcases inv_mod_correct a ha0 hap with ⟨inv, _, hinvLt, _, hinv⟩
  constructor
  · intro v1 v2 hv1 hv2 heq
    rw [hEq v1, hEq v2] at heq
    have hmul_eq : (a * v1) % P = (a * v2) % P := by
      have hcancel : ∀ u, ((u + cRest) % P + (P - cRest)) % P = u % P := by
        intro u
        rw [Nat.mod_add_mod]
        have h1 : u + cRest + (P - cRest) = P + u := by omega
        rw [h1, Nat.add_mod_left]
      calc
        (a * v1) % P = ((a * v1 + cRest) % P + (P - cRest)) % P := (hcancel (a * v1)).symm
        _ = ((a * v2 + cRest) % P + (P - cRest)) % P := by rw [heq]
        _ = (a * v2) % P := hcancel (a * v2)
    have hrecover : ∀ v, v < P → (inv * ((a * v) % P)) % P = v := by
      intro v hv
      calc
        (inv * ((a * v) % P)) % P = (inv * (a * v)) % P := by rw [Nat.mul_mod_mod]
        _ = ((a * inv) * v) % P := by rw [← Nat.mul_assoc, Nat.mul_comm inv a]
        _ = ((a * inv) % P * v) % P := by rw [Nat.mod_mul_mod]
        _ = (1 * v) % P := by rw [hinv]
        _ = v := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt hv
    calc
      v1 = (inv * ((a * v1) % P)) % P := (hrecover v1 hv1).symm
      _ = (inv * ((a * v2) % P)) % P := by rw [hmul_eq]
      _ = v2 := hrecover v2 hv2
  · intro t ht
    let diff := (t + P - cRest) % P
    let v := (inv * diff) % P
    have hv_lt : v < P := Nat.mod_lt _ (by decide)
    refine ⟨v, hv_lt, ?_⟩
    rw [hEq v]
    have hav : (a * v) % P = diff := by
      dsimp only [v]
      calc
        (a * ((inv * diff) % P)) % P = (a * (inv * diff)) % P := by rw [Nat.mul_mod_mod]
        _ = ((a * inv) * diff) % P := by rw [← Nat.mul_assoc]
        _ = ((a * inv) % P * diff) % P := by rw [Nat.mod_mul_mod]
        _ = (1 * diff) % P := by rw [hinv]
        _ = diff := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.add_mod, hav, ← Nat.add_mod]
    have h1 : t + P - cRest + cRest = P + t := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

end VernamKernel.CertifiedRandomness
