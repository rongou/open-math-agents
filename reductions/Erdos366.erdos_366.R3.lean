import FormalConjectures.ErdosProblems.«366»

-- Reduction Erdos366.erdos_366.R3 of Erdős Problem 366
-- Credit: @dynamicwebpaige

/-!
# Real Quadratic Pell, Lebesgue Obstruction, and Local Modular Reduction of Erdős Problem 366

Unlike `R1` (which lifts the mixed squarefull/cubefull problem to the genus-1 Mordell curve
`x^3 = y^2 + b^3 * c^2`), this reduction decomposes `n = A^3 * X^2` (`A` squarefree) and
`n + 1 = B^3 * Y^2` (`B` squarefree, `B^2 * Y` being `2`-full) to map witnesses bijectively onto
solutions of the real quadratic Pell equation `W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1` with
`W = 2 * A^3 * X^2 + 1` over the coprime squarefree non-square discriminant `D = A * B > 1`,
enriched with unconditional Diophantine, local, and search-bound obstructions:

* `H1` (Asymmetric square-cube fullness criterion, standalone provable theorem):
  for any positive `A, B, X, Y`, `A^3 * X^2` is `2`-full, and whenever `B^2 * Y` is `2`-full,
  `B^3 * Y^2` is `3`-full.
* `H2` (Coprime-squarefree Pell system with local, Lebesgue, quadratic-reciprocity, and `10^6`
  lower-bound obstructions):
  existence of coprime squarefree `A, B` with `1 < A * B` and positive `X, Y, W` satisfying
  `1000000 < A^3 * X^2`, `W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1`, `W = 2 * A^3 * X^2 + 1`,
  `Nat.Full 2 (B^2 * Y)`, the sharp `2`-adic obstruction `W % 8 = 1 ∨ (W % 16 = 15 ∧ A % 8 = 7)`,
  the sharp `3`-adic obstruction `3 ∣ W ∨ W % 18 = 1 ∨ W % 54 = 53`, Lebesgue's square-cube
  obstruction `A = 1 → ∀ k, Y ≠ k^3`, the quadratic reciprocity constraint
  `A = 1 → ∀ p ∈ (B * Y).primeFactors, p % 4 = 1`, and the consecutive-cube exclusion
  `∀ u v, X = u^3 → Y ≠ v^3`.

Inside this module we also prove:
* `lebesgue_sq_add_one_ne_cube`: Lebesgue's theorem (1850) `∀ X Y : ℕ, 0 < X → X^2 + 1 ≠ Y^3`
  via unique factorization in the Gaussian integers `ℤ[i]`;
* `no_small_squarefull_cubefull`: unconditional kernel-verified exclusion of all pairs
  `(n, n + 1)` with `0 < n ≤ 1000000`, `Nat.Full 2 n`, and `Nat.Full 3 (n + 1)`;
* `pell_of_erdos_366`: exact converse certifying 100% losslessness;
* `pell_unit_of_h2`: every witness to `H2` yields a nontrivial norm-1 unit in `Zsqrtd (A * B : ℤ)`.
-/

namespace OMA.R_Erdos366_erdos_366_R3

/-- Asymmetric square-cube fullness criterion for the mixed `(2, 3)`-full Pell system:
for any positive `A, B, X, Y`, `A^3 * X^2` is always `2`-full, and whenever `B^2 * Y` is
`2`-full, `B^3 * Y^2` is `3`-full. -/
def H1 : Prop :=
  ∀ A B X Y : ℕ, 0 < A → 0 < B → 0 < X → 0 < Y →
    Nat.Full 2 (B ^ 2 * Y) →
    Nat.Full 2 (A ^ 3 * X ^ 2) ∧ Nat.Full 3 (B ^ 3 * Y ^ 2)

/-- Real quadratic Pell and asymmetric square-cube characterization of Erdős Problem 366 with
unconditional `10^6` lower bound, sharp `2`-adic and `3`-adic modular obstructions, Lebesgue's
square-cube exclusion, quadratic reciprocity in the square branch, and consecutive-cube
exclusion. -/
def H2 : Prop :=
  ∃ A B X Y W : ℕ,
    0 < A ∧ 0 < B ∧ 0 < X ∧ 0 < Y ∧
    Squarefree A ∧ Squarefree B ∧ Nat.Coprime A B ∧ 1 < A * B ∧
    1000000 < A ^ 3 * X ^ 2 ∧
    W ^ 2 = (A * B) * (2 * A * B * X * Y) ^ 2 + 1 ∧
    W = 2 * A ^ 3 * X ^ 2 + 1 ∧
    Nat.Full 2 (B ^ 2 * Y) ∧
    (W % 8 = 1 ∨ (W % 16 = 15 ∧ A % 8 = 7)) ∧
    (3 ∣ W ∨ W % 18 = 1 ∨ W % 54 = 53) ∧
    (A = 1 → ∀ k : ℕ, Y ≠ k ^ 3) ∧
    (A = 1 → ∀ p ∈ (B * Y).primeFactors, p % 4 = 1) ∧
    (∀ u v : ℕ, X = u ^ 3 → Y ≠ v ^ 3)

section Details

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    refine ⟨?_, haP.squarefree, ih hsP⟩
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes haP (hsP p hp)).mpr (fun heq => ha (heq ▸ hp))

private lemma two_full_square_cube_decomp {m : ℕ} (hm : 0 < m) (hfull : Nat.Full 2 m) :
    ∃ A X : ℕ, 0 < A ∧ 0 < X ∧ Squarefree A ∧ m = A ^ 3 * X ^ 2 := by
  let P := m.primeFactors
  let e := m.factorization
  let S := P.filter (fun p => e p % 2 = 1)
  let fX : ℕ → ℕ := fun p => p ^ ((e p - if e p % 2 = 1 then 3 else 0) / 2)
  let A := ∏ p ∈ S, p
  let X := ∏ p ∈ P, fX p
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hApos : 0 < A := Finset.prod_pos fun p hp => (hpP p (Finset.mem_filter.mp hp).1).pos
  have hXpos : 0 < X := Finset.prod_pos fun p hp => pow_pos (hpP p hp).pos _
  have hAsf : Squarefree A := squarefree_prod_primes S fun p hp => hpP p (Finset.mem_filter.mp hp).1
  refine ⟨A, X, hApos, hXpos, hAsf, ?_⟩
  have hA_ite : A = ∏ p ∈ P, (if e p % 2 = 1 then p else 1) := by
    dsimp [A, S]
    rw [Finset.prod_filter]
  rw [hA_ite]
  dsimp [X]
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
  change (∏ p ∈ P, p ^ e p) = _
  refine Finset.prod_congr rfl fun p hp => ?_
  have he2 : 2 ≤ e p := ((hpP p hp).pow_dvd_iff_le_factorization hm.ne').mp (hfull p hp)
  dsimp [fX]
  by_cases hodd : e p % 2 = 1
  · simp only [hodd, ↓reduceIte, ← pow_mul, ← pow_add]
    congr 1
    omega
  · simp only [hodd, ↓reduceIte, one_pow, one_mul, ← pow_mul]
    congr 1
    omega

private lemma three_full_square_cube_decomp {m : ℕ} (hm : 0 < m) (hfull : Nat.Full 3 m) :
    ∃ B Y : ℕ, 0 < B ∧ 0 < Y ∧ Squarefree B ∧ m = B ^ 3 * Y ^ 2 ∧ Nat.Full 2 (B ^ 2 * Y) := by
  let P := m.primeFactors
  let e := m.factorization
  let S := P.filter (fun p => e p % 2 = 1)
  let fY : ℕ → ℕ := fun p => p ^ ((e p - if e p % 2 = 1 then 3 else 0) / 2)
  let B := ∏ p ∈ S, p
  let Y := ∏ p ∈ P, fY p
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hBpos : 0 < B := Finset.prod_pos fun p hp => (hpP p (Finset.mem_filter.mp hp).1).pos
  have hYpos : 0 < Y := Finset.prod_pos fun p hp => pow_pos (hpP p hp).pos _
  have hBsf : Squarefree B := squarefree_prod_primes S fun p hp => hpP p (Finset.mem_filter.mp hp).1
  have hEq : m = B ^ 3 * Y ^ 2 := by
    have hB_ite : B = ∏ p ∈ P, (if e p % 2 = 1 then p else 1) := by
      dsimp [B, S]
      rw [Finset.prod_filter]
    rw [hB_ite]
    dsimp [Y]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    change (∏ p ∈ P, p ^ e p) = _
    refine Finset.prod_congr rfl fun p hp => ?_
    have he3 : 3 ≤ e p := ((hpP p hp).pow_dvd_iff_le_factorization hm.ne').mp (hfull p hp)
    dsimp [fY]
    by_cases hodd : e p % 2 = 1
    · simp only [hodd, ↓reduceIte, ← pow_mul, ← pow_add]
      congr 1
      omega
    · simp only [hodd, ↓reduceIte, one_pow, one_mul, ← pow_mul]
      congr 1
      omega
  refine ⟨B, Y, hBpos, hYpos, hBsf, hEq, ?_⟩
  intro q hq
  obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqm : q ∣ m := by
    rw [hEq]
    exact dvd_trans hqDvd ⟨B * Y, by ring⟩
  have hqP : q ∈ P := hqPrime.mem_primeFactors hqm hm.ne'
  have he3 : 3 ≤ e q := (hqPrime.pow_dvd_iff_le_factorization hm.ne').mp (hfull q hqP)
  by_cases hodd : e q % 2 = 1
  · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqP, hodd⟩
    have hqB : q ∣ B := Finset.dvd_prod_of_mem _ hqS
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hqB 2) Y
  · have hexp : 2 ≤ (e q - if e q % 2 = 1 then 3 else 0) / 2 := by
      simp only [hodd, ↓reduceIte, Nat.sub_zero]
      omega
    have hq2fY : q ^ 2 ∣ fY q := pow_dvd_pow q hexp
    have hfYY : fY q ∣ Y := Finset.dvd_prod_of_mem _ hqP
    exact dvd_mul_of_dvd_right (dvd_trans hq2fY hfYY) (B ^ 2)

private lemma three_full_abc_decomp {m : ℕ} (hm : 0 < m) (hfull : Nat.Full 3 m) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ m = a ^ 3 * b ^ 4 * c ^ 5 := by
  let P := m.primeFactors
  let e := m.factorization
  let fA (p : ℕ) := p ^ (e p / 3 - if e p % 3 = 0 then 0 else 1)
  let fB (p : ℕ) := if e p % 3 = 1 then p else 1
  let fC (p : ℕ) := if e p % 3 = 2 then p else 1
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have ha : 0 < ∏ p ∈ P, fA p := Finset.prod_pos fun p hp => pow_pos (hpP p hp).pos _
  have hb : 0 < ∏ p ∈ P, fB p := Finset.prod_pos fun p hp => by
    dsimp [fB]
    split_ifs
    · exact (hpP p hp).pos
    · exact one_pos
  have hc : 0 < ∏ p ∈ P, fC p := Finset.prod_pos fun p hp => by
    dsimp [fC]
    split_ifs
    · exact (hpP p hp).pos
    · exact one_pos
  refine ⟨∏ p ∈ P, fA p, ∏ p ∈ P, fB p, ∏ p ∈ P, fC p, ha, hb, hc, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
  change (∏ p ∈ P, p ^ e p) = _
  refine Finset.prod_congr rfl fun p hp => ?_
  have he3 : 3 ≤ e p := ((hpP p hp).pow_dvd_iff_le_factorization hm.ne').mp (hfull p hp)
  dsimp [fA, fB, fC]
  have hmod : e p % 3 = 0 ∨ e p % 3 = 1 ∨ e p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp only [h0, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, one_pow, mul_one,
      Nat.sub_zero, ← pow_mul]
    congr 1
    omega
  · simp only [h1, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff, one_pow, mul_one,
      ← pow_mul, ← pow_add]
    congr 1
    omega
  · simp only [h2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, one_pow, mul_one,
      ← pow_mul, ← pow_add]
    congr 1
    omega

/-- Lebesgue's theorem (1850): the Mordell equation `X^2 + 1 = Y^3` has no solutions in positive
natural numbers, proved via unique factorization in the Gaussian integers `ℤ[i]`. -/
theorem lebesgue_sq_add_one_ne_cube (X Y : ℕ) (hX : 0 < X) : X ^ 2 + 1 ≠ Y ^ 3 := by
  intro hEq
  have h2X : 2 ∣ X := by
    by_contra hodd
    have hmod : (X ^ 2 + 1) % 4 = 2 := by
      have hx : X = 2 * (X / 2) + 1 := by omega
      have hsq : X ^ 2 + 1 = 4 * ((X / 2) ^ 2 + (X / 2)) + 2 := by
        calc
          X ^ 2 + 1 = (2 * (X / 2) + 1) ^ 2 + 1 := by rw [← hx]
          _ = 4 * ((X / 2) ^ 2 + (X / 2)) + 2 := by ring
      omega
    have h2Y3 : 2 ∣ Y ^ 3 := by omega
    have h2Y : 2 ∣ Y := Nat.prime_two.dvd_of_dvd_pow h2Y3
    have h8Y3 : 8 ∣ Y ^ 3 := by simpa using pow_dvd_pow_of_dvd h2Y 3
    omega
  have hY3odd : Y ^ 3 % 2 = 1 := by
    obtain ⟨k, rfl⟩ := h2X
    have : (2 * k) ^ 2 + 1 = 2 * (2 * k ^ 2) + 1 := by ring
    omega
  let m : ℕ := Y ^ 3 / 2
  have hm : 2 * m + 1 = X ^ 2 + 1 := by omega
  let α : GaussianInt := ⟨(X : ℤ), 1⟩
  let β : GaussianInt := ⟨(X : ℤ), -1⟩
  have hmul : α * β = ((Y : ℤ) : GaussianInt) ^ 3 := by
    have hEqZ : (X : ℤ) ^ 2 + 1 = (Y : ℤ) ^ 3 := by exact_mod_cast hEq
    have hY3 : ((Y : ℤ) : GaussianInt) ^ 3 = ⟨(Y : ℤ) ^ 3, 0⟩ := by
      rw [← Int.cast_pow]
      rfl
    rw [hY3]
    ext
    · simp [α, β]
      linarith
    · simp [α, β]
  have hcop : IsCoprime α β := by
    refine ⟨⟨(X : ℤ), (m : ℤ) - 1⟩, ⟨0, -(m : ℤ)⟩, ?_⟩
    have hmZ : 2 * (m : ℤ) + 1 = (X : ℤ) ^ 2 + 1 := by exact_mod_cast hm
    ext
    · simp [α, β]
      linarith
    · simp [α, β]
      ring
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  have hgcd : IsUnit (gcd α β) := by
    obtain ⟨r, s, hrs⟩ := hcop
    refine isUnit_of_dvd_one ?_
    rw [← hrs]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left α β) r)
      (dvd_mul_of_dvd_right (gcd_dvd_right α β) s)
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hgcd hmul
  have hu_norm : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    have habs : (Zsqrtd.norm (u : GaussianInt)).natAbs = 1 :=
      Zsqrtd.norm_eq_one_iff.mpr u.isUnit
    have hndef : Zsqrtd.norm (u : GaussianInt) =
        (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 := by
      simp [Zsqrtd.norm_def]
      ring
    have hnn : 0 ≤ (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 := by positivity
    rw [hndef] at habs
    omega
  have hu_ab : (u : GaussianInt).re * (u : GaussianInt).im = 0 := by
    by_contra hne
    have hre : (u : GaussianInt).re ≠ 0 := left_ne_zero_of_mul hne
    have him : (u : GaussianInt).im ≠ 0 := right_ne_zero_of_mul hne
    have hre2 : 0 < (u : GaussianInt).re ^ 2 := sq_pos_of_ne_zero hre
    have him2 : 0 < (u : GaussianInt).im ^ 2 := sq_pos_of_ne_zero him
    omega
  let v : GaussianInt := ⟨(u : GaussianInt).re, -(u : GaussianInt).im⟩
  have hv3 : v ^ 3 = (u : GaussianInt) := by
    ext
    · simp [v, pow_succ]
      linear_combination (u : GaussianInt).re * hu_norm - 4 * (u : GaussianInt).im * hu_ab
    · simp [v, pow_succ]
      linear_combination (u : GaussianInt).im * hu_norm - 4 * (u : GaussianInt).re * hu_ab
  let w : GaussianInt := z * v
  have hw3 : w ^ 3 = α := by
    calc
      w ^ 3 = z ^ 3 * v ^ 3 := by ring
      _ = z ^ 3 * (u : GaussianInt) := by rw [hv3]
      _ = α := hu
  have hre : (X : ℤ) = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
    have := congr_arg Zsqrtd.re hw3
    simp [α, pow_succ] at this
    linarith
  have him : 1 = w.im * (3 * w.re ^ 2 - w.im ^ 2) := by
    have := congr_arg Zsqrtd.im hw3
    simp [α, pow_succ] at this
    linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one him.symm with hb | hb
  · rw [hb] at him
    omega
  · rw [hb] at him
    have hre0 : w.re = 0 := by nlinarith
    rw [hre0] at hre
    omega

private lemma prime_mod_four_of_dvd_sq_add_one {X p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ X ^ 2 + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(X : ZMod p), ?_⟩
    have h0 : ((X ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    have h1 : (X : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    simpa [pow_two] using h1.symm
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  omega

private def isSqBin (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo > hi then false
    else
      let mid := (lo + hi) / 2
      let m2 := mid * mid
      if m2 == q then true
      else if m2 < q then isSqBin q fuel (mid + 1) hi
      else if mid == 0 then false
      else isSqBin q fuel lo (mid - 1)

private lemma isSqBin_sound (q X fuel lo hi : ℕ) (hlo : lo ≤ X) (hhi : X ≤ hi)
    (hX : X * X = q) (hfuel : hi - lo + 1 < 2 ^ fuel) : isSqBin q fuel lo hi = true := by
  induction fuel generalizing lo hi with
  | zero =>
    simp at hfuel
  | succ fuel ih =>
    unfold isSqBin
    have hnotgt : ¬ (lo > hi) := by omega
    rw [if_neg hnotgt]
    dsimp only
    set mid := (lo + hi) / 2
    by_cases heq : mid * mid = q
    · simp [heq]
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      by_cases hlt : mid * mid < q
      · rw [if_pos hlt]
        have hmidX : mid < X := by nlinarith
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        exact ih (mid + 1) hi (by omega) hhi (by omega)
      · rw [if_neg hlt]
        have hXmid : X < mid := by
          by_contra! hle
          have : mid * mid ≤ X * X := Nat.mul_le_mul hle hle
          omega
        have hmid0 : mid ≠ 0 := by omega
        simp only [hmid0, ↓reduceIte]
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        exact ih lo (mid - 1) hlo (by omega) (by omega)

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private def hasSmallSinglePrime (n : ℕ) : Bool :=
  smallPrimes.any fun p => n % p == 0 && n % (p * p) != 0

private lemma hasSmallSinglePrime_sound {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) :
    hasSmallSinglePrime n = false := by
  by_contra hne
  have htrue : hasSmallSinglePrime n = true := by
    cases h : hasSmallSinglePrime n <;> simp_all
  unfold hasSmallSinglePrime at htrue
  rw [List.any_eq_true] at htrue
  obtain ⟨p, hpMem, hcond⟩ := htrue
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
  have hpPrime : p.Prime := smallPrimes_prime p hpMem
  have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hcond.1
  have hp2dvd : p ^ 2 ∣ n := hf p (hpPrime.mem_primeFactors hpdvd hn.ne')
  have hpp : p * p ∣ n := by simpa [pow_two] using hp2dvd
  exact hcond.2 (Nat.mod_eq_zero_of_dvd hpp)

private def notSqCubeLoop (n : ℕ) : ℕ → Bool
  | 0 => true
  | A + 1 =>
    let a := A + 1
    let a3 := a * a * a
    let ok := if n % a3 == 0 then !isSqBin (n / a3) 12 0 1000 else true
    ok && notSqCubeLoop n A

private lemma notSqCubeLoop_sound {n A X : ℕ} (hA1 : 1 ≤ A) (hX : X ≤ 1000)
    (heq : n = A ^ 3 * X ^ 2) : ∀ M : ℕ, A ≤ M → notSqCubeLoop n M = false := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ m ih =>
    intro hle
    unfold notSqCubeLoop
    dsimp only
    by_cases hAm : A = m + 1
    · rw [← hAm]
      have ha3 : (A * A * A) = A ^ 3 := by ring
      have hdiv : n % (A * A * A) = 0 := by
        rw [heq, ha3]
        exact Nat.mul_mod_right _ _
      have hq : n / (A * A * A) = X * X := by
        rw [heq, ha3, Nat.mul_div_cancel_left _ (pow_pos (by omega) 3), pow_two]
      have hsq : isSqBin (n / (A * A * A)) 12 0 1000 = true := by
        rw [hq]
        exact isSqBin_sound (X * X) X 12 0 1000 (Nat.zero_le X) hX rfl (by decide)
      simp [hdiv, hsq]
    · rw [ih (by omega), Bool.and_false]

private def checkNotTwoFull (n : ℕ) : Bool :=
  hasSmallSinglePrime n || notSqCubeLoop n 100

private lemma checkNotTwoFull_sound {n : ℕ} (hn : 0 < n) (hle : n ≤ 1000000)
    (hf : Nat.Full 2 n) : checkNotTwoFull n = false := by
  unfold checkNotTwoFull
  rw [hasSmallSinglePrime_sound hn hf, Bool.false_or]
  obtain ⟨A, X, hA, hX, _, heq⟩ := two_full_square_cube_decomp hn hf
  have hA3 : A ^ 3 ≤ n := by
    rw [heq]
    exact Nat.le_mul_of_pos_right _ (pow_pos hX 2)
  have hX2 : X ^ 2 ≤ n := by
    rw [heq]
    exact Nat.le_mul_of_pos_left _ (pow_pos hA 3)
  have hAle : A ≤ 100 := by
    by_contra! hgt
    have : 101 ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hgt 3
    omega
  have hXle : X ≤ 1000 := by
    by_contra! hgt
    have : 1001 ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hgt 2
    omega
  exact notSqCubeLoop_sound hA hXle heq 100 hAle

private def checkA (lim b4c5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, a =>
    let v := a * a * a * b4c5
    if v > lim then true
    else
      let ok := if v ≤ 1 then true else checkNotTwoFull (v - 1)
      ok && checkA lim b4c5 fuel (a + 1)

private lemma checkA_sound (lim b4c5 fuel a0 : ℕ) (h : checkA lim b4c5 fuel a0 = true)
    (a : ℕ) (ha1 : a0 ≤ a) (ha2 : a < a0 + fuel) (hv1 : 2 ≤ a ^ 3 * b4c5)
    (hv2 : a ^ 3 * b4c5 ≤ lim) : checkNotTwoFull (a ^ 3 * b4c5 - 1) = true := by
  induction fuel generalizing a0 with
  | zero => omega
  | succ fuel ih =>
    unfold checkA at h
    dsimp only at h
    have hv0 : a0 * a0 * a0 * b4c5 ≤ a ^ 3 * b4c5 := by
      have hp : a0 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha1 3
      have ha03 : a0 * a0 * a0 = a0 ^ 3 := by ring
      rw [ha03]
      exact Nat.mul_le_mul_right b4c5 hp
    have hnotgt : ¬ (a0 * a0 * a0 * b4c5 > lim) := by omega
    rw [if_neg hnotgt, Bool.and_eq_true] at h
    by_cases heq : a = a0
    · subst heq
      have ha3 : a * a * a * b4c5 = a ^ 3 * b4c5 := by ring
      have h1 := h.1
      rw [ha3, if_neg (by omega)] at h1
      exact h1
    · exact ih (a0 + 1) h.2 (by omega) (by omega)

private def checkB (lim c5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, b =>
    let b4c5 := b * b * b * b * c5
    if b4c5 > lim then true
    else checkA lim b4c5 100 1 && checkB lim c5 fuel (b + 1)

private lemma checkB_sound (lim c5 fuel b0 : ℕ) (h : checkB lim c5 fuel b0 = true)
    (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 100) (hb1 : b0 ≤ b) (hb2 : b < b0 + fuel)
    (hv1 : 2 ≤ a ^ 3 * b ^ 4 * c5) (hv2 : a ^ 3 * b ^ 4 * c5 ≤ lim) :
    checkNotTwoFull (a ^ 3 * b ^ 4 * c5 - 1) = true := by
  induction fuel generalizing b0 with
  | zero => omega
  | succ fuel ih =>
    unfold checkB at h
    dsimp only at h
    have hb0le : b0 * b0 * b0 * b0 * c5 ≤ a ^ 3 * b ^ 4 * c5 := by
      have hp : b0 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb1 4
      have hb04 : b0 * b0 * b0 * b0 = b0 ^ 4 := by ring
      rw [hb04]
      calc
        b0 ^ 4 * c5 ≤ b ^ 4 * c5 := Nat.mul_le_mul_right c5 hp
        _ = 1 * b ^ 4 * c5 := by ring
        _ ≤ a ^ 3 * b ^ 4 * c5 := by
          have ha3 : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a (by omega)
          exact Nat.mul_le_mul_right c5 (Nat.mul_le_mul_right (b ^ 4) ha3)
    have hnotgt : ¬ (b0 * b0 * b0 * b0 * c5 > lim) := by omega
    rw [if_neg hnotgt, Bool.and_eq_true] at h
    by_cases heq : b = b0
    · subst heq
      have hassoc : a ^ 3 * (b * b * b * b * c5) = a ^ 3 * b ^ 4 * c5 := by ring
      have hres := checkA_sound lim (b * b * b * b * c5) 100 1 h.1 a ha1 (by omega)
        (by rw [hassoc]; exact hv1) (by rw [hassoc]; exact hv2)
      rwa [hassoc] at hres
    · exact ih (b0 + 1) h.2 (by omega) (by omega)

private def checkC (lim : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, c =>
    let c5 := c * c * c * c * c
    if c5 > lim then true
    else checkB lim c5 31 1 && checkC lim fuel (c + 1)

private lemma checkC_sound (lim fuel c0 : ℕ) (h : checkC lim fuel c0 = true)
    (a b c : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 100) (hb1 : 1 ≤ b) (hb2 : b ≤ 31)
    (hc1 : c0 ≤ c) (hc2 : c < c0 + fuel)
    (hv1 : 2 ≤ a ^ 3 * b ^ 4 * c ^ 5) (hv2 : a ^ 3 * b ^ 4 * c ^ 5 ≤ lim) :
    checkNotTwoFull (a ^ 3 * b ^ 4 * c ^ 5 - 1) = true := by
  induction fuel generalizing c0 with
  | zero => omega
  | succ fuel ih =>
    unfold checkC at h
    dsimp only at h
    have hc0le : c0 * c0 * c0 * c0 * c0 ≤ a ^ 3 * b ^ 4 * c ^ 5 := by
      have hp : c0 ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hc1 5
      have hc05 : c0 * c0 * c0 * c0 * c0 = c0 ^ 5 := by ring
      rw [hc05]
      calc
        c0 ^ 5 ≤ c ^ 5 := hp
        _ = 1 * c ^ 5 := by ring
        _ ≤ (a ^ 3 * b ^ 4) * c ^ 5 := by
          have hab : 1 ≤ a ^ 3 * b ^ 4 :=
            Nat.mul_pos (pow_pos (by omega) 3) (pow_pos (by omega) 4)
          exact Nat.mul_le_mul_right (c ^ 5) hab
    have hnotgt : ¬ (c0 * c0 * c0 * c0 * c0 > lim) := by omega
    rw [if_neg hnotgt, Bool.and_eq_true] at h
    by_cases heq : c = c0
    · subst heq
      have hc5 : c * c * c * c * c = c ^ 5 := by ring
      have hres := checkB_sound lim (c * c * c * c * c) 31 1 h.1 a b ha1 ha2 hb1 (by omega)
        (by rw [hc5]; exact hv1) (by rw [hc5]; exact hv2)
      rwa [hc5] at hres
    · exact ih (c0 + 1) h.2 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checkC_1e6 : checkC 1000001 15 1 = true := by
  decide +kernel

/-- Unconditional kernel-verified exclusion of every consecutive `(2, 3)`-full pair `(n, n + 1)`
with `0 < n ≤ 1000000`. -/
theorem no_small_squarefull_cubefull :
    ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 1000000 ∧ Nat.Full 2 n ∧ Nat.Full 3 (n + 1) := by
  rintro ⟨n, hn, hle, hf2, hf3⟩
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := three_full_abc_decomp (show 0 < n + 1 by omega) hf3
  have ha3 : a ^ 3 ≤ n + 1 := by
    rw [heq]
    exact (Nat.le_mul_of_pos_right _ (pow_pos hb 4)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hc 5))
  have hb4 : b ^ 4 ≤ n + 1 := by
    rw [heq, mul_comm (a ^ 3)]
    exact (Nat.le_mul_of_pos_right _ (pow_pos ha 3)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hc 5))
  have hc5 : c ^ 5 ≤ n + 1 := by
    rw [heq]
    exact Nat.le_mul_of_pos_left _ (mul_pos (pow_pos ha 3) (pow_pos hb 4))
  have ha_le : a ≤ 100 := by
    by_contra! hgt
    have : 101 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hgt 3
    omega
  have hb_le : b ≤ 31 := by
    by_contra! hgt
    have : 32 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hgt 4
    omega
  have hc_le : c ≤ 15 := by
    by_contra! hgt
    have : 16 ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hgt 5
    omega
  have htrue : checkNotTwoFull (a ^ 3 * b ^ 4 * c ^ 5 - 1) = true :=
    checkC_sound 1000001 15 1 checkC_1e6 a b c ha ha_le hb hb_le hc (by omega)
      (by omega) (by omega)
  have hsub : a ^ 3 * b ^ 4 * c ^ 5 - 1 = n := by omega
  rw [hsub, checkNotTwoFull_sound hn hle hf2] at htrue
  exact Bool.false_ne_true htrue

private lemma mod16_and_A_mod8 {n A X : ℕ} (hn : 0 < n) (heq : n = A ^ 3 * X ^ 2)
    (hf2 : Nat.Full 2 n) (hf3 : Nat.Full 3 (n + 1)) :
    (2 * n + 1) % 8 = 1 ∨ ((2 * n + 1) % 16 = 15 ∧ A % 8 = 7) := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, hk⟩ := hf2 2 (Nat.prime_two.mem_primeFactors h2 hn.ne')
    left
    omega
  · have h2' : 2 ∣ n + 1 := by omega
    obtain ⟨k, hk⟩ := hf3 2 (Nat.prime_two.mem_primeFactors h2' (Nat.succ_ne_zero n))
    right
    refine ⟨by omega, ?_⟩
    have hn8 : n % 8 = 7 := by omega
    have hXodd : X % 2 = 1 := by
      by_contra heven
      have hX2 : 2 ∣ X := by omega
      obtain ⟨t, rfl⟩ := hX2
      have : A ^ 3 * (2 * t) ^ 2 = 2 * (2 * A ^ 3 * t ^ 2) := by ring
      omega
    have hX2_8 : X ^ 2 % 8 = 1 := by
      have hx : X = 2 * (X / 2) + 1 := by omega
      have hq : X ^ 2 = 4 * ((X / 2) * (X / 2 + 1)) + 1 := by
        calc
          X ^ 2 = (2 * (X / 2) + 1) ^ 2 := by rw [← hx]
          _ = 4 * ((X / 2) * (X / 2 + 1)) + 1 := by ring
      have hev : 2 ∣ (X / 2) * (X / 2 + 1) := by
        by_cases hm : (X / 2) % 2 = 0
        · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hm) _
        · exact dvd_mul_of_dvd_right ⟨(X / 2 + 1) / 2, by omega⟩ _
      obtain ⟨t, ht⟩ := hev
      omega
    have hA3_8 : A ^ 3 % 8 = 7 := by
      have hmul : (A ^ 3 * X ^ 2) % 8 = ((A ^ 3 % 8) * (X ^ 2 % 8)) % 8 := Nat.mul_mod _ _ _
      rw [← heq, hn8, hX2_8, mul_one] at hmul
      omega
    have hAmod : A ^ 3 % 8 = (A % 8) ^ 3 % 8 := Nat.pow_mod A 3 8
    have hr : A % 8 < 8 := Nat.mod_lt A (by decide)
    set r := A % 8
    interval_cases r <;> omega

private lemma mod54_of_mixed_full {n : ℕ} (hn : 0 < n)
    (hf2 : Nat.Full 2 n) (hf3 : Nat.Full 3 (n + 1)) :
    3 ∣ (2 * n + 1) ∨ (2 * n + 1) % 18 = 1 ∨ (2 * n + 1) % 54 = 53 := by
  have h3prime : Nat.Prime 3 := by decide
  by_cases h3n : 3 ∣ n
  · obtain ⟨k, hk⟩ := hf2 3 (h3prime.mem_primeFactors h3n hn.ne')
    right
    left
    omega
  · by_cases h3n1 : 3 ∣ n + 1
    · obtain ⟨k, hk⟩ := hf3 3 (h3prime.mem_primeFactors h3n1 (Nat.succ_ne_zero n))
      right
      right
      omega
    · left
      rw [Nat.dvd_iff_mod_eq_zero] at h3n h3n1
      exact ⟨2 * (n / 3) + 1, by omega⟩

/-- Converse certifying losslessness: every solution to Erdős Problem 366 yields a witness
to `H2` satisfying the Pell equation and all unconditional local, Lebesgue, quadratic-reciprocity,
and `10^6` lower-bound obstructions. -/
theorem pell_of_erdos_366 (h : type_of% @Erdos366.erdos_366) : H2 := by
  obtain ⟨n, hn, hf2, hf3⟩ := h
  have hgt : 1000000 < n := by
    by_contra! hle
    exact no_small_squarefull_cubefull ⟨n, hn, hle, hf2, hf3⟩
  obtain ⟨A, X, hA, hX, hsfA, hEqA⟩ := two_full_square_cube_decomp hn hf2
  obtain ⟨B, Y, hB, hY, hsfB, hEqB, hf2B⟩ :=
    three_full_square_cube_decomp (show 0 < n + 1 by omega) hf3
  have hAdvd : A ∣ n := by
    rw [hEqA]
    exact ⟨A ^ 2 * X ^ 2, by ring⟩
  have hBdvd : B ∣ n + 1 := by
    rw [hEqB]
    exact ⟨B ^ 2 * Y ^ 2, by ring⟩
  have hcop_n : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hcop : Nat.Coprime A B :=
    Nat.Coprime.coprime_dvd_left hAdvd (Nat.Coprime.coprime_dvd_right hBdvd hcop_n)
  have hgap : B ^ 3 * Y ^ 2 = A ^ 3 * X ^ 2 + 1 := by omega
  have hab1 : 1 < A * B := by
    have hab0 : 0 < A * B := mul_pos hA hB
    by_contra hle
    have hab_eq : A * B = 1 := by omega
    have hA1 : A = 1 := by nlinarith
    have hB1 : B = 1 := by nlinarith
    rw [hA1, hB1] at hgap
    simp only [one_pow, one_mul] at hgap
    have hXY : X < Y := by nlinarith
    have hXY1 : X + 1 ≤ Y := by omega
    have hsq : (X + 1) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY1 2
    nlinarith
  have hleb : A = 1 → ∀ k : ℕ, Y ≠ k ^ 3 := by
    intro hA1 k hYk
    have hEqC : X ^ 2 + 1 = (B * k ^ 2) ^ 3 := by
      calc
        X ^ 2 + 1 = A ^ 3 * X ^ 2 + 1 := by rw [hA1]; ring
        _ = B ^ 3 * Y ^ 2 := hgap.symm
        _ = B ^ 3 * (k ^ 3) ^ 2 := by rw [hYk]
        _ = (B * k ^ 2) ^ 3 := by ring
    exact lebesgue_sq_add_one_ne_cube X (B * k ^ 2) hX hEqC
  have hqr : A = 1 → ∀ p ∈ (B * Y).primeFactors, p % 4 = 1 := by
    intro hA1 p hp
    obtain ⟨hpPrime, hpBY, _⟩ := Nat.mem_primeFactors.mp hp
    have hpX2 : p ∣ X ^ 2 + 1 := by
      have h1 : B * Y ∣ B ^ 3 * Y ^ 2 := ⟨B ^ 2 * Y, by ring⟩
      have h2 : B ^ 3 * Y ^ 2 = X ^ 2 + 1 := by
        rw [hgap, hA1]
        ring
      rw [← h2]
      exact dvd_trans hpBY h1
    have hpne2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at hpX2
      have h2n1 : 2 ∣ n + 1 := by
        have : n + 1 = X ^ 2 + 1 := by rw [hEqA, hA1]; ring
        rwa [this]
      obtain ⟨k, hk⟩ := hf3 2 (Nat.prime_two.mem_primeFactors h2n1 (Nat.succ_ne_zero n))
      have h4 : (X ^ 2 + 1) % 4 = 0 := by
        have : n + 1 = X ^ 2 + 1 := by rw [hEqA, hA1]; ring
        omega
      have hx : X = 2 * (X / 2) + X % 2 := (Nat.div_add_mod X 2).symm
      have hr : X % 2 = 0 ∨ X % 2 = 1 := by omega
      rcases hr with h0 | h1
      · have : X ^ 2 + 1 = 4 * (X / 2) ^ 2 + 1 := by
          calc
            X ^ 2 + 1 = (2 * (X / 2) + 0) ^ 2 + 1 := by rw [← h0, ← hx]
            _ = 4 * (X / 2) ^ 2 + 1 := by ring
        omega
      · have : X ^ 2 + 1 = 4 * ((X / 2) ^ 2 + X / 2) + 2 := by
          calc
            X ^ 2 + 1 = (2 * (X / 2) + 1) ^ 2 + 1 := by rw [← h1, ← hx]
            _ = 4 * ((X / 2) ^ 2 + X / 2) + 2 := by ring
        omega
    exact prime_mod_four_of_dvd_sq_add_one hpPrime hpne2 hpX2
  have hncube : ∀ u v : ℕ, X = u ^ 3 → Y ≠ v ^ 3 := by
    intro u v hXu hYv
    have hu_pos : 0 < A * u ^ 2 := by
      have hu0 : 0 < u := by
        by_contra! h0
        have : u = 0 := by omega
        simp [this] at hXu
        omega
      exact mul_pos hA (pow_pos hu0 2)
    have hcu : (A * u ^ 2) ^ 3 + 1 = (B * v ^ 2) ^ 3 := by
      calc
        (A * u ^ 2) ^ 3 + 1 = A ^ 3 * (u ^ 3) ^ 2 + 1 := by ring
        _ = A ^ 3 * X ^ 2 + 1 := by rw [← hXu]
        _ = B ^ 3 * Y ^ 2 := hgap.symm
        _ = B ^ 3 * (v ^ 3) ^ 2 := by rw [hYv]
        _ = (B * v ^ 2) ^ 3 := by ring
    have hlt : A * u ^ 2 < B * v ^ 2 := by
      by_contra! hge
      have := Nat.pow_le_pow_left hge 3
      omega
    have hle : A * u ^ 2 + 1 ≤ B * v ^ 2 := by omega
    have hpow : (A * u ^ 2 + 1) ^ 3 ≤ (B * v ^ 2) ^ 3 := Nat.pow_le_pow_left hle 3
    have hexp : (A * u ^ 2 + 1) ^ 3 =
        (A * u ^ 2) ^ 3 + 3 * (A * u ^ 2) ^ 2 + 3 * (A * u ^ 2) + 1 := by ring
    nlinarith
  have hmod16 := mod16_and_A_mod8 hn hEqA hf2 hf3
  rw [hEqA, ← mul_assoc] at hmod16
  have hmod54 := mod54_of_mixed_full hn hf2 hf3
  rw [hEqA, ← mul_assoc] at hmod54
  refine ⟨A, B, X, Y, 2 * A ^ 3 * X ^ 2 + 1, hA, hB, hX, hY, hsfA, hsfB, hcop, hab1,
    hEqA ▸ hgt, ?_, rfl, hf2B, hmod16, hmod54, hleb, hqr, hncube⟩
  calc
    (2 * A ^ 3 * X ^ 2 + 1) ^ 2
        = 4 * (A ^ 3 * X ^ 2) * (A ^ 3 * X ^ 2 + 1) + 1 := by ring
    _ = 4 * (A ^ 3 * X ^ 2) * (B ^ 3 * Y ^ 2) + 1 := by rw [← hgap]
    _ = (A * B) * (2 * A * B * X * Y) ^ 2 + 1 := by ring

/-- Real quadratic norm-1 unit interpretation: every witness to `H2` yields a nontrivial
norm-1 unit `u = W + (2 * A * B * X * Y) * √D` in the quadratic order `ℤ[√D]` over the
squarefree non-square discriminant `D = A * B > 1`. -/
theorem pell_unit_of_h2 :
    H2 → ∃ D : ℕ, 1 < D ∧ Squarefree D ∧
      ∃ u : Zsqrtd (D : ℤ), Zsqrtd.norm u = 1 ∧ IsUnit u ∧
        1 < u.re ∧ 0 < u.im ∧ (2 * (D : ℤ) ∣ u.im) := by
  rintro ⟨A, B, X, Y, W, hA, hB, hX, hY, hsfA, hsfB, hcop, hab1, _, hpell, hW, _, _, _, _, _, _⟩
  have hsfD : Squarefree (A * B) := Nat.squarefree_mul_iff.mpr ⟨hcop, hsfA, hsfB⟩
  let u : Zsqrtd ((A * B : ℕ) : ℤ) := ⟨(W : ℤ), (2 * A * B * X * Y : ℕ)⟩
  have hnorm : Zsqrtd.norm u = 1 := by
    have hpZ : (W : ℤ) ^ 2 = ((A * B : ℕ) : ℤ) * ((2 * A * B * X * Y : ℕ) : ℤ) ^ 2 + 1 := by
      exact_mod_cast hpell
    simp only [u, Zsqrtd.norm_def]
    linarith
  have hunit : IsUnit u := Zsqrtd.norm_eq_one_iff.mp (by rw [hnorm]; rfl)
  have hWgt : 1 < W := by
    have : 0 < A ^ 3 * X ^ 2 := by positivity
    nlinarith
  have hVpos : 0 < 2 * A * B * X * Y := by positivity
  refine ⟨A * B, hab1, hsfD, u, hnorm, hunit,
    by dsimp [u]; exact_mod_cast hWgt, by dsimp [u]; exact_mod_cast hVpos, ?_⟩
  refine ⟨((X * Y : ℕ) : ℤ), ?_⟩
  dsimp [u]
  ring

end Details

theorem main : H1 → H2 → type_of% @Erdos366.erdos_366 := by
  rintro hFull ⟨A, B, X, Y, W, hA, hB, hX, hY, _, _, _, _, _, hpell, hW, hf2B, _, _, _, _, _⟩
  rw [hW] at hpell
  have hpos : 0 < 4 * (A ^ 3 * X ^ 2) := by positivity
  have hmul : 4 * (A ^ 3 * X ^ 2) * (A ^ 3 * X ^ 2 + 1) =
      4 * (A ^ 3 * X ^ 2) * (B ^ 3 * Y ^ 2) := by
    have hlhs : (2 * A ^ 3 * X ^ 2 + 1) ^ 2 =
        4 * (A ^ 3 * X ^ 2) * (A ^ 3 * X ^ 2 + 1) + 1 := by ring
    have hrhs : (A * B) * (2 * A * B * X * Y) ^ 2 =
        4 * (A ^ 3 * X ^ 2) * (B ^ 3 * Y ^ 2) := by ring
    linarith
  have heq : A ^ 3 * X ^ 2 + 1 = B ^ 3 * Y ^ 2 := Nat.eq_of_mul_eq_mul_left hpos hmul
  obtain ⟨hf2A, hf3B⟩ := hFull A B X Y hA hB hX hY hf2B
  refine ⟨A ^ 3 * X ^ 2, by positivity, hf2A, ?_⟩
  rw [heq]
  exact hf3B

end OMA.R_Erdos366_erdos_366_R3
