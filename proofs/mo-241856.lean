import OMAStatements.S_mo_241856

/-!
# Proof of `mo-241856` (Ramanujan's Most Beautiful Identity)

We prove `OMA.S_mo_241856.main`:
  `∑' n, p(5n+4) q^n = 5 * (q^5; q^5)_∞^5 / (q; q)_∞^6`  for all `q : ℂ` with `‖q‖ < 1`.

Method (Hirschhorn's elementary 5-dissection proof, completely algebraic in `PowerSeries ℤ/ℂ`
until final evaluation at `q ∈ ℂ`):
1. Cauchy's denominator-free finite Jacobi triple product (`qBinom` induction) + formal derivative
   at `Z = 1` gives Jacobi's cube identity `E(X)^3 = ∑_{m ≥ 0} (-1)^m (2m + 1) X^(m(m+1)/2)`
   for `E = PowerSeries.pentagonalSeries ℤ`.
2. Splitting `E = A - X * B - X^2 * C'` into residue classes mod 5 (with `B = E(X^25)`) and
   extracting the `2 mod 5` slice of `E^3` yields `3 X^2 A (B^2 - A C') = 0`, hence `A C' = B^2`.
3. Taking the 5th-root-of-unity norm `∏_{k=0}^4 E(ζ^k X)` gives `E(X^25) * E(X) * H = E(X^5)^6`,
   and multiplying by `P(X) = E(X)⁻¹` and extracting `coeff (5n+4)` yields the exact formal
   power series identity `(∑ p(5n+4) X^n) * E(X)^6 = 5 * E(X^5)^5`.
4. Absolute convergence of `∑ p(n) q^n` and `∏' (1 - q^(n+1))` for `‖q‖ < 1` transfers the
   power-series identity directly to `ℂ` via Cauchy product.
-/

namespace MO241856Proof

open Finset Filter Topology PowerSeries

/-! ### Part 1: Denominator-Free Finite Jacobi Triple Product & Jacobi's Cube Identity -/

private noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | M + 1, r + 1 => qBinom M (r + 1) + Polynomial.X ^ (M - r) * qBinom M r

private lemma qBinom_zero (M : ℕ) : qBinom M 0 = 1 := by cases M <;> rfl

private lemma qBinom_gt : ∀ {M r : ℕ}, M < r → qBinom M r = 0
  | 0, r + 1, _ => rfl
  | M + 1, r + 1, h => by
    simp only [qBinom, qBinom_gt (show M < r + 1 by omega), qBinom_gt (show M < r by omega),
      mul_zero, add_zero]

private lemma qBinom_self : ∀ M : ℕ, qBinom M M = 1
  | 0 => rfl
  | M + 1 => by
    simp only [qBinom, qBinom_gt (show M < M + 1 by omega), Nat.sub_self, pow_zero, one_mul,
      zero_add, qBinom_self M]

private lemma qBinom_succ_right (M r : ℕ) :
    qBinom (M + 1) (r + 1) = qBinom M (r + 1) + Polynomial.X ^ (M - r) * qBinom M r := rfl

private lemma qBinom_succ_left : ∀ (M r : ℕ),
    qBinom (M + 1) (r + 1) = Polynomial.X ^ (r + 1) * qBinom M (r + 1) + qBinom M r
  | 0, 0 => by simp [qBinom]
  | 0, r + 1 => by simp [qBinom]
  | M + 1, 0 => by
    have ih := qBinom_succ_left M 0
    simp only [qBinom_succ_right, qBinom_zero, Nat.sub_zero, mul_one] at ih ⊢
    conv_lhs => rw [ih]
    ring
  | M + 1, r + 1 => by
    by_cases hle : r + 1 ≤ M
    · have ih1 := qBinom_succ_left M (r + 1)
      have ih2 := qBinom_succ_left M r
      conv_lhs => rw [qBinom_succ_right (M + 1) (r + 1), ih1, ih2]
      have hpow : (Polynomial.X : Polynomial ℤ) ^ (M + 1 - (r + 1)) * Polynomial.X ^ (r + 1) =
          Polynomial.X ^ (M + 1) := by
        rw [← pow_add, show M + 1 - (r + 1) + (r + 1) = M + 1 by omega]
      have hpow2 : (Polynomial.X : Polynomial ℤ) ^ (r + 2) * Polynomial.X ^ (M - (r + 1)) =
          Polynomial.X ^ (M + 1) := by
        rw [← pow_add, show r + 2 + (M - (r + 1)) = M + 1 by omega]
      calc Polynomial.X ^ (r + 2) * qBinom M (r + 2) + qBinom M (r + 1) +
            Polynomial.X ^ (M + 1 - (r + 1)) * (Polynomial.X ^ (r + 1) * qBinom M (r + 1) + qBinom M r)
          = Polynomial.X ^ (r + 2) * qBinom M (r + 2) +
            (Polynomial.X ^ (M + 1 - (r + 1)) * Polynomial.X ^ (r + 1)) * qBinom M (r + 1) +
            (qBinom M (r + 1) + Polynomial.X ^ (M + 1 - (r + 1)) * qBinom M r) := by ring
        _ = Polynomial.X ^ (r + 2) * qBinom M (r + 2) +
            Polynomial.X ^ (M + 1) * qBinom M (r + 1) +
            qBinom (M + 1) (r + 1) := by
              rw [hpow, show M + 1 - (r + 1) = M - r by omega, ← qBinom_succ_right]
        _ = Polynomial.X ^ (r + 2) * (qBinom M (r + 2) + Polynomial.X ^ (M - (r + 1)) * qBinom M (r + 1)) +
            qBinom (M + 1) (r + 1) := by rw [mul_add, ← mul_assoc, hpow2]
        _ = Polynomial.X ^ (r + 2) * qBinom (M + 1) (r + 2) + qBinom (M + 1) (r + 1) := by
              rw [← qBinom_succ_right]
    · by_cases heq : r = M
      · subst heq
        rw [qBinom_self (r + 2), qBinom_gt (show r + 1 < r + 2 by omega), qBinom_self (r + 1)]; simp
      · rw [qBinom_gt (by omega), qBinom_gt (by omega), qBinom_gt (by omega)]; simp

private def qPoch {R : Type*} [CommRing R] (m : ℕ) (x : R) : R :=
  ∏ j ∈ Finset.range m, (1 - x ^ (j + 1))

private lemma qPoch_zero {R : Type*} [CommRing R] (x : R) : qPoch 0 x = 1 := rfl

private lemma qPoch_succ {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    qPoch (m + 1) x = qPoch m x * (1 - x ^ (m + 1)) := Finset.prod_range_succ _ m

private noncomputable def evalZ {R : Type*} [CommRing R] (x : R) (p : Polynomial ℤ) : R :=
  Polynomial.eval₂ (Int.castRingHom R) x p

private lemma evalZ_zero {R : Type*} [CommRing R] (x : R) : evalZ x 0 = 0 := by simp [evalZ]
private lemma evalZ_one {R : Type*} [CommRing R] (x : R) : evalZ x 1 = 1 := by simp [evalZ]
private lemma evalZ_X {R : Type*} [CommRing R] (x : R) : evalZ x Polynomial.X = x := by simp [evalZ]
private lemma evalZ_add {R : Type*} [CommRing R] (x : R) (p q : Polynomial ℤ) :
    evalZ x (p + q) = evalZ x p + evalZ x q := by simp [evalZ, Polynomial.eval₂_add]
private lemma evalZ_mul {R : Type*} [CommRing R] (x : R) (p q : Polynomial ℤ) :
    evalZ x (p * q) = evalZ x p * evalZ x q := by simp [evalZ, Polynomial.eval₂_mul]
private lemma evalZ_pow {R : Type*} [CommRing R] (x : R) (p : Polynomial ℤ) (n : ℕ) :
    evalZ x (p ^ n) = (evalZ x p) ^ n := by simp [evalZ, Polynomial.eval₂_pow]

private lemma qPoch_mul_qBinom {R : Type*} [CommRing R] : ∀ (M r : ℕ) (_ : r ≤ M) (x : R),
    qPoch r x * qPoch (M - r) x * evalZ x (qBinom M r) = qPoch M x
  | M, 0, _, x => by simp [qPoch_zero, qBinom_zero, evalZ_one]
  | 0, r + 1, h, _ => by omega
  | M + 1, r + 1, h, x => by
    by_cases hlt : r + 1 ≤ M
    · have ih1 := qPoch_mul_qBinom M (r + 1) hlt x
      have ih2 := qPoch_mul_qBinom M r (by omega) x
      have hsub : M + 1 - (r + 1) = M - r := by omega
      have hsub' : M - r = (M - (r + 1)) + 1 := by omega
      have h1 : qPoch (M - r) x = qPoch (M - (r + 1)) x * (1 - x ^ (M - r)) := by
        conv_lhs => rw [hsub', qPoch_succ]
        rw [← hsub']
      have h2 : qPoch (r + 1) x = qPoch r x * (1 - x ^ (r + 1)) := qPoch_succ r x
      rw [hsub, qBinom_succ_right, evalZ_add, evalZ_mul, evalZ_pow, evalZ_X]
      calc qPoch (r + 1) x * qPoch (M - r) x *
            (evalZ x (qBinom M (r + 1)) + x ^ (M - r) * evalZ x (qBinom M r))
          = qPoch (r + 1) x * qPoch (M - r) x * evalZ x (qBinom M (r + 1)) +
            qPoch (r + 1) x * qPoch (M - r) x * (x ^ (M - r) * evalZ x (qBinom M r)) := by ring
        _ = (qPoch (r + 1) x * qPoch (M - (r + 1)) x * evalZ x (qBinom M (r + 1))) *
              (1 - x ^ (M - r)) +
            (qPoch r x * qPoch (M - r) x * evalZ x (qBinom M r)) *
              (x ^ (M - r) * (1 - x ^ (r + 1))) := by
                conv_lhs => arg 1; rw [h1]
                conv_lhs => arg 2; rw [h2]
                ring
        _ = qPoch M x * (1 - x ^ (M - r)) + qPoch M x * (x ^ (M - r) * (1 - x ^ (r + 1))) := by
              rw [ih1, ih2]
        _ = qPoch M x * (1 - x ^ (M - r) * x ^ (r + 1)) := by ring
        _ = qPoch M x * (1 - x ^ (M + 1)) := by
              rw [← pow_add, show M - r + (r + 1) = M + 1 by omega]
        _ = qPoch (M + 1) x := (qPoch_succ M x).symm
    · have heq : r + 1 = M + 1 := by omega
      rw [heq, Nat.sub_self, qPoch_zero, qBinom_self, evalZ_one]; ring

private def triZ (k : ℤ) : ℕ := (k * (k - 1) / 2).toNat

private lemma triZ_cast (k : ℤ) : (triZ k : ℤ) = k * (k - 1) / 2 := by
  unfold triZ
  have hnn : 0 ≤ k * (k - 1) := by
    by_cases hk : 0 ≤ k
    · by_cases hk0 : k = 0
      · simp [hk0]
      · exact mul_nonneg hk (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))

private lemma triZ_succ_int (k : ℤ) : (triZ (k + 1) : ℤ) = (triZ k : ℤ) + k := by
  rw [triZ_cast, triZ_cast]
  have heq : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by ring
  rw [heq, Int.add_mul_ediv_left _ _ (by norm_num)]

private def sgnZ {R : Type*} [CommRing R] (k : ℤ) : R := if k % 2 = 0 then 1 else -1

private lemma sgnZ_zero {R : Type*} [CommRing R] : sgnZ (0 : ℤ) = (1 : R) := by simp [sgnZ]

private lemma sgnZ_add_one {R : Type*} [CommRing R] (k : ℤ) : sgnZ (k + 1) = -(sgnZ k : R) := by
  unfold sgnZ; have h : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  split_ifs with h1 h2 <;> simp_all

private lemma sgnZ_sub_one {R : Type*} [CommRing R] (k : ℤ) : sgnZ (k - 1) = -(sgnZ k : R) := by
  have h := sgnZ_add_one (R := R) (k - 1); rw [sub_add_cancel] at h; rw [h, neg_neg]

private theorem finite_jtp {R : Type*} [CommRing R] (x z : R) : ∀ (a b : ℕ),
    (∏ m ∈ Finset.range a, (1 - x ^ m * z)) * (∏ m ∈ Finset.range b, (z - x ^ (m + 1))) =
      ∑ j ∈ Finset.range (a + b + 1),
        sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
          x ^ triZ ((j : ℤ) - (b : ℤ)) * z ^ j
  | 0, 0 => by simp [sgnZ_zero, qBinom_zero, evalZ_one, triZ]
  | a + 1, b => by
    have ih := finite_jtp x z a b
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (1 - x ^ a * z), ← mul_assoc, ih]
    let T : ℕ → R := fun j =>
      sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
        x ^ triZ ((j : ℤ) - (b : ℤ)) * z ^ j
    change (∑ j ∈ Finset.range (a + b + 1), T j) * (1 - x ^ a * z) = _
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hS1 : ∑ j ∈ Finset.range (a + b + 1), T j = ∑ j ∈ Finset.range (a + 1 + b + 1), T j := by
      conv_rhs => rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ]
      simp [T, qBinom_gt (show a + b < a + b + 1 by omega), evalZ_zero]
    have hS2 : ∑ j ∈ Finset.range (a + b + 1), T j * (x ^ a * z) =
        ∑ j ∈ Finset.range (a + 1 + b + 1), if j = 0 then 0 else T (j - 1) * (x ^ a * z) := by
      conv_rhs => rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ']
      simp
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    cases j with
    | zero => simp only [↓reduceIte, sub_zero, T, qBinom_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, T]
      rw [show a + 1 + b = (a + b) + 1 by omega, qBinom_succ_right, evalZ_add, evalZ_mul, evalZ_pow,
        evalZ_X]
      have hsgn : sgnZ ((j : ℤ) - (b : ℤ)) = -(sgnZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) : R) := by
        have := sgnZ_sub_one (R := R) (((j + 1 : ℕ) : ℤ) - (b : ℤ))
        have heq : ((j + 1 : ℕ) : ℤ) - (b : ℤ) - 1 = (j : ℤ) - (b : ℤ) := by push_cast; ring
        rwa [heq] at this
      have hjb : j ≤ a + b := by omega
      have hexp : triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) + (a + b - j) = triZ ((j : ℤ) - (b : ℤ)) + a := by
        have h1 := triZ_succ_int ((j : ℤ) - (b : ℤ))
        have heq : ((j + 1 : ℕ) : ℤ) - (b : ℤ) = (j : ℤ) - (b : ℤ) + 1 := by push_cast; ring
        rw [heq]; zify [hjb]; linarith
      have hpow : x ^ (a + b - j) * x ^ triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) =
          x ^ triZ ((j : ℤ) - (b : ℤ)) * x ^ a := by
        rw [← pow_add, ← pow_add, add_comm (a + b - j), hexp]
      rw [hsgn, pow_succ z j]
      calc sgnZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) (j + 1)) *
              x ^ triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * (z ^ j * z) -
            -sgnZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
              x ^ triZ ((j : ℤ) - (b : ℤ)) * z ^ j * (x ^ a * z)
          = sgnZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) (j + 1)) *
              x ^ triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * (z ^ j * z) +
            sgnZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
              (x ^ triZ ((j : ℤ) - (b : ℤ)) * x ^ a) * (z ^ j * z) := by ring
        _ = sgnZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) *
              (evalZ x (qBinom (a + b) (j + 1)) +
                x ^ (a + b - j) * evalZ x (qBinom (a + b) j)) *
              x ^ triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * (z ^ j * z) := by rw [← hpow]; ring
  | a, b + 1 => by
    have ih := finite_jtp x z a b
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    let T : ℕ → R := fun j =>
      sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
        x ^ triZ ((j : ℤ) - (b : ℤ)) * z ^ j
    change (∑ j ∈ Finset.range (a + b + 1), T j) * (z - x ^ (b + 1)) = _
    rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
    have hS1 : ∑ j ∈ Finset.range (a + b + 1), T j * z =
        ∑ j ∈ Finset.range (a + (b + 1) + 1), if j = 0 then 0 else T (j - 1) * z := by
      conv_rhs => rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ']
      simp
    have hS2 : ∑ j ∈ Finset.range (a + b + 1), T j * x ^ (b + 1) =
        ∑ j ∈ Finset.range (a + (b + 1) + 1), T j * x ^ (b + 1) := by
      conv_rhs => rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ]
      simp [T, qBinom_gt (show a + b < a + b + 1 by omega), evalZ_zero]
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    cases j with
    | zero =>
      simp only [↓reduceIte, zero_sub, T, qBinom_zero, evalZ_one, pow_zero, mul_one, Nat.cast_zero]
      have hsgn : sgnZ (-((b + 1 : ℕ) : ℤ)) = -(sgnZ (-(b : ℤ)) : R) := by
        have := sgnZ_sub_one (R := R) (-(b : ℤ))
        have heq : -(b : ℤ) - 1 = -((b + 1 : ℕ) : ℤ) := by push_cast; ring
        rwa [heq] at this
      have hexp : triZ (-((b + 1 : ℕ) : ℤ)) = triZ (-(b : ℤ)) + (b + 1) := by
        have h1 := triZ_succ_int (-((b + 1 : ℕ) : ℤ))
        have heq : -((b + 1 : ℕ) : ℤ) + 1 = -(b : ℤ) := by push_cast; ring
        rw [heq] at h1
        have hcast : (triZ (-((b + 1 : ℕ) : ℤ)) : ℤ) = (triZ (-(b : ℤ)) : ℤ) + ((b + 1 : ℕ) : ℤ) := by
          linarith
        exact_mod_cast hcast
      rw [hsgn, hexp, pow_add]; ring
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, T]
      rw [show a + (b + 1) = (a + b) + 1 by omega, qBinom_succ_left, evalZ_add, evalZ_mul, evalZ_pow,
        evalZ_X]
      have heq1 : ((j + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = (j : ℤ) - (b : ℤ) := by push_cast; ring
      have hsgn2 : sgnZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) = -(sgnZ ((j : ℤ) - (b : ℤ)) : R) := by
        have := sgnZ_add_one (R := R) ((j : ℤ) - (b : ℤ))
        have heq : (j : ℤ) - (b : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) - (b : ℤ) := by push_cast; ring
        rwa [heq] at this
      have hexp2 : triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) + (b + 1) = triZ ((j : ℤ) - (b : ℤ)) + (j + 1) := by
        have h1 := triZ_succ_int ((j : ℤ) - (b : ℤ))
        have heq : (j : ℤ) - (b : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) - (b : ℤ) := by push_cast; ring
        rw [heq] at h1; omega
      have hpow2 : x ^ (j + 1) * x ^ triZ ((j : ℤ) - (b : ℤ)) =
          x ^ triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * x ^ (b + 1) := by
        rw [← pow_add, ← pow_add, add_comm (j + 1), hexp2]
      rw [heq1, hsgn2, pow_succ z j]
      calc sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
              x ^ triZ ((j : ℤ) - (b : ℤ)) * z ^ j * z -
            -sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) (j + 1)) *
              x ^ triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * (z ^ j * z) * x ^ (b + 1)
          = sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
              x ^ triZ ((j : ℤ) - (b : ℤ)) * (z ^ j * z) +
            sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) (j + 1)) *
              (x ^ triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * x ^ (b + 1)) * (z ^ j * z) := by ring
        _ = sgnZ ((j : ℤ) - (b : ℤ)) *
              (x ^ (j + 1) * evalZ x (qBinom (a + b) (j + 1)) +
                evalZ x (qBinom (a + b) j)) *
              x ^ triZ ((j : ℤ) - (b : ℤ)) * (z ^ j * z) := by rw [← hpow2]; ring

/-- Congruence of `qPoch M X` with `PowerSeries.pentagonalSeries ℤ` modulo `X^(d+1)` for `M ≥ d`. -/
private lemma coeff_qPoch_eq_pentagonal (d M : ℕ) (hM : d ≤ M) :
    ∀ n ≤ d, (qPoch M (X : PowerSeries ℤ)).coeff n = (PowerSeries.pentagonalSeries ℤ).coeff n := by
  have hmul_high : ∀ (f : PowerSeries ℤ) (e : ℕ), d < e →
      ∀ n ≤ d, (f * (1 - X ^ e)).coeff n = f.coeff n := by
    intro f e he n hn
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero]
  have hqPoch_stable : ∀ (M₁ M₂ : ℕ), d ≤ M₁ → M₁ ≤ M₂ → ∀ n ≤ d,
      (qPoch M₂ (X : PowerSeries ℤ)).coeff n = (qPoch M₁ (X : PowerSeries ℤ)).coeff n := by
    intro M₁ M₂ h1 h12 n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show M₁ + (t + 1) = (M₁ + t) + 1 by omega, qPoch_succ]
      rw [hmul_high _ (M₁ + t + 1) (by omega) n hn]
      exact ih (by omega)
  intro n hn
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ n
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let K := max M (max d ((s₀.sup id) + 1))
  have hs0_le : s₀ ≤ Finset.range K := fun x hx =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx)
      (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right d _).trans (le_max_right M _))))
  have hK := hs₀ (Finset.range K) hs0_le
  change (qPoch K (X : PowerSeries ℤ)).coeff n = (PowerSeries.pentagonalSeries ℤ).coeff n at hK
  rw [← hK]
  exact (hqPoch_stable M K hM (le_max_left _ _) n hn).symm

/-- **Jacobi's Cube Identity** in `PowerSeries ℤ`:
`((pentagonalSeries ℤ)^3).coeff n = 0` whenever `n % 5 = 2` (in fact `n` is not triangular `m(m+1)/2`). -/
private lemma pentagonal_cube_coeff_eq_zero_of_not_tri (n : ℕ)
    (hnot : ∀ m : ℕ, m * (m + 1) / 2 ≠ n) :
    ((PowerSeries.pentagonalSeries ℤ) ^ 3).coeff n = 0 := by
  let d := n
  let N := 2 * d + 4
  -- Apply `finite_jtp` in `Polynomial (PowerSeries ℤ)` with `x = C X`, `z = Polynomial.X`
  let x : PowerSeries ℤ := PowerSeries.X
  have hjtp := finite_jtp (Polynomial.C x) (Polynomial.X : Polynomial (PowerSeries ℤ)) N N
  -- Peel `m = 0` off the first product: `1 - 1 * Z = 1 - Z`
  have hpeel : (∏ m ∈ Finset.range N, (1 - (Polynomial.C x) ^ m * Polynomial.X)) =
      (1 - Polynomial.X) * ∏ m ∈ Finset.range (N - 1), (1 - (Polynomial.C x) ^ (m + 1) * Polynomial.X) := by
    have hN : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN, Finset.prod_range_succ']
    simp [mul_comm]
  rw [hpeel, mul_assoc] at hjtp
  -- Take formal derivative with respect to `Z = Polynomial.X` and evaluate at `Z = 1`!
  have hderiv := congrArg (fun p => Polynomial.eval (1 : PowerSeries ℤ) (Polynomial.derivative p)) hjtp
  have hLHS : Polynomial.eval (1 : PowerSeries ℤ)
      (Polynomial.derivative ((1 - Polynomial.X) *
        ((∏ m ∈ Finset.range (N - 1), (1 - (Polynomial.C x) ^ (m + 1) * Polynomial.X)) *
          (∏ m ∈ Finset.range N, (Polynomial.X - (Polynomial.C x) ^ (m + 1)))))) =
      - (qPoch (N - 1) x * qPoch N x) := by
    have h0 : Polynomial.eval (1 : PowerSeries ℤ) (1 - Polynomial.X) = 0 := by simp
    have hd0 : Polynomial.derivative (1 - (Polynomial.X : Polynomial (PowerSeries ℤ))) = -1 := by simp
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_mul, hd0, h0, zero_mul, add_zero, Polynomial.eval_neg, Polynomial.eval_one,
      neg_mul, one_mul]
    congr 1
    rw [Polynomial.eval_prod, Polynomial.eval_prod]
    congr 1
    · unfold qPoch
      refine Finset.prod_congr rfl fun m _ => by simp
    · unfold qPoch
      refine Finset.prod_congr rfl fun m _ => by simp
  have hRHS : Polynomial.eval (1 : PowerSeries ℤ)
      (Polynomial.derivative (∑ j ∈ Finset.range (N + N + 1),
        sgnZ ((j : ℤ) - (N : ℤ)) * evalZ (Polynomial.C x) (qBinom (N + N) j) *
          (Polynomial.C x) ^ triZ ((j : ℤ) - (N : ℤ)) * Polynomial.X ^ j)) =
      ∑ j ∈ Finset.range (N + N + 1),
        (j : PowerSeries ℤ) * (sgnZ ((j : ℤ) - (N : ℤ)) * evalZ x (qBinom (N + N) j) *
          x ^ triZ ((j : ℤ) - (N : ℤ))) := by
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have haeval : evalZ (Polynomial.C x) (qBinom (N + N) j) =
        Polynomial.C (evalZ x (qBinom (N + N) j)) := by
      unfold evalZ
      rw [Polynomial.hom_eval₂]
      congr 1
    have hsgnC : (sgnZ ((j : ℤ) - (N : ℤ)) : Polynomial (PowerSeries ℤ)) =
        Polynomial.C (sgnZ ((j : ℤ) - (N : ℤ)) : PowerSeries ℤ) := by
      unfold sgnZ; split_ifs <;> simp
    rw [haeval, hsgnC, ← map_pow, ← map_mul, ← map_mul]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    ring
  rw [hLHS, hRHS] at hderiv
  -- Multiply by `qPoch d x` and extract `coeff n`!
  have hmul := congrArg (fun f => (qPoch d x * f).coeff n) hderiv
  -- Helper: `qPoch M x ≡ qPoch d x (mod X^(d+1))` for `M ≥ d`
  have hmul_high : ∀ (f : PowerSeries ℤ) (e : ℕ), d < e →
      ∀ r ≤ d, (f * (1 - X ^ e)).coeff r = f.coeff r := by
    intro f e he r hr
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero]
  have hqPoch_mul_eq : ∀ (M : ℕ), d ≤ M → ∀ (f : PowerSeries ℤ) (r : ℕ), r ≤ d →
      (f * qPoch M x).coeff r = (f * qPoch d x).coeff r := by
    intro M hM f r hr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hM
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show d + (t + 1) = (d + t) + 1 by omega, qPoch_succ, ← mul_assoc]
      rw [hmul_high _ (d + t + 1) (by omega) r hr]
      exact ih (by omega)
  have hqPoch_const : (qPoch d x).coeff 0 = 1 := by
    have := coeff_qPoch_eq_pentagonal d d le_rfl 0 (Nat.zero_le d)
    simpa [show (0 : ℕ) = pentagonal 0 by rfl, PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0] using this
  -- Inverse congruence: `qPoch d x * evalZ x (qBinom (2*N) j) ≡ 1 (mod X^(d+1))` for `|j - N| ≤ d + 2`
  have hqBinom_inv : ∀ j : ℕ, j ≤ N + N → ((j : ℤ) - (N : ℤ)).natAbs ≤ d + 2 →
      ∀ r ≤ d, (qPoch d x * evalZ x (qBinom (N + N) j)).coeff r = (1 : PowerSeries ℤ).coeff r := by
    intro j hj hdist r hr
    have hle1 : d ≤ j := by omega
    have hle2 : d ≤ N + N - j := by omega
    have hraw := qPoch_mul_qBinom (N + N) j hj x
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have hL : (qPoch d x * (qPoch d x * evalZ x (qBinom (N + N) j))).coeff r =
          (qPoch d x).coeff r := by
        have h1 : (qPoch d x * (qPoch d x * evalZ x (qBinom (N + N) j))).coeff r =
            (qPoch j x * qPoch (N + N - j) x * evalZ x (qBinom (N + N) j)).coeff r := by
          have ha := hqPoch_mul_eq (N + N - j) hle2 (evalZ x (qBinom (N + N) j) * qPoch j x) r hr
          have hb := hqPoch_mul_eq j hle1 (evalZ x (qBinom (N + N) j) * qPoch d x) r hr
          have hc : qPoch d x * (qPoch d x * evalZ x (qBinom (N + N) j)) =
              evalZ x (qBinom (N + N) j) * qPoch d x * qPoch d x := by ring
          have hd : qPoch j x * qPoch (N + N - j) x * evalZ x (qBinom (N + N) j) =
              evalZ x (qBinom (N + N) j) * qPoch j x * qPoch (N + N - j) x := by ring
          have he : evalZ x (qBinom (N + N) j) * qPoch j x * qPoch d x =
              evalZ x (qBinom (N + N) j) * qPoch d x * qPoch j x := by ring
          rw [hc, ← hb, ← he, ← ha, ← hd]
        exact h1.trans ((congrArg (PowerSeries.coeff r) hraw).trans (by
          simpa using hqPoch_mul_eq (N + N) (by omega) 1 r hr))
      set g : PowerSeries ℤ := qPoch d x * evalZ x (qBinom (N + N) j) - 1
      have hzero : (qPoch d x * g).coeff r = 0 := by simp only [g, mul_sub, mul_one, map_sub, hL, sub_self]
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (qPoch d x).coeff a * g.coeff b),
        Finset.sum_range_succ'] at hzero
      have htail : ∑ m ∈ Finset.range r, (qPoch d x).coeff (m + 1) * g.coeff (r - (m + 1)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hih := ih (r - (m + 1)) (by omega) (by omega)
        have hg0 : g.coeff (r - (m + 1)) = 0 := by
          simp only [g, map_sub, hih, sub_self]
        rw [hg0, mul_zero]
      rw [htail, zero_add, Nat.sub_zero, hqPoch_const, one_mul] at hzero
      simp only [g, map_sub, sub_eq_zero] at hzero
      exact hzero
  -- Evaluate LHS of `hmul`: `- ((pentagonalSeries ℤ) ^ 3).coeff n`
  have hLHS_n : (qPoch d x * -(qPoch (N - 1) x * qPoch N x)).coeff n =
      -((PowerSeries.pentagonalSeries ℤ) ^ 3).coeff n := by
    rw [mul_neg, map_neg]
    congr 1
    have h1 : (qPoch d x * (qPoch (N - 1) x * qPoch N x)).coeff n = ((qPoch d x) ^ 3).coeff n := by
      have ha : (qPoch d x * qPoch (N - 1) x * qPoch N x).coeff n =
          (qPoch d x * qPoch (N - 1) x * qPoch d x).coeff n := hqPoch_mul_eq N (by omega) _ n le_rfl
      have hb : (qPoch d x * qPoch d x * qPoch (N - 1) x).coeff n =
          (qPoch d x * qPoch d x * qPoch d x).coeff n := hqPoch_mul_eq (N - 1) (by omega) _ n le_rfl
      have hc : qPoch d x * (qPoch (N - 1) x * qPoch N x) = qPoch d x * qPoch (N - 1) x * qPoch N x := by ring
      have hd : qPoch d x * qPoch (N - 1) x * qPoch d x = qPoch d x * qPoch d x * qPoch (N - 1) x := by ring
      have he : qPoch d x * qPoch d x * qPoch d x = (qPoch d x) ^ 3 := by ring
      rw [hc, ha, hd, hb, he]
    rw [h1]
    -- Replace `qPoch d x` by `pentagonalSeries ℤ` in `coeff n (f^3)`!
    have hmul_congr : ∀ (f₁ f₂ g₁ g₂ : PowerSeries ℤ),
        (∀ r ≤ d, f₁.coeff r = f₂.coeff r) → (∀ r ≤ d, g₁.coeff r = g₂.coeff r) →
        ∀ r ≤ d, (f₁ * g₁).coeff r = (f₂ * g₂).coeff r := by
      intro f₁ f₂ g₁ g₂ hf hg r hr
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hf p.1 (by omega), hg p.2 (by omega)]
    have hsq := hmul_congr _ _ _ _ (coeff_qPoch_eq_pentagonal d d le_rfl) (coeff_qPoch_eq_pentagonal d d le_rfl)
    have hcb := hmul_congr _ _ _ _ hsq (coeff_qPoch_eq_pentagonal d d le_rfl) n le_rfl
    simpa [pow_succ, pow_zero, one_mul] using hcb
  -- Evaluate RHS of `hmul`: EVERY term vanishes since `triZ (j - N) ≠ n` for all `j`!
  have hRHS_0 : (qPoch d x * ∑ j ∈ Finset.range (N + N + 1),
      (j : PowerSeries ℤ) * (sgnZ ((j : ℤ) - (N : ℤ)) * evalZ x (qBinom (N + N) j) *
        x ^ triZ ((j : ℤ) - (N : ℤ)))).coeff n = 0 := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    set r : ℤ := (j : ℤ) - (N : ℤ)
    have hrew : qPoch d x * ((j : PowerSeries ℤ) * (sgnZ r * evalZ x (qBinom (N + N) j) * x ^ triZ r)) =
        PowerSeries.C ((j : ℤ) * (sgnZ r : ℤ)) * (qPoch d x * evalZ x (qBinom (N + N) j)) *
          X ^ triZ r := by
      have hsgnC : (sgnZ r : PowerSeries ℤ) = PowerSeries.C (sgnZ r : ℤ) := by
        unfold sgnZ; split_ifs <;> simp
      have hjC : (j : PowerSeries ℤ) = PowerSeries.C (j : ℤ) := by simp
      rw [hsgnC, hjC, map_mul]; simp only [x]; ring
    rw [hrew, PowerSeries.coeff_mul_X_pow']
    by_cases hle : triZ r ≤ n
    · rw [if_pos hle, PowerSeries.coeff_C_mul]
      have hdist : r.natAbs ≤ d + 2 := by
        have ht := triZ_cast r
        rcases Int.eq_nat_or_neg r with ⟨s, hs | hs⟩
        · rw [hs] at ht hle ⊢
          have htri_le : (s : ℤ) * ((s : ℤ) - 1) / 2 ≤ (d : ℤ) := by
            have : (triZ (s : ℤ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hle
            omega
          have hs_le : s ≤ d + 2 := by
            by_contra hbig; push Not at hbig
            have h1 : (d + 3 : ℤ) * (d + 2) ≤ (s : ℤ) * ((s : ℤ) - 1) := by nlinarith
            have h2 : 2 * ((d : ℤ) + 1) ≤ (d + 3 : ℤ) * (d + 2) := by nlinarith
            omega
          simpa using hs_le
        · rw [hs] at ht hle ⊢
          have htri_le : (s : ℤ) * ((s : ℤ) + 1) / 2 ≤ (d : ℤ) := by
            have heq : (-(s : ℤ)) * (-(s : ℤ) - 1) = (s : ℤ) * ((s : ℤ) + 1) := by ring
            rw [heq] at ht
            have : (triZ (-(s : ℤ)) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hle
            omega
          have hs_le : s ≤ d + 2 := by
            by_contra hbig; push Not at hbig
            have h1 : (d + 3 : ℤ) * (d + 4) ≤ (s : ℤ) * ((s : ℤ) + 1) := by nlinarith
            have h2 : 2 * ((d : ℤ) + 1) ≤ (d + 3 : ℤ) * (d + 4) := by nlinarith
            omega
          simpa using hs_le
      rw [hqBinom_inv j (by omega) hdist (n - triZ r) (by omega), PowerSeries.coeff_one]
      have hne : triZ r ≠ n := by
        intro heq
        rcases Int.eq_nat_or_neg r with ⟨s, hs | hs⟩
        · cases s with
          | zero => exact hnot 0 (by simpa [hs, triZ] using heq)
          | succ s =>
            have htri : triZ ((s + 1 : ℕ) : ℤ) = s * (s + 1) / 2 := by
              have h2 : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
                Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
              have ht := triZ_cast ((s + 1 : ℕ) : ℤ)
              have hprod : ((s + 1 : ℕ) : ℤ) * (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) * ((s : ℤ) + 1) := by
                push_cast; ring
              rw [hprod] at ht
              have hd2 : (2 : ℤ) ∣ (s : ℤ) * ((s : ℤ) + 1) := by
                have := (Nat.even_mul_succ_self s).two_dvd
                exact_mod_cast this
              have h2t : 2 * (triZ ((s + 1 : ℕ) : ℤ) : ℤ) = (s : ℤ) * ((s : ℤ) + 1) := by
                rw [ht]; exact Int.mul_ediv_cancel' hd2
              have h2z : 2 * ((s * (s + 1) / 2 : ℕ) : ℤ) = (s : ℤ) * ((s : ℤ) + 1) := by
                have := congrArg (Nat.cast (R := ℤ)) h2
                simpa using this
              omega
            exact hnot s (by rw [← htri, ← hs]; exact heq)
        · have htri : triZ (-(s : ℤ)) = s * (s + 1) / 2 := by
            have h2 : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
            have ht := triZ_cast (-(s : ℤ))
            have hprod : (-(s : ℤ)) * (-(s : ℤ) - 1) = (s : ℤ) * ((s : ℤ) + 1) := by ring
            rw [hprod] at ht
            have hd2 : (2 : ℤ) ∣ (s : ℤ) * ((s : ℤ) + 1) := by
              have := (Nat.even_mul_succ_self s).two_dvd
              exact_mod_cast this
            have h2t : 2 * (triZ (-(s : ℤ)) : ℤ) = (s : ℤ) * ((s : ℤ) + 1) := by
              rw [ht]; exact Int.mul_ediv_cancel' hd2
            have h2z : 2 * ((s * (s + 1) / 2 : ℕ) : ℤ) = (s : ℤ) * ((s : ℤ) + 1) := by
              have := congrArg (Nat.cast (R := ℤ)) h2
              simpa using this
            omega
          exact hnot s (by rw [← htri, ← hs]; exact heq)
      rw [if_neg (by omega), mul_zero]
    · rw [if_neg hle]
  rw [hLHS_n, hRHS_0] at hmul
  omega

/-! ### Part 2: 5-Dissection of `E(X)`, `A * C' = B ^ 2`, and 5th-Root Norm Identity -/

/-- Extract the `r mod 5` slice of a power series. -/
private noncomputable def slice5 {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if n % 5 = r then f.coeff n else 0

private lemma coeff_slice5 {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) (n : ℕ) :
    (slice5 r f).coeff n = if n % 5 = r then f.coeff n else 0 :=
  PowerSeries.coeff_mk _ _

private lemma sum_slice5 {R : Type*} [CommRing R] (f : PowerSeries R) :
    slice5 0 f + slice5 1 f + slice5 2 f + slice5 3 f + slice5 4 f = f := by
  ext n
  simp only [map_add, coeff_slice5]
  have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h <;> simp [h]

/-- A power series is 5-sparse if all coefficients at indices not divisible by 5 vanish. -/
private def IsFiveSparse {R : Type*} [CommRing R] (f : PowerSeries R) : Prop :=
  ∀ n : ℕ, n % 5 ≠ 0 → f.coeff n = 0

private lemma isFiveSparse_mul {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : IsFiveSparse f) (hg : IsFiveSparse g) : IsFiveSparse (f * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : p.1 % 5 = 0
  · rw [hg p.2 (by omega), mul_zero]
  · rw [hf p.1 h1, zero_mul]

private lemma isFiveSparse_add {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : IsFiveSparse f) (hg : IsFiveSparse g) : IsFiveSparse (f + g) := by
  intro n hn; rw [map_add, hf n hn, hg n hn, add_zero]

private lemma isFiveSparse_sub {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : IsFiveSparse f) (hg : IsFiveSparse g) : IsFiveSparse (f - g) := by
  intro n hn; rw [map_sub, hf n hn, hg n hn, sub_zero]

private lemma isFiveSparse_pow {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : IsFiveSparse f) : ∀ k : ℕ, IsFiveSparse (f ^ k)
  | 0 => fun n hn => by rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
  | k + 1 => by rw [pow_succ]; exact isFiveSparse_mul (isFiveSparse_pow hf k) hf

private lemma isFiveSparse_X_pow_five {R : Type*} [CommRing R] (m : ℕ) :
    IsFiveSparse ((X : PowerSeries R) ^ (5 * m)) := by
  intro n hn; rw [PowerSeries.coeff_X_pow, if_neg (by omega)]

private lemma isFiveSparse_C {R : Type*} [CommRing R] (c : R) :
    IsFiveSparse (PowerSeries.C c) := by
  intro n hn; rw [PowerSeries.coeff_C, if_neg (by omega)]

/-- Expansion `f(X^d)` for `d ≥ 1`. -/
private noncomputable def expandPow {R : Type*} [CommRing R] (d : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if d ∣ n then f.coeff (n / d) else 0

private lemma coeff_expandPow {R : Type*} [CommRing R] (d : ℕ) (f : PowerSeries R) (n : ℕ) :
    (expandPow d f).coeff n = if d ∣ n then f.coeff (n / d) else 0 := PowerSeries.coeff_mk _ _

private lemma expandPow_mul {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (f g : PowerSeries R) :
    expandPow d (f * g) = expandPow d f * expandPow d g := by
  ext n
  rw [coeff_expandPow, PowerSeries.coeff_mul n (expandPow d f) (expandPow d g)]
  by_cases hdvd : d ∣ n
  · rw [if_pos hdvd, PowerSeries.coeff_mul]
    obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m (by omega)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (expandPow d f).coeff a * (expandPow d g).coeff b)]
    have hbij : ∑ a ∈ Finset.range (m + 1), f.coeff a * g.coeff (m - a) =
        ∑ a ∈ (Finset.range (d * m + 1)).filter (fun a => d ∣ a),
          (expandPow d f).coeff a * (expandPow d g).coeff (d * m - a) := by
      refine Finset.sum_bij (fun a _ => d * a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by nlinarith, dvd_mul_right d a⟩
      · intro a₁ _ a₂ _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
      · intro b hb; rw [Finset.mem_filter, Finset.mem_range] at hb
        obtain ⟨a, rfl⟩ := hb.2
        exact ⟨a, Finset.mem_range.mpr (by nlinarith), rfl⟩
      · intro a ha; rw [Finset.mem_range] at ha
        rw [coeff_expandPow, coeff_expandPow, if_pos (dvd_mul_right d a), Nat.mul_div_cancel_left a (by omega)]
        have hsub : d * m - d * a = d * (m - a) := (Nat.mul_sub d m a).symm
        rw [hsub, if_pos (dvd_mul_right d (m - a)), Nat.mul_div_cancel_left (m - a) (by omega)]
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    rw [Finset.mem_filter] at ha
    have hnd : ¬ d ∣ a := fun h => ha ⟨by assumption, h⟩
    rw [coeff_expandPow, if_neg hnd, zero_mul]
  · rw [if_neg hdvd]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : d ∣ p.1
    · have h2 : ¬ d ∣ p.2 := fun h2 => hdvd (hp ▸ dvd_add h1 h2)
      rw [coeff_expandPow, coeff_expandPow, if_neg h2, mul_zero]
    · rw [coeff_expandPow, if_neg h1, zero_mul]

private lemma expandPow_one {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) :
    expandPow d (1 : PowerSeries R) = 1 := by
  ext n; rw [coeff_expandPow]; simp only [PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [if_neg hn0]; split_ifs with h h2
    · exfalso; obtain ⟨m, rfl⟩ := h; rw [Nat.mul_div_cancel_left m (by omega)] at h2; subst h2; simp at hn0
    · rfl
    · rfl

private lemma expandPow_pow {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (f : PowerSeries R) :
    ∀ k : ℕ, expandPow d (f ^ k) = (expandPow d f) ^ k
  | 0 => by simp [expandPow_one d hd]
  | k + 1 => by rw [pow_succ, pow_succ, expandPow_mul d hd, expandPow_pow d hd f k]

private lemma expandPow_C_mul {R : Type*} [CommRing R] (d : ℕ) (c : R) (f : PowerSeries R) :
    expandPow d (PowerSeries.C c * f) = PowerSeries.C c * expandPow d f := by
  ext n; simp only [coeff_expandPow, PowerSeries.coeff_C_mul]; split_ifs <;> simp

private lemma expandPow_comp {R : Type*} [CommRing R] (d₁ d₂ : ℕ) (hd1 : 1 ≤ d₁) (hd2 : 1 ≤ d₂)
    (f : PowerSeries R) :
    expandPow d₁ (expandPow d₂ f) = expandPow (d₁ * d₂) f := by
  ext n; simp only [coeff_expandPow]
  by_cases h : d₁ * d₂ ∣ n
  · obtain ⟨q, rfl⟩ := h
    have h1 : d₁ ∣ d₁ * d₂ * q := ⟨d₂ * q, by ring⟩
    have hdiv1 : d₁ * d₂ * q / d₁ = d₂ * q := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [if_pos h1, hdiv1, if_pos (dvd_mul_right d₂ q), Nat.mul_div_cancel_left _ (by omega),
      if_pos (dvd_mul_right (d₁ * d₂) q), Nat.mul_div_cancel_left _ (by nlinarith)]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; obtain ⟨r, hr⟩ := h1; rw [hr, Nat.mul_div_cancel_left _ (by omega)] at h2
      obtain ⟨q, rfl⟩ := h2; exact h ⟨q, by rw [hr]; ring⟩
    · rfl
    · rfl

private lemma expandPow_five_sparse {R : Type*} [CommRing R] (d : ℕ) (hd : 5 ∣ d) (f : PowerSeries R) :
    IsFiveSparse (expandPow d f) := by
  intro n hn; rw [coeff_expandPow, if_neg]
  intro h; exact hn (Nat.mod_eq_zero_of_dvd (hd.trans h))

/-- Exact 5-dissection of `E = pentagonalSeries ℤ`: `E = A - X * B - X^2 * C'` with `A * C' = B^2`. -/
private lemma pentagonal_five_dissection :
    let E := PowerSeries.pentagonalSeries ℤ
    let A := slice5 0 E
    let B := expandPow 25 E
    let C' := PowerSeries.mk fun n => if n % 5 = 0 then -E.coeff (n + 2) else 0
    IsFiveSparse A ∧ IsFiveSparse B ∧ IsFiveSparse C' ∧
      E = A - X * B - X ^ 2 * C' ∧ A * C' = B ^ 2 := by
  set E := PowerSeries.pentagonalSeries ℤ
  set A := slice5 0 E
  set B := expandPow 25 E
  set C' := PowerSeries.mk fun n => if n % 5 = 0 then -E.coeff (n + 2) else 0
  have hA_sp : IsFiveSparse A := fun n hn => by rw [coeff_slice5, if_neg hn]
  have hB_sp : IsFiveSparse B := expandPow_five_sparse 25 (by norm_num) E
  have hC_sp : IsFiveSparse C' := fun n hn => by simp [C', hn]
  -- Exact integer formula `2 * pentagonal k = k * (3 * k - 1)`
  have htwo_pent : ∀ k : ℤ, 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := by
    intro k
    have hdef : (pentagonal k : ℤ) = k * (3 * k - 1) / 2 := by
      rw [pentagonal_def]
      have hnn : 0 ≤ k * (3 * k - 1) := by
        rcases le_or_gt 0 k with hk | hk
        · rcases eq_or_lt_of_le hk with rfl | hkpos
          · simp
          · exact mul_nonneg hk (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))
    have hd : (2 : ℤ) ∣ k * (3 * k - 1) := by
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (3 * (t + t) - 1), by ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
    omega
  have hpent_emod : ∀ k : ℤ, (k * (3 * k - 1)) % 5 = ((k % 5) * (3 * (k % 5) - 1)) % 5 := by
    intro k
    have hk : k = 5 * (k / 5) + k % 5 := (Int.mul_ediv_add_emod k 5).symm
    have heq : k * (3 * k - 1) = (k % 5) * (3 * (k % 5) - 1) +
        5 * ((k / 5) * (15 * (k / 5) + 6 * (k % 5) - 1)) := by
      conv_lhs => rw [hk]
      ring
    rw [heq, Int.add_mul_emod_self_left]
  -- Pentagonal numbers mod 5 lie in `{0, 1, 2}`
  have hpent_mod : ∀ k : ℤ, pentagonal k % 5 = 0 ∨ pentagonal k % 5 = 1 ∨ pentagonal k % 5 = 2 := by
    intro k
    have h2 := htwo_pent k
    have hmod5 : (k * (3 * k - 1)) % 5 = 0 ∨ (k * (3 * k - 1)) % 5 = 2 ∨ (k * (3 * k - 1)) % 5 = 4 := by
      have hk : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      rw [hpent_emod k]
      rcases hk with h | h | h | h | h <;> rw [h] <;> decide
    omega
  -- `slice5 1 E = -(X * B)`
  have hslice1 : slice5 1 E = -(X * B) := by
    ext n
    rw [coeff_slice5, map_neg, show (X : PowerSeries ℤ) * B = X ^ 1 * B by simp,
      PowerSeries.coeff_X_pow_mul']
    by_cases hmod : n % 5 = 1
    · rw [if_pos hmod, if_pos (by omega : 1 ≤ n), coeff_expandPow]
      -- Show `E.coeff n = - (if 25 ∣ n - 1 then E.coeff ((n - 1) / 25) else 0)`
      have h1_iff : ∀ k : ℤ, pentagonal k = n → ∃ m : ℤ, k = 5 * m + 1 := by
        intro k hk
        have h2 := htwo_pent k
        have hkmod : (k * (3 * k - 1)) % 5 = 2 := by omega
        rw [hpent_emod k] at hkmod
        have hk5 : k % 5 = 1 := by
          have : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] at hkmod <;> simp_all
        exact ⟨k / 5, by omega⟩
      have hpent_5m1 : ∀ m : ℤ, pentagonal (5 * m + 1) = 25 * pentagonal (-m) + 1 := by
        intro m
        have h1 := htwo_pent (5 * m + 1)
        have h2 := htwo_pent (-m)
        have h3 : (5 * m + 1) * (3 * (5 * m + 1) - 1) = 25 * ((-m) * (3 * (-m) - 1)) + 2 := by ring
        omega
      by_cases hex : ∃ k : ℤ, pentagonal k = n
      · obtain ⟨k, hk⟩ := hex
        obtain ⟨m, rfl⟩ := h1_iff k hk
        have hn_eq : n = 25 * pentagonal (-m) + 1 := by rw [← hk, hpent_5m1 m]
        have hdvd25 : 25 ∣ n - 1 := ⟨pentagonal (-m), by omega⟩
        have hdiv : (n - 1) / 25 = pentagonal (-m) := by omega
        rw [if_pos hdvd25, hdiv, ← hk, PowerSeries.coeff_pentagonalSeries_pentagonal,
          PowerSeries.coeff_pentagonalSeries_pentagonal]
        have hsgn : (Int.negOnePow (5 * m + 1) : ℤ) = -(Int.negOnePow (-m) : ℤ) := by
          rw [Int.negOnePow_add, Int.negOnePow_neg]
          have : Int.negOnePow (5 * m) = Int.negOnePow m := by
            rw [show (5 * m : ℤ) = 4 * m + m by ring, Int.negOnePow_add,
              show (4 * m : ℤ) = 2 * (2 * m) by ring, Int.negOnePow_two_mul, one_mul]
          rw [this]; simp
        exact hsgn
      · have hE0 : E.coeff n = 0 := PowerSeries.coeff_pentagonalSeries_eq_zero ℤ (by simpa [Set.mem_range] using hex)
        rw [hE0]
        split_ifs with hdvd25
        · have hnot : (n - 1) / 25 ∉ Set.range pentagonal := by
            rintro ⟨r, hr⟩
            apply hex
            refine ⟨5 * (-r) + 1, ?_⟩
            rw [hpent_5m1 (-r), neg_neg, hr]
            omega
          rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot, neg_zero]
        · simp
    · rw [if_neg hmod]
      by_cases hn0 : 1 ≤ n
      · rw [if_pos hn0, coeff_expandPow, if_neg (by omega), neg_zero]
      · rw [if_neg hn0, neg_zero]
  -- `E = A - X * B - X^2 * C'`
  have hE_eq : E = A - X * B - X ^ 2 * C' := by
    rw [← sum_slice5 E]
    have hs3 : slice5 3 E = 0 := by
      ext n; rw [coeff_slice5, map_zero]
      split_ifs with h
      · refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
        rintro ⟨k, hk⟩; rcases hpent_mod k with h0 | h1 | h2 <;> omega
      · rfl
    have hs4 : slice5 4 E = 0 := by
      ext n; rw [coeff_slice5, map_zero]
      split_ifs with h
      · refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
        rintro ⟨k, hk⟩; rcases hpent_mod k with h0 | h1 | h2 <;> omega
      · rfl
    have hs2 : slice5 2 E = -(X ^ 2 * C') := by
      ext n; rw [coeff_slice5, map_neg, PowerSeries.coeff_X_pow_mul']
      by_cases hmod : n % 5 = 2
      · rw [if_pos hmod, if_pos (by omega : 2 ≤ n)]
        simp only [C', PowerSeries.coeff_mk, show (n - 2) % 5 = 0 by omega, ↓reduceIte,
          show n - 2 + 2 = n by omega, neg_neg]
      · rw [if_neg hmod]
        split_ifs with h2
        · simp only [C', PowerSeries.coeff_mk, show ¬ (n - 2) % 5 = 0 by omega, ↓reduceIte, neg_zero]
        · simp
    rw [hslice1, hs2, hs3, hs4]; ring
  -- Extract `slice5 2 (E ^ 3) = 0` to prove `A * C' = B ^ 2`!
  have hAC : A * C' = B ^ 2 := by
    have hE3_slice2 : slice5 2 (E ^ 3) = 0 := by
      ext n; rw [coeff_slice5, map_zero]
      split_ifs with hmod
      · refine pentagonal_cube_coeff_eq_zero_of_not_tri n fun m hm => ?_
        have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
        have hmod5 : (m * (m + 1)) % 5 = 0 ∨ (m * (m + 1)) % 5 = 1 ∨ (m * (m + 1)) % 5 = 2 := by
          have : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
          have h1 : (m * (m + 1)) % 5 = ((m % 5) * (m % 5 + 1)) % 5 := by
            have hm5 : m = 5 * (m / 5) + m % 5 := (Nat.div_add_mod m 5).symm
            have heq : m * (m + 1) = (m % 5) * (m % 5 + 1) +
                5 * ((m / 5) * (5 * (m / 5) + 2 * (m % 5) + 1)) := by
              conv_lhs => rw [hm5]
              ring
            rw [heq, Nat.add_mul_mod_self_left]
          rw [h1]; rcases this with h | h | h | h | h <;> rw [h] <;> decide
        omega
      · rfl
    -- Compute `slice5 2 ((A - X*B - X^2*C')^3) = 3 * X^2 * A * (B^2 - A*C')`!
    have hsp_slice : ∀ (r : ℕ) (s : ℕ) (f : PowerSeries ℤ), IsFiveSparse f → r < 5 →
        slice5 r (X ^ s * f) = if s % 5 = r then X ^ s * f else 0 := by
      intro r s f hf hr
      ext n; rw [coeff_slice5, PowerSeries.coeff_X_pow_mul']
      by_cases hsr : s % 5 = r
      · rw [if_pos hsr, PowerSeries.coeff_X_pow_mul']
        split_ifs with h1 h2
        · rfl
        · rfl
        · exact (hf (n - s) (by omega)).symm
        · rfl
      · rw [if_neg hsr, map_zero]
        split_ifs with h1 h2
        · exact hf (n - s) (by omega)
        · rfl
        · rfl
    have hsp_add : ∀ (r : ℕ) (f g : PowerSeries ℤ), slice5 r (f + g) = slice5 r f + slice5 r g := by
      intro r f g; ext n; simp only [map_add, coeff_slice5]; split_ifs <;> simp
    have hsp_sub : ∀ (r : ℕ) (f g : PowerSeries ℤ), slice5 r (f - g) = slice5 r f - slice5 r g := by
      intro r f g; ext n; simp only [map_sub, coeff_slice5]; split_ifs <;> simp
    have hexp3 : E ^ 3 =
        X ^ 0 * (A ^ 3 - X ^ 5 * (3 * B * C' ^ 2)) -
        X ^ 1 * (3 * A ^ 2 * B + X ^ 5 * C' ^ 3) +
        X ^ 2 * (3 * A * (B ^ 2 - A * C')) +
        X ^ 3 * (6 * A * B * C' - B ^ 3) +
        X ^ 4 * (3 * C' * (A * C' - B ^ 2)) := by
      rw [hE_eq]; ring
    have hsp0 : IsFiveSparse (A ^ 3 - X ^ 5 * (3 * B * C' ^ 2)) :=
      isFiveSparse_sub (isFiveSparse_pow hA_sp 3)
        (isFiveSparse_mul (isFiveSparse_X_pow_five 1)
          (isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 3) hB_sp) (isFiveSparse_pow hC_sp 2)))
    have hsp1 : IsFiveSparse (3 * A ^ 2 * B + X ^ 5 * C' ^ 3) :=
      isFiveSparse_add
        (isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 3) (isFiveSparse_pow hA_sp 2)) hB_sp)
        (isFiveSparse_mul (isFiveSparse_X_pow_five 1) (isFiveSparse_pow hC_sp 3))
    have hsp2 : IsFiveSparse (3 * A * (B ^ 2 - A * C')) :=
      isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 3) hA_sp)
        (isFiveSparse_sub (isFiveSparse_pow hB_sp 2) (isFiveSparse_mul hA_sp hC_sp))
    have hsp3 : IsFiveSparse (6 * A * B * C' - B ^ 3) :=
      isFiveSparse_sub
        (isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 6) hA_sp) hB_sp) hC_sp)
        (isFiveSparse_pow hB_sp 3)
    have hsp4 : IsFiveSparse (3 * C' * (A * C' - B ^ 2)) :=
      isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 3) hC_sp)
        (isFiveSparse_sub (isFiveSparse_mul hA_sp hC_sp) (isFiveSparse_pow hB_sp 2))
    rw [hexp3, hsp_add, hsp_add, hsp_add, hsp_sub,
      hsp_slice 2 0 _ hsp0 (by norm_num), hsp_slice 2 1 _ hsp1 (by norm_num),
      hsp_slice 2 2 _ hsp2 (by norm_num), hsp_slice 2 3 _ hsp3 (by norm_num),
      hsp_slice 2 4 _ hsp4 (by norm_num)] at hE3_slice2
    simp only [Nat.zero_mod, Nat.one_mod, show (2 : ℕ) % 5 = 2 by norm_num,
      show (3 : ℕ) % 5 = 3 by norm_num, show (4 : ℕ) % 5 = 4 by norm_num,
      ↓reduceIte, show ¬ (0 = 2) by omega, show ¬ (1 = 2) by omega,
      show ¬ (3 = 2) by omega, show ¬ (4 = 2) by omega,
      sub_zero, zero_add, add_zero] at hE3_slice2
    have hA_ne : A ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.coeff 0) h0
      rw [coeff_slice5, if_pos (by norm_num : 0 % 5 = 0),
        show (0 : ℕ) = pentagonal 0 by rfl, PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0,
        map_zero] at this
      norm_num at this
    have hX2_ne : (X : PowerSeries ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 PowerSeries.X_ne_zero
    have h3_ne : (3 : PowerSeries ℤ) ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.coeff 0) h0
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 by rfl, PowerSeries.coeff_zero_C, map_zero] at this
      norm_num at this
    have hmul0 : (X ^ 2 * (3 * A)) * (B ^ 2 - A * C') = 0 := by
      calc (X ^ 2 * (3 * A)) * (B ^ 2 - A * C')
          = X ^ 2 * (3 * A * (B ^ 2 - A * C')) := by ring
        _ = 0 := hE3_slice2
    have hfac_ne : X ^ 2 * (3 * A) ≠ 0 := mul_ne_zero hX2_ne (mul_ne_zero h3_ne hA_ne)
    have hsub0 : B ^ 2 - A * C' = 0 := (mul_eq_zero.mp hmul0).resolve_left hfac_ne
    exact (sub_eq_zero.mp hsub0).symm
  exact ⟨hA_sp, hB_sp, hC_sp, hE_eq, hAC⟩

/-! ### Part 3: 5th-Root Norm Identity & Formal Ramanujan Identity in `PowerSeries ℤ` -/

/-- Scaling `X ↦ c * X` on `PowerSeries ℂ`. -/
private noncomputable def scaleX (c : ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => c ^ n * f.coeff n

private lemma coeff_scaleX (c : ℂ) (f : PowerSeries ℂ) (n : ℕ) :
    (scaleX c f).coeff n = c ^ n * f.coeff n := PowerSeries.coeff_mk _ _

private lemma scaleX_sub (c : ℂ) (f g : PowerSeries ℂ) :
    scaleX c (f - g) = scaleX c f - scaleX c g := by
  ext n; simp [coeff_scaleX, mul_sub]

private lemma scaleX_one (c : ℂ) : scaleX c 1 = 1 := by
  ext n; rw [coeff_scaleX, PowerSeries.coeff_one]; split_ifs with h
  · subst h; simp
  · simp

private lemma scaleX_X_pow (c : ℂ) (m : ℕ) :
    scaleX c ((X : PowerSeries ℂ) ^ m) = PowerSeries.C (c ^ m) * X ^ m := by
  ext n; rw [coeff_scaleX, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h; ring
  · simp

private lemma scaleX_mul (c : ℂ) (f g : PowerSeries ℂ) :
    scaleX c (f * g) = scaleX c f * scaleX c g := by
  ext n
  rw [coeff_scaleX, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_scaleX, coeff_scaleX, ← hp, pow_add]; ring

private lemma scaleX_prod {ι : Type*} (c : ℂ) (s : Finset ι) (f : ι → PowerSeries ℂ) :
    scaleX c (∏ i ∈ s, f i) = ∏ i ∈ s, scaleX c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scaleX_one]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, scaleX_mul, ih]

private lemma scaleX_five_sparse {c : ℂ} (hc : c ^ 5 = 1) {f : PowerSeries ℂ} (hf : IsFiveSparse f) :
    scaleX c f = f := by
  ext n; rw [coeff_scaleX]
  by_cases h5 : n % 5 = 0
  · obtain ⟨q, rfl⟩ : 5 ∣ n := Nat.dvd_of_mod_eq_zero h5
    rw [pow_mul, hc, one_pow, one_mul]
  · rw [hf n h5, mul_zero]

/-- Primitive 5th root of unity in `ℂ`. -/
private noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  unfold zeta5
  rw [← Complex.exp_nat_mul]
  have heq : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_two_pi_mul_I]

private lemma zeta5_ne_one : zeta5 ≠ 1 := by
  unfold zeta5
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hre : (2 * Real.pi / 5 : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hk
    simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at h1
    linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk_eq : (k : ℝ) = 1 / 5 := by
    have h1 : (2 * Real.pi) * (1 / 5) = (2 * Real.pi) * (k : ℝ) := by linarith
    exact (mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h1).symm
  have hlt : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := ⟨by linarith, by linarith⟩
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hlt.1
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hlt.2
  omega

private lemma zeta5_sum_eq_zero : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have hfac : (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = zeta5 ^ 5 - 1 := by ring
  rw [zeta5_pow_five, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

private lemma prod_one_sub_zeta5_pow (m : ℕ) (y : PowerSeries ℂ) :
    ∏ k ∈ Finset.range 5, (1 - PowerSeries.C ((zeta5 ^ k) ^ m) * y) =
      if 5 ∣ m then (1 - y) ^ 5 else 1 - y ^ 5 := by
  have hrew : ∀ k : ℕ, (zeta5 ^ k) ^ m = (zeta5 ^ m) ^ k := fun k => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [hrew]
  by_cases h5 : 5 ∣ m
  · rw [if_pos h5]
    obtain ⟨q, rfl⟩ := h5
    have hzm : zeta5 ^ (5 * q) = 1 := by rw [pow_mul, zeta5_pow_five, one_pow]
    simp [hzm, Finset.prod_const]
  · rw [if_neg h5]
    -- `w = zeta5 ^ m` is also a primitive 5th root of unity (`w^5 = 1, w ≠ 1, 1+w+w^2+w^3+w^4 = 0`)
    set w : ℂ := zeta5 ^ m
    have hw5 : w ^ 5 = 1 := by
      dsimp only [w]
      rw [← pow_mul, mul_comm m 5, pow_mul, zeta5_pow_five, one_pow]
    have hw_ne : w ≠ 1 := by
      have hm_mod : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      have hw_eq : w = zeta5 ^ (m % 5) := by
        simp only [w]
        conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
      rw [hw_eq]
      intro h1
      have hsub : zeta5 = 1 := by
        rcases hm_mod with h | h | h | h
        · simpa [h] using h1
        · have h3 : zeta5 = (zeta5 ^ 2) ^ 3 := by
            rw [← pow_mul, show (2 * 3 : ℕ) = 5 + 1 by rfl, pow_add, zeta5_pow_five, one_mul, pow_one]
          rw [h] at h1; rw [h3, h1, one_pow]
        · have h2 : zeta5 = (zeta5 ^ 3) ^ 2 := by
            rw [← pow_mul, show (3 * 2 : ℕ) = 5 + 1 by rfl, pow_add, zeta5_pow_five, one_mul, pow_one]
          rw [h] at h1; rw [h2, h1, one_pow]
        · have h4 : zeta5 = (zeta5 ^ 4) ^ 4 := by
            rw [← pow_mul, show (4 * 4 : ℕ) = 5 * 3 + 1 by rfl, pow_add, pow_mul, zeta5_pow_five,
              one_pow, one_mul, pow_one]
          rw [h] at h1; rw [h4, h1, one_pow]
      exact zeta5_ne_one hsub
    have hw_sum : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 := by
      have hfac : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4) = w ^ 5 - 1 := by ring
      rw [hw5, sub_self] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw_ne)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    have hCsum : PowerSeries.C (1 + w + w ^ 2 + w ^ 3 + w ^ 4) = 0 := by rw [hw_sum, map_zero]
    have hCw5 : (PowerSeries.C w : PowerSeries ℂ) ^ 5 = 1 := by rw [← map_pow, hw5, map_one]
    have hCw_sum : (1 : PowerSeries ℂ) + PowerSeries.C w + PowerSeries.C w ^ 2 +
        PowerSeries.C w ^ 3 + PowerSeries.C w ^ 4 = 0 := by
      simpa only [map_add, map_pow, map_one] using hCsum
    simp only [pow_zero, pow_one, map_one, one_mul, map_pow]
    set W : PowerSeries ℂ := PowerSeries.C w
    have hexp : (1 - y) * (1 - W * y) * (1 - W ^ 2 * y) * (1 - W ^ 3 * y) * (1 - W ^ 4 * y) =
        1 - (1 + W + W ^ 2 + W ^ 3 + W ^ 4) * y +
          (W + W ^ 3) * (1 + W + W ^ 2 + W ^ 3 + W ^ 4) * y ^ 2 -
          (W ^ 3 + W ^ 5) * (1 + W + W ^ 2 + W ^ 3 + W ^ 4) * y ^ 3 +
          W ^ 6 * (1 + W + W ^ 2 + W ^ 3 + W ^ 4) * y ^ 4 -
          (W ^ 5) ^ 2 * y ^ 5 := by ring
    rw [hexp, hCw_sum, hCw5]; ring

/-- Geometric inverse `(1 - X^e)⁻¹ = ∑_{j ≥ 0} X^(j * e)` in `PowerSeries ℤ`. -/
private noncomputable def geomSeries (e : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if e ∣ n then 1 else 0

private lemma one_sub_X_pow_mul_geomSeries (e : ℕ) (he : 1 ≤ e) :
    (1 - (X : PowerSeries ℤ) ^ e) * geomSeries e = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0; rw [if_pos (dvd_zero e), if_neg (by omega), if_pos rfl, sub_zero]
  · rw [if_neg hn0]
    by_cases hle : e ≤ n
    · rw [if_pos hle]
      have hdvd : e ∣ n - e ↔ e ∣ n := by
        constructor
        · intro ⟨t, ht⟩; exact ⟨t + 1, by rw [mul_add, mul_one, ← ht]; omega⟩
        · intro ⟨t, ht⟩; exact ⟨t - 1, by
            have ht1 : 1 ≤ t := by
              by_contra h0; push Not at h0
              have : t = 0 := by omega
              subst this; omega
            zify [hle, ht1]; nlinarith⟩
      by_cases h : e ∣ n
      · rw [if_pos h, if_pos (hdvd.mpr h), sub_self]
      · rw [if_neg h, if_neg (fun h' => h (hdvd.mp h')), sub_self]
    · rw [if_neg hle, sub_zero, if_neg]
      intro hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) hle

private noncomputable def partProd (M : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.range M, geomSeries (m + 1)

private lemma qPoch_mul_partProd (M : ℕ) :
    qPoch M (X : PowerSeries ℤ) * partProd M = 1 := by
  unfold qPoch partProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun m _ => one_sub_X_pow_mul_geomSeries (m + 1) (by omega)

private lemma coeff_partProd_eq_card (M n : ℕ) :
    (partProd M).coeff n =
      (((Finset.univ : Finset (Fin M → Fin (n + 1))).filter (fun mult =>
        ∑ m : Fin M, (m.1 + 1) * (mult m).1 = n)).card : ℤ) := by
  unfold partProd
  induction M generalizing n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one,
      Finset.univ_eq_empty, Finset.sum_empty]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]
      have : ((Finset.univ : Finset (Fin 0 → Fin (n + 1))).filter (fun _ => 0 = n)) = ∅ := by
        ext f; simp [Ne.symm hn0]
      rw [this, Finset.card_empty, Nat.cast_zero]
  | succ M ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s =>
        (∏ m ∈ Finset.range M, geomSeries (m + 1)).coeff r * (geomSeries (M + 1)).coeff s)]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        (∏ m ∈ Finset.range M, geomSeries (m + 1)).coeff r * (geomSeries (M + 1)).coeff (n - r) =
        (((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
          (∑ m : Fin M, (m.1 + 1) * (mult m.castSucc).1 = r) ∧
          (M + 1) * (mult (Fin.last M)).1 = n - r)).card : ℤ) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [ih r]
      simp only [geomSeries, PowerSeries.coeff_mk]
      by_cases hdvd : M + 1 ∣ n - r
      · rw [if_pos hdvd, mul_one]
        obtain ⟨q, hq⟩ := hdvd
        have hq_le : q ≤ n := by
          have : q ≤ (M + 1) * q := Nat.le_mul_of_pos_left q (by omega)
          omega
        have hbij : ((Finset.univ : Finset (Fin M → Fin (r + 1))).filter (fun mult =>
            ∑ m : Fin M, (m.1 + 1) * (mult m).1 = r)).card =
          ((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
            (∑ m : Fin M, (m.1 + 1) * (mult m.castSucc).1 = r) ∧
            (M + 1) * (mult (Fin.last M)).1 = n - r)).card := by
          refine Finset.card_bij
            (fun f _ => Fin.snoc (fun m => ⟨(f m).1, by have := (f m).2; omega⟩) ⟨q, by omega⟩)
            ?_ ?_ ?_
          · intro f hf
            rw [Finset.mem_filter] at hf ⊢
            exact ⟨Finset.mem_univ _, by simpa [Fin.snoc_castSucc] using hf.2, by simp [Fin.snoc_last, hq]⟩
          · intro f₁ _ f₂ _ heq
            funext m
            have hm := congrFun heq m.castSucc
            simp only [Fin.snoc_castSucc, Fin.mk.injEq] at hm
            exact Fin.ext hm
          · intro g hg
            rw [Finset.mem_filter] at hg
            have hlast : (g (Fin.last M)).1 = q :=
              Nat.eq_of_mul_eq_mul_left (by omega : 0 < M + 1) (hg.2.2.trans hq)
            have hbound : ∀ m : Fin M, (g m.castSucc).1 < r + 1 := fun m => by
              have hle_sum : (m.1 + 1) * (g m.castSucc).1 ≤ r :=
                (Finset.single_le_sum (f := fun m' : Fin M => (m'.1 + 1) * (g m'.castSucc).1)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)).trans_eq hg.2.1
              have : (g m.castSucc).1 ≤ (m.1 + 1) * (g m.castSucc).1 :=
                Nat.le_mul_of_pos_left _ (by omega)
              omega
            refine ⟨fun m => ⟨(g m.castSucc).1, hbound m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2.1⟩, ?_⟩
            funext i
            refine Fin.lastCases ?_ (fun m => by simp [Fin.snoc_castSucc]) i
            simp [Fin.snoc_last, Fin.ext_iff, hlast]
        exact_mod_cast hbij
      · rw [if_neg hdvd, mul_zero]
        have hempty : ((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
            (∑ m : Fin M, (m.1 + 1) * (mult m.castSucc).1 = r) ∧
            (M + 1) * (mult (Fin.last M)).1 = n - r)) = ∅ := by
          ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, heq⟩; exact hdvd ⟨(g (Fin.last M)).1, heq.symm⟩
        rw [hempty, Finset.card_empty, Nat.cast_zero]
    rw [Finset.sum_congr rfl hterm]
    have hfib : (∑ r ∈ Finset.range (n + 1),
        ((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
          (∑ m : Fin M, (m.1 + 1) * (mult m.castSucc).1 = r) ∧
          (M + 1) * (mult (Fin.last M)).1 = n - r)).card) =
        ((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
          ∑ m : Fin (M + 1), (m.1 + 1) * (mult m).1 = n)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext mult
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, h1, h2⟩
          rw [Fin.sum_univ_castSucc]
          change (∑ m : Fin M, (m.1 + 1) * (mult m.castSucc).1) + (M + 1) * (mult (Fin.last M)).1 = n
          rw [h1, h2]; omega
        · intro hsum
          rw [Fin.sum_univ_castSucc] at hsum
          change (∑ m : Fin M, (m.1 + 1) * (mult m.castSucc).1) + (M + 1) * (mult (Fin.last M)).1 = n at hsum
          exact ⟨∑ m : Fin M, (m.1 + 1) * (mult m.castSucc).1, by omega, rfl, by omega⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro g h1 h2; rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.1.symm.trans h2.2.1)
    exact_mod_cast hfib

private lemma coeff_partProd_nonneg (M n : ℕ) : 0 ≤ (partProd M).coeff n := by
  rw [coeff_partProd_eq_card]; exact Nat.cast_nonneg _

private lemma coeff_partProd_le_partition (M n : ℕ) :
    (partProd M).coeff n ≤ (Fintype.card (Nat.Partition n) : ℤ) := by
  rw [coeff_partProd_eq_card]
  have hle : ((Finset.univ : Finset (Fin M → Fin (n + 1))).filter (fun mult =>
      ∑ m : Fin M, (m.1 + 1) * (mult m).1 = n)).card ≤
      (Finset.univ : Finset (Nat.Partition n)).card := by
    refine Finset.card_le_card_of_injOn
      (fun mult =>
        if h : ∑ m : Fin M, (m.1 + 1) * (mult m).1 = n then
          ⟨∑ m : Fin M, Multiset.replicate (mult m).1 (m.1 + 1),
            by
              intro i hi
              have hcpos : 0 < Multiset.count i (∑ m : Fin M, Multiset.replicate (mult m).1 (m.1 + 1)) :=
                Multiset.count_pos.mpr hi
              by_contra h0
              have hi0 : i = 0 := by omega
              subst hi0
              have hc0 : Multiset.count 0 (∑ m : Fin M, Multiset.replicate (mult m).1 (m.1 + 1)) = 0 := by
                simp only [Multiset.count_sum', Multiset.count_replicate]
                exact Finset.sum_eq_zero fun m _ => if_neg (by omega)
              omega,
            by
              simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
              exact (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans h⟩
        else Nat.Partition.indiscrete n)
      (fun _ _ => Finset.mem_univ _) ?_
    intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
    dsimp only at heq
    rw [dif_pos hf₁.2, dif_pos hf₂.2] at heq
    have hp := congrArg Nat.Partition.parts heq
    funext m
    have hc := congrArg (Multiset.count (m.1 + 1)) hp
    simp only [Multiset.count_sum', Multiset.count_replicate] at hc
    rw [Finset.sum_eq_single m (fun j _ hj => by rw [if_neg (by intro h; exact hj (Fin.ext (by omega)))])
          (fun h => absurd (Finset.mem_univ m) h)] at hc
    rw [Finset.sum_eq_single m (fun j _ hj => by rw [if_neg (by intro h; exact hj (Fin.ext (by omega)))])
          (fun h => absurd (Finset.mem_univ m) h)] at hc
    simp only [↓reduceIte] at hc
    exact Fin.ext hc
  rw [Finset.card_univ] at hle
  exact_mod_cast hle

private lemma coeff_partProd_eq_partition (M n : ℕ) (hn : n ≤ M) :
    (partProd M).coeff n = (Fintype.card (Nat.Partition n) : ℤ) := by
  rw [coeff_partProd_eq_card]
  have hcard : ((Finset.univ : Finset (Fin M → Fin (n + 1))).filter (fun mult =>
      ∑ m : Fin M, (m.1 + 1) * (mult m).1 = n)).card =
      (Finset.univ : Finset (Nat.Partition n)).card := by
    refine Finset.card_bij
      (fun mult hmult =>
        ⟨∑ m : Fin M, Multiset.replicate (mult m).1 (m.1 + 1),
          by
            intro i hi
            have hcpos : 0 < Multiset.count i (∑ m : Fin M, Multiset.replicate (mult m).1 (m.1 + 1)) :=
              Multiset.count_pos.mpr hi
            by_contra h0
            have hi0 : i = 0 := by omega
            subst hi0
            have hc0 : Multiset.count 0 (∑ m : Fin M, Multiset.replicate (mult m).1 (m.1 + 1)) = 0 := by
              simp only [Multiset.count_sum', Multiset.count_replicate]
              exact Finset.sum_eq_zero fun m _ => if_neg (by omega)
            omega,
          by
            simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
            exact (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans (Finset.mem_filter.mp hmult).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro f₁ _ f₂ _ heq
      have hp := congrArg Nat.Partition.parts heq
      funext m
      have hc := congrArg (Multiset.count (m.1 + 1)) hp
      simp only [Multiset.count_sum', Multiset.count_replicate] at hc
      rw [Finset.sum_eq_single m (fun j _ hj => by rw [if_neg (by intro h; exact hj (Fin.ext (by omega)))])
            (fun h => absurd (Finset.mem_univ m) h)] at hc
      rw [Finset.sum_eq_single m (fun j _ hj => by rw [if_neg (by intro h; exact hj (Fin.ext (by omega)))])
            (fun h => absurd (Finset.mem_univ m) h)] at hc
      simp only [↓reduceIte] at hc
      exact Fin.ext hc
    · intro p _
      have hcard_le : p.parts.card ≤ n := by
        have hsum : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) → s.card ≤ s.sum := fun s =>
          Multiset.induction_on s (fun _ => by simp) fun x s ih hle => by
            simp only [Multiset.card_cons, Multiset.sum_cons]
            have hx := hle x (Multiset.mem_cons_self x s)
            have hs := ih (fun y hy => hle y (Multiset.mem_cons_of_mem hy))
            omega
        exact (hsum p.parts fun x hx => p.parts_pos hx).trans_eq p.parts_sum
      let mult : Fin M → Fin (n + 1) := fun m =>
        ⟨p.parts.count (m.1 + 1), lt_of_le_of_lt ((Multiset.count_le_card _ _).trans hcard_le) (Nat.lt_succ_self n)⟩
      have hparts_eq : ∑ m : Fin M, Multiset.replicate (mult m).1 (m.1 + 1) = p.parts := by
        ext x
        rw [Multiset.count_sum']
        by_cases hx : 1 ≤ x ∧ x ≤ M
        · let m₀ : Fin M := ⟨x - 1, by omega⟩
          rw [Finset.sum_eq_single m₀]
          · simp [mult, m₀, Nat.sub_add_cancel hx.1]
          · intro j _ hj
            rw [Multiset.count_replicate, if_neg]
            intro h; exact hj (Fin.ext (by simp [m₀]; omega))
          · intro h; exact absurd (Finset.mem_univ m₀) h
        · have hx0 : p.parts.count x = 0 := by
            rw [Multiset.count_eq_zero]
            intro hmem
            have hpos := p.parts_pos hmem
            have hle_n : x ≤ n := (Multiset.le_sum_of_mem hmem).trans_eq p.parts_sum
            omega
          rw [hx0]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Multiset.count_replicate, if_neg]; omega
      have hsum_eq : ∑ m : Fin M, (m.1 + 1) * (mult m).1 = n := by
        have h1 := congrArg Multiset.sum hparts_eq
        rw [p.parts_sum, Multiset.sum_sum] at h1
        refine (Finset.sum_congr rfl fun m _ => ?_).trans h1
        rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
      exact ⟨mult, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_eq⟩, Nat.Partition.ext hparts_eq⟩
  rw [Finset.card_univ] at hcard
  exact_mod_cast hcard

private noncomputable def partSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)

private lemma partSeries_mul_pentagonal :
    partSeries * PowerSeries.pentagonalSeries ℤ = 1 := by
  ext n
  rw [PowerSeries.coeff_mul]
  have hcongr : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        partSeries.coeff p.1 * (PowerSeries.pentagonalSeries ℤ).coeff p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (partProd n).coeff p.1 * (qPoch n (X : PowerSeries ℤ)).coeff p.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [partSeries, PowerSeries.coeff_mk, ← coeff_partProd_eq_partition n p.1 (by omega),
      ← coeff_qPoch_eq_pentagonal n n le_rfl p.2 (by omega)]
  rw [hcongr, ← PowerSeries.coeff_mul, mul_comm, qPoch_mul_partProd n]

private lemma qPoch_split_pow {R : Type*} [CommRing R] (t k M : ℕ) (hk : k ≤ M) (x : R) :
    qPoch M (x ^ t) = (∏ j ∈ Finset.range k, (1 - x ^ (t * (j + 1)))) *
      ∏ j ∈ Finset.range (M - k), (1 - x ^ (t * (k + j + 1))) := by
  unfold qPoch
  conv_lhs => rw [show M = k + (M - k) by omega, Finset.prod_range_add]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul]
  · exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul]

private lemma expandPow_qPoch {R : Type*} [CommRing R] (t : ℕ) (ht : 1 ≤ t) (M : ℕ) :
    expandPow t (qPoch M (X : PowerSeries R)) = qPoch M ((X : PowerSeries R) ^ t) := by
  unfold qPoch
  induction M with
  | zero => simp [expandPow_one t ht]
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, expandPow_mul t ht, ih]
    congr 1
    ext j
    rw [coeff_expandPow]
    by_cases hdvd : t ∣ j
    · rw [if_pos hdvd, map_sub, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_one,
        ← pow_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left q (by omega)]
      have hq0 : (q = 0) ↔ (t * q = 0) := by constructor <;> intro h <;> nlinarith
      have hqm : (q = m + 1) ↔ (t * q = t * (m + 1)) := by
        constructor
        · intro h; rw [h]
        · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t)
      simp only [hq0, hqm]
    · rw [if_neg hdvd, map_sub, PowerSeries.coeff_one, ← pow_mul, PowerSeries.coeff_X_pow]
      have hj0 : j ≠ 0 := by intro h; subst h; exact hdvd (dvd_zero t)
      have hjm : j ≠ t * (m + 1) := by intro h; subst h; exact hdvd (dvd_mul_right t (m + 1))
      rw [if_neg hj0, if_neg hjm, sub_self]

private lemma norm_qPoch_five (d : ℕ) :
    ∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) (qPoch (5 * (d + 1)) (X : PowerSeries ℂ)) =
      (∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (5 * (j + 1)))) ^ 5 *
      ∏ m ∈ (Finset.range (5 * (d + 1))).filter (fun m => ¬ 5 ∣ m + 1),
        (1 - (X : PowerSeries ℂ) ^ (5 * (m + 1))) := by
  let M := 5 * (d + 1)
  have hsw : ∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) (qPoch M (X : PowerSeries ℂ)) =
      ∏ m ∈ Finset.range M, ∏ k ∈ Finset.range 5,
        (1 - PowerSeries.C ((zeta5 ^ k) ^ (m + 1)) * (X : PowerSeries ℂ) ^ (m + 1)) := by
    have h1 : ∀ k ∈ Finset.range 5, scaleX (zeta5 ^ k) (qPoch M (X : PowerSeries ℂ)) =
        ∏ m ∈ Finset.range M, (1 - PowerSeries.C ((zeta5 ^ k) ^ (m + 1)) * (X : PowerSeries ℂ) ^ (m + 1)) := by
      intro k _; unfold qPoch
      rw [scaleX_prod]
      refine Finset.prod_congr rfl fun m _ => by rw [scaleX_sub, scaleX_one, scaleX_X_pow]
    rw [Finset.prod_congr rfl h1, Finset.prod_comm]
  rw [hsw]
  have h2 : ∀ m ∈ Finset.range M,
      ∏ k ∈ Finset.range 5, (1 - PowerSeries.C ((zeta5 ^ k) ^ (m + 1)) * (X : PowerSeries ℂ) ^ (m + 1)) =
      if 5 ∣ m + 1 then (1 - (X : PowerSeries ℂ) ^ (m + 1)) ^ 5
      else 1 - (X : PowerSeries ℂ) ^ (5 * (m + 1)) := fun m _ => by
    rw [prod_one_sub_zeta5_pow (m + 1) ((X : PowerSeries ℂ) ^ (m + 1)), ← pow_mul, mul_comm (m + 1) 5]
  rw [Finset.prod_congr rfl h2, ← Finset.prod_filter_mul_prod_filter_not (Finset.range M) (fun m => 5 ∣ m + 1)]
  congr 1
  · rw [Finset.prod_congr rfl (fun m hm => if_pos (Finset.mem_filter.mp hm).2), Finset.prod_pow]
    congr 1
    refine Finset.prod_bij (fun m _ => (m + 1) / 5 - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_range]; obtain ⟨q, hq⟩ := hm.2; omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      obtain ⟨q₁, hq₁⟩ := hm₁.2; obtain ⟨q₂, hq₂⟩ := hm₂.2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨5 * (j + 1) - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j + 1, by omega⟩⟩, by omega⟩
    · intro m hm; rw [Finset.mem_filter] at hm; obtain ⟨q, hq⟩ := hm.2
      congr 2; omega
  · exact Finset.prod_congr rfl fun m hm => if_neg (Finset.mem_filter.mp hm).2

private lemma qPoch_pair_five (d : ℕ) :
    (∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (25 * (j + 1)))) *
      (∏ m ∈ (Finset.range (5 * (d + 1))).filter (fun m => ¬ 5 ∣ m + 1),
        (1 - (X : PowerSeries ℂ) ^ (5 * (m + 1)))) =
      qPoch (5 * (d + 1)) ((X : PowerSeries ℂ) ^ 5) := by
  have h1 : ∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (25 * (j + 1))) =
      ∏ m ∈ (Finset.range (5 * (d + 1))).filter (fun m => 5 ∣ m + 1),
        (1 - (X : PowerSeries ℂ) ^ (5 * (m + 1))) := by
    refine Finset.prod_bij (fun j _ => 5 * (j + 1) - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j + 1, by omega⟩⟩
    · intro j₁ _ j₂ _ h; omega
    · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨q, hq⟩ := hm.2
      exact ⟨q - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; congr 2; omega
  rw [h1, Finset.prod_filter_mul_prod_filter_not]
  unfold qPoch
  exact Finset.prod_congr rfl fun m _ => by rw [← pow_mul]

/-- 5th-root norm identity in `PowerSeries ℂ`:
`E_ℂ(X^25) * ∏_{k < 5} E_ℂ(ζ^k X) = E_ℂ(X^5)^6`. -/
private lemma norm_pentagonal_complex :
    let E_C := (PowerSeries.pentagonalSeries ℤ).map (Int.castRingHom ℂ)
    expandPow 25 E_C * ∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) E_C = (expandPow 5 E_C) ^ 6 := by
  set E := PowerSeries.pentagonalSeries ℤ
  set E_C := E.map (Int.castRingHom ℂ)
  ext d
  let M : ℕ := 5 * (d + 1)
  have hqPoch_C : ∀ (n : ℕ), n ≤ M → (qPoch M (X : PowerSeries ℂ)).coeff n = E_C.coeff n := by
    intro n hn
    have hmap : qPoch M (X : PowerSeries ℂ) = (qPoch M (X : PowerSeries ℤ)).map (Int.castRingHom ℂ) := by
      unfold qPoch; simp [map_prod, map_sub, map_one, map_pow]
    rw [hmap, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_qPoch_eq_pentagonal M M le_rfl n hn]
  have hmul_congr : ∀ (f₁ f₂ g₁ g₂ : PowerSeries ℂ),
      (∀ r ≤ d, f₁.coeff r = f₂.coeff r) → (∀ r ≤ d, g₁.coeff r = g₂.coeff r) →
      ∀ r ≤ d, (f₁ * g₁).coeff r = (f₂ * g₂).coeff r := by
    intro f₁ f₂ g₁ g₂ hf hg r hr
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hf p.1 (by omega), hg p.2 (by omega)]
  have hmul_high : ∀ (f : PowerSeries ℂ) (e : ℕ), d < e →
      ∀ r ≤ d, (f * (1 - X ^ e)).coeff r = f.coeff r := by
    intro f e he r hr
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero]
  have hprod_high : ∀ (f : PowerSeries ℂ) (s : Finset ℕ) (e : ℕ → ℕ),
      (∀ m ∈ s, d < e m) → ∀ r ≤ d, (f * ∏ m ∈ s, (1 - (X : PowerSeries ℂ) ^ (e m))).coeff r = f.coeff r := by
    intro f s e he
    classical
    induction s using Finset.induction_on with
    | empty => intro r _; simp
    | @insert a s ha ih =>
      intro r hr
      rw [Finset.prod_insert ha, ← mul_assoc, mul_comm f, mul_assoc, mul_comm (1 - X ^ e a)]
      rw [hmul_high _ (e a) (he a (Finset.mem_insert_self a s)) r hr]
      exact ih (fun m hm => he m (Finset.mem_insert_of_mem hm)) r hr
  have hscale_congr : ∀ k : ℕ, ∀ r ≤ d,
      (scaleX (zeta5 ^ k) E_C).coeff r = (scaleX (zeta5 ^ k) (qPoch M (X : PowerSeries ℂ))).coeff r := by
    intro k r hr; rw [coeff_scaleX, coeff_scaleX, hqPoch_C r (by omega)]
  have hprod5_congr : ∀ r ≤ d,
      (∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) E_C).coeff r =
      (∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) (qPoch M (X : PowerSeries ℂ))).coeff r := by
    have hstep : ∀ K : ℕ, ∀ r ≤ d,
        (∏ k ∈ Finset.range K, scaleX (zeta5 ^ k) E_C).coeff r =
        (∏ k ∈ Finset.range K, scaleX (zeta5 ^ k) (qPoch M (X : PowerSeries ℂ))).coeff r := by
      intro K; induction K with
      | zero => intro r _; simp
      | succ K ih => intro r hr; rw [Finset.prod_range_succ, Finset.prod_range_succ]; exact hmul_congr _ _ _ _ ih (hscale_congr K) r hr
    exact hstep 5
  have hexp_qPoch : ∀ (t : ℕ) (ht : 1 ≤ t), ∀ r ≤ d,
      (expandPow t E_C).coeff r = (qPoch M ((X : PowerSeries ℂ) ^ t)).coeff r := by
    intro t ht r hr
    rw [← expandPow_qPoch t ht M, coeff_expandPow, coeff_expandPow]
    split_ifs with hdvd
    · exact (hqPoch_C (r / t) (by have : r / t ≤ r := Nat.div_le_self r t; omega)).symm
    · rfl
  have hLHS_fin : (expandPow 25 E_C * ∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) E_C).coeff d =
      (qPoch M ((X : PowerSeries ℂ) ^ 25) *
        ∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) (qPoch M (X : PowerSeries ℂ))).coeff d :=
    hmul_congr _ _ _ _ (hexp_qPoch 25 (by omega)) hprod5_congr d le_rfl
  have hRHS_fin : ((expandPow 5 E_C) ^ 6).coeff d = ((qPoch M ((X : PowerSeries ℂ) ^ 5)) ^ 6).coeff d := by
    have hpow_congr : ∀ K : ℕ, ∀ r ≤ d, ((expandPow 5 E_C) ^ K).coeff r = ((qPoch M ((X : PowerSeries ℂ) ^ 5)) ^ K).coeff r := by
      intro K; induction K with
      | zero => intro r _; simp
      | succ K ih => intro r hr; rw [pow_succ, pow_succ]; exact hmul_congr _ _ _ _ ih (hexp_qPoch 5 (by omega)) r hr
    exact hpow_congr 6 d le_rfl
  rw [hLHS_fin, hRHS_fin, norm_qPoch_five d]
  have hLHS_rew : qPoch M ((X : PowerSeries ℂ) ^ 25) *
      ((∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (5 * (j + 1)))) ^ 5 *
       ∏ m ∈ (Finset.range M).filter (fun m => ¬ 5 ∣ m + 1), (1 - (X : PowerSeries ℂ) ^ (5 * (m + 1)))) =
      (qPoch M ((X : PowerSeries ℂ) ^ 5) * (∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (5 * (j + 1)))) ^ 5) *
      ∏ j ∈ Finset.range (M - (d + 1)), (1 - (X : PowerSeries ℂ) ^ (25 * (d + 1 + j + 1))) := by
    rw [qPoch_split_pow 25 (d + 1) M (by omega), ← qPoch_pair_five d]
    set U1 := ∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (25 * (j + 1)))
    set U2 := ∏ j ∈ Finset.range (M - (d + 1)), (1 - (X : PowerSeries ℂ) ^ (25 * (d + 1 + j + 1)))
    set U3 := (∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (5 * (j + 1)))) ^ 5
    set U4 := ∏ m ∈ (Finset.range M).filter (fun m => ¬ 5 ∣ m + 1), (1 - (X : PowerSeries ℂ) ^ (5 * (m + 1)))
    ring
  rw [hLHS_rew, hprod_high _ _ (fun j => 25 * (d + 1 + j + 1)) (fun j _ => by omega) d le_rfl]
  have hq5_eq : ∀ r ≤ d, (qPoch M ((X : PowerSeries ℂ) ^ 5)).coeff r =
      (∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (5 * (j + 1)))).coeff r := by
    intro r hr
    rw [qPoch_split_pow 5 (d + 1) M (by omega)]
    exact hprod_high _ _ (fun j => 5 * (d + 1 + j + 1)) (fun j _ => by omega) r hr
  have hpow5_eq : ∀ K : ℕ, ∀ r ≤ d, ((qPoch M ((X : PowerSeries ℂ) ^ 5)) ^ K).coeff r =
      ((∏ j ∈ Finset.range (d + 1), (1 - (X : PowerSeries ℂ) ^ (5 * (j + 1)))) ^ K).coeff r := by
    intro K; induction K with
    | zero => intro r _; simp
    | succ K ih => intro r hr; rw [pow_succ, pow_succ]; exact hmul_congr _ _ _ _ ih hq5_eq r hr
  rw [pow_succ' (qPoch M ((X : PowerSeries ℂ) ^ 5)) 5]
  exact hmul_congr _ _ _ _ (fun r _ => rfl) (fun r hr => (hpow5_eq 5 r hr).symm) d le_rfl

/-- Formal power series version of Ramanujan's Most Beautiful Identity in `PowerSeries ℤ`! -/
private lemma ramanujan_powerSeries :
    let E := PowerSeries.pentagonalSeries ℤ
    let P5 := PowerSeries.mk fun n => (Fintype.card (Nat.Partition (5 * n + 4)) : ℤ)
    P5 * E ^ 6 = PowerSeries.C 5 * (expandPow 5 E) ^ 5 := by
  set E := PowerSeries.pentagonalSeries ℤ
  set A := slice5 0 E
  set B := expandPow 25 E
  set C' := PowerSeries.mk fun n => if n % 5 = 0 then -E.coeff (n + 2) else 0
  obtain ⟨hA_sp, hB_sp, hC_sp, hE_eq, hAC⟩ := pentagonal_five_dissection
  change IsFiveSparse A at hA_sp
  change IsFiveSparse B at hB_sp
  change IsFiveSparse C' at hC_sp
  change E = A - X * B - X ^ 2 * C' at hE_eq
  change A * C' = B ^ 2 at hAC
  -- Define Hirschhorn's cofactor `H ∈ PowerSeries ℤ`!
  set H : PowerSeries ℤ :=
    A ^ 4 + X * (A ^ 3 * B) + X ^ 2 * (2 * A ^ 2 * B ^ 2) + X ^ 3 * (3 * A * B ^ 3) +
    X ^ 4 * (5 * B ^ 4) - X ^ 5 * (3 * B ^ 3 * C') + X ^ 6 * (2 * B ^ 2 * C' ^ 2) -
    X ^ 7 * (B * C' ^ 3) + X ^ 8 * C' ^ 4
  -- Prove `B * E * H = (expandPow 5 E) ^ 6` via `norm_pentagonal_complex`!
  have hBEH : B * E * H = (expandPow 5 E) ^ 6 := by
    -- Lift to `PowerSeries ℂ` where `Int.castRingHom ℂ` is injective on coefficients!
    let φ : PowerSeries ℤ →+* PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ)
    have hφ_inj : Function.Injective φ := by
      intro f g h; ext n
      have := congrArg (PowerSeries.coeff n) h
      simp only [φ, PowerSeries.coeff_map, Int.coe_castRingHom] at this
      exact Int.cast_injective this
    apply hφ_inj
    have hφ_exp : ∀ (d : ℕ) (f : PowerSeries ℤ), φ (expandPow d f) = expandPow d (φ f) := by
      intro d f; ext n; simp only [φ, coeff_expandPow, PowerSeries.coeff_map]; split_ifs <;> simp
    have hφ_sp : ∀ (f : PowerSeries ℤ), IsFiveSparse f → IsFiveSparse (φ f) := by
      intro f hf n hn; simp only [φ, PowerSeries.coeff_map, hf n hn, map_zero]
    have hnorm := norm_pentagonal_complex
    dsimp only at hnorm
    -- Show `∏_{k < 5} scaleX (ζ^k) (φ E) = φ E * φ H` using `E = A - X*B - X^2*C'` and `A*C' = B^2`!
    have hE_C : φ E = φ A - X * φ B - X ^ 2 * φ C' := by
      conv_lhs => rw [hE_eq]
      simp [φ, map_sub, map_mul, map_pow, PowerSeries.map_X]
    have hprod_eq : ∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) (φ E) = φ E * φ H := by
      have hscale_E : ∀ k : ℕ, scaleX (zeta5 ^ k) (φ E) =
          φ A - PowerSeries.C (zeta5 ^ k) * (X * φ B) - PowerSeries.C (zeta5 ^ (2 * k)) * (X ^ 2 * φ C') := by
        intro k
        have hz5 : (zeta5 ^ k) ^ 5 = 1 := by
          rw [← pow_mul, mul_comm k 5, pow_mul, zeta5_pow_five, one_pow]
        have hscale_X : scaleX (zeta5 ^ k) (X : PowerSeries ℂ) = PowerSeries.C (zeta5 ^ k) * X := by
          simpa using scaleX_X_pow (zeta5 ^ k) 1
        rw [hE_C, scaleX_sub, scaleX_sub, scaleX_five_sparse hz5 (hφ_sp A hA_sp),
          scaleX_mul, scaleX_mul, scaleX_five_sparse hz5 (hφ_sp B hB_sp),
          scaleX_five_sparse hz5 (hφ_sp C' hC_sp), hscale_X, scaleX_X_pow]
        simp only [← pow_mul, mul_comm k 2]
        ring
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_one]
      have hscale_1 : scaleX (1 : ℂ) (φ E) = φ E := by ext n; simp [coeff_scaleX]
      simp only [pow_zero, hscale_1, hscale_E]
      have hH_C : φ H =
          (φ A) ^ 4 + X * ((φ A) ^ 3 * φ B) + X ^ 2 * (2 * (φ A) ^ 2 * (φ B) ^ 2) +
          X ^ 3 * (3 * φ A * (φ B) ^ 3) + X ^ 4 * (5 * (φ B) ^ 4) -
          X ^ 5 * (3 * (φ B) ^ 3 * φ C') + X ^ 6 * (2 * (φ B) ^ 2 * (φ C') ^ 2) -
          X ^ 7 * (φ B * (φ C') ^ 3) + X ^ 8 * (φ C') ^ 4 := by
        simp only [H, φ, map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X]
      rw [hH_C]
      have hAC_C : φ A * φ C' = (φ B) ^ 2 := by
        rw [← map_mul, hAC, map_pow]
      set a := φ A
      set b := φ B
      set c := φ C'
      set W : PowerSeries ℂ := PowerSeries.C zeta5
      have hW5 : W ^ 5 = 1 := by simp only [W, ← map_pow, zeta5_pow_five, map_one]
      have hWsum : 1 + W + W ^ 2 + W ^ 3 + W ^ 4 = 0 := by
        have h1 : PowerSeries.C (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = 0 := by
          rw [zeta5_sum_eq_zero, map_zero]
        simpa only [W, map_add, map_pow, map_one] using h1
      have hCW : ∀ k : ℕ, PowerSeries.C (zeta5 ^ k) = W ^ k := fun k => by simp [W, map_pow]
      simp only [hCW]
      -- Show the product of the 4 conjugate factors `(k = 1, 2, 3, 4)` equals `φ H`!
      have h4 : (a - W ^ 1 * (X * b) - W ^ (2 * 1) * (X ^ 2 * c)) *
          (a - W ^ 2 * (X * b) - W ^ (2 * 2) * (X ^ 2 * c)) *
          (a - W ^ 3 * (X * b) - W ^ (2 * 3) * (X ^ 2 * c)) *
          (a - W ^ 4 * (X * b) - W ^ (2 * 4) * (X ^ 2 * c)) =
          a ^ 4 + X * (a ^ 3 * b) + X ^ 2 * (2 * a ^ 2 * b ^ 2) +
          X ^ 3 * (3 * a * b ^ 3) + X ^ 4 * (5 * b ^ 4) -
          X ^ 5 * (3 * b ^ 3 * c) + X ^ 6 * (2 * b ^ 2 * c ^ 2) -
          X ^ 7 * (b * c ^ 3) + X ^ 8 * c ^ 4 := by
        have hW6 : W ^ 6 = W := by rw [show (6 : ℕ) = 5 + 1 by rfl, pow_add, hW5, one_mul, pow_one]
        have hW8 : W ^ 8 = W ^ 3 := by rw [show (8 : ℕ) = 5 + 3 by rfl, pow_add, hW5, one_mul]
        rw [show (2 * 1 : ℕ) = 2 by rfl, show (2 * 2 : ℕ) = 4 by rfl,
          show (2 * 3 : ℕ) = 6 by rfl, show (2 * 4 : ℕ) = 8 by rfl, hW6, hW8]
        -- Replace `a * c = b^2` after reducing powers of `W` mod `W^5 = 1` and `1 + W + W^2 + W^3 + W^4 = 0`!
        have hW4 : W ^ 4 = -(1 + W + W ^ 2 + W ^ 3) := by
          have := hWsum; linear_combination this
        have hW_id :
            (a - W * (X * b) - W ^ 2 * (X ^ 2 * c)) *
            (a - W ^ 2 * (X * b) - W ^ 4 * (X ^ 2 * c)) *
            (a - W ^ 3 * (X * b) - W * (X ^ 2 * c)) *
            (a - W ^ 4 * (X * b) - W ^ 3 * (X ^ 2 * c)) =
            a ^ 4 + X * a ^ 3 * b + X ^ 2 * (a ^ 2 * b ^ 2 + a ^ 3 * c) +
            X ^ 3 * (a * b ^ 3 + 2 * a ^ 2 * b * c) +
            X ^ 4 * (b ^ 4 + 3 * a * b ^ 2 * c + a ^ 2 * c ^ 2) -
            X ^ 5 * (b ^ 3 * c + 2 * a * b * c ^ 2) +
            X ^ 6 * (b ^ 2 * c ^ 2 + a * c ^ 3) -
            X ^ 7 * (b * c ^ 3) + X ^ 8 * c ^ 4 := by
          -- Reduce both sides using `W^5 = 1` and `1 + W + W^2 + W^3 + W^4 = 0`
          have hsub : (a - W * (X * b) - W ^ 2 * (X ^ 2 * c)) *
              (a - W ^ 2 * (X * b) - W ^ 4 * (X ^ 2 * c)) *
              (a - W ^ 3 * (X * b) - W * (X ^ 2 * c)) *
              (a - W ^ 4 * (X * b) - W ^ 3 * (X ^ 2 * c)) -
              (a ^ 4 + X * a ^ 3 * b + X ^ 2 * (a ^ 2 * b ^ 2 + a ^ 3 * c) +
               X ^ 3 * (a * b ^ 3 + 2 * a ^ 2 * b * c) +
               X ^ 4 * (b ^ 4 + 3 * a * b ^ 2 * c + a ^ 2 * c ^ 2) -
               X ^ 5 * (b ^ 3 * c + 2 * a * b * c ^ 2) +
               X ^ 6 * (b ^ 2 * c ^ 2 + a * c ^ 3) -
               X ^ 7 * (b * c ^ 3) + X ^ 8 * c ^ 4) = 0 := by
            -- Expand as a polynomial in `W` and substitute `W^5 = 1` repeatedly via `ring_nf` + `hW5` + `hW4`!
            have hp : ∀ k : ℕ, W ^ (k + 5) = W ^ k := fun k => by rw [pow_add, hW5, mul_one]
            ring_nf
            simp only [
              show W ^ 13 = W ^ 3 by rw [show (13 : ℕ) = 3 + 5 + 5 by rfl, hp, hp],
              show W ^ 12 = W ^ 2 by rw [show (12 : ℕ) = 2 + 5 + 5 by rfl, hp, hp],
              show W ^ 11 = W by rw [show (11 : ℕ) = 1 + 5 + 5 by rfl, hp, hp, pow_one],
              show W ^ 10 = 1 by rw [show (10 : ℕ) = 0 + 5 + 5 by rfl, hp, hp, pow_zero],
              show W ^ 9 = W ^ 4 by rw [show (9 : ℕ) = 4 + 5 by rfl, hp],
              show W ^ 8 = W ^ 3 by rw [show (8 : ℕ) = 3 + 5 by rfl, hp],
              show W ^ 7 = W ^ 2 by rw [show (7 : ℕ) = 2 + 5 by rfl, hp],
              show W ^ 6 = W by rw [show (6 : ℕ) = 1 + 5 by rfl, hp, pow_one],
              hW5, hW4]
            ring
          exact sub_eq_zero.mp hsub
        rw [pow_one, hW_id]
        have h0 : a * c - b ^ 2 = 0 := sub_eq_zero.mpr hAC_C
        linear_combination
          (X ^ 2 * a ^ 2 + 2 * X ^ 3 * a * b + X ^ 4 * (3 * b ^ 2 + a * c + b ^ 2) -
           2 * X ^ 5 * b * c + X ^ 6 * c ^ 2) * h0
      calc φ E * (a - W ^ 1 * (X * b) - W ^ (2 * 1) * (X ^ 2 * c)) *
            (a - W ^ 2 * (X * b) - W ^ (2 * 2) * (X ^ 2 * c)) *
            (a - W ^ 3 * (X * b) - W ^ (2 * 3) * (X ^ 2 * c)) *
            (a - W ^ 4 * (X * b) - W ^ (2 * 4) * (X ^ 2 * c))
          = φ E * ((a - W ^ 1 * (X * b) - W ^ (2 * 1) * (X ^ 2 * c)) *
            (a - W ^ 2 * (X * b) - W ^ (2 * 2) * (X ^ 2 * c)) *
            (a - W ^ 3 * (X * b) - W ^ (2 * 3) * (X ^ 2 * c)) *
            (a - W ^ 4 * (X * b) - W ^ (2 * 4) * (X ^ 2 * c))) := by ring
        _ = φ E * _ := by rw [h4]
    calc φ (B * E * H)
        = expandPow 25 (φ E) * (φ E * φ H) := by simp only [B, map_mul, hφ_exp]; ring
      _ = expandPow 25 (φ E) * ∏ k ∈ Finset.range 5, scaleX (zeta5 ^ k) (φ E) := by rw [← hprod_eq]
      _ = (expandPow 5 (φ E)) ^ 6 := hnorm
      _ = φ ((expandPow 5 E) ^ 6) := by simp only [map_pow, hφ_exp]
  -- Multiply `B * E * H = (expandPow 5 E) ^ 6` by `partSeries` (where `partSeries * E = 1`)!
  have hPH : partSeries * (expandPow 5 E) ^ 6 = B * H := by
    calc partSeries * (expandPow 5 E) ^ 6
        = partSeries * (B * E * H) := by rw [hBEH]
      _ = (partSeries * E) * (B * H) := by ring
      _ = 1 * (B * H) := by rw [partSeries_mul_pentagonal]
      _ = B * H := one_mul _
  -- Extract `slice5 4` of both sides!
  have hslice_mul : ∀ (f g : PowerSeries ℤ), IsFiveSparse g →
      slice5 4 (f * g) = slice5 4 f * g := by
    intro f g hg; ext n
    rw [coeff_slice5, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    split_ifs with h4
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp2 : p.2 % 5 = 0
      · rw [coeff_slice5, if_pos (by omega)]
      · rw [hg p.2 hp2, mul_zero, mul_zero]
    · symm; refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp2 : p.2 % 5 = 0
      · rw [coeff_slice5, if_neg (by omega), zero_mul]
      · rw [hg p.2 hp2, mul_zero]
  have hsp_slice4 : ∀ (s : ℕ) (f : PowerSeries ℤ), IsFiveSparse f →
      slice5 4 (X ^ s * f) = if s % 5 = 4 then X ^ s * f else 0 := by
    intro s f hf; ext n
    rw [coeff_slice5, PowerSeries.coeff_X_pow_mul']
    by_cases hsr : s % 5 = 4
    · rw [if_pos hsr, PowerSeries.coeff_X_pow_mul']
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact (hf (n - s) (by omega)).symm
      · rfl
    · rw [if_neg hsr, map_zero]
      split_ifs with h1 h2
      · exact hf (n - s) (by omega)
      · rfl
      · rfl
  have hslice_add : ∀ f g : PowerSeries ℤ, slice5 4 (f + g) = slice5 4 f + slice5 4 g := by
    intro f g; ext n; simp only [map_add, coeff_slice5]; split_ifs <;> simp
  have hslice_sub : ∀ f g : PowerSeries ℤ, slice5 4 (f - g) = slice5 4 f - slice5 4 g := by
    intro f g; ext n; simp only [map_sub, coeff_slice5]; split_ifs <;> simp
  have hslice_H : slice5 4 H = X ^ 4 * (5 * B ^ 4) := by
    have hsp0 : IsFiveSparse (A ^ 4) := isFiveSparse_pow hA_sp 4
    have hsp1 : IsFiveSparse (A ^ 3 * B) := isFiveSparse_mul (isFiveSparse_pow hA_sp 3) hB_sp
    have hsp2 : IsFiveSparse (2 * A ^ 2 * B ^ 2) :=
      isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 2) (isFiveSparse_pow hA_sp 2)) (isFiveSparse_pow hB_sp 2)
    have hsp3 : IsFiveSparse (3 * A * B ^ 3) :=
      isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 3) hA_sp) (isFiveSparse_pow hB_sp 3)
    have hsp4 : IsFiveSparse (5 * B ^ 4) := isFiveSparse_mul (isFiveSparse_C 5) (isFiveSparse_pow hB_sp 4)
    have hsp5 : IsFiveSparse (3 * B ^ 3 * C') :=
      isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 3) (isFiveSparse_pow hB_sp 3)) hC_sp
    have hsp6 : IsFiveSparse (2 * B ^ 2 * C' ^ 2) :=
      isFiveSparse_mul (isFiveSparse_mul (isFiveSparse_C 2) (isFiveSparse_pow hB_sp 2)) (isFiveSparse_pow hC_sp 2)
    have hsp7 : IsFiveSparse (B * C' ^ 3) := isFiveSparse_mul hB_sp (isFiveSparse_pow hC_sp 3)
    have hsp8 : IsFiveSparse (C' ^ 4) := isFiveSparse_pow hC_sp 4
    have hH_rew : H =
        X ^ 0 * A ^ 4 + X ^ 1 * (A ^ 3 * B) + X ^ 2 * (2 * A ^ 2 * B ^ 2) + X ^ 3 * (3 * A * B ^ 3) +
        X ^ 4 * (5 * B ^ 4) - X ^ 5 * (3 * B ^ 3 * C') + X ^ 6 * (2 * B ^ 2 * C' ^ 2) -
        X ^ 7 * (B * C' ^ 3) + X ^ 8 * C' ^ 4 := by simp only [H]; ring
    rw [hH_rew, hslice_add, hslice_sub, hslice_add, hslice_sub, hslice_add, hslice_add, hslice_add, hslice_add,
      hsp_slice4 0 _ hsp0, hsp_slice4 1 _ hsp1, hsp_slice4 2 _ hsp2, hsp_slice4 3 _ hsp3,
      hsp_slice4 4 _ hsp4, hsp_slice4 5 _ hsp5, hsp_slice4 6 _ hsp6, hsp_slice4 7 _ hsp7,
      hsp_slice4 8 _ hsp8]
    norm_num
  have hs4_eq := congrArg (slice5 4) hPH
  rw [hslice_mul partSeries ((expandPow 5 E) ^ 6) (isFiveSparse_pow (expandPow_five_sparse 5 dvd_rfl E) 6),
    mul_comm B H, hslice_mul H B hB_sp, hslice_H] at hs4_eq
  -- Compare `coeff (5 * n + 4)` on both sides!
  set P5 : PowerSeries ℤ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition (5 * n + 4)) : ℤ)
  have hs4_P : slice5 4 partSeries = X ^ 4 * expandPow 5 P5 := by
    ext n; rw [coeff_slice5, PowerSeries.coeff_X_pow_mul']
    by_cases hmod : n % 5 = 4
    · rw [if_pos hmod, if_pos (by omega : 4 ≤ n), coeff_expandPow]
      have hdvd : 5 ∣ n - 4 := ⟨n / 5, by omega⟩
      rw [if_pos hdvd]
      simp only [partSeries, P5, PowerSeries.coeff_mk]
      rw [show 5 * ((n - 4) / 5) + 4 = n by omega]
    · rw [if_neg hmod]
      split_ifs with h4
      · rw [coeff_expandPow, if_neg (by omega)]
      · rfl
  have hB_eq : B = expandPow 5 (expandPow 5 E) := by
    simp only [B]; rw [expandPow_comp 5 5 (by omega) (by omega)]
  have hs4_final : X ^ 4 * expandPow 5 (P5 * E ^ 6) = X ^ 4 * expandPow 5 (PowerSeries.C 5 * (expandPow 5 E) ^ 5) := by
    calc X ^ 4 * expandPow 5 (P5 * E ^ 6)
        = (X ^ 4 * expandPow 5 P5) * (expandPow 5 E) ^ 6 := by
            rw [expandPow_mul 5 (by omega), expandPow_pow 5 (by omega)]; ring
      _ = slice5 4 partSeries * (expandPow 5 E) ^ 6 := by rw [hs4_P]
      _ = X ^ 4 * (5 * B ^ 4) * B := hs4_eq
      _ = X ^ 4 * (PowerSeries.C 5 * (expandPow 5 (expandPow 5 E)) ^ 5) := by
            rw [← hB_eq, show (5 : PowerSeries ℤ) = PowerSeries.C 5 by rfl]; ring
      _ = X ^ 4 * expandPow 5 (PowerSeries.C 5 * (expandPow 5 E) ^ 5) := by
            rw [expandPow_C_mul, expandPow_pow 5 (by omega)]
  ext n
  have hc := congrArg (PowerSeries.coeff (5 * n + 4)) hs4_final
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    if_pos (by omega : 4 ≤ 5 * n + 4), if_pos (by omega : 4 ≤ 5 * n + 4)] at hc
  simp only [Nat.add_sub_cancel, coeff_expandPow, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left n (by omega : 0 < 5)] at hc
  exact hc

/-! ### Part 4: Analytic Evaluation on `‖q‖ < 1` in `ℂ` -/

private lemma abs_coeff_qPoch_le_partProd (M : ℕ) :
    ∀ n : ℕ, |(qPoch M (X : PowerSeries ℤ)).coeff n| ≤ (partProd M).coeff n := by
  induction M with
  | zero =>
    intro n; unfold qPoch partProd
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ M ih =>
    intro n
    rw [qPoch_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
    have hstep : (partProd (M + 1)).coeff n =
        ∑ r ∈ Finset.range (n + 1), (partProd M).coeff r * if M + 1 ∣ n - r then 1 else 0 := by
      unfold partProd
      rw [Finset.prod_range_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s =>
          (∏ m ∈ Finset.range M, geomSeries (m + 1)).coeff r * (geomSeries (M + 1)).coeff s)]
      simp only [geomSeries, PowerSeries.coeff_mk]
    rw [hstep]
    have hterm_nn : ∀ r ∈ Finset.range (n + 1),
        0 ≤ (partProd M).coeff r * if M + 1 ∣ n - r then 1 else 0 := fun r _ =>
      mul_nonneg (coeff_partProd_nonneg M r) (by split_ifs <;> norm_num)
    by_cases hle : M + 1 ≤ n
    · rw [if_pos hle]
      have htri : |(qPoch M (X : PowerSeries ℤ)).coeff n - (qPoch M (X : PowerSeries ℤ)).coeff (n - (M + 1))| ≤
          |(qPoch M (X : PowerSeries ℤ)).coeff n| + |(qPoch M (X : PowerSeries ℤ)).coeff (n - (M + 1))| :=
        abs_sub _ _
      have h1 : |(qPoch M (X : PowerSeries ℤ)).coeff n| + |(qPoch M (X : PowerSeries ℤ)).coeff (n - (M + 1))| ≤
          (partProd M).coeff n + (partProd M).coeff (n - (M + 1)) := add_le_add (ih n) (ih (n - (M + 1)))
      have hpair : (partProd M).coeff n + (partProd M).coeff (n - (M + 1)) ≤
          ∑ r ∈ Finset.range (n + 1), (partProd M).coeff r * if M + 1 ∣ n - r then 1 else 0 := by
        have hsub_mem : ({n, n - (M + 1)} : Finset ℕ) ⊆ Finset.range (n + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub_mem (fun r hr _ => hterm_nn r hr)
        have hne : n ≠ n - (M + 1) := by omega
        rw [Finset.sum_pair hne, Nat.sub_self, if_pos (dvd_zero _), mul_one,
          show n - (n - (M + 1)) = M + 1 by omega, if_pos dvd_rfl, mul_one] at hsum_le
        exact hsum_le
      exact htri.trans (h1.trans hpair)
    · rw [if_neg hle, sub_zero]
      have h1 : |(qPoch M (X : PowerSeries ℤ)).coeff n| ≤ (partProd M).coeff n := ih n
      have h2 : (partProd M).coeff n ≤
          ∑ r ∈ Finset.range (n + 1), (partProd M).coeff r * if M + 1 ∣ n - r then 1 else 0 := by
        have hle1 := Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (Nat.lt_succ_self n))
        simpa [Nat.sub_self] using hle1
      exact h1.trans h2

private lemma summable_partition_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ) * r ^ n := by
  -- Bound partial sums `∑_{n < N} p(n) r^n ≤ ∏_{m < N} (1 - r^(m+1))⁻¹ ≤ (∏' m, (1 - r^(m+1)))⁻¹`!
  have hgeom : Summable fun m : ℕ => ‖-(r ^ (m + 1))‖ := by
    have h1 : Summable fun m : ℕ => r ^ m := summable_geometric_of_lt_one hr0 hr1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (h1.mul_left r)
    rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hr0 _), pow_succ']
  have hmult : Multipliable fun m : ℕ => (1 : ℝ) - r ^ (m + 1) := by
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hgeom
  have hfac_pos : ∀ m : ℕ, 0 < 1 - r ^ (m + 1) := fun m => by
    have : r ^ (m + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
    linarith
  have htprod_pos : 0 < ∏' m : ℕ, (1 - r ^ (m + 1)) := by
    have hne : ∏' m : ℕ, (1 - r ^ (m + 1)) ≠ 0 := by
      simpa [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable
        (fun m => by simpa [sub_eq_add_neg] using (hfac_pos m).ne') hgeom
    have hge : 0 ≤ ∏' m : ℕ, (1 - r ^ (m + 1)) :=
      ge_of_tendsto' hmult.hasProd.tendsto_prod_nat fun N =>
        Finset.prod_nonneg fun m _ => (hfac_pos m).le
    exact lt_of_le_of_ne hge hne.symm
  -- For every `N`, `∏' m, (1 - r^(m+1)) ≤ ∏ m < N, (1 - r^(m+1))`
  have htprod_le : ∀ N : ℕ, ∏' m : ℕ, (1 - r ^ (m + 1)) ≤ ∏ m ∈ Finset.range N, (1 - r ^ (m + 1)) := by
    intro N
    refine le_of_tendsto hmult.hasProd.tendsto_prod_nat ?_
    rw [Filter.eventually_atTop]
    refine ⟨N, fun M hM => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [Finset.prod_range_add]
    have htail_le : ∏ j ∈ Finset.range t, (1 - r ^ (N + j + 1)) ≤ 1 :=
      Finset.prod_le_one (fun j _ => (hfac_pos _).le) (fun j _ => by linarith [pow_nonneg hr0 (N + j + 1)])
    have hpre_nn : 0 ≤ ∏ m ∈ Finset.range N, (1 - r ^ (m + 1)) :=
      Finset.prod_nonneg fun m _ => (hfac_pos m).le
    nlinarith
  -- Induction on `M`: `∑ n < N, ((partProd M).coeff n : ℝ) * r^n ≤ ∏ m < M, (1 - r^(m+1))⁻¹`!
  have hpart_bound : ∀ (M N : ℕ),
      ∑ n ∈ Finset.range N, ((partProd M).coeff n : ℝ) * r ^ n ≤
      ∏ m ∈ Finset.range M, (1 - r ^ (m + 1))⁻¹ := by
    intro M
    induction M with
    | zero =>
      intro N; simp only [Finset.range_zero, Finset.prod_empty]
      cases N with
      | zero => simp
      | succ N =>
        rw [Finset.sum_eq_single 0]
        · unfold partProd; simp
        · intro n _ hn0; unfold partProd; simp [PowerSeries.coeff_one, hn0]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
    | succ M ih =>
      intro N
      rw [Finset.prod_range_succ]
      have hstep : ∀ n : ℕ, ((partProd (M + 1)).coeff n : ℝ) * r ^ n =
          ∑ k ∈ Finset.range (n + 1),
            ((partProd M).coeff k : ℝ) * r ^ k * (if M + 1 ∣ n - k then r ^ (n - k) else 0) := by
        intro n
        have hc : (partProd (M + 1)).coeff n =
            ∑ k ∈ Finset.range (n + 1), (partProd M).coeff k * if M + 1 ∣ n - k then 1 else 0 := by
          unfold partProd
          rw [Finset.prod_range_succ, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
              (∏ m ∈ Finset.range M, geomSeries (m + 1)).coeff a * (geomSeries (M + 1)).coeff b)]
          simp only [geomSeries, PowerSeries.coeff_mk]
        rw [hc]; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        split_ifs
        · rw [mul_one, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : k ≤ n)]
        · simp
      rw [Finset.sum_congr rfl fun n _ => hstep n]
      -- Bound double sum by `(∑ k < N, ((partProd M).coeff k : ℝ) * r^k) * (∑ j < N, (r^(M+1))^j)`!
      have hdouble :
          (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
            ((partProd M).coeff k : ℝ) * r ^ k * (if M + 1 ∣ n - k then r ^ (n - k) else 0)) ≤
          (∑ k ∈ Finset.range N, ((partProd M).coeff k : ℝ) * r ^ k) *
            ∑ j ∈ Finset.range N, (r ^ (M + 1)) ^ j := by
        rw [Finset.sum_mul]
        trans ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
            if k ≤ n ∧ M + 1 ∣ n - k then ((partProd M).coeff k : ℝ) * r ^ k * r ^ (n - k) else 0
        · refine le_of_eq (Finset.sum_congr rfl fun n hn => ?_)
          rw [Finset.mem_range] at hn
          have hcongr : ∑ k ∈ Finset.range (n + 1),
              ((partProd M).coeff k : ℝ) * r ^ k * (if M + 1 ∣ n - k then r ^ (n - k) else 0) =
            ∑ k ∈ Finset.range (n + 1),
              if k ≤ n ∧ M + 1 ∣ n - k then ((partProd M).coeff k : ℝ) * r ^ k * r ^ (n - k) else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            by_cases h : M + 1 ∣ n - k
            · rw [if_pos h, if_pos ⟨by omega, h⟩]
            · rw [if_neg h, mul_zero, if_neg (fun h' => h h'.2)]
          rw [hcongr]
          exact Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N)) fun k _ hnot => by
            rw [Finset.mem_range] at hnot; exact if_neg (by omega)
        · rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [Finset.mul_sum]
          -- Map each `n` with `k ≤ n < N` and `M + 1 ∣ n - k` injectively to `j = (n - k) / (M + 1) < N`!
          have hle_j : ∑ n ∈ (Finset.range N).filter (fun n => k ≤ n ∧ M + 1 ∣ n - k),
              ((partProd M).coeff k : ℝ) * r ^ k * r ^ (n - k) ≤
              ∑ j ∈ Finset.range N, ((partProd M).coeff k : ℝ) * r ^ k * (r ^ (M + 1)) ^ j := by
            have hsub : ((Finset.range N).filter (fun n => k ≤ n ∧ M + 1 ∣ n - k)).image (fun n => (n - k) / (M + 1)) ⊆
                Finset.range N := by
              intro j hj; rw [Finset.mem_image] at hj; obtain ⟨n, hn, rfl⟩ := hj
              rw [Finset.mem_filter, Finset.mem_range] at hn
              rw [Finset.mem_range]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
            have hinj : Set.InjOn (fun n => (n - k) / (M + 1))
                ((Finset.range N).filter (fun n => k ≤ n ∧ M + 1 ∣ n - k)) := by
              intro n₁ hn₁ n₂ hn₂ h
              rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
              obtain ⟨q₁, hq₁⟩ := hn₁.2.2; obtain ⟨q₂, hq₂⟩ := hn₂.2.2
              have h1 : (n₁ - k) / (M + 1) = q₁ := by rw [hq₁, Nat.mul_div_cancel_left _ (by omega)]
              have h2 : (n₂ - k) / (M + 1) = q₂ := by rw [hq₂, Nat.mul_div_cancel_left _ (by omega)]
              dsimp only at h; rw [h1, h2] at h; subst h; omega
            have heq_img : ∑ n ∈ (Finset.range N).filter (fun n => k ≤ n ∧ M + 1 ∣ n - k),
                ((partProd M).coeff k : ℝ) * r ^ k * r ^ (n - k) =
                ∑ j ∈ ((Finset.range N).filter (fun n => k ≤ n ∧ M + 1 ∣ n - k)).image (fun n => (n - k) / (M + 1)),
                  ((partProd M).coeff k : ℝ) * r ^ k * (r ^ (M + 1)) ^ j := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_filter] at hn
              obtain ⟨q, hq⟩ := hn.2.2
              rw [hq, Nat.mul_div_cancel_left q (by omega), pow_mul]
            rw [heq_img]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
              mul_nonneg (mul_nonneg (by exact_mod_cast coeff_partProd_nonneg M k) (pow_nonneg hr0 k))
                (pow_nonneg (pow_nonneg hr0 _) j)
          rw [← Finset.sum_filter]
          exact hle_j
      -- Combine with `∑ j < N, (r^(M+1))^j ≤ (1 - r^(M+1))⁻¹` and `ih N`!
      have hgeom_le : ∑ j ∈ Finset.range N, (r ^ (M + 1)) ^ j ≤ (1 - r ^ (M + 1))⁻¹ := by
        have hpos : 0 < 1 - r ^ (M + 1) := hfac_pos M
        rw [geom_sum_eq (pow_lt_one₀ hr0 hr1 (by omega)).ne, div_eq_mul_inv]
        have hnum : (r ^ (M + 1)) ^ N - 1 = -(1 - (r ^ (M + 1)) ^ N) := by ring
        have hden : r ^ (M + 1) - 1 = -(1 - r ^ (M + 1)) := by ring
        rw [hnum, hden, inv_neg, neg_mul_neg]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) (by linarith [pow_nonneg (pow_nonneg hr0 (M + 1)) N])
      have hS_nn : 0 ≤ ∑ k ∈ Finset.range N, ((partProd M).coeff k : ℝ) * r ^ k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast coeff_partProd_nonneg M k) (pow_nonneg hr0 k)
      have hG_nn : 0 ≤ ∑ j ∈ Finset.range N, (r ^ (M + 1)) ^ j :=
        Finset.sum_nonneg fun j _ => pow_nonneg (pow_nonneg hr0 _) j
      exact hdouble.trans ((mul_le_mul (ih N) hgeom_le hG_nn (Finset.prod_nonneg fun m _ => inv_nonneg.mpr (hfac_pos m).le)))
  refine summable_of_sum_range_le (c := (∏' m : ℕ, (1 - r ^ (m + 1)))⁻¹)
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) fun N => ?_
  have hEq : ∑ n ∈ Finset.range N, (Fintype.card (Nat.Partition n) : ℝ) * r ^ n =
      ∑ n ∈ Finset.range N, ((partProd N).coeff n : ℝ) * r ^ n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have h1 := coeff_partProd_eq_partition N n (by omega)
    congr 1; exact_mod_cast h1.symm
  rw [hEq]
  refine (hpart_bound N N).trans ?_
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ htprod_pos (htprod_le N)

private noncomputable def evalPS (f : PowerSeries ℤ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (f.coeff n : ℂ) * q ^ n

private def IsAbsConv (f : PowerSeries ℤ) (q : ℂ) : Prop :=
  Summable fun n : ℕ => ‖(f.coeff n : ℂ) * q ^ n‖

private lemma isAbsConv_mul {f g : PowerSeries ℤ} {q : ℂ}
    (hf : IsAbsConv f q) (hg : IsAbsConv g q) : IsAbsConv (f * g) q := by
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h1
  rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  have heq : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((f.coeff p.1 * g.coeff p.2 : ℤ) : ℂ) * q ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((f.coeff p.1 : ℂ) * q ^ p.1) * ((g.coeff p.2 : ℂ) * q ^ p.2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    push_cast; rw [← hp, pow_add]; ring
  rw [heq]

private lemma evalPS_mul {f g : PowerSeries ℤ} {q : ℂ}
    (hf : IsAbsConv f q) (hg : IsAbsConv g q) :
    evalPS (f * g) q = evalPS f q * evalPS g q := by
  unfold evalPS
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  push_cast; rw [← hp, pow_add]; ring

private lemma isAbsConv_pow {f : PowerSeries ℤ} {q : ℂ} (hf : IsAbsConv f q) :
    ∀ k : ℕ, IsAbsConv (f ^ k) q
  | 0 => by
    unfold IsAbsConv
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [PowerSeries.coeff_one, hn]
  | k + 1 => by rw [pow_succ]; exact isAbsConv_mul (isAbsConv_pow hf k) hf

private lemma evalPS_pow {f : PowerSeries ℤ} {q : ℂ} (hf : IsAbsConv f q) :
    ∀ k : ℕ, evalPS (f ^ k) q = (evalPS f q) ^ k
  | 0 => by
    unfold evalPS
    rw [pow_zero, tsum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro n hn; simp [PowerSeries.coeff_one, hn]
  | k + 1 => by
    rw [pow_succ, pow_succ, evalPS_mul (isAbsConv_pow hf k) hf, evalPS_pow hf k]

private lemma evalPS_C_mul (c : ℤ) (f : PowerSeries ℤ) (q : ℂ) :
    evalPS (PowerSeries.C c * f) q = (c : ℂ) * evalPS f q := by
  unfold evalPS
  rw [← tsum_mul_left]
  refine tsum_congr fun n => by rw [PowerSeries.coeff_C_mul]; push_cast; ring

private lemma norm_pentagonal_coeff_le_one (n : ℕ) :
    ‖((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ)‖ ≤ 1 := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    have hsq : (Int.negOnePow k : ℤ) * (Int.negOnePow k : ℤ) = 1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add, show k + k = 2 * k by ring, Int.negOnePow_two_mul]
      rfl
    have h1 : (Int.negOnePow k : ℤ) = 1 ∨ (Int.negOnePow k : ℤ) = -1 := by
      have hfac : ((Int.negOnePow k : ℤ) - 1) * ((Int.negOnePow k : ℤ) + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
    rcases h1 with h1 | h1 <;> rw [h1] <;> simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]; simp

private lemma isAbsConv_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    IsAbsConv (PowerSeries.pentagonalSeries ℤ) q := by
  have hgeom : Summable fun n : ℕ => ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_mul, norm_pow]
  nlinarith [norm_pentagonal_coeff_le_one n, pow_nonneg (norm_nonneg q) n]

private lemma isAbsConv_expandPow5_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    IsAbsConv (expandPow 5 (PowerSeries.pentagonalSeries ℤ)) q := by
  have hgeom : Summable fun n : ℕ => ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_mul, norm_pow, coeff_expandPow]
  split_ifs
  · nlinarith [norm_pentagonal_coeff_le_one (n / 5), pow_nonneg (norm_nonneg q) n]
  · simp [pow_nonneg (norm_nonneg q) n]

private lemma evalPS_pentagonal_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    evalPS (PowerSeries.pentagonalSeries ℤ) q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  have hgeom : Summable fun m : ℕ => ‖-(q ^ (m + 1))‖ := by
    have h1 : Summable fun m : ℕ => ‖q‖ ^ m := summable_geometric_of_lt_one (norm_nonneg q) hq
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (h1.mul_left ‖q‖)
    rw [norm_neg, norm_pow, pow_succ']
  have hmult : Multipliable fun m : ℕ => (1 : ℂ) - q ^ (m + 1) := by
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hgeom
  have ht1 : Tendsto (fun M => qPoch M q) atTop (𝓝 (∏' n : ℕ, (1 - q ^ (n + 1)))) :=
    hmult.hasProd.tendsto_prod_nat
  have htri_succ : ∀ N : ℕ, (N + 1) * (N + 2) / 2 = N * (N + 1) / 2 + (N + 1) := fun N => by
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (N + 1)).two_dvd
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self N).two_dvd
    have h3 : (N + 1) * (N + 2) = N * (N + 1) + 2 * (N + 1) := by ring
    omega
  have hfin : ∀ N : ℕ, ∀ n > N * (N + 1) / 2, (qPoch N (X : PowerSeries ℤ)).coeff n = 0 := by
    intro N; induction N with
    | zero => intro n hn; unfold qPoch; simp [PowerSeries.coeff_one, show n ≠ 0 by omega]
    | succ N ihN =>
      intro n hn
      rw [qPoch_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
      have hts := htri_succ N
      rw [show (N + 1) * (N + 1 + 1) / 2 = (N + 1) * (N + 2) / 2 by rfl] at hn
      rw [ihN n (by omega)]
      split_ifs with hle
      · rw [ihN (n - (N + 1)) (by omega), sub_self]
      · simp
  -- Every `qPoch M q` equals `∑' n, ((qPoch M X).coeff n : ℂ) * q^n`!
  have hqPoch_eval : ∀ M : ℕ, qPoch M q = ∑' n : ℕ, ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n := by
    intro M
    induction M with
    | zero =>
      unfold qPoch; simp only [Finset.range_zero, Finset.prod_empty]
      rw [tsum_eq_single 0]
      · simp [PowerSeries.coeff_one]
      · intro n hn; simp [PowerSeries.coeff_one, hn]
    | succ M ih =>
      rw [qPoch_succ, ih, mul_sub, mul_one]
      let B0 := M * (M + 1) / 2
      let B1 := (M + 1) * (M + 2) / 2
      have hB : B1 = B0 + (M + 1) := htri_succ M
      have hL1 : ∑' n : ℕ, ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n =
          ∑ n ∈ Finset.range (B1 + 1), ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n :=
        tsum_eq_sum fun n hn => by rw [Finset.mem_range] at hn; simp [hfin M n (by omega)]
      have hL2 : ∑' n : ℕ, ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n =
          ∑ n ∈ Finset.range (B0 + 1), ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n :=
        tsum_eq_sum fun n hn => by rw [Finset.mem_range] at hn; simp [hfin M n (by omega)]
      have hR : ∑' n : ℕ, ((qPoch (M + 1) (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n =
          ∑ n ∈ Finset.range (B1 + 1), ((qPoch (M + 1) (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n :=
        tsum_eq_sum fun n hn => by
          rw [Finset.mem_range] at hn
          have hlt : (M + 1) * (M + 1 + 1) / 2 < n := by
            change (M + 1) * (M + 2) / 2 < n
            dsimp only [B1] at hn; omega
          simp [hfin (M + 1) n hlt]
      rw [hR]
      have hshift : (∑ n ∈ Finset.range (B0 + 1), ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n) * q ^ (M + 1) =
          ∑ n ∈ Finset.range (B1 + 1),
            if M + 1 ≤ n then ((qPoch M (X : PowerSeries ℤ)).coeff (n - (M + 1)) : ℂ) * q ^ n else 0 := by
        rw [Finset.sum_mul]
        have hsplit : Finset.range (B1 + 1) = Finset.range (M + 1) ∪ (Finset.range (B0 + 1)).image (· + (M + 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hx
            by_cases hlt : x < M + 1
            · exact Or.inl hlt
            · exact Or.inr ⟨x - (M + 1), by omega, by omega⟩
          · rintro (hx | ⟨y, hy, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.range (M + 1)) ((Finset.range (B0 + 1)).image (· + (M + 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2; rw [Finset.mem_range] at hx1; rw [Finset.mem_image] at hx2
          obtain ⟨y, _, rfl⟩ := hx2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hz : ∑ n ∈ Finset.range (M + 1),
            (if M + 1 ≤ n then ((qPoch M (X : PowerSeries ℤ)).coeff (n - (M + 1)) : ℂ) * q ^ n else 0) = 0 :=
          Finset.sum_eq_zero fun n hn => if_neg (by rw [Finset.mem_range] at hn; omega)
        rw [hz, zero_add, Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [if_pos (by omega), Nat.add_sub_cancel, pow_add]; ring
      rw [show (∑' n : ℕ, ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n) -
            (∑' n : ℕ, ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n) * q ^ (M + 1) =
          (∑ n ∈ Finset.range (B1 + 1), ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n) -
          (∑ n ∈ Finset.range (B0 + 1), ((qPoch M (X : PowerSeries ℤ)).coeff n : ℂ) * q ^ n) * q ^ (M + 1) by
            rw [← hL1, ← hL2]]
      rw [hshift, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [qPoch_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
      split_ifs <;> push_cast <;> ring
  have ht2 : Tendsto (fun M => qPoch M q) atTop (𝓝 (evalPS (PowerSeries.pentagonalSeries ℤ) q)) := by
    simp_rw [hqPoch_eval]
    refine tendsto_tsum_of_dominated_convergence (summable_partition_pow (norm_nonneg q) hq) ?_ ?_
    · intro n
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun M hM => ?_
      rw [coeff_qPoch_eq_pentagonal n M hM n le_rfl]
    · refine Filter.Eventually.of_forall fun M n => ?_
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      have h1 : |(qPoch M (X : PowerSeries ℤ)).coeff n| ≤ (Fintype.card (Nat.Partition n) : ℤ) :=
        (abs_coeff_qPoch_le_partProd M n).trans (coeff_partProd_le_partition M n)
      have h2 : (|(qPoch M (X : PowerSeries ℤ)).coeff n| : ℝ) ≤ (Fintype.card (Nat.Partition n) : ℝ) := by
        exact_mod_cast h1
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg q) n)
  exact tendsto_nhds_unique ht2 ht1

private lemma evalPS_expandPow5_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    evalPS (expandPow 5 (PowerSeries.pentagonalSeries ℤ)) q = ∏' n : ℕ, (1 - q ^ (5 * (n + 1))) := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hrew : (∏' n : ℕ, (1 - q ^ (5 * (n + 1)))) = ∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1)) :=
    tprod_congr fun n => by rw [pow_mul]
  rw [hrew, ← evalPS_pentagonal_eq_tprod hq5]
  unfold evalPS
  have hbij : Function.Injective (fun n : ℕ => 5 * n) := fun a b h => by dsimp only at h; omega
  have hsupp : Function.support (fun m : ℕ => ((expandPow 5 (PowerSeries.pentagonalSeries ℤ)).coeff m : ℂ) * q ^ m) ⊆
      Set.range (fun n : ℕ => 5 * n) := by
    intro m hm
    rw [Function.mem_support] at hm
    by_contra hnot
    have hnd : ¬ 5 ∣ m := fun ⟨k, hk⟩ => hnot ⟨k, hk.symm⟩
    apply hm
    rw [coeff_expandPow, if_neg hnd]; simp
  rw [← hbij.tsum_eq hsupp]
  refine tsum_congr fun n => ?_
  rw [coeff_expandPow, if_pos (dvd_mul_right 5 n), Nat.mul_div_cancel_left n (by norm_num), pow_mul]

private theorem mo_241856_proof :
    ∀ q : ℂ, ‖q‖ < 1 →
      ∑' n : ℕ, (Fintype.card (Nat.Partition (5 * n + 4)) : ℂ) * q ^ n =
        5 * (∏' n : ℕ, (1 - q ^ (5 * (n + 1)))) ^ 5 / (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 6 := by
  intro q hq
  set E := PowerSeries.pentagonalSeries ℤ
  set P5 : PowerSeries ℤ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition (5 * n + 4)) : ℤ)
  have hP5_conv : IsAbsConv P5 q := by
    have h5' : Summable fun n : ℕ => (Fintype.card (Nat.Partition (5 * n + 4)) : ℝ) * ‖q‖ ^ n := by
      -- Since `‖q‖ < 1`, choose `s` with `‖q‖^(1/5) < 1` so `s^(5n+4) = s^4 * ‖q‖^n`!
      set s : ℝ := ‖q‖ ^ ((1 : ℝ) / 5)
      have hs0 : 0 ≤ s := Real.rpow_nonneg (norm_nonneg q) _
      have hs1 : s < 1 := Real.rpow_lt_one (norm_nonneg q) hq (by norm_num)
      have hsum_s : Summable fun n : ℕ => (Fintype.card (Nat.Partition (5 * n + 4)) : ℝ) * s ^ (5 * n + 4) :=
        (summable_partition_pow hs0 hs1).comp_injective (fun a b h => by omega)
      by_cases hq0 : ‖q‖ = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
        simp only [Finset.mem_singleton] at hn; simp [hq0, zero_pow hn]
      · have hs_pos : 0 < s := Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)) _
        have hs5 : s ^ 5 = ‖q‖ := by
          simp only [s, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg q)]
          norm_num
        have hmul := hsum_s.mul_left (s ^ 4)⁻¹
        refine hmul.congr fun n => ?_
        rw [pow_add, pow_mul, hs5]
        field_simp [hs_pos.ne']
    refine h5'.congr fun n => ?_
    simp only [P5, PowerSeries.coeff_mk, norm_mul, norm_pow, Complex.norm_intCast]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hE_conv : IsAbsConv E q := isAbsConv_pentagonal hq
  have hE5_conv : IsAbsConv (expandPow 5 E) q := isAbsConv_expandPow5_pentagonal hq
  have hid := congrArg (fun f => evalPS f q) ramanujan_powerSeries
  rw [evalPS_mul hP5_conv (isAbsConv_pow hE_conv 6), evalPS_pow hE_conv 6,
    evalPS_C_mul, evalPS_pow hE5_conv 5,
    evalPS_pentagonal_eq_tprod hq, evalPS_expandPow5_pentagonal hq] at hid
  have hprod_ne : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := by
    have hgeom : Summable fun m : ℕ => ‖-(q ^ (m + 1))‖ := by
      have h1 : Summable fun m : ℕ => ‖q‖ ^ m := summable_geometric_of_lt_one (norm_nonneg q) hq
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (h1.mul_left ‖q‖)
      rw [norm_neg, norm_pow, pow_succ']
    have hne : ∏' m : ℕ, (1 + -(q ^ (m + 1))) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable (fun m h0 => by
        have h1 : q ^ (m + 1) = 1 := by linear_combination -h0
        have h2 : ‖q ^ (m + 1)‖ = 1 := by rw [h1, norm_one]
        rw [norm_pow] at h2
        have h3 : ‖q‖ ^ (m + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
        linarith) hgeom
    simpa [sub_eq_add_neg] using hne
  have hLHS : evalPS P5 q = ∑' n : ℕ, (Fintype.card (Nat.Partition (5 * n + 4)) : ℂ) * q ^ n := by
    unfold evalPS; refine tsum_congr fun n => by simp [P5]
  rw [hLHS] at hid
  rw [eq_div_iff (pow_ne_zero 6 hprod_ne)]
  simpa using hid

end MO241856Proof

theorem OMA.solution : type_of% @OMA.S_mo_241856.main :=
  MO241856Proof.mo_241856_proof
