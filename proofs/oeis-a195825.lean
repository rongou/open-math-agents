import OMAStatements.S_oeis_a195825
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Tauto

/-!
# Proof of OEIS A195825 (Omar E. Pol's Generalized Pentagonal Plateaus)

We prove `OMA.S_oeis_a195825.main` completely algebraically in `PowerSeries ℤ`:
1. Establish Cauchy's denominator-free finite Jacobi triple product via `qBinom` induction.
2. Specialize at `x = X ^ (k + 2)`, `z = X` modulo `X ^ (d + 1)` to factor the recurrence
   denominator `D_k(X)` as `(1 - X) * ∏_{m=1}^d (1 - X^(m(k+2)-1))(1 - X^(m(k+2)))(1 - X^(m(k+2)+1))`.
3. Deduce that `Δ_k(n) = T(n, k) - T(n - 1, k)` counts 3-colored partitions `(a, b, c, p₁, p₂, p₃)`
   with weighted sum `(a + b + c)(k + 2) + |p₃| - |p₁| = n`.
4. Read off immediately that `Δ_k(n) > 0 ↔ ∃ M, M(k+1) ≤ n ≤ M(k+3)`, characterizing all plateaus
   as `[i(k+3), (i+1)k + i]` for `0 ≤ i < m` with exact plateau values `a210843 i`.
-/

namespace OEISA195825Proof

open Finset PowerSeries OMA.S_oeis_a195825

/-! ### Part 1: Denominator-Free Finite Jacobi Triple Product (`q`-Binomial Engine) -/

/-- `q`-binomial polynomial defined by the `q`-Pascal recurrence. -/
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

/-- Symmetric `q`-Pascal recurrence: `qBinom (M+1) (r+1) = X^(r+1) * qBinom M (r+1) + qBinom M r`. -/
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
          Polynomial.X ^ (M + 1 - (r + 1) + (r + 1)) := (pow_add _ _ _).symm
      have hexp1 : M + 1 - (r + 1) + (r + 1) = M + 1 := by omega
      have hexp2 : (r + 2) + (M - (r + 1)) = M + 1 := by omega
      have hpow2 : (Polynomial.X : Polynomial ℤ) ^ (r + 2) * Polynomial.X ^ (M - (r + 1)) =
          Polynomial.X ^ (M + 1) := by rw [← pow_add, hexp2]
      calc Polynomial.X ^ (r + 2) * qBinom M (r + 2) + qBinom M (r + 1) +
            Polynomial.X ^ (M + 1 - (r + 1)) * (Polynomial.X ^ (r + 1) * qBinom M (r + 1) + qBinom M r)
          = Polynomial.X ^ (r + 2) * qBinom M (r + 2) +
            (Polynomial.X ^ (M + 1 - (r + 1)) * Polynomial.X ^ (r + 1)) * qBinom M (r + 1) +
            (qBinom M (r + 1) + Polynomial.X ^ (M + 1 - (r + 1)) * qBinom M r) := by ring
        _ = Polynomial.X ^ (r + 2) * qBinom M (r + 2) +
            Polynomial.X ^ (M + 1) * qBinom M (r + 1) +
            qBinom (M + 1) (r + 1) := by
              rw [hpow, hexp1, show M + 1 - (r + 1) = M - r by omega, ← qBinom_succ_right]
        _ = Polynomial.X ^ (r + 2) * (qBinom M (r + 2) + Polynomial.X ^ (M - (r + 1)) * qBinom M (r + 1)) +
            qBinom (M + 1) (r + 1) := by
              rw [mul_add, ← mul_assoc, hpow2]
        _ = Polynomial.X ^ (r + 2) * qBinom (M + 1) (r + 2) + qBinom (M + 1) (r + 1) := by
              rw [← qBinom_succ_right]
    · by_cases heq : r = M
      · subst heq
        rw [qBinom_self (r + 2), qBinom_gt (show r + 1 < r + 2 by omega), qBinom_self (r + 1)]
        simp
      · have hlt : M + 1 < r + 1 := by omega
        rw [qBinom_gt (by omega), qBinom_gt (by omega), qBinom_gt hlt]
        simp

/-- Finite `q`-Pochhammer symbol `∏_{j=1}^m (1 - x^j)`. -/
private def qPoch {R : Type*} [CommRing R] (m : ℕ) (x : R) : R :=
  ∏ j ∈ Finset.range m, (1 - x ^ (j + 1))

private lemma qPoch_zero {R : Type*} [CommRing R] (x : R) : qPoch 0 x = 1 := rfl

private lemma qPoch_succ {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    qPoch (m + 1) x = qPoch m x * (1 - x ^ (m + 1)) :=
  Finset.prod_range_succ _ m

/-- Diamond-free evaluation of an integer polynomial at `x` in any `CommRing R`. -/
private noncomputable def evalZ {R : Type*} [CommRing R] (x : R) (p : Polynomial ℤ) : R :=
  Polynomial.eval₂ (Int.castRingHom R) x p

private lemma evalZ_zero {R : Type*} [CommRing R] (x : R) : evalZ x 0 = 0 := by
  simp [evalZ]

private lemma evalZ_one {R : Type*} [CommRing R] (x : R) : evalZ x 1 = 1 := by
  simp [evalZ]

private lemma evalZ_X {R : Type*} [CommRing R] (x : R) : evalZ x Polynomial.X = x := by
  simp [evalZ]

private lemma evalZ_add {R : Type*} [CommRing R] (x : R) (p q : Polynomial ℤ) :
    evalZ x (p + q) = evalZ x p + evalZ x q := by
  simp [evalZ, Polynomial.eval₂_add]

private lemma evalZ_mul {R : Type*} [CommRing R] (x : R) (p q : Polynomial ℤ) :
    evalZ x (p * q) = evalZ x p * evalZ x q := by
  simp [evalZ, Polynomial.eval₂_mul]

private lemma evalZ_pow {R : Type*} [CommRing R] (x : R) (p : Polynomial ℤ) (n : ℕ) :
    evalZ x (p ^ n) = (evalZ x p) ^ n := by
  simp [evalZ, Polynomial.eval₂_pow]

/-- `qPoch r x * qPoch (M - r) x * evalZ x (qBinom M r) = qPoch M x` for `r ≤ M`. -/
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
                conv_lhs =>
                  arg 1
                  rw [h1]
                conv_lhs =>
                  arg 2
                  rw [h2]
                ring
        _ = qPoch M x * (1 - x ^ (M - r)) + qPoch M x * (x ^ (M - r) * (1 - x ^ (r + 1))) := by
              rw [ih1, ih2]
        _ = qPoch M x * (1 - x ^ (M - r) * x ^ (r + 1)) := by ring
        _ = qPoch M x * (1 - x ^ (M + 1)) := by
              rw [← pow_add, show M - r + (r + 1) = M + 1 by omega]
        _ = qPoch (M + 1) x := (qPoch_succ M x).symm
    · have heq : r + 1 = M + 1 := by omega
      rw [heq, Nat.sub_self, qPoch_zero, qBinom_self, evalZ_one]; ring

/-- Nonnegative triangular exponent `k(k-1)/2` for any integer `k : ℤ`. -/
private def triZ (k : ℤ) : ℕ :=
  (k * (k - 1) / 2).toNat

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

/-- Sign `(-1 : R) ^ k` for `k : ℤ` via parity. -/
private def sgnZ {R : Type*} [CommRing R] (k : ℤ) : R :=
  if k % 2 = 0 then 1 else -1

private lemma sgnZ_zero {R : Type*} [CommRing R] : sgnZ (0 : ℤ) = (1 : R) := by simp [sgnZ]

private lemma sgnZ_add_one {R : Type*} [CommRing R] (k : ℤ) :
    sgnZ (k + 1) = -(sgnZ k : R) := by
  unfold sgnZ
  have h : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  split_ifs with h1 h2 <;> simp_all

private lemma sgnZ_sub_one {R : Type*} [CommRing R] (k : ℤ) :
    sgnZ (k - 1) = -(sgnZ k : R) := by
  have h := sgnZ_add_one (R := R) (k - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-- **Cauchy's Denominator-Free Finite Jacobi Triple Product** in any commutative ring `R`:
`∏_{m=0}^{a-1} (1 - x^m z) * ∏_{m=0}^{b-1} (z - x^{m+1}) =
 ∑_{j=0}^{a+b} (-1)^(j-b) * qBinom(a+b, j)(x) * x^tri(j-b) * z^j`. -/
private theorem finite_jtp {R : Type*} [CommRing R] (x z : R) : ∀ (a b : ℕ),
    (∏ m ∈ Finset.range a, (1 - x ^ m * z)) * (∏ m ∈ Finset.range b, (z - x ^ (m + 1))) =
      ∑ j ∈ Finset.range (a + b + 1),
        sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
          x ^ triZ ((j : ℤ) - (b : ℤ)) * z ^ j
  | 0, 0 => by simp [sgnZ_zero, qBinom_zero, evalZ_one, triZ]
  | a + 1, b => by
    have ih := finite_jtp x z a b
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (1 - x ^ a * z), ← mul_assoc, ih]
    -- Expand `(∑_{j=0}^{a+b} T j) * (1 - x^a * z)`
    let T : ℕ → R := fun j =>
      sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
        x ^ triZ ((j : ℤ) - (b : ℤ)) * z ^ j
    have hsplit : (∑ j ∈ Finset.range (a + b + 1), T j) * (1 - x ^ a * z) =
        (∑ j ∈ Finset.range (a + b + 1), T j) -
        ∑ j ∈ Finset.range (a + b + 1), T j * (x ^ a * z) := by
      rw [mul_sub, mul_one, Finset.sum_mul]
    change (∑ j ∈ Finset.range (a + b + 1), T j) * (1 - x ^ a * z) = _
    rw [hsplit]
    have hS1 : ∑ j ∈ Finset.range (a + b + 1), T j =
        ∑ j ∈ Finset.range (a + 1 + b + 1), T j := by
      conv_rhs => rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ]
      have h0 : T (a + b + 1) = 0 := by
        simp [T, qBinom_gt (show a + b < a + b + 1 by omega), evalZ_zero]
      rw [h0, add_zero]
    have hS2 : ∑ j ∈ Finset.range (a + b + 1), T j * (x ^ a * z) =
        ∑ j ∈ Finset.range (a + 1 + b + 1), if j = 0 then 0 else T (j - 1) * (x ^ a * z) := by
      conv_rhs => rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ']
      simp
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    cases j with
    | zero =>
      simp only [↓reduceIte, sub_zero, T, qBinom_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, T]
      rw [show a + 1 + b = (a + b) + 1 by omega, qBinom_succ_right, evalZ_add, evalZ_mul, evalZ_pow,
        evalZ_X]
      have hsgn : sgnZ (((j : ℤ) : ℤ) - (b : ℤ)) = -(sgnZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) : R) := by
        have := sgnZ_sub_one (R := R) (((j + 1 : ℕ) : ℤ) - (b : ℤ))
        have heq : ((j + 1 : ℕ) : ℤ) - (b : ℤ) - 1 = (j : ℤ) - (b : ℤ) := by push_cast; ring
        rwa [heq] at this
      have hjb : j ≤ a + b := by omega
      have hexp : triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) + (a + b - j) =
          triZ ((j : ℤ) - (b : ℤ)) + a := by
        have h1 := triZ_succ_int ((j : ℤ) - (b : ℤ))
        have heq : ((j + 1 : ℕ) : ℤ) - (b : ℤ) = (j : ℤ) - (b : ℤ) + 1 := by push_cast; ring
        rw [heq]
        zify [hjb]
        linarith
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
              x ^ triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) * (z ^ j * z) := by
                rw [← hpow]; ring
  | a, b + 1 => by
    have ih := finite_jtp x z a b
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    let T : ℕ → R := fun j =>
      sgnZ ((j : ℤ) - (b : ℤ)) * evalZ x (qBinom (a + b) j) *
        x ^ triZ ((j : ℤ) - (b : ℤ)) * z ^ j
    change (∑ j ∈ Finset.range (a + b + 1), T j) * (z - x ^ (b + 1)) = _
    have hsplit : (∑ j ∈ Finset.range (a + b + 1), T j) * (z - x ^ (b + 1)) =
        (∑ j ∈ Finset.range (a + b + 1), T j * z) -
        ∑ j ∈ Finset.range (a + b + 1), T j * x ^ (b + 1) := by
      rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
    rw [hsplit]
    have hS1 : ∑ j ∈ Finset.range (a + b + 1), T j * z =
        ∑ j ∈ Finset.range (a + (b + 1) + 1), if j = 0 then 0 else T (j - 1) * z := by
      conv_rhs => rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ']
      simp
    have hS2 : ∑ j ∈ Finset.range (a + b + 1), T j * x ^ (b + 1) =
        ∑ j ∈ Finset.range (a + (b + 1) + 1), T j * x ^ (b + 1) := by
      conv_rhs => rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ]
      have h0 : T (a + b + 1) = 0 := by
        simp [T, qBinom_gt (show a + b < a + b + 1 by omega), evalZ_zero]
      rw [h0, zero_mul, add_zero]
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
        have hcast : ((triZ (-((b + 1 : ℕ) : ℤ)) : ℤ)) = (triZ (-(b : ℤ)) : ℤ) + ((b + 1 : ℕ) : ℤ) := by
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
      have hexp2 : triZ (((j + 1 : ℕ) : ℤ) - (b : ℤ)) + (b + 1) =
          triZ ((j : ℤ) - (b : ℤ)) + (j + 1) := by
        have h1 := triZ_succ_int ((j : ℤ) - (b : ℤ))
        have heq : (j : ℤ) - (b : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) - (b : ℤ) := by push_cast; ring
        rw [heq] at h1
        omega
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
              x ^ triZ ((j : ℤ) - (b : ℤ)) * (z ^ j * z) := by
                rw [← hpow2]; ring

/-! ### Part 2: Power Series Factorization of the A195825 Recurrence Denominator -/

/-- Exact exponent `e(r, k) = (k + 2) * r(r - 1) / 2 + r` for `r : ℤ`. -/
private def gpExp (k : ℕ) (r : ℤ) : ℕ :=
  (k + 2) * triZ r + r.toNat - (-r).toNat

private lemma gpExp_pos (k : ℕ) (s : ℕ) (hs : 1 ≤ s) :
    gpExp k (s : ℤ) = genPolygonal (2 * s - 1) k := by
  unfold gpExp genPolygonal triZ
  have hodd : (2 * s - 1) % 2 = 1 := by omega
  have hr : (2 * s - 1 + 1) / 2 = s := by omega
  simp only [hodd, ↓reduceIte, hr]
  have h1 : (-(s : ℤ)).toNat = 0 := by omega
  have h2 : ((s : ℤ)).toNat = s := by omega
  have h3 : ((s : ℤ) * ((s : ℤ) - 1) / 2).toNat = s * (s - 1) / 2 := by
    have hnn : 0 ≤ (s : ℤ) * ((s : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    zify [hs]
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  rw [h1, h2, h3, Nat.sub_zero]
  have heven : 2 ∣ s * (s - 1) := (Nat.even_mul_pred_self s).two_dvd
  have hmul : (k + 2) * (s * (s - 1) / 2) = ((k + 2) * (s * (s - 1))) / 2 :=
    (Nat.mul_div_assoc (k + 2) heven).symm
  rw [hmul]
  have heq : (k + 2) * (s * (s - 1)) + 2 * s = s * ((k + 2) * s - k) := by
    have hle : k ≤ (k + 2) * s := by nlinarith
    zify [hs, hle]; ring
  omega

private lemma gpExp_neg (k : ℕ) (s : ℕ) (hs : 1 ≤ s) :
    gpExp k (-(s : ℤ)) = genPolygonal (2 * s) k := by
  unfold gpExp genPolygonal triZ
  have hev : (2 * s) % 2 = 0 := by omega
  have hr : (2 * s + 1) / 2 = s := by omega
  simp only [hev, show ¬ (0 = 1) by omega, ↓reduceIte, hr]
  have h1 : (-(s : ℤ)).toNat = 0 := by omega
  have h2 : (-(-(s : ℤ))).toNat = s := by omega
  have h3 : ((-(s : ℤ)) * (-(s : ℤ) - 1) / 2).toNat = s * (s + 1) / 2 := by
    have heq : (-(s : ℤ)) * (-(s : ℤ) - 1) = (s : ℤ) * ((s : ℤ) + 1) := by ring
    rw [heq]
    have hnn : 0 ≤ (s : ℤ) * ((s : ℤ) + 1) := by positivity
    zify
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  rw [h1, h2, h3, add_zero]
  have heven : 2 ∣ s * (s + 1) := (Nat.even_mul_succ_self s).two_dvd
  have hmul : (k + 2) * (s * (s + 1) / 2) = ((k + 2) * (s * (s + 1))) / 2 :=
    (Nat.mul_div_assoc (k + 2) heven).symm
  rw [hmul]
  have hle2 : 2 * s ≤ (k + 2) * (s * (s + 1)) := by
    have hss : s ≤ s * (s + 1) := Nat.le_mul_of_pos_right s (by omega)
    nlinarith
  have heq : (k + 2) * (s * (s + 1)) - 2 * s = s * ((k + 2) * s + k) := by
    zify [hle2]; ring
  omega

private lemma gpExp_zero (k : ℕ) : gpExp k 0 = 0 := by simp [gpExp, triZ]

private lemma gpExp_ge_abs (k : ℕ) (hk : 1 ≤ k) (r : ℤ) : r.natAbs ≤ gpExp k r := by
  rcases Int.eq_nat_or_neg r with ⟨s, rfl | rfl⟩
  · cases s with
    | zero => simp [gpExp_zero]
    | succ s =>
      rw [gpExp_pos k (s + 1) (by omega), genPolygonal]
      have hodd : (2 * (s + 1) - 1) % 2 = 1 := by omega
      have hr : (2 * (s + 1) - 1 + 1) / 2 = s + 1 := by omega
      simp only [hodd, ↓reduceIte, hr, Int.natAbs_natCast]
      have h1 : 2 ≤ (k + 2) * (s + 1) - k := by
        have : k + 2 ≤ (k + 2) * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h2 : 2 * (s + 1) ≤ (s + 1) * ((k + 2) * (s + 1) - k) := by
        simpa [mul_comm] using Nat.mul_le_mul_left (s + 1) h1
      omega
  · cases s with
    | zero => simp [gpExp_zero]
    | succ s =>
      rw [gpExp_neg k (s + 1) (by omega), genPolygonal]
      have hev : (2 * (s + 1)) % 2 = 0 := by omega
      have hr : (2 * (s + 1) + 1) / 2 = s + 1 := by omega
      simp only [hev, show ¬ (0 = 1) by omega, ↓reduceIte, hr, Int.natAbs_neg, Int.natAbs_natCast]
      have h1 : 2 ≤ (k + 2) * (s + 1) + k := by nlinarith
      have h2 : 2 * (s + 1) ≤ (s + 1) * ((k + 2) * (s + 1) + k) := by
        simpa [mul_comm] using Nat.mul_le_mul_left (s + 1) h1
      omega

private lemma genPolygonal_strictMono (k : ℕ) (hk : 1 ≤ k) :
    ∀ {j₁ j₂ : ℕ}, 1 ≤ j₁ → j₁ < j₂ → genPolygonal j₁ k < genPolygonal j₂ k := by
  have hstep : ∀ j : ℕ, 1 ≤ j → genPolygonal j k < genPolygonal (j + 1) k := by
    intro j hj
    unfold genPolygonal
    rcases Nat.even_or_odd j with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hs1 : 1 ≤ s := by omega
      have h1 : j % 2 = 0 := by omega
      have h2 : (j + 1) % 2 = 1 := by omega
      have hr1 : (j + 1) / 2 = s := by omega
      have hr2 : (j + 1 + 1) / 2 = s + 1 := by omega
      simp only [h1, h2, hr1, hr2, show ¬ (0 = 1) by omega, ↓reduceIte]
      have hcmp : s * ((k + 2) * s + k) + 2 ≤ (s + 1) * ((k + 2) * (s + 1) - k) := by
        have hle : k ≤ (k + 2) * (s + 1) := by nlinarith
        zify [hle]; nlinarith
      omega
    · have h1 : j % 2 = 1 := by omega
      have h2 : (j + 1) % 2 = 0 := by omega
      have hr1 : (j + 1) / 2 = s + 1 := by omega
      have hr2 : (j + 1 + 1) / 2 = s + 1 := by omega
      simp only [h1, h2, hr1, hr2, show ¬ (0 = 1) by omega, ↓reduceIte]
      have hcmp : (s + 1) * ((k + 2) * (s + 1) - k) + 2 ≤ (s + 1) * ((k + 2) * (s + 1) + k) := by
        have hle : k ≤ (k + 2) * (s + 1) := by nlinarith
        zify [hle]; nlinarith
      omega
  intro j₁ j₂ hj₁ hlt
  induction hlt with
  | refl => exact hstep j₁ hj₁
  | @step m h ih => exact ih.trans (hstep m (hj₁.trans (Nat.le_of_lt h)))

private lemma genPolygonal_ge_self (k : ℕ) (hk : 1 ≤ k) : ∀ j : ℕ, 1 ≤ j → j ≤ genPolygonal j k := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      unfold genPolygonal; simp
    | succ j =>
      have h1 := ih (by omega)
      have h2 := genPolygonal_strictMono k hk (by omega) (show j + 1 < j + 1 + 1 by omega)
      omega

private lemma gpExp_injective (k : ℕ) (hk : 1 ≤ k) : Function.Injective (gpExp k) := by
  intro r₁ r₂ heq
  have hpos_ne : ∀ s : ℕ, 1 ≤ s → gpExp k (s : ℤ) ≠ 0 := fun s hs => by
    have := gpExp_ge_abs k hk s; simp at this; omega
  have hneg_ne : ∀ s : ℕ, 1 ≤ s → gpExp k (-(s : ℤ)) ≠ 0 := fun s hs => by
    have := gpExp_ge_abs k hk (-s); simp at this; omega
  rcases Int.eq_nat_or_neg r₁ with ⟨s₁, rfl | rfl⟩ <;>
  rcases Int.eq_nat_or_neg r₂ with ⟨s₂, rfl | rfl⟩
  · cases s₁ with
    | zero =>
      cases s₂ with
      | zero => rfl
      | succ s₂ => exact absurd heq.symm (by simpa [gpExp_zero] using hpos_ne (s₂ + 1) (by omega))
    | succ s₁ =>
      cases s₂ with
      | zero => exact absurd heq (by simpa [gpExp_zero] using hpos_ne (s₁ + 1) (by omega))
      | succ s₂ =>
        rw [gpExp_pos k _ (by omega), gpExp_pos k _ (by omega)] at heq
        by_contra hne
        rcases lt_or_gt_of_ne (show 2 * (s₁ + 1) - 1 ≠ 2 * (s₂ + 1) - 1 by omega) with h | h
        · exact (genPolygonal_strictMono k hk (by omega) h).ne heq
        · exact (genPolygonal_strictMono k hk (by omega) h).ne heq.symm
  · cases s₁ with
    | zero =>
      cases s₂ with
      | zero => simp
      | succ s₂ => exact absurd heq.symm (by simpa [gpExp_zero] using hneg_ne (s₂ + 1) (by omega))
    | succ s₁ =>
      cases s₂ with
      | zero => exact absurd heq (by simpa [gpExp_zero] using hpos_ne (s₁ + 1) (by omega))
      | succ s₂ =>
        rw [gpExp_pos k _ (by omega), gpExp_neg k _ (by omega)] at heq
        rcases lt_or_gt_of_ne (show 2 * (s₁ + 1) - 1 ≠ 2 * (s₂ + 1) by omega) with h | h
        · exact absurd heq (genPolygonal_strictMono k hk (by omega) h).ne
        · exact absurd heq.symm (genPolygonal_strictMono k hk (by omega) h).ne
  · cases s₁ with
    | zero =>
      cases s₂ with
      | zero => simp
      | succ s₂ => exact absurd heq.symm (by simpa [gpExp_zero] using hpos_ne (s₂ + 1) (by omega))
    | succ s₁ =>
      cases s₂ with
      | zero => exact absurd heq (by simpa [gpExp_zero] using hneg_ne (s₁ + 1) (by omega))
      | succ s₂ =>
        rw [gpExp_neg k _ (by omega), gpExp_pos k _ (by omega)] at heq
        rcases lt_or_gt_of_ne (show 2 * (s₁ + 1) ≠ 2 * (s₂ + 1) - 1 by omega) with h | h
        · exact absurd heq (genPolygonal_strictMono k hk (by omega) h).ne
        · exact absurd heq.symm (genPolygonal_strictMono k hk (by omega) h).ne
  · cases s₁ with
    | zero =>
      cases s₂ with
      | zero => rfl
      | succ s₂ => exact absurd heq.symm (by simpa [gpExp_zero] using hneg_ne (s₂ + 1) (by omega))
    | succ s₁ =>
      cases s₂ with
      | zero => exact absurd heq (by simpa [gpExp_zero] using hneg_ne (s₁ + 1) (by omega))
      | succ s₂ =>
        rw [gpExp_neg k _ (by omega), gpExp_neg k _ (by omega)] at heq
        by_contra hne
        rcases lt_or_gt_of_ne (show 2 * (s₁ + 1) ≠ 2 * (s₂ + 1) by omega) with h | h
        · exact (genPolygonal_strictMono k hk (by omega) h).ne heq
        · exact (genPolygonal_strictMono k hk (by omega) h).ne heq.symm

/-- Recurrence denominator power series `D_k(X) = 1 - ∑_{j ≥ 1} signSeq(j-1) X^{genPolygonal j k}`. -/
private noncomputable def denomSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1
    else - ∑ j ∈ Finset.Icc 1 n, if genPolygonal j k = n then signSeq (j - 1) else 0

/-- Generating series `F_k(X) = ∑_{n ≥ 0} T(n, k) X^n`. -/
private noncomputable def TSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => T n k

private lemma TSeries_mul_denomSeries (k : ℕ) (hk : 1 ≤ k) :
    TSeries k * denomSeries k = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (TSeries k).coeff a * (denomSeries k).coeff b) 0]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceIte, TSeries, denomSeries,
      PowerSeries.coeff_mk, mul_one]
    unfold T
    simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (TSeries k).coeff a * (denomSeries k).coeff b) (n + 1)]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, TSeries, denomSeries, PowerSeries.coeff_mk, ↓reduceIte, mul_one]
    have hT : T (n + 1) k =
        ∑ j ∈ Finset.Icc 1 (n + 1),
          if genPolygonal j k ≤ n + 1 ∧ 1 ≤ genPolygonal j k then
            signSeq (j - 1) * T (n + 1 - genPolygonal j k) k
          else 0 := by
      conv_lhs => unfold T
      simp only [Nat.succ_ne_zero, ↓reduceIte, dite_eq_ite]
      exact Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun j =>
        if genPolygonal j k ≤ n + 1 ∧ 1 ≤ genPolygonal j k then
          signSeq (j - 1) * T (n + 1 - genPolygonal j k) k
        else 0)
    have hsum_neg : ∑ a ∈ Finset.range (n + 1),
        T a k * (if n + 1 - a = 0 then 1
          else - ∑ j ∈ Finset.Icc 1 (n + 1 - a), if genPolygonal j k = n + 1 - a then signSeq (j - 1) else 0) =
        - ∑ j ∈ Finset.Icc 1 (n + 1),
          if genPolygonal j k ≤ n + 1 ∧ 1 ≤ genPolygonal j k then
            signSeq (j - 1) * T (n + 1 - genPolygonal j k) k
          else 0 := by
      have h1 : ∑ a ∈ Finset.range (n + 1),
          T a k * (if n + 1 - a = 0 then 1
            else - ∑ j ∈ Finset.Icc 1 (n + 1 - a), if genPolygonal j k = n + 1 - a then signSeq (j - 1) else 0) =
          - ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 (n + 1),
            if genPolygonal j k = n + 1 - a then signSeq (j - 1) * T a k else 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_range] at ha
        rw [if_neg (by omega), mul_neg, Finset.mul_sum]
        congr 1
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le (n + 1) a)) ?_).trans ?_
        · intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          have hge := genPolygonal_ge_self k hk j hj.1
          rw [if_neg (by omega), mul_zero]
        · refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      rw [h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hg_pos : 1 ≤ genPolygonal j k := (genPolygonal_ge_self k hk j hj.1).trans' hj.1
      by_cases hle : genPolygonal j k ≤ n + 1
      · rw [if_pos ⟨hle, hg_pos⟩]
        rw [Finset.sum_eq_single (n + 1 - genPolygonal j k)]
        · rw [if_pos (by omega)]
        · intro a _ hne
          rw [if_neg (by omega)]
        · intro hnot
          exfalso; apply hnot
          rw [Finset.mem_range]; omega
      · rw [if_neg (fun h => hle h.1)]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finset.mem_range] at ha
        rw [if_neg (by omega)]
    rw [hsum_neg, hT]
    ring

/-- Truncated finite product `(1 - X) * ∏_{m=1}^d (1 - X^(m(k+2)-1))(1 - X^(m(k+2)))(1 - X^(m(k+2)+1))`. -/
private noncomputable def truncProd (k d : ℕ) : PowerSeries ℤ :=
  (1 - X) * ∏ m ∈ Finset.range d,
    ((1 - X ^ ((m + 1) * (k + 2) - 1)) * (1 - X ^ ((m + 1) * (k + 2))) * (1 - X ^ ((m + 1) * (k + 2) + 1)))

/-- Key congruence: `coeff n (denomSeries k) = coeff n (truncProd k d)` for all `n ≤ d`. -/
private lemma coeff_denomSeries_eq_truncProd (k d : ℕ) (hk : 1 ≤ k) :
    ∀ n ≤ d, (denomSeries k).coeff n = (truncProd k d).coeff n := by
  -- Use `finite_jtp` in `PowerSeries ℤ` with `x = X ^ (k + 2)`, `z = X`, `a = b = N` where `N = 2 * d + 2`.
  let N : ℕ := 2 * d + 2
  let x : PowerSeries ℤ := X ^ (k + 2)
  -- Helper: multiplying by `1 - X^e` with `e > d` preserves all coefficients `≤ d`
  have hmul_high : ∀ (f : PowerSeries ℤ) (e : ℕ), d < e →
      ∀ n ≤ d, (f * (1 - X ^ e)).coeff n = f.coeff n := by
    intro f e he n hn
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
    rw [if_neg (by omega), sub_zero]
  have hprod_high : ∀ (f : PowerSeries ℤ) (M : ℕ) (e : ℕ → ℕ),
      (∀ m ∈ Finset.range M, d < e m) →
      ∀ n ≤ d, (f * ∏ m ∈ Finset.range M, (1 - X ^ (e m))).coeff n = f.coeff n := by
    intro f M e he
    induction M with
    | zero => intro n _; simp
    | succ M ih =>
      intro n hn
      rw [Finset.prod_range_succ, ← mul_assoc]
      rw [hmul_high _ _ (he M (Finset.mem_range.mpr (Nat.lt_succ_self M))) n hn]
      exact ih (fun m hm => he m (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)))) n hn
  -- Congruence of `qPoch M x` with `qPoch d x` modulo `X^(d+1)` for `M ≥ d`
  have hqPoch_eq : ∀ (M : ℕ), d ≤ M → ∀ (f : PowerSeries ℤ) (n : ℕ), n ≤ d →
      (f * qPoch M x).coeff n = (f * qPoch d x).coeff n := by
    intro M hM f n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hM
    have hsplit : qPoch (d + t) x = qPoch d x * ∏ m ∈ Finset.range t, (1 - X ^ ((d + m + 1) * (k + 2))) := by
      unfold qPoch
      rw [Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      simp only [x, ← pow_mul, mul_comm (k + 2)]
    rw [hsplit, ← mul_assoc]
    exact hprod_high (f * qPoch d x) t (fun m => (d + m + 1) * (k + 2))
      (fun m _ => by nlinarith) n hn
  -- `qPoch d x` is a unit in `PowerSeries ℤ` since its constant coeff is 1!
  have hqPoch_const : PowerSeries.constantCoeff (qPoch d x) = 1 := by
    unfold qPoch
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [map_sub, map_one, show x ^ (j + 1) = (X : PowerSeries ℤ) ^ ((k + 2) * (j + 1)) by
      simp only [x, ← pow_mul], map_pow, PowerSeries.constantCoeff_X, zero_pow (by positivity), sub_zero]
  -- Modulo `X^(d+1)`, `qPoch d x * evalZ x (qBinom (2*N) j) ≡ 1` whenever `|j - N| ≤ d`
  have hqBinom_inv : ∀ j : ℕ, j ≤ 2 * N → ((j : ℤ) - (N : ℤ)).natAbs ≤ d →
      ∀ n ≤ d, (qPoch d x * evalZ x (qBinom (2 * N) j)).coeff n = (1 : PowerSeries ℤ).coeff n := by
    intro j hj hdist
    have hle1 : d ≤ j := by omega
    have hle2 : d ≤ 2 * N - j := by omega
    have hle3 : d ≤ 2 * N := by omega
    have hraw := qPoch_mul_qBinom (2 * N) j hj x
    -- Prove by strong induction on `n ≤ d` using `hqPoch_const = 1`!
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hL : (qPoch d x * (qPoch d x * evalZ x (qBinom (2 * N) j))).coeff n =
          (qPoch d x).coeff n := by
        have h1 : (qPoch d x * (qPoch d x * evalZ x (qBinom (2 * N) j))).coeff n =
            (qPoch j x * qPoch (2 * N - j) x * evalZ x (qBinom (2 * N) j)).coeff n := by
          have ha : (evalZ x (qBinom (2 * N) j) * qPoch j x * qPoch (2 * N - j) x).coeff n =
              (evalZ x (qBinom (2 * N) j) * qPoch j x * qPoch d x).coeff n :=
            hqPoch_eq (2 * N - j) hle2 _ n hn
          have hb : (evalZ x (qBinom (2 * N) j) * qPoch d x * qPoch j x).coeff n =
              (evalZ x (qBinom (2 * N) j) * qPoch d x * qPoch d x).coeff n :=
            hqPoch_eq j hle1 _ n hn
          have hc : qPoch d x * (qPoch d x * evalZ x (qBinom (2 * N) j)) =
              evalZ x (qBinom (2 * N) j) * qPoch d x * qPoch d x := by ring
          have hd : qPoch j x * qPoch (2 * N - j) x * evalZ x (qBinom (2 * N) j) =
              evalZ x (qBinom (2 * N) j) * qPoch j x * qPoch (2 * N - j) x := by ring
          have he : evalZ x (qBinom (2 * N) j) * qPoch j x * qPoch d x =
              evalZ x (qBinom (2 * N) j) * qPoch d x * qPoch j x := by ring
          rw [hc, ← hb, ← he, ← ha, ← hd]
        exact h1.trans ((congrArg (PowerSeries.coeff n) hraw).trans (by
          simpa using hqPoch_eq (2 * N) hle3 1 n hn))
      -- Subtract `(qPoch d x * 1).coeff n` and isolate `n`-th term!
      set g : PowerSeries ℤ := qPoch d x * evalZ x (qBinom (2 * N) j) - 1
      have hzero : (qPoch d x * g).coeff n = 0 := by
        simp only [g, mul_sub, mul_one, map_sub, hL, sub_self]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (qPoch d x).coeff a * g.coeff b)] at hzero
      rw [Finset.sum_range_succ'] at hzero
      have htail : ∑ m ∈ Finset.range n, (qPoch d x).coeff (m + 1) * g.coeff (n - (m + 1)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hlt : n - (m + 1) < n := by omega
        have hg0 : g.coeff (n - (m + 1)) = 0 := by
          simp only [g, map_sub, ih _ hlt (by omega), sub_self]
        rw [hg0, mul_zero]
      rw [htail, zero_add, Nat.sub_zero] at hzero
      have hc0 : (qPoch d x).coeff 0 = 1 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hqPoch_const
      rw [hc0, one_mul] at hzero
      simp only [g, map_sub, sub_eq_zero] at hzero
      exact hzero
  -- Now apply `finite_jtp x X N N`, multiply by `qPoch d x`, and read off `coeff (N + n)`!
  have hjtp := finite_jtp x (X : PowerSeries ℤ) N N
  have hmul_jtp : qPoch d x * ((∏ m ∈ Finset.range N, (1 - x ^ m * (X : PowerSeries ℤ))) *
      (∏ m ∈ Finset.range N, ((X : PowerSeries ℤ) - x ^ (m + 1)))) =
      qPoch d x * ∑ j ∈ Finset.range (N + N + 1),
        sgnZ ((j : ℤ) - (N : ℤ)) * evalZ x (qBinom (N + N) j) *
          x ^ triZ ((j : ℤ) - (N : ℤ)) * (X : PowerSeries ℤ) ^ j :=
    congrArg (fun f => qPoch d x * f) hjtp
  intro n hn
  have hcoeff := congrArg (PowerSeries.coeff (N + n)) hmul_jtp
  -- Factor `X^N` out of the LHS product `∏_{m < N} (X - x^(m+1))`
  have hLHS_factor :
      qPoch d x * ((∏ m ∈ Finset.range N, (1 - x ^ m * X)) * (∏ m ∈ Finset.range N, (X - x ^ (m + 1)))) =
      X ^ N * (qPoch d x * ((∏ m ∈ Finset.range N, (1 - X ^ (m * (k + 2) + 1))) *
        (∏ m ∈ Finset.range N, (1 - X ^ ((m + 1) * (k + 2) - 1))))) := by
    have h1 : ∏ m ∈ Finset.range N, (1 - x ^ m * X) =
        ∏ m ∈ Finset.range N, (1 - X ^ (m * (k + 2) + 1)) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [pow_succ]
      simp only [x, ← pow_mul, mul_comm (k + 2)]
    have h2 : ∏ m ∈ Finset.range N, (X - x ^ (m + 1)) =
        X ^ N * ∏ m ∈ Finset.range N, (1 - X ^ ((m + 1) * (k + 2) - 1)) := by
      rw [show (X : PowerSeries ℤ) ^ N = ∏ _m ∈ Finset.range N, (X : PowerSeries ℤ) by simp]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      have heq : X * X ^ ((m + 1) * (k + 2) - 1) = x ^ (m + 1) := by
        simp only [x, ← pow_mul, ← pow_succ']
        congr 1; rw [mul_comm (k + 2) (m + 1)]
        have : 1 ≤ (m + 1) * (k + 2) := by nlinarith
        omega
      rw [mul_sub, mul_one, heq]
    rw [h1, h2]; ring
  rw [hLHS_factor, PowerSeries.coeff_X_pow_mul'] at hcoeff
  rw [if_pos (Nat.le_add_right N n), Nat.add_sub_cancel_left] at hcoeff
  -- Simplify LHS coeff n to `(truncProd k d).coeff n`!
  have hLHS_eq :
      (qPoch d x * ((∏ m ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ (m * (k + 2) + 1))) *
        (∏ m ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2) - 1))))).coeff n =
      (truncProd k d).coeff n := by
    have hsplit1 : ∏ m ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ (m * (k + 2) + 1)) =
        (1 - (X : PowerSeries ℤ)) * (∏ m ∈ Finset.range d, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2) + 1))) *
        (∏ m ∈ Finset.range (N - 1 - d), (1 - (X : PowerSeries ℤ) ^ ((d + m + 1) * (k + 2) + 1))) := by
      have hN1 : N = (1 + d) + (N - 1 - d) := by omega
      conv_lhs => rw [hN1, Finset.prod_range_add]
      rw [show 1 + d = d + 1 by omega, Finset.prod_range_succ']
      simp only [zero_mul, zero_add, pow_one]
      have htail : ∏ m ∈ Finset.range (N - 1 - d), (1 - (X : PowerSeries ℤ) ^ ((d + 1 + m) * (k + 2) + 1)) =
          ∏ m ∈ Finset.range (N - 1 - d), (1 - (X : PowerSeries ℤ) ^ ((d + m + 1) * (k + 2) + 1)) := by
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [show d + 1 + m = d + m + 1 by omega]
      rw [htail]; ring
    have hsplit2 : ∏ m ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2) - 1)) =
        (∏ m ∈ Finset.range d, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2) - 1))) *
        (∏ m ∈ Finset.range (N - d), (1 - (X : PowerSeries ℤ) ^ ((d + m + 1) * (k + 2) - 1))) := by
      have hNd : N = d + (N - d) := by omega
      conv_lhs => rw [hNd, Finset.prod_range_add]
    have htp : truncProd k d =
        (1 - (X : PowerSeries ℤ)) * (qPoch d x * ((∏ m ∈ Finset.range d, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2) + 1))) *
          (∏ m ∈ Finset.range d, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2) - 1))))) := by
      unfold truncProd qPoch
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hq : ∏ j ∈ Finset.range d, (1 - x ^ (j + 1)) =
          ∏ m ∈ Finset.range d, (1 - X ^ ((m + 1) * (k + 2))) := by
        refine Finset.prod_congr rfl fun m _ => by simp only [x, ← pow_mul, mul_comm (k + 2)]
      rw [hq]; ring
    rw [hsplit1, hsplit2]
    have hrew : qPoch d x *
        ((1 - X) * (∏ m ∈ Finset.range d, (1 - X ^ ((m + 1) * (k + 2) + 1))) *
          (∏ m ∈ Finset.range (N - 1 - d), (1 - X ^ ((d + m + 1) * (k + 2) + 1))) *
        ((∏ m ∈ Finset.range d, (1 - X ^ ((m + 1) * (k + 2) - 1))) *
          (∏ m ∈ Finset.range (N - d), (1 - X ^ ((d + m + 1) * (k + 2) - 1))))) =
        truncProd k d *
          (∏ m ∈ Finset.range (N - 1 - d), (1 - X ^ ((d + m + 1) * (k + 2) + 1))) *
          (∏ m ∈ Finset.range (N - d), (1 - X ^ ((d + m + 1) * (k + 2) - 1))) := by
      rw [htp]; ring
    rw [hrew]
    rw [hprod_high _ (N - d) (fun m => (d + m + 1) * (k + 2) - 1)
      (fun m _ => by
        have h1 : d + 2 ≤ (d + m + 1) * (k + 2) := by nlinarith
        omega) n hn]
    exact hprod_high _ (N - 1 - d) (fun m => (d + m + 1) * (k + 2) + 1) (fun m _ => by nlinarith) n hn
  rw [hLHS_eq] at hcoeff
  -- Simplify RHS coeff (N + n) to `(denomSeries k).coeff n`!
  rw [Finset.mul_sum, map_sum] at hcoeff
  have hRHS_term : ∀ j ∈ Finset.range (N + N + 1),
      (qPoch d x * (sgnZ ((j : ℤ) - (N : ℤ)) * evalZ x (qBinom (N + N) j) *
        x ^ triZ ((j : ℤ) - (N : ℤ)) * X ^ j)).coeff (N + n) =
      if gpExp k ((j : ℤ) - (N : ℤ)) = n then sgnZ ((j : ℤ) - (N : ℤ)) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    set r : ℤ := (j : ℤ) - (N : ℤ)
    have hexp_eq : (k + 2) * triZ r + j = N + gpExp k r := by
      unfold gpExp
      have hge := gpExp_ge_abs k hk r
      unfold gpExp at hge
      rcases Int.eq_nat_or_neg r with ⟨s, hs | hs⟩
      · have h1 : r.toNat = s := by omega
        have h2 : (-r).toNat = 0 := by omega
        rw [h1, h2]; omega
      · have h1 : r.toNat = 0 := by omega
        have h2 : (-r).toNat = s := by omega
        rw [h1, h2]
        have htri : s ≤ (k + 2) * triZ r := by omega
        omega
    have hterm_rew :
        qPoch d x * (sgnZ r * evalZ x (qBinom (N + N) j) * x ^ triZ r * X ^ j) =
        PowerSeries.C (sgnZ r : ℤ) * (qPoch d x * evalZ x (qBinom (N + N) j)) *
          X ^ (N + gpExp k r) := by
      have hsgn_c : (sgnZ r : PowerSeries ℤ) = PowerSeries.C (sgnZ r : ℤ) := by
        unfold sgnZ; split_ifs <;> simp
      simp only [x, ← pow_mul, mul_comm (k + 2)]
      rw [hsgn_c, ← hexp_eq, pow_add]; ring
    rw [hterm_rew, PowerSeries.coeff_mul_X_pow']
    by_cases hle : N + gpExp k r ≤ N + n
    · rw [if_pos hle, PowerSeries.coeff_C_mul]
      have hdist : r.natAbs ≤ d := (gpExp_ge_abs k hk r).trans (by omega)
      have hsub : N + n - (N + gpExp k r) = n - gpExp k r := by omega
      rw [hsub, show N + N = 2 * N by omega]
      rw [hqBinom_inv j (by omega) hdist (n - gpExp k r) (by omega), PowerSeries.coeff_one]
      by_cases heq : gpExp k r = n
      · rw [if_pos heq, if_pos (by omega), mul_one]
      · rw [if_neg heq, if_neg (by omega), mul_zero]
    · rw [if_neg hle, if_neg (by omega)]
  have hRHS_sum : (∑ j ∈ Finset.range (N + N + 1),
      (qPoch d x * (sgnZ ((j : ℤ) - (N : ℤ)) * evalZ x (qBinom (N + N) j) *
        x ^ triZ ((j : ℤ) - (N : ℤ)) * (X : PowerSeries ℤ) ^ j)).coeff (N + n)) =
      ∑ j ∈ Finset.range (N + N + 1),
        if gpExp k ((j : ℤ) - (N : ℤ)) = n then (sgnZ ((j : ℤ) - (N : ℤ)) : ℤ) else 0 :=
    Finset.sum_congr rfl hRHS_term
  have htrunc_eq_sum : (truncProd k d).coeff n =
      ∑ j ∈ Finset.range (N + N + 1),
        if gpExp k ((j : ℤ) - (N : ℤ)) = n then (sgnZ ((j : ℤ) - (N : ℤ)) : ℤ) else 0 :=
    hcoeff.trans hRHS_sum
  rw [htrunc_eq_sum]
  -- Match `denomSeries k` with the sum over `j ∈ range (N + N + 1)`!
  unfold denomSeries
  rw [PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single N]
    · simp [gpExp_zero, sgnZ_zero]
    · intro j _ hne
      have hne0 : (j : ℤ) - (N : ℤ) ≠ 0 := by omega
      have hgp : gpExp k ((j : ℤ) - (N : ℤ)) ≠ 0 := fun h =>
        hne0 (gpExp_injective k hk (h.trans (gpExp_zero k).symm))
      rw [if_neg hgp]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    -- Show both sides agree by `gpExp_injective`!
    by_cases hex : ∃ j ∈ Finset.Icc 1 (n + 1), genPolygonal j k = n + 1
    · obtain ⟨j₀, hj₀, hgj₀⟩ := hex
      have hL : - ∑ j ∈ Finset.Icc 1 (n + 1), (if genPolygonal j k = n + 1 then signSeq (j - 1) else 0) =
          - signSeq (j₀ - 1) := by
        congr 1
        rw [Finset.sum_eq_single j₀]
        · rw [if_pos hgj₀]
        · intro j hj hne
          rw [Finset.mem_Icc] at hj hj₀
          rcases lt_or_gt_of_ne hne with h | h
          · rw [if_neg ((genPolygonal_strictMono k hk hj.1 h).trans_eq hgj₀).ne]
          · rw [if_neg (fun h' => (genPolygonal_strictMono k hk hj₀.1 h).ne (hgj₀.trans h'.symm))]
        · intro hnot; exact absurd hj₀ hnot
      rw [hL]
      rw [Finset.mem_Icc] at hj₀
      rcases Nat.even_or_odd j₀ with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hs1 : 1 ≤ s := by omega
        have hj0_eq : j₀ = 2 * s := by omega
        have hgp_s : gpExp k (-(s : ℤ)) = n + 1 := by rw [gpExp_neg k s hs1, ← hj0_eq, hgj₀]
        have hs_le : s ≤ n + 1 := by
          have := gpExp_ge_abs k hk (-(s : ℤ)); rw [hgp_s] at this; simpa using this
        rw [Finset.sum_eq_single (N - s)]
        · have hr_eq : ((N - s : ℕ) : ℤ) - (N : ℤ) = -(s : ℤ) := by omega
          rw [hr_eq, if_pos hgp_s]
          unfold signSeq sgnZ
          have h1 : (j₀ - 1) / 2 = s - 1 := by omega
          rw [h1]
          rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hmod : (-(s : ℤ)) % 2 = 0 := by omega
            have hpow : (-1 : ℤ) ^ (s - 1) = -1 := by
              rw [show s - 1 = 2 * (t - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
            rw [if_pos hmod, hpow]; ring
          · have hmod : (-(s : ℤ)) % 2 ≠ 0 := by omega
            have hpow : (-1 : ℤ) ^ (s - 1) = 1 := by
              rw [show s - 1 = 2 * t by omega, pow_mul]; norm_num
            rw [if_neg hmod, hpow]
        · intro j _ hne
          refine if_neg fun h => hne ?_
          have hinj := gpExp_injective k hk (h.trans hgp_s.symm)
          omega
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · have hj0_eq : j₀ = 2 * (s + 1) - 1 := by omega
        have hgp_s : gpExp k ((s + 1 : ℕ) : ℤ) = n + 1 := by rw [gpExp_pos k (s + 1) (by omega), ← hj0_eq, hgj₀]
        have hs_le : s + 1 ≤ n + 1 := by
          have := gpExp_ge_abs k hk ((s + 1 : ℕ) : ℤ)
          rw [hgp_s, Int.natAbs_natCast] at this
          exact this
        rw [Finset.sum_eq_single (N + (s + 1))]
        · have hr_eq : ((N + (s + 1) : ℕ) : ℤ) - (N : ℤ) = ((s + 1 : ℕ) : ℤ) := by omega
          rw [hr_eq, if_pos hgp_s]
          unfold signSeq sgnZ
          have h1 : (j₀ - 1) / 2 = s := by omega
          rw [h1]
          rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hmod : (((s + 1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
            have hpow : (-1 : ℤ) ^ s = 1 := by rw [show s = 2 * t by omega, pow_mul]; norm_num
            rw [if_neg hmod, hpow]
          · have hmod : (((s + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
            have hpow : (-1 : ℤ) ^ s = -1 := by rw [show s = 2 * t + 1 by omega, pow_succ, pow_mul]; norm_num
            rw [if_pos hmod, hpow]; ring
        · intro j _ hne
          refine if_neg fun h => hne ?_
          have hinj := gpExp_injective k hk (h.trans hgp_s.symm)
          omega
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · push Not at hex
      have hL : - ∑ j ∈ Finset.Icc 1 (n + 1), (if genPolygonal j k = n + 1 then signSeq (j - 1) else 0) = 0 := by
        rw [Finset.sum_eq_zero (fun j hj => if_neg (hex j hj)), neg_zero]
      rw [hL]
      symm
      refine Finset.sum_eq_zero fun j _ => if_neg fun h => ?_
      set r : ℤ := (j : ℤ) - (N : ℤ)
      rcases Int.eq_nat_or_neg r with ⟨s, hs | hs⟩
      · cases s with
        | zero => simp [hs, gpExp_zero] at h
        | succ s =>
          rw [hs, gpExp_pos k (s + 1) (by omega)] at h
          have hge := genPolygonal_ge_self k hk (2 * (s + 1) - 1) (by omega)
          exact hex (2 * (s + 1) - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
      · cases s with
        | zero => simp [hs, gpExp_zero] at h
        | succ s =>
          rw [hs, gpExp_neg k (s + 1) (by omega)] at h
          have hge := genPolygonal_ge_self k hk (2 * (s + 1)) (by omega)
          exact hex (2 * (s + 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h

/-! ### Part 3: 3-Color Partition Interpretation of `Δ_k(n) = T(n, k) - T(n - 1, k)` -/

/-- The geometric inverse `(1 - X^e)⁻¹ = ∑_{j ≥ 0} X^(j * e)` in `PowerSeries ℤ` for `e ≥ 1`. -/
private noncomputable def geomSeries (e : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if e ∣ n then 1 else 0

private lemma one_sub_X_pow_mul_geomSeries (e : ℕ) (he : 1 ≤ e) :
    (1 - (X : PowerSeries ℤ) ^ e) * geomSeries e = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    rw [if_pos (dvd_zero e), if_neg (by omega), if_pos rfl, sub_zero]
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
      intro hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) hle

/-- Generating series for 1-color shifted partitions into parts `m(k+2) + ε` (`m ∈ 1..d`):
`∏_{m=1}^d geomSeries (m(k+2) + ε)`. -/
private noncomputable def colorProd (k d : ℕ) (shift : ℤ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.range d, geomSeries (((m + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat

/-- Single-color shifted partition count: partitions `p : Nat.Partition w` with weighted sum `n`. -/
private noncomputable def shiftPartCount (k : ℕ) (shift : ℤ) (n : ℕ) : ℕ :=
  ∑ w ∈ Finset.range (n + 1),
    ((Finset.univ : Finset (Nat.Partition w)).filter (fun p =>
      (w * (k + 2) : ℤ) + shift * (p.parts.card : ℤ) = (n : ℤ))).card

private lemma partition_card_le (w : ℕ) (p : Nat.Partition w) : p.parts.card ≤ w := by
  have hsum : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) → s.card ≤ s.sum := fun s =>
    Multiset.induction_on s (fun _ => by simp) fun x s ih hle => by
      simp only [Multiset.card_cons, Multiset.sum_cons]
      have hx := hle x (Multiset.mem_cons_self x s)
      have hs := ih (fun y hy => hle y (Multiset.mem_cons_of_mem hy))
      omega
  exact (hsum p.parts fun x hx => p.parts_pos hx).trans_eq p.parts_sum

private lemma shiftPartWeight_ge (m k : ℕ) (hk : 1 ≤ k) (shift : ℤ)
    (hshift : shift = -1 ∨ shift = 0 ∨ shift = 1) :
    m + 1 ≤ (((m + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat ∧
    0 ≤ ((m + 1 : ℕ) * (k + 2) : ℤ) + shift := by
  have h3 : ((m + 1 : ℕ) : ℤ) * 3 ≤ ((m + 1 : ℕ) : ℤ) * ((k : ℤ) + 2) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  rcases hshift with rfl | rfl | rfl <;> constructor <;> omega

private lemma multiset_card_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

private lemma coeff_colorProd_eq_shiftPartCount (k d : ℕ) (hk : 1 ≤ k) (shift : ℤ)
    (hshift : shift = -1 ∨ shift = 0 ∨ shift = 1) :
    ∀ n ≤ d, (colorProd k d shift).coeff n = (shiftPartCount k shift n : ℤ) := by
  have hpart : ∀ (M : ℕ) (n : ℕ),
      (∏ m ∈ Finset.range M, geomSeries (((m + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat).coeff n =
      (((Finset.univ : Finset (Fin M → Fin (n + 1))).filter (fun mult =>
        ∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m).1 = n)).card : ℤ) := by
    intro M
    induction M with
    | zero =>
      intro n
      simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one,
        Finset.univ_eq_empty, Finset.sum_empty]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [if_neg hn0]
        have : ((Finset.univ : Finset (Fin 0 → Fin (n + 1))).filter (fun _ => 0 = n)) = ∅ := by
          ext f; simp [Ne.symm hn0]
        rw [this, Finset.card_empty, Nat.cast_zero]
    | succ M ih =>
      intro n
      set e : ℕ := (((M + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat
      rw [Finset.prod_range_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s =>
          (∏ m ∈ Finset.range M, geomSeries (((m + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat).coeff r *
            (geomSeries e).coeff s)]
      have he_pos : 1 ≤ e := by
        have := (shiftPartWeight_ge M k hk shift hshift).1
        simp only [e]; omega
      have hterm : ∀ r ∈ Finset.range (n + 1),
          (∏ m ∈ Finset.range M, geomSeries (((m + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat).coeff r *
            (geomSeries e).coeff (n - r) =
          (((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
            (∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m.castSucc).1 = r) ∧
            e * (mult (Fin.last M)).1 = n - r)).card : ℤ) := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [ih r]
        simp only [geomSeries, PowerSeries.coeff_mk]
        by_cases hdvd : e ∣ n - r
        · rw [if_pos hdvd, mul_one]
          obtain ⟨q, hq⟩ := hdvd
          have hq_le : q ≤ n := by
            have : q ≤ e * q := Nat.le_mul_of_pos_left q he_pos
            omega
          have hbij : ((Finset.univ : Finset (Fin M → Fin (r + 1))).filter (fun mult =>
              ∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m).1 = r)).card =
            ((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
              (∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m.castSucc).1 = r) ∧
              e * (mult (Fin.last M)).1 = n - r)).card := by
            refine Finset.card_bij
              (fun f _ => Fin.snoc (fun m => ⟨(f m).1, by have := (f m).2; omega⟩) ⟨q, by omega⟩)
              ?_ ?_ ?_
            · intro f hf
              rw [Finset.mem_filter] at hf ⊢
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · simpa [Fin.snoc_castSucc] using hf.2
              · simp [Fin.snoc_last, hq]
            · intro f₁ _ f₂ _ heq
              funext m
              have hm := congrFun heq m.castSucc
              simp only [Fin.snoc_castSucc, Fin.mk.injEq] at hm
              exact Fin.ext hm
            · intro g hg
              rw [Finset.mem_filter] at hg
              have hlast : (g (Fin.last M)).1 = q := by
                have h1 := hg.2.2
                rw [hq] at h1
                exact Nat.eq_of_mul_eq_mul_left he_pos h1
              have hbound : ∀ m : Fin M, (g m.castSucc).1 < r + 1 := by
                intro m
                have hpos_m : 1 ≤ (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat := by
                  have := (shiftPartWeight_ge m.1 k hk shift hshift).1; omega
                have hle_sum : (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (g m.castSucc).1 ≤ r :=
                  (Finset.single_le_sum
                    (f := fun m' : Fin M => (((m'.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (g m'.castSucc).1)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)).trans_eq hg.2.1
                nlinarith
              refine ⟨fun m => ⟨(g m.castSucc).1, hbound m⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hg.2.1⟩
              · funext i
                refine Fin.lastCases ?_ (fun m => by simp [Fin.snoc_castSucc]) i
                simp [Fin.snoc_last, Fin.ext_iff, hlast]
          exact_mod_cast hbij
        · rw [if_neg hdvd, mul_zero]
          have hempty : ((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
              (∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m.castSucc).1 = r) ∧
              e * (mult (Fin.last M)).1 = n - r)) = ∅ := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨_, heq⟩
            exact hdvd ⟨(g (Fin.last M)).1, heq.symm⟩
          rw [hempty, Finset.card_empty, Nat.cast_zero]
      rw [Finset.sum_congr rfl hterm]
      -- Combine fibers over `r ∈ range (n + 1)`
      have hfib : (∑ r ∈ Finset.range (n + 1),
          ((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
            (∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m.castSucc).1 = r) ∧
            e * (mult (Fin.last M)).1 = n - r)).card) =
          ((Finset.univ : Finset (Fin (M + 1) → Fin (n + 1))).filter (fun mult =>
            ∑ m : Fin (M + 1), (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m).1 = n)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext mult
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, hr, h1, h2⟩
            rw [Fin.sum_univ_castSucc]
            change (∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m.castSucc).1) +
              e * (mult (Fin.last M)).1 = n
            rw [h1, h2]; omega
          · intro hsum
            rw [Fin.sum_univ_castSucc] at hsum
            change (∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m.castSucc).1) +
              e * (mult (Fin.last M)).1 = n at hsum
            refine ⟨∑ m : Fin M, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m.castSucc).1,
              by omega, rfl, by omega⟩
        · intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro g h1 h2
          rw [Finset.mem_filter] at h1 h2
          exact hne (h1.2.1.symm.trans h2.2.1)
      exact_mod_cast hfib
  -- Now establish bijection between `mult : Fin d → Fin (n + 1)` and `(w, p : Nat.Partition w)` for `n ≤ d`!
  intro n hn
  unfold colorProd
  rw [hpart d n]
  unfold shiftPartCount
  have hcard :
      ((Finset.univ : Finset (Fin d → Fin (n + 1))).filter (fun mult =>
        ∑ m : Fin d, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m).1 = n)).card =
      ∑ w ∈ Finset.range (n + 1),
        ((Finset.univ : Finset (Nat.Partition w)).filter (fun p =>
          (w * (k + 2) : ℤ) + shift * (p.parts.card : ℤ) = (n : ℤ))).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun mult hmult =>
        let w := ∑ m : Fin d, (m.1 + 1) * (mult m).1
        let parts : Multiset ℕ := ∑ m : Fin d, Multiset.replicate (mult m).1 (m.1 + 1)
        ⟨w, ⟨parts,
          fun {x} hx => by
            by_contra hx0
            have hx_eq : x = 0 := by omega
            subst hx_eq
            have hcpos : 0 < Multiset.count 0 parts := Multiset.count_pos.mpr hx
            have hc0 : Multiset.count 0 parts = 0 := by
              simp only [parts, Multiset.count_sum', Multiset.count_replicate]
              exact Finset.sum_eq_zero fun m _ => if_neg (by omega)
            omega,
          by
            simp only [parts, w, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
            refine Finset.sum_congr rfl fun m _ => mul_comm _ _⟩⟩)
      ?_ ?_ ?_
    · intro mult hmult
      rw [Finset.mem_filter] at hmult
      have hsum_eq : ∑ m : Fin d, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m).1 = n := hmult.2
      have hpos : ∀ m : Fin d, m.1 + 1 ≤ (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat := fun m =>
        (shiftPartWeight_ge m.1 k hk shift hshift).1
      have hw_le : ∑ m : Fin d, (m.1 + 1) * (mult m).1 ≤ n :=
        (Finset.sum_le_sum fun m _ => Nat.mul_le_mul_right _ (hpos m)).trans_eq hsum_eq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      refine ⟨Nat.lt_succ_of_le hw_le, Finset.mem_univ _, ?_⟩
      have hcard_parts : (∑ m : Fin d, Multiset.replicate (mult m).1 (m.1 + 1)).card =
          ∑ m : Fin d, (mult m).1 := by
        rw [multiset_card_finset_sum]
        refine Finset.sum_congr rfl fun m _ => Multiset.card_replicate _ _
      rw [hcard_parts]
      have hcast : ((∑ m : Fin d, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m).1 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast hsum_eq
      calc ((∑ m : Fin d, (m.1 + 1) * (mult m).1 : ℕ) : ℤ) * ((k : ℤ) + 2) +
            shift * ((∑ m : Fin d, (mult m).1 : ℕ) : ℤ)
          = ∑ m : Fin d, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift) * ((mult m).1 : ℤ) := by
              push_cast
              rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Fin d, (((((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat : ℤ) * ((mult m).1 : ℤ)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Int.toNat_of_nonneg (shiftPartWeight_ge m.1 k hk shift hshift).2]
        _ = ((∑ m : Fin d, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat * (mult m).1 : ℕ) : ℤ) := by
              push_cast; rfl
        _ = (n : ℤ) := hcast
    · intro f₁ _ f₂ _ heq
      have hparts_eq : ∀ {w₁ w₂ : ℕ} {p₁ : Nat.Partition w₁} {p₂ : Nat.Partition w₂},
          (⟨w₁, p₁⟩ : Σ w, Nat.Partition w) = ⟨w₂, p₂⟩ → p₁.parts = p₂.parts := by
        intro w₁ w₂ p₁ p₂ h; cases h; rfl
      have hp : (∑ m : Fin d, Multiset.replicate (f₁ m).1 (m.1 + 1)) =
          (∑ m : Fin d, Multiset.replicate (f₂ m).1 (m.1 + 1)) := hparts_eq heq
      funext m
      have hc := congrArg (Multiset.count (m.1 + 1)) hp
      simp only [Multiset.count_sum', Multiset.count_replicate] at hc
      rw [Finset.sum_eq_single m (fun j _ hj => by rw [if_neg (by intro h; exact hj (Fin.ext (by omega)))])
            (fun h => absurd (Finset.mem_univ m) h)] at hc
      rw [Finset.sum_eq_single m (fun j _ hj => by rw [if_neg (by intro h; exact hj (Fin.ext (by omega)))])
            (fun h => absurd (Finset.mem_univ m) h)] at hc
      simp only [↓reduceIte] at hc
      exact Fin.ext hc
    · rintro ⟨w, p⟩ hwp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hwp
      obtain ⟨hw_lt, _, hweight⟩ := hwp
      have hcard_le_w : p.parts.card ≤ w := partition_card_le w p
      have hw_le_d : w ≤ d := by
        have h3 : (w : ℤ) * 3 ≤ (w : ℤ) * ((k : ℤ) + 2) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hw_cast : (w : ℤ) * ((k : ℤ) + 2) + shift * (p.parts.card : ℤ) = (n : ℤ) := by
          simpa using hweight
        rcases hshift with rfl | rfl | rfl <;> omega
      have hcnt_lt : ∀ m : Fin d, p.parts.count (m.1 + 1) < n + 1 := fun m =>
        lt_of_le_of_lt ((Multiset.count_le_card (m.1 + 1) p.parts).trans hcard_le_w) hw_lt
      let mult : Fin d → Fin (n + 1) := fun m => ⟨p.parts.count (m.1 + 1), hcnt_lt m⟩
      have hparts_eq : ∑ m : Fin d, Multiset.replicate (mult m).1 (m.1 + 1) = p.parts := by
        ext x
        rw [Multiset.count_sum']
        by_cases hx : 1 ≤ x ∧ x ≤ d
        · let m₀ : Fin d := ⟨x - 1, by omega⟩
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
            have hle_w : x ≤ w := by
              rw [← p.parts_sum]
              exact Multiset.le_sum_of_mem hmem
            omega
          rw [hx0]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Multiset.count_replicate, if_neg]
          omega
      have hw_eq : ∑ m : Fin d, (m.1 + 1) * (mult m).1 = w := by
        have h1 := congrArg Multiset.sum hparts_eq
        rw [p.parts_sum, Multiset.sum_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun m _ => by
          rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
      have hcard_eq : ∑ m : Fin d, (mult m).1 = p.parts.card := by
        have h1 := congrArg Multiset.card hparts_eq
        rw [multiset_card_finset_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun m _ => (Multiset.card_replicate _ _).symm
      refine ⟨mult, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        zify
        calc ∑ m : Fin d, (((((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift).toNat : ℤ) * ((mult m).1 : ℤ))
            = ∑ m : Fin d, (((m.1 + 1 : ℕ) * (k + 2) : ℤ) + shift) * ((mult m).1 : ℤ) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Int.toNat_of_nonneg (shiftPartWeight_ge m.1 k hk shift hshift).2]
          _ = ((∑ m : Fin d, (m.1 + 1) * (mult m).1 : ℕ) : ℤ) * (k + 2) +
              shift * ((∑ m : Fin d, (mult m).1 : ℕ) : ℤ) := by
                push_cast
                rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun m _ => by ring
          _ = (w * (k + 2) : ℤ) + shift * (p.parts.card : ℤ) := by rw [hw_eq, hcard_eq]
          _ = (n : ℤ) := hweight
      · have hsig : ∀ {w₁ w₂ : ℕ} {p₁ : Nat.Partition w₁} {p₂ : Nat.Partition w₂},
            w₁ = w₂ → p₁.parts = p₂.parts → (⟨w₁, p₁⟩ : Σ w, Nat.Partition w) = ⟨w₂, p₂⟩ := by
          intro w₁ w₂ p₁ p₂ hw hp; subst hw; congr 1; exact Nat.Partition.ext hp
        exact hsig hw_eq hparts_eq
  exact_mod_cast hcard

/-- Exact 3-color partition formula for the first difference `Δ_k(n) = ((1 - X) * TSeries k).coeff n`. -/
private lemma coeff_diff_eq_three_color (k n : ℕ) (hk : 1 ≤ k) :
    ((1 - X) * TSeries k).coeff n =
      ∑ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1),
          ∑ c ∈ Finset.range (n + 1),
            ((Fintype.card (Nat.Partition b) : ℤ) *
              (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
                (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ)) := by
  -- From `TSeries k * denomSeries k = 1` and `denomSeries k ≡ truncProd k n (mod X^(n+1))`,
  -- we get `((1 - X) * TSeries k) * (∏_{m=1}^n (1 - X^(m(k+2)-1))(1 - X^(m(k+2)))(1 - X^(m(k+2)+1))) ≡ 1`.
  -- Multiplying by `colorProd k n (-1) * colorProd k n 0 * colorProd k n 1` gives exact equality at coeff `n`!
  set P : PowerSeries ℤ := colorProd k n (-1) * colorProd k n 0 * colorProd k n 1
  set Q : PowerSeries ℤ := ∏ m ∈ Finset.range n,
    ((1 - X ^ ((m + 1) * (k + 2) - 1)) * (1 - X ^ ((m + 1) * (k + 2))) * (1 - X ^ ((m + 1) * (k + 2) + 1)))
  have hQP : Q * P = 1 := by
    have h1 : (∏ m ∈ Finset.range n, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2) - 1))) *
        colorProd k n (-1) = 1 := by
      unfold colorProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun m _ => ?_
      have he : (((m + 1 : ℕ) * (k + 2) : ℤ) + (-1)).toNat = (m + 1) * (k + 2) - 1 := by
        have hge : 1 ≤ (m + 1) * (k + 2) := by nlinarith
        have hnn := (shiftPartWeight_ge m k hk (-1) (Or.inl rfl)).2
        apply Nat.cast_injective (R := ℤ)
        rw [Int.toNat_of_nonneg hnn]
        zify [hge]; ring
      rw [he]
      exact one_sub_X_pow_mul_geomSeries _ (by
        have h2 : 2 ≤ (m + 1) * (k + 2) := by nlinarith
        omega)
    have h2 : (∏ m ∈ Finset.range n, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2)))) *
        colorProd k n 0 = 1 := by
      unfold colorProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun m _ => ?_
      have he : (((m + 1 : ℕ) * (k + 2) : ℤ) + 0).toNat = (m + 1) * (k + 2) := by
        have hnn := (shiftPartWeight_ge m k hk 0 (Or.inr (Or.inl rfl))).2
        apply Nat.cast_injective (R := ℤ)
        rw [Int.toNat_of_nonneg hnn]
        push_cast; ring
      rw [he]
      exact one_sub_X_pow_mul_geomSeries _ (by nlinarith)
    have h3 : (∏ m ∈ Finset.range n, (1 - (X : PowerSeries ℤ) ^ ((m + 1) * (k + 2) + 1))) *
        colorProd k n 1 = 1 := by
      unfold colorProd
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun m _ => ?_
      have he : (((m + 1 : ℕ) * (k + 2) : ℤ) + 1).toNat = (m + 1) * (k + 2) + 1 := by
        have hnn := (shiftPartWeight_ge m k hk 1 (Or.inr (Or.inr rfl))).2
        apply Nat.cast_injective (R := ℤ)
        rw [Int.toNat_of_nonneg hnn]
        push_cast; ring
      rw [he]
      exact one_sub_X_pow_mul_geomSeries _ (by nlinarith)
    simp only [Q, P]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    calc (∏ x ∈ range n, (1 - X ^ ((x + 1) * (k + 2) - 1))) *
          (∏ x ∈ range n, (1 - X ^ ((x + 1) * (k + 2)))) *
          (∏ x ∈ range n, (1 - X ^ ((x + 1) * (k + 2) + 1))) *
          (colorProd k n (-1) * colorProd k n 0 * colorProd k n 1)
        = ((∏ x ∈ range n, (1 - X ^ ((x + 1) * (k + 2) - 1))) * colorProd k n (-1)) *
          ((∏ x ∈ range n, (1 - X ^ ((x + 1) * (k + 2)))) * colorProd k n 0) *
          ((∏ x ∈ range n, (1 - X ^ ((x + 1) * (k + 2) + 1))) * colorProd k n 1) := by ring
      _ = 1 := by rw [h1, h2, h3]; ring
  have htrunc_eq : ∀ r ≤ n, ((1 - X) * TSeries k * Q).coeff r = (1 : PowerSeries ℤ).coeff r := by
    intro r hr
    have hrew : (1 - X) * TSeries k * Q = TSeries k * truncProd k n := by
      unfold truncProd; ring
    rw [hrew, PowerSeries.coeff_mul]
    have hcongr : ∑ p ∈ Finset.antidiagonal r, (TSeries k).coeff p.1 * (truncProd k n).coeff p.2 =
        ∑ p ∈ Finset.antidiagonal r, (TSeries k).coeff p.1 * (denomSeries k).coeff p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_denomSeries_eq_truncProd k n hk p.2 (by omega)]
    rw [hcongr, ← PowerSeries.coeff_mul, TSeries_mul_denomSeries k hk]
  have hDelta_eq_P : ((1 - X) * TSeries k).coeff n = P.coeff n := by
    calc ((1 - X) * TSeries k).coeff n
        = ((1 - X) * TSeries k * (Q * P)).coeff n := by rw [hQP, mul_one]
      _ = (((1 - X) * TSeries k * Q) * P).coeff n := by ring_nf
      _ = ∑ p ∈ Finset.antidiagonal n, ((1 - X) * TSeries k * Q).coeff p.1 * P.coeff p.2 :=
            PowerSeries.coeff_mul _ _ _
      _ = ∑ p ∈ Finset.antidiagonal n, (1 : PowerSeries ℤ).coeff p.1 * P.coeff p.2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_antidiagonal] at hp
            rw [htrunc_eq p.1 (by omega)]
      _ = ((1 : PowerSeries ℤ) * P).coeff n := (PowerSeries.coeff_mul _ _ _).symm
      _ = P.coeff n := by rw [one_mul]
  rw [hDelta_eq_P]
  -- Expand `P.coeff n = (colorProd k n (-1) * colorProd k n 0 * colorProd k n 1).coeff n`
  simp only [P]
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r u =>
      (colorProd k n (-1) * colorProd k n 0).coeff r * (colorProd k n 1).coeff u)]
  have h1 : ∑ r ∈ Finset.range (n + 1),
      (colorProd k n (-1) * colorProd k n 0).coeff r * (colorProd k n 1).coeff (n - r) =
      ∑ r ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.range (r + 1),
          (shiftPartCount k (-1) s : ℤ) * (shiftPartCount k 0 (r - s) : ℤ)) *
        (shiftPartCount k 1 (n - r) : ℤ) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun s t =>
        (colorProd k n (-1)).coeff s * (colorProd k n 0).coeff t)]
    rw [coeff_colorProd_eq_shiftPartCount k n hk 1 (Or.inr (Or.inr rfl)) (n - r) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [coeff_colorProd_eq_shiftPartCount k n hk (-1) (Or.inl rfl) s (by omega)]
    rw [coeff_colorProd_eq_shiftPartCount k n hk 0 (Or.inr (Or.inl rfl)) (r - s) (by omega)]
  rw [h1]
  -- Unfold `shiftPartCount` and swap sums!
  have h0_eq : ∀ t ≤ n, shiftPartCount k 0 t =
      ∑ b ∈ Finset.range (n + 1), if b * (k + 2) = t then Fintype.card (Nat.Partition b) else 0 := by
    intro t ht
    unfold shiftPartCount
    have hcongr : ∑ w ∈ Finset.range (t + 1),
        ((Finset.univ : Finset (Nat.Partition w)).filter (fun p =>
          (w * (k + 2) : ℤ) + 0 * (p.parts.card : ℤ) = (t : ℤ))).card =
      ∑ w ∈ Finset.range (t + 1),
        if w * (k + 2) = t then Fintype.card (Nat.Partition w) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hpred : ∀ p : Nat.Partition w,
          ((w * (k + 2) : ℤ) + 0 * (p.parts.card : ℤ) = (t : ℤ)) ↔ w * (k + 2) = t := fun p => by
        rw [zero_mul, add_zero]; exact_mod_cast Iff.rfl
      by_cases hw : w * (k + 2) = t
      · rw [if_pos hw, Finset.filter_true_of_mem (fun p _ => (hpred p).mpr hw), Finset.card_univ]
      · rw [if_neg hw, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _; exact fun h => hw ((hpred p).mp h)
    rw [hcongr]
    exact Finset.sum_subset (Finset.range_mono (by omega : t + 1 ≤ n + 1)) fun w _ hnot => by
      rw [Finset.mem_range] at hnot
      exact if_neg (by have : w * 3 ≤ w * (k + 2) := Nat.mul_le_mul_left _ (by omega); omega)
  have hm1_eq : ∀ s ≤ n, shiftPartCount k (-1) s =
      ∑ a ∈ Finset.range (n + 1),
        ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card := by
    intro s hs
    unfold shiftPartCount
    have hcongr : ∑ a ∈ Finset.range (s + 1),
        ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ =>
          (a * (k + 2) : ℤ) + (-1) * (p₁.parts.card : ℤ) = (s : ℤ))).card =
      ∑ a ∈ Finset.range (s + 1),
        ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card := by
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1; ext p₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> (zify at h ⊢; linarith)
    rw [hcongr]
    exact Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ n + 1)) fun a _ hnot => by
      rw [Finset.mem_range] at hnot
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p₁ _
      have hc : p₁.parts.card ≤ a := partition_card_le a p₁
      have h3 : a * 3 ≤ a * (k + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
  have hp1_eq : ∀ u ≤ n, shiftPartCount k 1 u =
      ∑ c ∈ Finset.range (n + 1),
        ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = u)).card := by
    intro u hu
    unfold shiftPartCount
    have hcongr : ∑ c ∈ Finset.range (u + 1),
        ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ =>
          (c * (k + 2) : ℤ) + 1 * (p₃.parts.card : ℤ) = (u : ℤ))).card =
      ∑ c ∈ Finset.range (u + 1),
        ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = u)).card := by
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext p₃; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> (zify at h ⊢; linarith)
    rw [hcongr]
    exact Finset.sum_subset (Finset.range_mono (by omega : u + 1 ≤ n + 1)) fun c _ hnot => by
      rw [Finset.mem_range] at hnot
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p₃ _
      have h3 : c * 3 ≤ c * (k + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
  -- Now match both sides as natural number sums!
  suffices hnat :
      ∑ r ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.range (r + 1),
          shiftPartCount k (-1) s * shiftPartCount k 0 (r - s)) *
        shiftPartCount k 1 (n - r) =
      ∑ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1),
          ∑ c ∈ Finset.range (n + 1),
            Fintype.card (Nat.Partition b) *
              ((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
                (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card by
    exact_mod_cast hnat
  -- Expand LHS completely into a sum over `(a, b, c)` and re-group!
  have hLHS_exp :
      ∑ r ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.range (r + 1),
          shiftPartCount k (-1) s * shiftPartCount k 0 (r - s)) *
        shiftPartCount k 1 (n - r) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
        Fintype.card (Nat.Partition b) *
          (∑ s ∈ Finset.range (n + 1),
            if s + b * (k + 2) ≤ n then
              ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
              ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ =>
                c * (k + 2) + p₃.parts.card = n - (s + b * (k + 2)))).card
            else 0) := by
    have hstep1 : ∀ r ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.range (r + 1), shiftPartCount k (-1) s * shiftPartCount k 0 (r - s)) *
          shiftPartCount k 1 (n - r) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          Fintype.card (Nat.Partition b) *
            (∑ s ∈ Finset.range (r + 1),
              if b * (k + 2) = r - s then
                ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
                ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = n - r)).card
              else 0) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [hp1_eq (n - r) (by omega), Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      -- Push `∑ a`, `∑ b`, `∑ c` outside!
      have hinner : ∀ s ∈ Finset.range (r + 1),
          shiftPartCount k (-1) s * shiftPartCount k 0 (r - s) =
          ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            if b * (k + 2) = r - s then
              Fintype.card (Nat.Partition b) *
                ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card
            else 0 := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [hm1_eq s (by omega), h0_eq (r - s) (by omega), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      -- Reorder sums cleanly via `Finset.sum_congr` and `Finset.sum_comm`
      calc ∑ c ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (r + 1),
              shiftPartCount k (-1) s * shiftPartCount k 0 (r - s) *
                ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = n - r)).card
          = ∑ c ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (r + 1),
              ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
                if b * (k + 2) = r - s then
                  Fintype.card (Nat.Partition b) *
                    (((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
                    ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = n - r)).card)
                else 0 := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s hs => ?_
              rw [hinner s hs, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              split_ifs <;> ring
        _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
              Fintype.card (Nat.Partition b) *
                ∑ s ∈ Finset.range (r + 1),
                  if b * (k + 2) = r - s then
                    ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
                    ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = n - r)).card
                  else 0 := by
              -- Swap `s` inside `(a, b, c)`
              trans ∑ c ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
                  ∑ s ∈ Finset.range (r + 1),
                    if b * (k + 2) = r - s then
                      Fintype.card (Nat.Partition b) *
                        (((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
                        ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = n - r)).card)
                    else 0
              · refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep1]
    -- Push `∑ r` all the way inside `(a, b, c)`
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    -- Collapse `∑ r ∈ range (n+1), ∑ s ∈ range (r+1), if b*(k+2) = r - s then f(s, r) else 0`
    -- into `∑ s ∈ range (n+1), if s + b*(k+2) ≤ n then f(s, s + b*(k+2)) else 0`!
    trans ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        if s ≤ r ∧ b * (k + 2) = r - s then
          ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
          ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = n - r)).card
        else 0
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hcongr : ∑ s ∈ Finset.range (r + 1),
          (if b * (k + 2) = r - s then
            ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
            ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = n - r)).card
          else 0) =
        ∑ s ∈ Finset.range (r + 1),
          (if s ≤ r ∧ b * (k + 2) = r - s then
            ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
            ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ => c * (k + 2) + p₃.parts.card = n - r)).card
          else 0) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_range] at hs
        by_cases h : b * (k + 2) = r - s
        · rw [if_pos h, if_pos ⟨by omega, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2)]
      rw [hcongr]
      exact Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ n + 1)) fun s _ hnot => by
        rw [Finset.mem_range] at hnot
        exact if_neg (by omega)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hle : s + b * (k + 2) ≤ n
      · rw [if_pos hle, Finset.sum_eq_single (s + b * (k + 2))]
        · rw [if_pos ⟨by omega, by omega⟩]
        · intro r _ hne; rw [if_neg (by omega)]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · rw [if_neg hle]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        rw [if_neg (by omega)]
  rw [hLHS_exp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  -- Finally: fiber sum over `s = a*(k+2) - p₁.parts.card` equals product filter card!
  have hfib :
      (∑ s ∈ Finset.range (n + 1),
        if s + b * (k + 2) ≤ n then
          ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
          ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ =>
            c * (k + 2) + p₃.parts.card = n - (s + b * (k + 2)))).card
        else 0) =
      ((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
        (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card := by
    have hprod_eq : ∀ s ∈ Finset.range (n + 1),
        (if s + b * (k + 2) ≤ n then
          ((Finset.univ : Finset (Nat.Partition a)).filter (fun p₁ => a * (k + 2) = s + p₁.parts.card)).card *
          ((Finset.univ : Finset (Nat.Partition c)).filter (fun p₃ =>
            c * (k + 2) + p₃.parts.card = n - (s + b * (k + 2)))).card
        else 0) =
        ((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
          (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card ∧
          a * (k + 2) = s + pq.1.parts.card)).card := by
      intro s hs
      rw [Finset.mem_range] at hs
      by_cases hle : s + b * (k + 2) ≤ n
      · rw [if_pos hle, ← Finset.card_product]
        congr 1
        ext ⟨p₁, p₃⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdist : (a + b + c) * (k + 2) = a * (k + 2) + b * (k + 2) + c * (k + 2) := by ring
        have hsub : n - (s + b * (k + 2)) + (s + b * (k + 2)) = n := Nat.sub_add_cancel hle
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
      · rw [if_neg hle]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨p₁, p₃⟩ _ ⟨h1, h2⟩
        have hdist : (a + b + c) * (k + 2) = a * (k + 2) + b * (k + 2) + c * (k + 2) := by ring
        omega
    rw [Finset.sum_congr rfl hprod_eq, ← Finset.card_biUnion]
    · congr 1
      ext ⟨p₁, p₃⟩
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, h, _⟩; exact h
      · intro h
        have hc1 : p₁.parts.card ≤ a := partition_card_le a p₁
        have ha_ge : a ≤ a * (k + 2) := Nat.le_mul_of_pos_right a (by omega)
        have hsub_le : p₁.parts.card ≤ a * (k + 2) := hc1.trans ha_ge
        have hdist : (a + b + c) * (k + 2) = a * (k + 2) + b * (k + 2) + c * (k + 2) := by ring
        refine ⟨a * (k + 2) - p₁.parts.card, by omega, h, by omega⟩
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨p₁, p₃⟩ h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
  exact hfib

/-! ### Part 4: Positivity, Exact Plateaus, and Proof of `OMA.S_oeis_a195825.main` -/

/-- All-ones partition of `w` has exactly `w` parts. -/
private def onesPartition (w : ℕ) : Nat.Partition w where
  parts := Multiset.replicate w 1
  parts_pos := fun h => by rw [Multiset.mem_replicate] at h; omega
  parts_sum := by simp

private lemma onesPartition_card (w : ℕ) : (onesPartition w).parts.card = w := by
  simp [onesPartition]

private lemma diff_T_eq (k n : ℕ) (hn : 1 ≤ n) :
    T n k - T (n - 1) k = ((1 - X) * TSeries k).coeff n := by
  rw [sub_mul, one_mul, map_sub, show (X : PowerSeries ℤ) * TSeries k = X ^ 1 * TSeries k by simp,
    PowerSeries.coeff_X_pow_mul']
  simp only [TSeries, PowerSeries.coeff_mk, hn, ↓reduceIte]

private lemma threeColorTerm_nonneg (a b c k n : ℕ) :
    (0 : ℤ) ≤ (Fintype.card (Nat.Partition b) : ℤ) *
      (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
        (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma single_le_triple_sum (f : ℕ → ℕ → ℕ → ℤ) (hf : ∀ a b c, 0 ≤ f a b c)
    (N a b c : ℕ) (ha : a < N) (hb : b < N) (hc : c < N) :
    f a b c ≤ ∑ a' ∈ Finset.range N, ∑ b' ∈ Finset.range N, ∑ c' ∈ Finset.range N, f a' b' c' := by
  refine (Finset.single_le_sum (f := fun c' => f a b c') (fun c' _ => hf a b c')
    (Finset.mem_range.mpr hc)).trans ?_
  refine (Finset.single_le_sum (f := fun b' => ∑ c' ∈ Finset.range N, f a b' c')
    (fun b' _ => Finset.sum_nonneg fun c' _ => hf a b' c')
    (Finset.mem_range.mpr hb)).trans ?_
  exact Finset.single_le_sum (f := fun a' => ∑ b' ∈ Finset.range N, ∑ c' ∈ Finset.range N, f a' b' c')
    (fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun c' _ => hf a' b' c')
    (Finset.mem_range.mpr ha)

private lemma diff_nonneg (k n : ℕ) (hk : 1 ≤ k) :
    0 ≤ ((1 - X) * TSeries k).coeff n := by
  rw [coeff_diff_eq_three_color k n hk]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
    threeColorTerm_nonneg a b c k n

/-- Exact support characterization: `Δ_k(n) > 0 ↔ ∃ M, M(k+1) ≤ n ≤ M(k+3)`. -/
private lemma diff_pos_iff (k n : ℕ) (hk : 1 ≤ k) :
    0 < ((1 - X) * TSeries k).coeff n ↔ ∃ M : ℕ, M * (k + 1) ≤ n ∧ n ≤ M * (k + 3) := by
  rw [coeff_diff_eq_three_color k n hk]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1), ∀ c ∈ Finset.range (n + 1),
        (Fintype.card (Nat.Partition b) : ℤ) *
          (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
            (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) = 0 := by
      intro a _ b _ c _
      have hempty : ((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
          (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨p₁, p₃⟩ _ heq
        have hc1 := partition_card_le a p₁
        have hc3 := partition_card_le c p₃
        have hM := hnone (a + b + c)
        have hlo : (a + b + c) * (k + 1) ≤ n := by nlinarith
        have hhi : n ≤ (a + b + c) * (k + 3) := by nlinarith
        exact absurd hhi (not_le_of_gt (hM hlo))
      simp [hempty]
    have hsum0 : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
        (Fintype.card (Nat.Partition b) : ℤ) *
          (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
            (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => hzero a ha b hb c hc
    linarith
  · rintro ⟨M, hlo, hhi⟩
    have hM_le : M ≤ n := by nlinarith
    -- Construct explicit `(a, b, c)` witness!
    by_cases hmid : n ≤ M * (k + 2)
    · let a := M * (k + 2) - n
      let b := M - a
      let c := 0
      have ha_le : a ≤ M := by
        have h1 : M * (k + 2) = M * (k + 1) + M := by ring
        dsimp only [a]; omega
      have hterm_pos : (0 : ℤ) < (Fintype.card (Nat.Partition b) : ℤ) *
          (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
            (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) := by
        have hb_pos : 0 < Fintype.card (Nat.Partition b) :=
          Fintype.card_pos_iff.mpr ⟨onesPartition b⟩
        have hmem : (onesPartition a, onesPartition c) ∈
            (Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
              (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [onesPartition_card, onesPartition_card]
          have : a + b + c = M := by omega
          rw [this]; omega
        have hfc_pos : 0 < ((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
            (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card :=
          Finset.card_pos.mpr ⟨_, hmem⟩
        exact mul_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hfc_pos)
      have hle_sum := single_le_triple_sum
        (fun a' b' c' => (Fintype.card (Nat.Partition b') : ℤ) *
          (((Finset.univ : Finset (Nat.Partition a' × Nat.Partition c')).filter (fun pq =>
            (a' + b' + c') * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ))
        (fun a' b' c' => threeColorTerm_nonneg a' b' c' k n) (n + 1) a b c
        (by omega) (by omega) (by omega)
      linarith
    · let c := n - M * (k + 2)
      let b := M - c
      let a := 0
      have hc_le : c ≤ M := by
        have h1 : M * (k + 3) = M * (k + 2) + M := by ring
        dsimp only [c]; omega
      have hterm_pos : (0 : ℤ) < (Fintype.card (Nat.Partition b) : ℤ) *
          (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
            (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) := by
        have hb_pos : 0 < Fintype.card (Nat.Partition b) :=
          Fintype.card_pos_iff.mpr ⟨onesPartition b⟩
        have hmem : (onesPartition a, onesPartition c) ∈
            (Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
              (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [onesPartition_card, onesPartition_card]
          have : a + b + c = M := by omega
          rw [this]; omega
        have hfc_pos : 0 < ((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
            (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card :=
          Finset.card_pos.mpr ⟨_, hmem⟩
        exact mul_pos (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hfc_pos)
      have hle_sum := single_le_triple_sum
        (fun a' b' c' => (Fintype.card (Nat.Partition b') : ℤ) *
          (((Finset.univ : Finset (Nat.Partition a' × Nat.Partition c')).filter (fun pq =>
            (a' + b' + c') * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ))
        (fun a' b' c' => threeColorTerm_nonneg a' b' c' k n) (n + 1) a b c
        (by omega) (by omega) (by omega)
      linarith

private lemma T_eq_sum_diff (k N : ℕ) :
    T N k = ∑ n ∈ Finset.range (N + 1), ((1 - X) * TSeries k).coeff n := by
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, sub_mul, one_mul, map_sub,
      show (X : PowerSeries ℤ) * TSeries k = X ^ 1 * TSeries k by simp,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]
    simp only [TSeries, PowerSeries.coeff_mk]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, ← diff_T_eq k (N + 1) (by omega)]
    simp only [Nat.add_sub_cancel]; ring

private lemma triple_sum_diag (f : ℕ → ℕ → ℕ → ℕ) : ∀ i : ℕ,
    ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1 - a), ∑ c ∈ Finset.range (i + 1 - a - b), f a b c =
    ∑ w ∈ Finset.range (i + 1), ∑ a ∈ Finset.range (w + 1), ∑ b ∈ Finset.range (w + 1 - a), f a b (w - a - b)
  | 0 => by simp
  | i + 1 => by
    have ih := triple_sum_diag f i
    rw [Finset.sum_range_succ (fun w => ∑ a ∈ range (w + 1), ∑ b ∈ range (w + 1 - a), f a b (w - a - b)), ← ih]
    rw [Finset.sum_range_succ (fun a => ∑ b ∈ range (i + 1 + 1 - a), ∑ c ∈ range (i + 1 + 1 - a - b), f a b c)]
    rw [Finset.sum_range_succ (fun a => ∑ b ∈ range (i + 1 + 1 - a), f a b (i + 1 - a - b))]
    have htop1 : i + 1 + 1 - (i + 1) = 1 := by omega
    rw [htop1, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton]
    have htop2 : (1 : ℕ) - 0 = 1 := rfl
    have htop3 : i + 1 - (i + 1) - 0 = 0 := by omega
    rw [htop2, htop3, Finset.range_one, Finset.sum_singleton]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [show i + 1 + 1 - a = (i + 1 - a) + 1 by omega]
    rw [Finset.sum_range_succ (fun b => ∑ c ∈ range (i + 1 - a + 1 - b), f a b c)]
    rw [Finset.sum_range_succ (fun b => f a b (i + 1 - a - b))]
    have hsub0 : i + 1 - a + 1 - (i + 1 - a) = 1 := by omega
    have hsub1 : i + 1 - a - (i + 1 - a) = 0 := by omega
    rw [hsub0, hsub1, Finset.range_one, Finset.sum_singleton]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [show i + 1 - a + 1 - b = (i + 1 - a - b) + 1 by omega, Finset.sum_range_succ]

/-- Exact plateau value: for `2 * i < k`, `T (i * (k + 3)) k = a210843 i`. -/
private lemma T_plateau_level (k i : ℕ) (hk : 1 ≤ k) (hi : 2 * i < k) :
    T (i * (k + 3)) k = (a210843 i : ℤ) := by
  set N := i * (k + 3)
  rw [T_eq_sum_diff k N]
  have h1 : ∑ n ∈ Finset.range (N + 1), ((1 - X) * TSeries k).coeff n =
      ∑ n ∈ Finset.range (N + 1),
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1),
          (Fintype.card (Nat.Partition b) : ℤ) *
            (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
              (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [coeff_diff_eq_three_color k n hk]
    have hpad : ∀ (A B C : ℕ), n + 1 ≤ A → n + 1 ≤ B → n + 1 ≤ C →
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          (Fintype.card (Nat.Partition b) : ℤ) *
            (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
              (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) =
        ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, ∑ c ∈ Finset.range C,
          (Fintype.card (Nat.Partition b) : ℤ) *
            (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
              (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) := by
      intro A B C hA hB hC
      have hzero_big : ∀ a b c : ℕ, n < a ∨ n < b ∨ n < c →
          (Fintype.card (Nat.Partition b) : ℤ) *
            (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
              (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) = 0 := by
        intro a b c hbig
        have hempty : ((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
            (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro ⟨p₁, p₃⟩ _ heq
          have := partition_card_le a p₁
          rcases hbig with h | h | h <;> nlinarith
        simp [hempty]
      refine (Finset.sum_subset (Finset.range_mono hA) (fun a _ ha =>
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          hzero_big a b c (Or.inl (by rw [Finset.mem_range] at ha; omega)))).trans ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      refine (Finset.sum_subset (Finset.range_mono hB) (fun b _ hb =>
        Finset.sum_eq_zero fun c _ =>
          hzero_big a b c (Or.inr (Or.inl (by rw [Finset.mem_range] at hb; omega))))).trans ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_subset (Finset.range_mono hC) (fun c _ hc =>
        hzero_big a b c (Or.inr (Or.inr (by rw [Finset.mem_range] at hc; omega))))
    exact hpad (N + 1) (N + 1) (N + 1) (by omega) (by omega) (by omega)
  rw [h1]
  -- Swap `∑ n` inside `(a, b, c)`!
  rw [Finset.sum_comm]
  have hswap : ∀ a ∈ Finset.range (N + 1),
      ∑ n ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1),
        (Fintype.card (Nat.Partition b) : ℤ) *
          (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
            (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ) =
      ∑ b ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1),
        if a + b + c ≤ i then
          (Fintype.card (Nat.Partition a) : ℤ) * (Fintype.card (Nat.Partition b) : ℤ) *
            (Fintype.card (Nat.Partition c) : ℤ)
        else 0 := by
    intro a _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    have hfib : (∑ n ∈ Finset.range (N + 1),
        ((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
          (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card) =
        if a + b + c ≤ i then Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition c) else 0 := by
      rw [← Finset.card_biUnion]
      · by_cases habc : a + b + c ≤ i
        · rw [if_pos habc]
          have huniv : (Finset.range (N + 1)).biUnion (fun n =>
              (Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
                (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)) = Finset.univ := by
            ext ⟨p₁, p₃⟩
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            have hc1 := partition_card_le a p₁
            have hc3 := partition_card_le c p₃
            have hsub_le : p₁.parts.card ≤ (a + b + c) * (k + 2) + p₃.parts.card := by nlinarith
            refine ⟨(a + b + c) * (k + 2) + p₃.parts.card - p₁.parts.card, ?_, ?_⟩
            · have : (a + b + c) * (k + 2) + p₃.parts.card ≤ i * (k + 3) + p₁.parts.card := by nlinarith
              simp only [N]; omega
            · omega
          rw [huniv, Finset.card_univ, Fintype.card_prod]
        · rw [if_neg habc]
          have hempty : (Finset.range (N + 1)).biUnion (fun n =>
              (Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
                (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)) = ∅ := by
            ext ⟨p₁, p₃⟩
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.notMem_empty, iff_false]
            rintro ⟨n, hn, heq⟩
            have hc1 := partition_card_le a p₁
            have hge : (i + 1) * (k + 1) ≤ (a + b + c) * (k + 1) :=
              Nat.mul_le_mul_right (k + 1) (by omega)
            have hgap : N < (i + 1) * (k + 1) := by simp only [N]; nlinarith
            nlinarith
          rw [hempty, Finset.card_empty]
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨p₁, p₃⟩ h1 h2
        rw [Finset.mem_filter] at h1 h2
        omega
    have hfib_z : (∑ n ∈ Finset.range (N + 1),
        (((Finset.univ : Finset (Nat.Partition a × Nat.Partition c)).filter (fun pq =>
          (a + b + c) * (k + 2) + pq.2.parts.card = n + pq.1.parts.card)).card : ℤ)) =
        if a + b + c ≤ i then
          (Fintype.card (Nat.Partition a) : ℤ) * (Fintype.card (Nat.Partition c) : ℤ)
        else 0 := by
      have hcast := congrArg (Nat.cast (R := ℤ)) hfib
      rw [Nat.cast_sum] at hcast
      rw [hcast]
      split_ifs <;> simp
    rw [hfib_z]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hswap]
  -- Match with `a210843 i = ∑ w ≤ i, ∑ a ≤ w, ∑ b ≤ w - a, p(a) p(b) p(w - a - b)`!
  unfold a210843 a000716
  have hiN : i ≤ N := by simp only [N]; nlinarith
  suffices hnat :
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1),
        (if a + b + c ≤ i then
          Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition b) * Fintype.card (Nat.Partition c)
        else 0) =
      ∑ w ∈ Finset.range (i + 1), ∑ a ∈ Finset.range (w + 1), ∑ b ∈ Finset.range (w + 1 - a),
        Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition b) * Fintype.card (Nat.Partition (w - a - b)) by
    have hcast := congrArg (Nat.cast (R := ℤ)) hnat
    rw [← hcast]
    simp only [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp only [Nat.cast_mul, Nat.cast_zero]
  -- Rewrite RHS by pushing `w = a + b + c`
  let f (a b c : ℕ) : ℕ :=
    Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition b) * Fintype.card (Nat.Partition c)
  change ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ c ∈ Finset.range (N + 1),
      (if a + b + c ≤ i then f a b c else 0) =
    ∑ w ∈ Finset.range (i + 1), ∑ a ∈ Finset.range (w + 1), ∑ b ∈ Finset.range (w + 1 - a), f a b (w - a - b)
  trans ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1 - a), ∑ c ∈ Finset.range (i + 1 - a - b), f a b c
  · symm
    have hcongr : ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1 - a), ∑ c ∈ Finset.range (i + 1 - a - b), f a b c =
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1 - a), ∑ c ∈ Finset.range (i + 1 - a - b),
          (if a + b + c ≤ i then f a b c else 0) := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_range] at ha hb hc
      rw [if_pos (by omega)]
    rw [hcongr]
    refine (Finset.sum_congr rfl fun a ha => ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ N + 1)) fun a _ ha => by
        rw [Finset.mem_range] at ha
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => if_neg (by omega))
    rw [Finset.mem_range] at ha
    refine (Finset.sum_congr rfl fun b hb => ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : i + 1 - a ≤ N + 1)) fun b _ hb => by
        rw [Finset.mem_range] at hb
        exact Finset.sum_eq_zero fun c _ => if_neg (by omega))
    rw [Finset.mem_range] at hb
    exact Finset.sum_subset (Finset.range_mono (by omega : i + 1 - a - b ≤ N + 1)) fun c _ hc => by
      rw [Finset.mem_range] at hc
      exact if_neg (by omega)
  · exact triple_sum_diag f i

/-- **Main Proof of `OMA.S_oeis_a195825.main`:** -/
private theorem oeis_a195825_proof :
    ∀ k : ℕ, 1 ≤ k →
      let m := if k % 2 = 1 then (k + 1) / 2 else k / 2
      ∃ ps : Fin m → ℕ × ℕ,
        (∀ i j : Fin m, i < j → (ps i).2 < (ps j).1) ∧
        (∀ a b : ℕ, isPlateau (fun n => T n k) a b ↔ ∃ i : Fin m, ps i = (a, b)) ∧
        (∀ i : Fin m, (ps i).2 - (ps i).1 + 1 = k + 1 - 2 * i.val) ∧
        (∀ i : Fin m, T (ps i).1 k = (a210843 i.val : ℤ)) := by
  intro k hk
  dsimp only
  let m : ℕ := if k % 2 = 1 then (k + 1) / 2 else k / 2
  have hm_iff : ∀ i : ℕ, i < m ↔ 2 * i < k := fun i => by
    simp only [m]; split_ifs <;> omega
  let ps : Fin m → ℕ × ℕ := fun i => (i.1 * (k + 3), (i.1 + 1) * k + i.1)
  have hstep_ne : ∀ n : ℕ, 1 ≤ n → (T n k ≠ T (n - 1) k ↔ ∃ M : ℕ, M * (k + 1) ≤ n ∧ n ≤ M * (k + 3)) := by
    intro n hn
    have hnn := diff_nonneg k n hk
    have hdt := diff_T_eq k n hn
    constructor
    · intro hne
      have hpos : 0 < ((1 - X) * TSeries k).coeff n := by omega
      exact (diff_pos_iff k n hk).mp hpos
    · intro hex
      have hpos : 0 < ((1 - X) * TSeries k).coeff n := (diff_pos_iff k n hk).mpr hex
      omega
  have hstep_eq : ∀ n : ℕ, 1 ≤ n → (T n k = T (n - 1) k ↔ ¬ ∃ M : ℕ, M * (k + 1) ≤ n ∧ n ≤ M * (k + 3)) := by
    intro n hn
    rw [← not_ne_iff, not_iff_not]
    exact hstep_ne n hn
  -- Exact gap characterization: `n` is in a gap iff `∃ i < m, i*(k+3) < n ∧ n ≤ (i+1)*k + i`!
  have hgap_iff : ∀ n : ℕ, 1 ≤ n →
      ((¬ ∃ M : ℕ, M * (k + 1) ≤ n ∧ n ≤ M * (k + 3)) ↔
        ∃ i : Fin m, (ps i).1 < n ∧ n ≤ (ps i).2) := by
    intro n hn
    constructor
    · intro hno
      push Not at hno
      -- Pick largest `M` with `M * (k + 3) < n`!
      let M := (n - 1) / (k + 3)
      have hM_lt : M * (k + 3) < n := by
        dsimp only [M]
        have := Nat.div_mul_le_self (n - 1) (k + 3)
        omega
      have hM1_ge : n ≤ (M + 1) * (k + 3) := by
        dsimp only [M]
        have h1 := Nat.div_add_mod (n - 1) (k + 3)
        have h2 := Nat.mod_lt (n - 1) (by omega : 0 < k + 3)
        have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
        nlinarith
      have hM1_lt : n < (M + 1) * (k + 1) := by
        by_contra hge; push Not at hge
        exact absurd hM1_ge (not_le_of_gt (hno (M + 1) hge))
      have h2M : 2 * M < k := by nlinarith
      refine ⟨⟨M, (hm_iff M).mpr h2M⟩, hM_lt, by simp only [ps]; nlinarith⟩
    · rintro ⟨i, hlt, hle⟩ ⟨M, hlo, hhi⟩
      have hi : 2 * i.1 < k := (hm_iff i.1).mp i.2
      simp only [ps] at hlt hle
      by_cases hMi : M ≤ i.1
      · have : M * (k + 3) ≤ i.1 * (k + 3) := Nat.mul_le_mul_right _ hMi
        omega
      · have : (i.1 + 1) * (k + 1) ≤ M * (k + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
  refine ⟨ps, ?_, ?_, ?_, ?_⟩
  · -- Strictly ordered intervals
    intro i j hij
    simp only [ps]
    have hj : i.1 + 1 ≤ j.1 := hij
    nlinarith
  · -- Exact characterization of plateaus
    intro a b
    constructor
    · rintro ⟨hab, hconst, hleft, hright⟩
      -- Since `a < b`, `T (a + 1) k = T a k`, so `a + 1` lies in some gap `i : Fin m`!
      have ha1_eq : T (a + 1) k = T a k := hconst (a + 1) (by omega) (by omega)
      have ha1_gap : ¬ ∃ M : ℕ, M * (k + 1) ≤ a + 1 ∧ a + 1 ≤ M * (k + 3) :=
        (hstep_eq (a + 1) (by omega)).mp (by simpa using ha1_eq)
      obtain ⟨i, hi_lt, hi_le⟩ := (hgap_iff (a + 1) (by omega)).mp ha1_gap
      refine ⟨i, Prod.ext ?_ ?_⟩
      · -- Show `(ps i).1 = a`
        by_contra hne
        have hlt : (ps i).1 < a := by omega
        have ha_pos : 1 ≤ a := by omega
        have ha_gap : ¬ ∃ M : ℕ, M * (k + 1) ≤ a ∧ a ≤ M * (k + 3) :=
          (hgap_iff a ha_pos).mpr ⟨i, hlt, by omega⟩
        have ha_eq : T a k = T (a - 1) k := (hstep_eq a ha_pos).mpr ha_gap
        rcases hleft with rfl | hne_prev
        · omega
        · exact hne_prev ha_eq.symm
      · -- Show `(ps i).2 = b`
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- `(ps i).2 < b`: then `(ps i).2 + 1 ≤ b`, so `T ((ps i).2 + 1) k = T ((ps i).2) k`
          -- contradicting that `(ps i).2 + 1 = (i+1)*(k+1)` IS covered by `M = i + 1`!
          have heq1 : T ((ps i).2 + 1) k = T a k := hconst _ (by omega) (by omega)
          have heq2 : T (ps i).2 k = T a k := hconst _ (by omega) (by omega)
          have hcov : ∃ M : ℕ, M * (k + 1) ≤ (ps i).2 + 1 ∧ (ps i).2 + 1 ≤ M * (k + 3) :=
            ⟨i.1 + 1, by simp only [ps]; nlinarith, by simp only [ps]; nlinarith⟩
          have hne_step := (hstep_ne ((ps i).2 + 1) (by omega)).mpr hcov
          simp only [Nat.add_sub_cancel] at hne_step
          exact hne_step (heq1.trans heq2.symm)
        · -- `b < (ps i).2`: then `b + 1` is still in gap `i`, contradicting `hright`!
          have hb1_gap : ¬ ∃ M : ℕ, M * (k + 1) ≤ b + 1 ∧ b + 1 ≤ M * (k + 3) :=
            (hgap_iff (b + 1) (by omega)).mpr ⟨i, by omega, by omega⟩
          have hb1_eq : T (b + 1) k = T b k := by
            simpa using (hstep_eq (b + 1) (by omega)).mpr hb1_gap
          exact hright hb1_eq
    · rintro ⟨i, hpi⟩
      have ha_eq : a = (ps i).1 := (Prod.mk.inj hpi).1.symm
      have hb_eq : b = (ps i).2 := (Prod.mk.inj hpi).2.symm
      subst ha_eq; subst hb_eq
      have hi : 2 * i.1 < k := (hm_iff i.1).mp i.2
      refine ⟨by simp only [ps]; nlinarith, ?_, ?_, ?_⟩
      · intro n hlo hhi
        induction n with
        | zero =>
          have : (ps i).1 = 0 := by omega
          rw [this]
        | succ n ih =>
          by_cases hbase : n + 1 = (ps i).1
          · rw [hbase]
          · have hprev := ih (by omega) (by omega)
            have hgap : ¬ ∃ M : ℕ, M * (k + 1) ≤ n + 1 ∧ n + 1 ≤ M * (k + 3) :=
              (hgap_iff (n + 1) (by omega)).mpr ⟨i, by omega, hhi⟩
            have heq := (hstep_eq (n + 1) (by omega)).mpr hgap
            simp only [Nat.add_sub_cancel] at heq
            exact heq.trans hprev
      · by_cases hi0 : i.1 = 0
        · left; simp [ps, hi0]
        · right
          have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
          have hpos : 1 ≤ (ps i).1 := by simp only [ps]; nlinarith
          have hcov : ∃ M : ℕ, M * (k + 1) ≤ (ps i).1 ∧ (ps i).1 ≤ M * (k + 3) :=
            ⟨i.1, by simp only [ps]; nlinarith, by simp only [ps]; nlinarith⟩
          exact ((hstep_ne (ps i).1 hpos).mpr hcov).symm
      · have hcov : ∃ M : ℕ, M * (k + 1) ≤ (ps i).2 + 1 ∧ (ps i).2 + 1 ≤ M * (k + 3) :=
          ⟨i.1 + 1, by simp only [ps]; nlinarith, by simp only [ps]; nlinarith⟩
        have hne := (hstep_ne ((ps i).2 + 1) (by omega)).mpr hcov
        simpa using hne
  · -- Exact lengths `k + 1 - 2 * i`
    intro i
    have hi : 2 * i.1 < k := (hm_iff i.1).mp i.2
    simp only [ps]
    have hle1 : i.1 * (k + 3) ≤ (i.1 + 1) * k + i.1 := by nlinarith
    have hle2 : 2 * i.1 ≤ k + 1 := by omega
    zify [hle1, hle2]; ring
  · -- Exact plateau levels `a210843 i`
    intro i
    have hi : 2 * i.1 < k := (hm_iff i.1).mp i.2
    exact T_plateau_level k i.1 hk hi

end OEISA195825Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a195825.main :=
  OEISA195825Proof.oeis_a195825_proof
