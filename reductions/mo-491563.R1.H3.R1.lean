import OMAReductions.R_mo_491563_R1
import Mathlib

/-!
Reduction of step `mo-491563.R1.H3` (coefficientwise log-convexity of the polynomials
`P n = ∑ k, C(n, k) T k T (n - k) X ^ k` from `n = 4` on, `T` the central trinomial coefficients).

* `H1` is the classical three-term recurrence of `T`.
* `H2` is the log-convexity of `T` from 4 on. It is the constant coefficient of
  `P n * P (n + 2) - P (n + 1) ^ 2`, and by symmetry also the top one.
* `H3` is the remaining inequality, stated for the integer sequence that the recurrence
  determines. It has no polynomial and no binomial sum for `T` in it, and it asks only for
  the coefficients `1 ≤ m ≤ n + 1` (the lower half).

`main` reads the coefficients of `P n` off the definition, turns the coefficient of a product
into a convolution sum, and uses the palindromic symmetry `X ^ n * P n (1 / X) = P n`
(`Polynomial.reflect`) to get the upper half from the lower half. Coefficients above the degree
`2 n + 2` are zero.
-/

namespace OMA.R_mo_491563_R1_H3_R1

open OMA.S_mo_491563
open scoped BigOperators

/-- The three-term recurrence of the central trinomial coefficients. -/
def H1 : Prop :=
  ∀ n : ℕ, (n + 2) * centralTrinomial (n + 2) =
    (2 * n + 3) * centralTrinomial (n + 1) + 3 * (n + 1) * centralTrinomial n

/-- Log-convexity of the central trinomial coefficients from 4 on. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    centralTrinomial (n + 1) ^ 2 ≤ centralTrinomial n * centralTrinomial (n + 2)

/-- The lower-half coefficient inequality for the integer sequence fixed by the recurrence. -/
def H3 : Prop :=
  ∀ t : ℕ → ℤ, t 0 = 1 → t 1 = 1 →
    (∀ j : ℕ, ((j : ℤ) + 2) * t (j + 2) =
      (2 * (j : ℤ) + 3) * t (j + 1) + 3 * ((j : ℤ) + 1) * t j) →
    ∀ n : ℕ, 4 ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 →
      0 ≤ ∑ i ∈ Finset.range (m + 1),
        (((n.choose i : ℤ) * t i * t (n - i)) *
            (((n + 2).choose (m - i) : ℤ) * t (m - i) * t (n + 2 - (m - i))) -
          (((n + 1).choose i : ℤ) * t i * t (n + 1 - i)) *
            (((n + 1).choose (m - i) : ℤ) * t (m - i) * t (n + 1 - (m - i))))

theorem trinomial_zero : centralTrinomial 0 = 1 := by decide

theorem trinomial_one : centralTrinomial 1 = 1 := by decide

/-- The coefficients of `P n`. The formula also holds above the degree, where both sides are 0. -/
theorem coeff_w (n i : ℕ) :
    (weightedTrinomial 1 n).coeff i =
      (n.choose i : ℤ) * (centralTrinomial i : ℤ) * (centralTrinomial (n - i) : ℤ) := by
  unfold weightedTrinomial
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, pow_one]
  split_ifs with h
  · rfl
  · have hi : n < i := by omega
    rw [Nat.choose_eq_zero_of_lt hi]
    simp

theorem natDegree_w (n : ℕ) : (weightedTrinomial 1 n).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_w, Nat.choose_eq_zero_of_lt hN]
  simp

/-- `P n` is palindromic of degree `n`. -/
theorem reflect_w (n : ℕ) :
    Polynomial.reflect n (weightedTrinomial 1 n) = weightedTrinomial 1 n := by
  ext i
  rw [Polynomial.coeff_reflect]
  by_cases h : i ≤ n
  · rw [Polynomial.revAt_le h, coeff_w, coeff_w, Nat.choose_symm h, Nat.sub_sub_self h]
    ring
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

/-- A product `P a * P b` is palindromic of degree `a + b`. -/
theorem coeff_mul_symm (a b m : ℕ) (hm : m ≤ a + b) :
    (weightedTrinomial 1 a * weightedTrinomial 1 b).coeff (a + b - m) =
      (weightedTrinomial 1 a * weightedTrinomial 1 b).coeff m := by
  have h := Polynomial.reflect_mul (weightedTrinomial 1 a) (weightedTrinomial 1 b)
    (natDegree_w a) (natDegree_w b)
  rw [reflect_w, reflect_w] at h
  have h2 : (Polynomial.reflect (a + b) (weightedTrinomial 1 a * weightedTrinomial 1 b)).coeff m =
      (weightedTrinomial 1 a * weightedTrinomial 1 b).coeff m := by rw [h]
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le hm] at h2
  exact h2

theorem coeff_mul_zero (a b m : ℕ) (hm : a + b < m) :
    (weightedTrinomial 1 a * weightedTrinomial 1 b).coeff m = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (natDegree_w a) (natDegree_w b))) hm

/-- The coefficient of a product `P a * P b` as a convolution sum. -/
theorem coeff_mul_w (a b m : ℕ) :
    (weightedTrinomial 1 a * weightedTrinomial 1 b).coeff m =
      ∑ i ∈ Finset.range (m + 1),
        ((a.choose i : ℤ) * (centralTrinomial i : ℤ) * (centralTrinomial (a - i) : ℤ)) *
          ((b.choose (m - i) : ℤ) * (centralTrinomial (m - i) : ℤ) *
            (centralTrinomial (b - (m - i)) : ℤ)) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [coeff_w, coeff_w]

/-- The coefficient of `P n * P (n + 2) - P (n + 1) ^ 2` as one sum. -/
theorem coeff_D (n m : ℕ) :
    (weightedTrinomial 1 n * weightedTrinomial 1 (n + 2) - weightedTrinomial 1 (n + 1) ^ 2).coeff m =
      ∑ i ∈ Finset.range (m + 1),
        (((n.choose i : ℤ) * (centralTrinomial i : ℤ) * (centralTrinomial (n - i) : ℤ)) *
            (((n + 2).choose (m - i) : ℤ) * (centralTrinomial (m - i) : ℤ) *
              (centralTrinomial (n + 2 - (m - i)) : ℤ)) -
          (((n + 1).choose i : ℤ) * (centralTrinomial i : ℤ) * (centralTrinomial (n + 1 - i) : ℤ)) *
            (((n + 1).choose (m - i) : ℤ) * (centralTrinomial (m - i) : ℤ) *
              (centralTrinomial (n + 1 - (m - i)) : ℤ))) := by
  rw [Polynomial.coeff_sub, pow_two, coeff_mul_w, coeff_mul_w, ← Finset.sum_sub_distrib]

/-- The constant coefficient is the log-convexity defect of `T`. -/
theorem coeff_D_zero (n : ℕ) :
    (weightedTrinomial 1 n * weightedTrinomial 1 (n + 2) - weightedTrinomial 1 (n + 1) ^ 2).coeff 0 =
      (centralTrinomial n : ℤ) * (centralTrinomial (n + 2) : ℤ) -
        (centralTrinomial (n + 1) : ℤ) ^ 2 := by
  rw [coeff_D]
  simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.sub_zero, trinomial_zero,
    Nat.cast_one]
  ring

theorem main : H1 → H2 → H3 → OMA.R_mo_491563_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_mo_491563_R1.H3 qLogConvexTail
  intro n hn m
  have key : ∀ k : ℕ, k ≤ n + 1 →
      0 ≤ (weightedTrinomial 1 n * weightedTrinomial 1 (n + 2) -
        weightedTrinomial 1 (n + 1) ^ 2).coeff k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hk0, coeff_D_zero]
      have h := h2 n hn
      have hz : (centralTrinomial (n + 1) : ℤ) ^ 2 ≤
          (centralTrinomial n : ℤ) * (centralTrinomial (n + 2) : ℤ) := by exact_mod_cast h
      linarith
    · rw [coeff_D]
      refine h3 (fun j => (centralTrinomial j : ℤ)) ?_ ?_ ?_ n hn k hk0 hk
      · simp [trinomial_zero]
      · simp [trinomial_one]
      · intro j
        show ((j : ℤ) + 2) * (centralTrinomial (j + 2) : ℤ) =
          (2 * (j : ℤ) + 3) * (centralTrinomial (j + 1) : ℤ) +
            3 * ((j : ℤ) + 1) * (centralTrinomial j : ℤ)
        exact_mod_cast h1 j
  by_cases hm : m ≤ n + 1
  · exact key m hm
  · by_cases hm2 : m ≤ 2 * n + 2
    · have hs : (weightedTrinomial 1 n * weightedTrinomial 1 (n + 2) -
          weightedTrinomial 1 (n + 1) ^ 2).coeff m =
          (weightedTrinomial 1 n * weightedTrinomial 1 (n + 2) -
            weightedTrinomial 1 (n + 1) ^ 2).coeff (2 * n + 2 - m) := by
        have e1 := coeff_mul_symm n (n + 2) m (by omega)
        have e2 := coeff_mul_symm (n + 1) (n + 1) m (by omega)
        have i1 : n + (n + 2) - m = 2 * n + 2 - m := by omega
        have i2 : n + 1 + (n + 1) - m = 2 * n + 2 - m := by omega
        rw [i1] at e1
        rw [i2] at e2
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, pow_two, e1, e2]
      rw [hs]
      exact key _ (by omega)
    · rw [Polynomial.coeff_sub, pow_two, coeff_mul_zero n (n + 2) m (by omega),
        coeff_mul_zero (n + 1) (n + 1) m (by omega)]
      simp

end OMA.R_mo_491563_R1_H3_R1
