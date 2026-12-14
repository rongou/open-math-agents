import OMAStatements.S_oeis_a121782
import Mathlib

/-!
OEIS A121782. With `3 Σ_{j<N} (2j - c)^2 = 2(N-1)N(2N-1) - 6cN(N-1) + 3Nc^2` (induction on `N`)
one gets `3 side a = a(a+1)(a+2)`. Then `3 moment (i+1) (n-(i+1))` does not depend on `i`: for
`n = m + 2` it is `m^4 + 8m^3 + 26m^2 + 40m + 24 = (m+2)^2 (m^2+4m+6)`, so
`3 a(m+2) = (m+1)(m+2)^2((m+2)^2+2)`, the closed form. A degree-5 polynomial has vanishing sixth
difference, which gives the coefficients of `(1-x)^6` times the generating series for `n ≥ 6`;
the first six are computed from the closed form.
-/

namespace OMA.A121782

open OMA.S_oeis_a121782

lemma sq_sum (c : ℤ) (N : ℕ) :
    3 * ∑ j ∈ Finset.range N, (2 * (j : ℤ) - c) ^ 2 =
      2 * ((N : ℤ) - 1) * N * (2 * N - 1) - 6 * c * N * (N - 1) + 3 * N * c ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma side3 (a : ℕ) : 3 * side a = (a : ℤ) * (a + 1) * (a + 2) := by
  unfold side
  rw [sq_sum]
  push_cast
  ring

lemma term (i m : ℕ) (h : i ≤ m) :
    3 * moment (i + 1) (m + 2 - (i + 1)) = (m : ℤ) ^ 4 + 8 * m ^ 3 + 26 * m ^ 2 + 40 * m + 24 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by omega⟩
  rw [show i + j + 2 - (i + 1) = j + 1 by omega]
  unfold moment
  have h1 := side3 (i + 1)
  have h2 := side3 (j + 1)
  push_cast at h1 h2 ⊢
  linear_combination ((i : ℤ) + 1 + (j + 1)) * h1 + ((i : ℤ) + 1 + (j + 1)) * h2

lemma closed (n : ℕ) : 3 * a n = (n : ℤ) ^ 2 * (n - 1) * (n ^ 2 + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    unfold a
    rw [show m + 2 - 1 = m + 1 by omega, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i hi => term i m (by simp at hi; omega))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

end OMA.A121782

open OMA.S_oeis_a121782 OMA.A121782 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121782.main := by
  refine ⟨closed, fun n => ?_⟩
  rcases Nat.lt_or_ge n 6 with h | h
  · have := closed 0; have := closed 1; have := closed 2; have := closed 3; have := closed 4
    have := closed 5
    interval_cases n <;> norm_num [productCoeff, numerator] at * <;> linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have := closed k; have := closed (k + 1); have := closed (k + 2); have := closed (k + 3)
    have := closed (k + 4); have := closed (k + 5); have := closed (k + 6)
    simp (disch := omega) only [productCoeff, numerator, if_pos, Nat.reduceSubDiff, Nat.sub_zero,
      Nat.add_sub_cancel]
    push_cast at *
    simp
    linarith
