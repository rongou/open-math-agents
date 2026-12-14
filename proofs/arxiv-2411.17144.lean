import OMAStatements.S_arxiv_2411_17144
import Mathlib

open LaurentPolynomial

lemma OMA.P2411.tel (i : ℤ) (p : ℕ) :
    (1 - T 1 : LaurentPolynomial ℤ) * ∑ j ∈ Finset.range p, T ((j : ℤ) - i) =
      T (-i) - T ((p : ℤ) - i) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← T_add]
    push_cast
    rw [show (1 : ℤ) + ((p : ℤ) - i) = (p : ℤ) + 1 - i by ring]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have key : ∀ i ∈ Finset.range N,
      (T M : LaurentPolynomial ℤ) *
        ((1 - T 1) * ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)) =
      T (M - i) - T (M + (parts i : ℤ) - i) := by
    intro i _
    rw [OMA.P2411.tel, mul_sub, ← T_add, ← T_add]
    congr 2 <;> ring
  have hS : (T M : LaurentPolynomial ℤ) *
      ((1 - T 1) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)) =
      ∑ i ∈ Finset.range N, (T (M - i) - T (M + (parts i : ℤ) - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl key
  have hneg : ∑ i ∈ Finset.range N, (T (M - i) - T (M + (parts i : ℤ) - i) : LaurentPolynomial ℤ) =
      -∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - i) - T (M - i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc _ = (T M : LaurentPolynomial ℤ) - (1 - T (-1)) *
        (∑ i ∈ Finset.range N, (T (M - i) - T (M + (parts i : ℤ) - i))) := by
        rw [hneg]
        ring
    _ = _ := by
        rw [← hS]
        ring
