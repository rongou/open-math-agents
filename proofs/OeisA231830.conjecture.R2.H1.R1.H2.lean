import OMAReductions.R_OeisA231830_conjecture_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA231830_conjecture_R2_H1_R1.H2 := by
  intro p n
  intro r c q
  have key : ∀ m : ℕ, c m = ∑ i ∈ Finset.range m,
      q i * ∏ j ∈ Finset.Ico (i + 1) m, ((r j + 1) * (3 * r j + 1)) := by
    intro m
    induction m with
    | zero => exact (Finset.sum_range_zero _).symm
    | succ m ih =>
      have hc : c (m + 1) = q m + (r m + 1) * (3 * r m + 1) * c m := rfl
      rw [hc, ih, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one,
        Finset.mul_sum, add_comm (q m)]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have him : i + 1 ≤ m := by
        have := Finset.mem_range.mp hi
        omega
      rw [Finset.prod_Ico_succ_top him]
      ring
  rw [key n]
  push_cast
  ring
