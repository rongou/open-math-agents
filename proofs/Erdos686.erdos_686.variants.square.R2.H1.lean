import OMAReductions.R_Erdos686_erdos_686_variants_square_R2
import Mathlib

theorem P (n k : ℕ) : ∏ i ∈ Finset.Icc 1 k, (n + i) = k.factorial * (n + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]; ring

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R2.H1 := by
  rintro h N hN ⟨s, rfl⟩
  obtain ⟨k, a, b, hk, hka, hab, hc⟩ := h s (by nlinarith)
  refine ⟨k, hk, a - k, b - k, by omega, ?_⟩
  have := Nat.choose_pos hka
  rw [P, P, Nat.sub_add_cancel hka, Nat.sub_add_cancel (by omega), hc]
  push_cast
  field_simp
