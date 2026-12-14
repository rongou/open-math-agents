import OMAStatements.S_mo_158789

open Finset

-- Rewrite weight as the marginal joint sum, its total as the evidence, and risk as
-- (evidence - weight) / evidence; then one simp call settles every conjunct except nonnegativity.
theorem OMA.solution : type_of% @OMA.S_mo_158789.main := by
  intro S Y _ _ _ _ p t l o hp _ ht _ hl _ j e he q w P R
  have A (x : S) : w x = ∑ s, j s x o := sum_mul ..
  have B : ∑ x, w x = e := by simp only [A]; exact sum_comm
  have D (a : S) : R a = (e - w a) / e := by
    simp [R, he.ne', A, sum_ite, filter_ne', sum_erase_eq_sub, sum_sub_distrib]; rfl
  refine ⟨fun x => ?_, ?_, fun x => by simp only [P, B, A x], Finite.exists_max w, fun a => ?_⟩ <;> simp [P, B, D, div_le_div_iff_of_pos_right he, ← sum_div, he.ne', sub_add_eq_add_sub, le_sub_iff_add_le]
  exact div_nonneg (mul_nonneg (sum_nonneg fun s _ => mul_nonneg (hp s) (ht s x)) (hl x o)) he.le
