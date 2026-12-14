import OMAStatements.S_mo_335655

open OMA.S_mo_335655

theorem OMA.solution : type_of% @OMA.S_mo_335655.main := by
  classical
  intro h
  let B : Expansion := Finsupp.single (0, 0) 1
  have hB : below 1 B (-(-1)) := by
    intro i j hij
    change Finsupp.single (0, 0) (1 : ℂ) (i, j) ≠ 0 at hij
    obtain ⟨he, _⟩ := Finsupp.single_apply_ne_zero.mp hij
    cases he
    norm_num
  have hbad := h 1 (-1) 1 1 0 B (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp [below]) hB
  have hJ : jac 1 (Finsupp.single (-1 + (1 : ℤ), 1) 1 + 0)
      (Finsupp.single (-(-1), 0) 1 + B) = Finsupp.single (0, 0) (-1) := by
    norm_num [jac, B, Finsupp.sum_single_index, Finsupp.sum_add_index',
      mul_add, Finsupp.single_add]
    apply Finsupp.ext
    intro a
    by_cases ha : (0, 0) = a <;>
      simp [Finsupp.mul_apply, Finsupp.single_apply, ha]
  have hz := (hbad ⟨-1, by norm_num, hJ⟩).2
  exact (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) hz
