import OMAStatements.S_mo_252155
import Mathlib

open OMA.S_mo_252155

theorem OMA.solution : type_of% @OMA.S_mo_252155.main := by
  classical
  intro k _ _ _ d hd hc
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure k))
  simp at hu
  refine ⟨1, 1, 0, 0, 1, u, Or.inl one_ne_zero, Or.inr one_ne_zero, hu.1, ?_, ?_⟩
  · norm_num [equation]
  · simp [equation]
    intro h
    have h2 : u^2 - 1 = 0 := by
      apply (mul_eq_zero.mp (show u * (u^2 - 1) = 0 by linear_combination h)).resolve_left hu.1
    have hchar : (2 : AlgebraicClosure k) = 0 := by exact_mod_cast (CharP.cast_eq_zero (AlgebraicClosure k) 2)
    exact hu.2 (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination h2 - u * hchar + hchar)))

