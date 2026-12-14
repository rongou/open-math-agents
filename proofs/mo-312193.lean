import OMAStatements.S_mo_312193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312193.main := by
  intro R _ _ X f _ hG
  rw [irreducibleSpace_def]
  have hd : closure (f ⁻¹' {genericPoint (AlgebraicGeometry.Spec (CommRingCat.of R))})
      = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hs : genericPoint (AlgebraicGeometry.Spec (CommRingCat.of R)) ⤳ f x :=
      (genericPoint_spec _).specializes (by simp)
    obtain ⟨x', hx', hfx'⟩ := AlgebraicGeometry.Flat.generalizingMap f hs
    exact closure_mono (Set.singleton_subset_iff.mpr (by rw [Set.mem_preimage, hfx']; exact Set.mem_singleton _))
      (specializes_iff_mem_closure.mp hx')
  rw [Set.top_eq_univ, ← hd]
  exact hG.closure
