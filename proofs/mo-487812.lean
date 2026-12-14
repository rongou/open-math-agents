import OMAStatements.S_mo_487812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487812.main := by
  intro k V F G _ _ _ _ _ _ ρ σ I q _ hI hgen g x hx
  have heq : q.comp (TensorAlgebra.lift k ((TensorAlgebra.ι k).comp (ρ g))) =
      (σ g).toAlgHom.comp q := by
    apply TensorAlgebra.hom_ext
    ext v
    simp
    exact (hgen g v).symm
  rw [hI, TwoSidedIdeal.mem_ker] at hx ⊢
  change (q.comp (TensorAlgebra.lift k ((TensorAlgebra.ι k).comp (ρ g)))) x = 0
  rw [heq, AlgHom.comp_apply, hx]
  exact (σ g).map_zero
