import OMAStatements.S_mo_504339
import Mathlib

open CategoryTheory CategoryTheory.Functor Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨(NatIso.ofComponents (fun F => NatIso.ofComponents
    (fun X => Equiv.toIso (yonedaEquiv.trans Equiv.ulift.symm)) ?_) ?_).symm⟩
  · intro X Y f
    ext a
    apply ULift.ext
    exact (yonedaEquiv_naturality a f.unop).symm
  · intro F G α
    ext X a
    apply ULift.ext
    exact yonedaEquiv_comp a α
