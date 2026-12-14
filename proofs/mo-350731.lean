import OMAStatements.S_mo_350731
import Mathlib
open OMA.S_mo_350731

theorem OMA.solution : type_of% @OMA.S_mo_350731.main := by
  classical
  intro p hp A _ _ _ _ G
  letI := G.grp (L p)
  letI := AddCommGroup.zmodModule (G.killed (L p))
  let f (s : Gal(L p/ℚ_[p])) : Module.End (ZMod p) (P p A) :=
    (AddMonoidHom.mk' (fun x : P p A => (s.toAlgHom.restrictScalars ℤ_[p]).comp x) (G.natural _)).toZModLinearMap p
  let ρ : Representation (ZMod p) (Gal(L p/ℚ_[p])) (P p A) := by
    refine ⟨⟨f, ?_⟩, ?_⟩
    · exact LinearMap.ext (fun x => rfl)
    · intro s t
      exact LinearMap.ext (fun x => rfl)
  let b := Module.finBasis ℤ_[p] A
  haveI : Finite (P p A) := by infer_instance
  let S := Set.range (fun q : P p A × Fin (Module.finrank ℤ_[p] A) => q.1 (b q.2))
  let E := IntermediateField.adjoin ℚ_[p] S
  refine ⟨inferInstance, inferInstance, ρ, fun _ _ => rfl, E, IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x), ?_⟩
  intro s hs
  change f s = f (1 : Gal(L p/ℚ_[p]))
  refine LinearMap.ext (fun x => ?_)
  change (s.toAlgHom.restrictScalars ℤ_[p]).comp x = x
  apply AlgHom.toLinearMap_injective
  apply b.ext
  intro i
  exact (E.mem_fixingSubgroup_iff s).mp hs _ (IntermediateField.subset_adjoin _ _ ⟨(x,i), rfl⟩)
