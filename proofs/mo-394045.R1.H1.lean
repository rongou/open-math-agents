import OMAReductions.R_mo_394045_R1

-- Step mo-394045.R1.H1. The reduction mo-394045.R1 (credit @bigdegenenergy) proves
-- this hypothesis in its own file as the PRIVATE theorem `scheme_open_case`, which another file cannot name.
-- Its proof is copied below VERBATIM (same namespace, same `open` commands as at its position in the
-- reduction) under the public name `scheme_open_case_vendored`, and cited. All credit for the proof goes to
-- its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

namespace OMA.R_mo_394045_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_394045 (ComplexSpectrum SmoothProperSpace SchemeFiberProduct
  mapSectionsOver SectionsOver)
open OMA.S_mo_394045 (SchemePresheaf)

theorem scheme_open_case_vendored : H1 := by
  intro W U u g hu hg h
  letI : LocallyOfFiniteType u := hu
  letI : IsOpenImmersion g := hg
  letI : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace u
  refine (isIso_iff_isOpenImmersion_and_surjective g).2 ⟨hg, ⟨?_⟩⟩
  by_contra hns
  have hn : (Set.range g)ᶜ.Nonempty := by
    by_contra he
    apply hns
    intro z
    by_contra hz
    exact he ⟨z, hz⟩
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hn
    (IsOpenImmersion.isOpen_range g).isClosed_compl.isLocallyClosed
  let e := residueFieldIsoBase u z (mem_closedPoints_iff.mp hzc)
  let y : ComplexSpectrum ⟶ U := Spec.map e.hom ≫ U.fromSpecResidueField z
  have hy : y ≫ u = 𝟙 _ := by
    change Spec.map e.hom ≫ U.fromSpecResidueField z ≫ u = _
    rw [← SpecMap_residueFieldIsoBase_inv u z (mem_closedPoints_iff.mp hzc)]
    change Spec.map e.hom ≫ Spec.map e.inv = _
    rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id]
  obtain ⟨x, hx⟩ := h y hy
  apply hz
  let c : ComplexSpectrum := IsLocalRing.closedPoint ℂ
  refine ⟨x c, ?_⟩
  change (x ≫ g) c = z
  rw [hx]
  exact U.fromSpecResidueField_apply z _

end OMA.R_mo_394045_R1

theorem OMA.solution : OMA.R_mo_394045_R1.H1 :=
  OMA.R_mo_394045_R1.scheme_open_case_vendored
