import OMAStatements.S_mo_297685

open OMA.S_mo_297685
open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_297685.main := by
  intro N P _ _ _ _ _ _ F hF
  let projection := LinearMap.fst ℝ N P
  let K := ker (dualPeriod F)
  -- The twisted filtration is the annihilator of F, as in Keerthi Madapusi's
  -- duality argument (https://mathoverflow.net/questions/297685).
  have hK : K = (F.map projection).dualAnnihilator := by
    change ker (F.dualAnnihilator.mkQ.comp projection.dualMap) = _
    rw [ker_comp, Submodule.ker_mkQ]
    change ker (F.subtype.dualMap.comp projection.dualMap) = _
    rw [dualMap_comp_dualMap, ker_dualMap_eq_dualAnnihilator_range,
      range_comp, Submodule.range_subtype]
  refine ⟨?_, ?_, ?_⟩
  · have hplus : Disjoint (range F.subtype) (range (plus : P →ₗ[ℝ] N × P)) := by
      rw [Submodule.range_subtype, Submodule.disjoint_def]
      rintro x hx ⟨p, rfl⟩
      apply Submodule.disjoint_def.mp hF _ hx
      exact ⟨plus p, hx, by simp [sign, plus]⟩
    unfold first
    rw [← ker_eq_bot, ker_coprod_of_disjoint_range _ _ hplus, Submodule.ker_subtype,
      Submodule.ker_inr, Submodule.prod_bot]
  · change range (F.subtype.coprod plus) =
      ker ((K.subtype.dualMap.comp (Module.Dual.eval ℝ N)).comp projection)
    rw [ker_comp, ker_comp, ker_dualMap_eq_dualAnnihilator_range, Submodule.range_subtype,
      Submodule.comap_dualAnnihilator, hK, Subspace.dualAnnihilator_dualCoannihilator_eq,
      Submodule.comap_map_eq, range_coprod, Submodule.range_subtype]
    rw [LinearMap.range_inr]
  · have heval : Function.Surjective (Module.Dual.eval ℝ N) :=
      (Module.evalEquiv ℝ N).surjective
    have hprojection : Function.Surjective projection := LinearMap.fst_surjective
    exact (Subspace.dualRestrict_surjective (W := K)).comp
      (heval.comp hprojection)
