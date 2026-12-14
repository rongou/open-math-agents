import OMAStatements.S_mo_102080
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_102080.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B hB hcompact _ _ hAff
  let μ : Measure G := Measure.haar
  let F : C(B × G, H) := ⟨fun p => ((p.2⁻¹ • p.1 : B) : H), by fun_prop⟩
  let T := ContinuousMap.toLp (E := H) 2 μ ℝ
  let e : B → Lp H 2 μ := fun x => T (F.curry x)
  refine ⟨e, T.continuous.comp F.curry.continuous, ?_, ?_, ?_⟩
  · intro x y h
    have h' : F.curry x = F.curry y := ContinuousMap.toLp_injective μ h
    have h'' := DFunLike.congr_fun h' (1 : G)
    change (((1 : G)⁻¹ • x : B) : H) = ((1⁻¹ • y : B) : H) at h''
    exact Subtype.ext (by simpa using h'')
  · intro x y z a b ha hb hab hz
    have hf : F.curry z = a • F.curry x + b • F.curry y := by
      ext k
      exact hAff k⁻¹ x y z a b ha hb hab hz
    change T (F.curry z) = a • T (F.curry x) + b • T (F.curry y)
    rw [hf, map_add, map_smul, map_smul]
  · intro g x y
    let t : G → G := fun k => g⁻¹ * k
    have ht : MeasurePreserving t μ μ := measurePreserving_mul_left μ g⁻¹
    have he (w : B) : e (g • w) = Lp.compMeasurePreserving t ht (e w) := by
      apply Lp.ext
      refine (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ (F.curry (g • w))).trans ?_
      apply Filter.EventuallyEq.trans _ (Lp.coeFn_compMeasurePreserving (e w) ht).symm
      have hw := (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ (F.curry w)).comp_tendsto ht.quasiMeasurePreserving.tendsto_ae
      apply Filter.EventuallyEq.trans _ hw.symm
      filter_upwards with k
      change ((k⁻¹ • (g • w) : B) : H) = (((g⁻¹ * k)⁻¹ • w : B) : H)
      simp [mul_smul]
    rw [he x, he y]
    exact (Lp.isometry_compMeasurePreserving ht).dist_eq _ _
