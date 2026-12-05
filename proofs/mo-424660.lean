import OMAStatements.S_mo_424660
import Mathlib

open BoundedContinuousFunction

lemma evnorm424660 {α : Type} [TopologicalSpace α] (x : α) :
    ‖(BoundedContinuousFunction.evalCLM ℝ x : (α →ᵇ ℝ) →L[ℝ] ℝ)‖ = 1 := by
  have : Nonempty α := ⟨x⟩
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => ?_)
    rw [one_mul]
    exact f.norm_coe_le_norm x
  · have h := (BoundedContinuousFunction.evalCLM ℝ x : (α →ᵇ ℝ) →L[ℝ] ℝ).le_opNorm
      (BoundedContinuousFunction.const α (1:ℝ))
    rw [BoundedContinuousFunction.norm_const_eq] at h
    simpa using h

lemma part1_424660 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (e : C(Y, X))
    (he : Function.Bijective e) (l : StrongDual ℝ (X →ᵇ ℝ)) :
    ∃ L : StrongDual ℝ (Y →ᵇ ℝ),
        (∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f) ∧ ‖L‖ = ‖l‖ := by
  have hn : ∀ f : X →ᵇ ℝ, ‖f.compContinuous e‖ = ‖f‖ := by
    intro f
    apply le_antisymm (BoundedContinuousFunction.norm_compContinuous_le f e)
    rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro x
    obtain ⟨y, rfl⟩ := he.2 x
    exact (f.compContinuous e).norm_coe_le_norm y
  let φ : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ) :=
    { toFun := fun f => f.compContinuous e
      map_add' := fun f g => rfl
      map_smul' := fun c f => by ext; rfl
      norm_map' := hn }
  obtain ⟨L, hL, hLn⟩ := exists_extension_norm_eq (LinearMap.range φ.toLinearMap)
    (l.comp (φ.equivRange.symm.toLinearIsometry.toContinuousLinearMap))
  have hLf : ∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f := by
    intro f
    have h1 := hL (φ.equivRange f)
    calc L (f.compContinuous e) = l (φ.equivRange.symm (φ.equivRange f)) := h1
      _ = l f := by rw [LinearIsometryEquiv.symm_apply_apply]
  refine ⟨L, hLf, le_antisymm ?_ ?_⟩
  · rw [hLn]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg l) (fun x => ?_)
    have h3 := l.le_opNorm (φ.equivRange.symm x)
    rw [LinearIsometryEquiv.norm_map] at h3
    exact h3
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) (fun f => ?_)
    rw [← hLf f, ← hn f]
    exact L.le_opNorm _

theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  constructor
  · intro X Y _ _ e he l
    exact part1_424660 X Y e he l
  · refine ⟨BoundedContinuousFunction.evalCLM ℝ (OMA.S_mo_424660.forgetTopology 0),
      BoundedContinuousFunction.evalCLM ℝ (0:ℝ), BoundedContinuousFunction.evalCLM ℝ (1:ℝ),
      ?_, ?_, ?_, ?_⟩
    · intro h
      have h1 : Real.sin 0 = Real.sin 1 := DFunLike.congr_fun h
        (BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1
          (fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one x))
      have h2 := Real.sin_pos_of_pos_of_lt_pi (x := 1) one_pos (by linarith [Real.pi_gt_three])
      rw [Real.sin_zero] at h1
      linarith
    · intro f
      refine ⟨rfl, ?_⟩
      show f (OMA.S_mo_424660.forgetTopology 1) = f (OMA.S_mo_424660.forgetTopology 0)
      exact ((Inseparable.all _ _).map f.continuous).eq
    · rw [evnorm424660, evnorm424660]
    · rw [evnorm424660, evnorm424660]
