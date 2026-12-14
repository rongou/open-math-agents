import OMAStatements.S_mo_53248
open OMA.S_mo_53248
open scoped Manifold

theorem OMA.solution : type_of% @OMA.S_mo_53248.main := by
  intro 𝕜 E V H M _ _ _ _ _ _ _ _ _ _ _ _ _ I _ ωform hωform p w
  have hd (e : E) : (mfderiv (frameModel I 𝕜 E) 𝓘(ℝ, E) (fun q => (tautological q) e) p) w =
      (show E →L[𝕜] E from (mfderiv (frameModel I 𝕜 E) 𝓘(ℝ, E →L[𝕜] E) tautological p) w) e := by
    let f : (E →L[𝕜] E) →L[ℝ] E := (ContinuousLinearMap.apply 𝕜 E e).restrictScalars ℝ
    change mfderiv _ _ (f ∘ tautological) p w = _
    rw [mfderiv_comp (f := tautological) _ f.mdifferentiableAt
      (((contMDiff_isOpenEmbedding Units.isOpenEmbedding_val).comp contMDiff_snd p).mdifferentiableAt
        one_ne_zero), f.mfderiv_eq]
    rfl
  dsimp only
  refine (fun ha => ⟨ha, fun a h => (Units.mul_right_inj p.2).1 (ContinuousLinearMap.ext fun e => (h e).trans (ha e).symm), fun h => by simp [h]⟩) fun e => ?_
  rw [hd]
  change (p.2.val * _) e = _
  simp only [mul_add, Units.mul_inv_cancel_left]
  erw [Units.mul_inv_cancel_left, add_comm]; rfl
