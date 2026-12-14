import OMAStatements.S_mo_242947

open OMA.S_mo_242947

theorem projection_iff {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : U →L[ℝ] V) (hi : Function.Injective ι) :
    OrthogonalProjection (ι.comp ι.adjoint) ↔ Isometry ι := by
  rw [ι.isometry_iff_adjoint_comp_self]
  constructor
  · intro h
    ext x
    exact (ι.adjoint_comp_self_injective_iff.mpr hi) (hi (DFunLike.congr_fun h.2 (ι x)))
  · intro h
    refine ⟨by simp, ?_⟩
    ext x
    exact congrArg ι (DFunLike.congr_fun h (ι.adjoint x))

theorem OMA.solution : type_of% @OMA.S_mo_242947.main := by
  refine ⟨fun U V _ _ _ _ _ _ => projection_iff, ?_⟩
  let ι : ℝ →L[ℝ] ℝ := (2 : ℝ) • 1
  have hi : Function.Injective ι := by
    intro a b hab
    change (2 : ℝ) * a = 2 * b at hab
    linarith
  refine ⟨ι, hi, ⟨Unit, (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis, (hasSum_fintype _).summable⟩, ?_⟩
  intro h
  have hn := ((AddMonoidHomClass.isometry_iff_norm ι).mp ((projection_iff ι hi).mp h)) 1
  norm_num [ι, Real.norm_eq_abs] at hn

