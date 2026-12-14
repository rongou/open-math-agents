import OMAStatements.S_mo_500484

namespace OMA_mo_500484_Proof

open OMA.S_mo_500484

noncomputable def diffFDeriv {d : ℕ} (f : Diff d) (x : Fin d → ℝ) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  let h1 : DifferentiableAt ℝ f.toEquiv x :=
    f.contDiff_toFun.differentiable (by simp) x
  let h2 : DifferentiableAt ℝ f.toEquiv.symm (f.toEquiv x) :=
    f.contDiff_invFun.differentiable (by simp) (f.toEquiv x)
  let hcomp1 : (f.toEquiv.symm ∘ f.toEquiv) = id := by
    funext y; exact f.toEquiv.symm_apply_apply y
  let hcomp2 : (f.toEquiv ∘ f.toEquiv.symm) = id := by
    funext y; exact f.toEquiv.apply_symm_apply y
  ContinuousLinearEquiv.equivOfInverse
    (fderiv ℝ f.toEquiv x)
    (fderiv ℝ f.toEquiv.symm (f.toEquiv x))
    (fun v => by
      have h := fderiv_comp x h2 h1
      rw [hcomp1, fderiv_id] at h
      exact congrArg (fun T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => T v) h.symm)
    (fun v => by
      have h := fderiv_comp (f.toEquiv x)
        (f.contDiff_toFun.differentiable (by simp) (f.toEquiv.symm (f.toEquiv x))) h2
      rw [f.toEquiv.symm_apply_apply] at h
      rw [hcomp2, fderiv_id] at h
      exact congrArg (fun T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => T v) h.symm)

theorem diffFDeriv_apply {d : ℕ} (f : Diff d) (x v : Fin d → ℝ) :
    diffFDeriv f x v = fderiv ℝ f.toEquiv x v :=
  rfl

end OMA_mo_500484_Proof

theorem OMA.solution : type_of% @OMA.S_mo_500484.main := by
  intro d
  refine ⟨OMA_mo_500484_Proof.diffFDeriv, ?_, ?_, ?_, ?_⟩
  · intro x
    apply ContinuousLinearEquiv.ext
    funext v
    rw [OMA_mo_500484_Proof.diffFDeriv_apply]
    change fderiv ℝ id x v = v
    simp
  · intro g f x
    apply ContinuousLinearEquiv.ext
    funext v
    simp only [ContinuousLinearEquiv.trans_apply, OMA_mo_500484_Proof.diffFDeriv_apply]
    have hf : DifferentiableAt ℝ f.toEquiv x :=
      f.contDiff_toFun.differentiable (by simp) x
    have hg : DifferentiableAt ℝ g.toEquiv (f.toEquiv x) :=
      g.contDiff_toFun.differentiable (by simp) (f.toEquiv x)
    change fderiv ℝ (g.toEquiv ∘ f.toEquiv) x v =
      fderiv ℝ g.toEquiv (f.toEquiv x) (fderiv ℝ f.toEquiv x v)
    rw [fderiv_comp x hg hf]
    rfl
  · intro A
    refine ⟨⟨A.toEquiv, A.contDiff, A.symm.contDiff⟩, A.map_zero, ?_⟩
    apply ContinuousLinearEquiv.ext
    funext v
    rw [OMA_mo_500484_Proof.diffFDeriv_apply]
    change fderiv ℝ A.toContinuousLinearMap 0 v = A v
    rw [A.toContinuousLinearMap.fderiv]
    rfl
  · intro f v hf0
    rw [OMA_mo_500484_Proof.diffFDeriv_apply]
    have hf : HasFDerivAt f.toEquiv (fderiv ℝ f.toEquiv 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact (f.contDiff_toFun.differentiable (by simp) 0).hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hcomp : HasDerivAt (fun t : ℝ => f.toEquiv (t • v)) (fderiv ℝ f.toEquiv 0 v) 0 :=
      hf.comp_hasDerivAt 0 hlin
    have ht := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    simpa [hf0] using ht
