import OMAStatements.S_mo_332533

open Set MeasureTheory OMA.S_mo_332533

-- An affine function has the same weak and classical partial derivatives.
private lemma affine (c : ℝ) (L : Space 1 →L[ℝ] ℝ) :
    sobolev (fun x => c + L x) (fun _ i => L (Pi.single i 1)) := by
  let f (x : Space 1) := c + L x
  have hf : Continuous f := continuous_const.add L.continuous
  have hd (x) : HasFDerivAt f L x := by
    rw [show L = 0 + L by simp]
    exact (hasFDerivAt_const c x).add L.hasFDerivAt
  refine ⟨⟨hf.aestronglyMeasurable,(hf.pow 2).locallyIntegrable⟩,fun i =>
    ⟨⟨continuous_const.aestronglyMeasurable,(continuous_const.pow 2).locallyIntegrable⟩,
    fun φ hφ hc => ?_⟩⟩
  let e : Space 1 := Pi.single i 1
  have eqL (x) : fderiv ℝ f x = L := (hd x).fderiv
  simpa only [eqL] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := φ) (v := e)
    (by simp only [eqL]; exact (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).mul_left)
    ((hf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => (hd x).differentiableAt) (fun x _ => hφ.differentiable (by simp) x)

-- The affine witness from the original disproof works for both energy functionals.
private lemma fails (b : Bool) : ¬ positiveForSmall b := by
  intro h
  obtain ⟨δ,hδ,test⟩ := h 1 1 one_pos
  let L : Space 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  have first : L (Pi.single 0 1) = -1 := by norm_num [L,Pi.single_apply]
  have vol : volume.real (Icc (0 : Space 1) fun _ => (1 : ℝ)) = 1 := by
    simp [Measure.real,Real.volume_Icc_pi]
  have bound := test (δ/2) (by positivity) (by linarith) (fun _ => 1-δ/2) L
    (fun _ _ => 0) (fun _ i => L (Pi.single i 1)) (fun _ => rfl) (fun x => by simp [L])
    (by simpa using affine (1-δ/2) 0) (by simpa using affine 0 L)
    (by simp [constraint,first,vol])
  simp [energy,first,vol] at bound
  rw [neg_div, neg_mul, neg_pos] at bound
  exact bound.not_ge (by positivity)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332533.main) :=
  fun h => h.elim (fails false) (fails true)
