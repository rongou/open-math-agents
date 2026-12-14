import OMAReductions.R_arxiv_2610_08976_R1

-- Credit: @mrcoven94

open Filter MeasureTheory Set InnerProductSpace OMA.S_arxiv_2610_08976
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Complex polarization with the inner product linear in its second argument. -/
private def polarize (q : E → ℂ) (x y : E) : ℂ :=
  (q (x + y) - q (x - y) - Complex.I * q (x + Complex.I • y) +
    Complex.I * q (x - Complex.I • y)) / 4

private lemma polarize_bound {q : E → ℂ} {M : ℝ} (hq : ∀ x, ‖q x‖ ≤ M * ‖x‖ ^ 2)
    (x y : E) : ‖polarize q x y‖ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have pair (z : E) : ‖q (x + z)‖ + ‖q (x - z)‖ ≤ M * (2 * (‖x‖ ^ 2 + ‖z‖ ^ 2)) := by
    rw [← parallelogram_law_with_norm ℂ, mul_add]
    exact add_le_add (hq _) (hq _)
  unfold polarize
  rw [norm_div, RCLike.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul]
  have hi := pair (Complex.I • y)
  rw [norm_smul, Complex.norm_I, one_mul] at hi
  linarith only [pair y, hi]

private lemma form_bound (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) {M : ℝ}
    (h : ∀ x y, ‖B x y‖ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2)) (x y : E) :
    ‖B x y‖ ≤ 2 * M * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  -- Scale both vectors to the same length before applying the quadratic bound.
  have hxy := h ((‖y‖ : ℂ) • x) ((‖x‖ : ℂ) • y)
  rw [B.map_smulₛₗ₂, map_smul, Complex.conj_ofReal] at hxy
  simp only [norm_smul, Complex.norm_of_nonneg (norm_nonneg _)] at hxy
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx))
  rw [mul_assoc ‖y‖ ‖x‖]
  exact hxy.trans_eq (by ring)

variable [CompleteSpace E]

private lemma polarize_tendsto (A : ℕ → E →L[ℂ] E) (q : E → ℂ)
    (h : ∀ x, Tendsto (fun n => inner ℂ x (A n x)) atTop (𝓝 (q x))) (x y : E) :
    Tendsto (fun n => inner ℂ x (A n y)) atTop (𝓝 (polarize q x y)) := by
  have hp (n : ℕ) : inner ℂ x (A n y) = polarize (fun z => inner ℂ z (A n z)) x y := by
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left, polarize]
      using inner_map_polarization' (ContinuousLinearMap.adjoint (A n)).toLinearMap x y
  simp only [hp]
  exact ((((h _).sub (h _)).sub ((h _).const_mul Complex.I)).add
    ((h _).const_mul Complex.I)).div_const 4

/-- A pointwise limit of operator quadratic forms with a quadratic bound is representable. -/
private lemma represent_limit (A : ℕ → E →L[ℂ] E) (q : E → ℂ) {M : ℝ}
    (hq : ∀ x, ‖q x‖ ≤ M * ‖x‖ ^ 2)
    (h : ∀ x, Tendsto (fun n => inner ℂ x (A n x)) atTop (𝓝 (q x))) :
    ∃ T : E →L[ℂ] E, ∀ x, inner ℂ x (T x) = q x := by
  have hp := polarize_tendsto A q h
  have hadd (x y z : E) : polarize q (x + y) z = polarize q x z + polarize q y z := by
    apply tendsto_nhds_unique (hp _ _)
    simp only [inner_add_left]
    exact (hp x z).add (hp y z)
  have hsmul (c : ℂ) (x y : E) :
      polarize q (c • x) y = starRingEnd ℂ c • polarize q x y := by
    apply tendsto_nhds_unique (hp _ _)
    simp only [inner_smul_left, smul_eq_mul]
    exact (hp x y).const_mul _
  have hadd' (x y z : E) : polarize q x (y + z) = polarize q x y + polarize q x z := by
    apply tendsto_nhds_unique (hp _ _)
    simp only [map_add, inner_add_right]
    exact (hp x y).add (hp x z)
  have hsmul' (c : ℂ) (x y : E) : polarize q x (c • y) = c • polarize q x y := by
    apply tendsto_nhds_unique (hp _ _)
    simp only [map_smul, inner_smul_right, smul_eq_mul]
    exact (hp x y).const_mul _
  let B := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (polarize q) hadd hsmul hadd' hsmul'
  let C := B.mkContinuous₂ (2 * M) (form_bound B (polarize_bound hq))
  -- Riesz places the representing operator in the first slot.
  refine ⟨ContinuousLinearMap.adjoint (continuousLinearMapOfBilin C), fun x => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, continuousLinearMapOfBilin_apply]
  exact tendsto_nhds_unique (hp x x) (h x)

variable {R : SpectralResolution}

private lemma total_mass (hR : IsEngelResolution R) (u : L2) :
    R.scalarMeasure u univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [hR.2.2.2.1 u univ MeasurableSet.univ, hR.1, ContinuousLinearMap.id_apply]

private lemma finite_spectral (hR : IsEngelResolution R) (u : L2) :
    IsFiniteMeasure (R.scalarMeasure u) := by
  constructor
  rw [total_mass hR]
  exact ENNReal.ofReal_lt_top

private lemma projection_inner (hR : IsEngelResolution R) (u : L2)
    {s : Set ℝ} (hs : MeasurableSet s) :
    inner ℂ u (R.projection s u) = ((R.scalarMeasure u).real s : ℂ) := by
  have hid := hR.2.1 s s hs hs
  rw [inter_self] at hid
  have he : R.projection s (R.projection s u) = R.projection s u :=
    DFunLike.congr_fun hid.symm u
  rw [Measure.real, hR.2.2.2.1 u s hs, ENNReal.toReal_ofReal (sq_nonneg _),
    Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
    hR.2.2.1 s hs, he]

/-- Each value of a simple function weights the projection onto its fiber. -/
private def simpleOp (R : SpectralResolution) (f : SimpleFunc ℝ ℂ) : L2 →L[ℂ] L2 :=
  ∑ c ∈ f.range, c • R.projection (f ⁻¹' {c})

private lemma simpleOp_inner (hR : IsEngelResolution R) (f : SimpleFunc ℝ ℂ) (u : L2) :
    inner ℂ u (simpleOp R f u) = ∫ r, f r ∂(R.scalarMeasure u) := by
  let := finite_spectral hR u
  rw [simpleOp, sum_apply, inner_sum,
    f.integral_eq_sum f.integrable_of_isFiniteMeasure]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_apply, inner_smul_right,
    projection_inner hR u (f.measurableSet_fiber c), Complex.real_smul, mul_comm]

private lemma measurable_extension {F : Ici (0 : ℝ) → ℂ} (hF : Measurable F) :
    Measurable (extendMultiplier F) := by
  have he : extendMultiplier F =
      (Ici (0 : ℝ)).indicator (fun r => F ⟨max 0 r, mem_Ici.mpr (le_max_left 0 r)⟩) := by
    funext r
    by_cases hr : 0 ≤ r <;> simp [extendMultiplier, hr]
  rw [he]
  exact (hF.comp (measurable_const.max measurable_id).subtype_mk).indicator measurableSet_Ici

theorem OMA.solution : OMA.R_arxiv_2610_08976_R1.H1 := by
  rintro R hR F hF ⟨M, hM⟩
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, self_mem_Ici⟩)
  let g := extendMultiplier F
  have hg : Measurable g := measurable_extension hF
  have hb (r : ℝ) : ‖g r‖ ≤ M := by
    unfold g extendMultiplier
    split
    · exact hM _
    · exact norm_zero.le.trans h0
  -- A common sequence of simple functions works for all the scalar measures.
  let s := {z : ℂ | ‖z‖ ≤ M}
  have hs : (0 : ℂ) ∈ s := norm_zero.le.trans h0
  let f := SimpleFunc.approxOn g hg s 0 hs
  apply represent_limit (fun n => simpleOp R (f n))
    (fun u => ∫ r, g r ∂(R.scalarMeasure u)) (M := M)
  · intro u
    let := finite_spectral hR u
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans_eq ?_
    rw [Measure.real, total_mass hR, ENNReal.toReal_ofReal (sq_nonneg _)]
  · intro u
    let := finite_spectral hR u
    simp only [simpleOp_inner hR]
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (f n).measurable.aestronglyMeasurable) (integrable_const M) ?_ ?_
    · exact fun n => ae_of_all _ fun r => SimpleFunc.approxOn_mem hg hs n r
    · exact ae_of_all _ fun r => SimpleFunc.tendsto_approxOn hg hs (subset_closure (hb r))

end
