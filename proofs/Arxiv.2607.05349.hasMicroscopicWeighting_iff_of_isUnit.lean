import FormalConjectures.Arxiv.«2607.05349».MicroscopicWeighting

/- Original formalization by TheWaler (PR #367), with determinant-limit
   argument adapted from luciusacarr (PR #636). Roff and Willerton,
   The microscopic weighting on a metric space, arXiv:2607.05349v1, Theorem 3.8.
   One scaled matrix equation gives both implications. -/

open Arxiv.«2607.05349» Filter Matrix
open scoped Topology

section Proof

variable {X : Type*} [Fintype X]

private theorem mulVec_inv_apply [DecidableEq X] {M : Matrix X X ℝ} (hM : IsUnit M.det)
    {x y : X → ℝ} (h : M *ᵥ x = y) : M⁻¹ *ᵥ y = x := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

private noncomputable def differenceMatrix (X : Type*) [MetricSpace X] (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => (1 - Real.exp (-t * dist i j)) / t

private theorem tendsto_differenceMatrix [MetricSpace X] :
    Tendsto (differenceMatrix X) (𝓝[>] 0) (𝓝 (distanceMatrix X)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * dist i j)) (-dist i j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (dist i j)).exp
  simpa [differenceMatrix, distanceMatrix, sub_eq_add_neg, div_eq_mul_inv, mul_comm,
    add_comm] using hd.neg.tendsto_slope_zero_right

variable [DecidableEq X] [MetricSpace X]

private theorem similarity_eventually_isUnit :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (similarityMatrix X t).det := by
  let f := fun t => (similarityMatrix X t).det
  have ha : AnalyticOnNhd ℝ f Set.univ := by
    intro t _
    rw [show f = fun t => ∑ σ : Equiv.Perm X, (Equiv.Perm.sign σ : ℝ) *
        ∏ i, Real.exp (-t * dist (σ i) i) by
      ext t
      simp [f, Matrix.det_apply, similarityMatrix, Units.smul_def]]
    fun_prop
  have hmat : Tendsto (similarityMatrix X) atTop (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [similarityMatrix]
    · simpa [similarityMatrix, Function.comp_def, Matrix.one_apply, hij] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (dist_pos.2 hij))
  have hlim : Tendsto f atTop (𝓝 1) := by
    simpa [f, Function.comp_def] using (continuous_id.matrix_det.tendsto 1).comp hmat
  rcases (ha 0 trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨t, ht⟩ := (hlim.eventually_ne one_ne_zero).exists
    exact (ht (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      trivial h (show t ∈ Set.univ from trivial))).elim
  · exact (h.filter_mono (nhdsGT_le_nhdsNE 0)).mono fun _ => isUnit_iff_ne_zero.2

private theorem scaled_weighting {t : ℝ} (ht : t ≠ 0)
    (hZ : IsUnit (similarityMatrix X t).det) (hA : IsUnit (differenceMatrix X t).det) :
    let u := (differenceMatrix X t)⁻¹ *ᵥ (1 : X → ℝ)
    ((∑ i, u i) - t) • weighting X t = u := by
  dsimp only
  set A := differenceMatrix X t
  set u := A⁻¹ *ᵥ (1 : X → ℝ)
  have hAu : A *ᵥ u = 1 := by
    change A *ᵥ (A⁻¹ *ᵥ 1) = 1
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have hZJ : similarityMatrix X t = (Matrix.of fun _ _ => 1) - t • A := by
    ext i j
    simp [similarityMatrix, A, differenceMatrix, mul_div_cancel₀ _ ht]
  have hZu : similarityMatrix X t *ᵥ u = ((∑ i, u i) - t) • (1 : X → ℝ) := by
    rw [hZJ, sub_mulVec, smul_mulVec, hAu, sub_smul]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  rw [weighting, ← mulVec_smul]
  exact mulVec_inv_apply hZ hZu

end Proof

theorem OMA.solution : type_of% @Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit := by
  intro X _ _ _ _ h
  set D := distanceMatrix X
  set v := D⁻¹ *ᵥ (1 : X → ℝ)
  set s := ∑ i, v i
  have hDv : D *ᵥ v = 1 := by
    change D *ᵥ (D⁻¹ *ᵥ 1) = 1
    rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  have hv : v ≠ 0 := by
    intro hvzero
    rw [hvzero, mulVec_zero] at hDv
    simpa using congrFun hDv (Classical.arbitrary X)
  have hFC : HasFiniteConcentration D ↔ s ≠ 0 := by
    constructor
    · rintro ⟨g, c, hg, hDg⟩ hs
      have hc : Function.const X c = c • (1 : X → ℝ) := by ext i; simp
      have heq : g = c • v := by
        rw [hc] at hDg
        rw [← mulVec_smul]
        exact (mulVec_inv_apply h hDg).symm
      simp only [heq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hg
      change c * s = 1 at hg
      simp [hs] at hg
    · intro hs
      refine ⟨s⁻¹ • v, s⁻¹, ?_, ?_⟩
      · simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using inv_mul_cancel₀ hs
      · rw [mulVec_smul, hDv]
        ext i
        simp
  rw [hFC]
  let A := differenceMatrix X
  let u := fun t => (A t)⁻¹ *ᵥ (1 : X → ℝ)
  let denominator := fun t => (∑ i, u t i) - t
  have hA : Tendsto A (𝓝[>] 0) (𝓝 D) := tendsto_differenceMatrix
  have hu : Tendsto u (𝓝[>] 0) (𝓝 v) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto D⁻¹).comp
      ((continuousAt_matrix_inv _ (by
        simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ h.ne_zero)).tendsto.comp hA)
  have hd : Tendsto denominator (𝓝[>] 0) (𝓝 s) := by
    simpa [denominator] using (tendsto_finsetSum Finset.univ fun i _ => (tendsto_pi_nhds.1 hu) i).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), denominator t • weighting X t = u t := by
    filter_upwards [similarity_eventually_isUnit (X := X),
      ((continuous_id.matrix_det.tendsto D).comp hA).eventually_ne h.ne_zero,
      self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t hZ hAt ht
    exact scaled_weighting ht.ne' hZ (isUnit_iff_ne_zero.2 hAt)
  constructor
  · rintro ⟨w, hw⟩ hs
    have hsw := tendsto_nhds_unique ((hd.smul hw).congr' heq) hu
    exact hv (by simpa [hs] using hsw.symm)
  · intro hs
    refine ⟨s⁻¹ • v, ((hd.inv₀ hs).smul hu).congr' ?_⟩
    filter_upwards [heq, hd.eventually_ne hs] with t ht htne
    rw [← ht, smul_smul, inv_mul_cancel₀ htne, one_smul]
