import OMAStatements.S_mo_344880
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter Topology InnerProductSpace

lemma OMA.S_mo_344880.clm_harmonic (m : ℕ) (ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : HarmonicAt ℓ x := by
  refine ⟨ℓ.contDiff.contDiffAt, Filter.Eventually.of_forall fun z => ?_⟩
  have h2 : iteratedFDeriv ℝ 2 ℓ z = 0 := by
    rw [iteratedFDeriv_succ_eq_comp_right]
    have : fderiv ℝ ℓ = fun _ => ℓ := funext fun _ => ℓ.fderiv
    have h1 : (fun y => fderiv ℝ ℓ y) = fun _ => ℓ := this
    rw [Function.comp_apply, h1, iteratedFDeriv_const_of_ne (by norm_num), Pi.zero_apply]
    exact LinearIsometryEquiv.map_zero _
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [h2]

theorem OMA.solution : type_of% @OMA.S_mo_344880.main := by
  intro m D hD hDb ω hprob hsupp hharm y hy hex xs hxs hlim f hf
  obtain ⟨ℓ, hℓ⟩ := hex
  set K := frontier D with hKdef
  have hKc : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hDb.closure.subset frontier_subset_closure)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hf
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC y hy)
  obtain ⟨Cl, hCl⟩ := hKc.exists_bound_of_continuousOn ℓ.continuous.continuousOn
  have hle : ∀ z ∈ K, ℓ z ≤ ℓ y := by
    intro z hz
    by_cases hzy : z = y
    · rw [hzy]
    · exact (hℓ z (frontier_subset_closure hz) hzy).le
  -- facts about each measure
  have hae : ∀ x ∈ D, ∀ᵐ z ∂(ω x), z ∈ K := by
    intro x hx
    rw [ae_iff]
    exact hsupp x hx
  have hmeas : ∀ x ∈ D, AEStronglyMeasurable f (ω x) := by
    intro x hx
    rw [← Measure.restrict_eq_self_of_ae_mem (hae x hx)]
    exact hf.aestronglyMeasurable isClosed_frontier.measurableSet
  have hfint : ∀ x ∈ D, Integrable f (ω x) := by
    intro x hx
    have := hprob x hx
    refine Integrable.of_bound (hmeas x hx) C ?_
    filter_upwards [hae x hx] with z hz
    exact hC z hz
  have hlint : ∀ x ∈ D, Integrable ℓ (ω x) := by
    intro x hx
    have := hprob x hx
    refine Integrable.of_bound ℓ.continuous.aestronglyMeasurable Cl ?_
    filter_upwards [hae x hx] with z hz
    exact hCl z hz
  have hℓx : ∀ x ∈ D, ∫ z, ℓ z ∂(ω x) = ℓ x := fun x hx =>
    hharm x hx ℓ ℓ.continuous.continuousOn (fun z _ => OMA.S_mo_344880.clm_harmonic m ℓ z)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- the bad set
  set A := K ∩ (fun z => |f z - f y|) ⁻¹' Set.Ici (ε / 2) with hA
  have hAc : IsCompact A := by
    apply hKc.of_isClosed_subset _ Set.inter_subset_left
    exact ContinuousOn.preimage_isClosed_of_isClosed ((hf.sub continuousOn_const).abs)
      isClosed_frontier isClosed_Ici
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ > 0, ∀ z ∈ A, δ ≤ ℓ y - ℓ z := by
    by_cases hne : A.Nonempty
    · obtain ⟨z0, hz0, hmin⟩ := hAc.exists_isMinOn hne
        (continuous_const.sub ℓ.continuous).continuousOn
      refine ⟨ℓ y - ℓ z0, ?_, fun z hz => hmin hz⟩
      have hz0y : z0 ≠ y := by
        intro h
        have := hz0.2
        simp only [Set.mem_preimage, Set.mem_Ici, h, sub_self, abs_zero] at this
        linarith
      have := hℓ z0 (frontier_subset_closure hz0.1) hz0y
      linarith
    · refine ⟨1, one_pos, fun z hz => (hne ⟨z, hz⟩).elim⟩
  set c := 2 * C / δ with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ z ∈ K, |f z - f y| ≤ ε / 2 + c * (ℓ y - ℓ z) := by
    intro z hz
    have hlz := hle z hz
    by_cases hzA : z ∈ A
    · have h1 := hδA z hzA
      have h2 : |f z - f y| ≤ 2 * C := by
        have := hC z hz
        have := hC y hy
        rw [Real.norm_eq_abs] at *
        calc |f z - f y| ≤ |f z| + |f y| := abs_sub _ _
          _ ≤ 2 * C := by linarith
      have h3 : 2 * C ≤ c * (ℓ y - ℓ z) := by
        rw [hc, div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    · have : |f z - f y| < ε / 2 := by
        by_contra hcon
        exact hzA ⟨hz, le_of_not_gt hcon⟩
      have : 0 ≤ c * (ℓ y - ℓ z) := mul_nonneg hc0 (by linarith)
      linarith
  have hest : ∀ x ∈ D, |∫ z, f z ∂(ω x) - f y| ≤ ε / 2 + c * (ℓ y - ℓ x) := by
    intro x hx
    have := hprob x hx
    have e1 : ∫ z, f z ∂(ω x) - f y = ∫ z, (f z - f y) ∂(ω x) := by
      rw [integral_sub (hfint x hx) (integrable_const _), integral_const]
      simp
    rw [e1]
    refine (abs_integral_le_integral_abs).trans ?_
    have hrhs : Integrable (fun z => ε / 2 + c * (ℓ y - ℓ z)) (ω x) :=
      (integrable_const _).add (((integrable_const _).sub (hlint x hx)).const_mul c)
    calc ∫ z, |f z - f y| ∂(ω x) ≤ ∫ z, (ε / 2 + c * (ℓ y - ℓ z)) ∂(ω x) := by
          apply integral_mono_ae ((hfint x hx).sub (integrable_const _)).abs hrhs
          filter_upwards [hae x hx] with z hz
          exact hpt z hz
      _ = ε / 2 + c * (ℓ y - ℓ x) := by
          have hI2 : Integrable (fun z => c * (ℓ y - ℓ z)) (ω x) :=
            ((integrable_const (ℓ y)).sub (hlint x hx)).const_mul c
          have hI3 : Integrable (fun z => ℓ y - ℓ z) (ω x) :=
            (integrable_const (ℓ y)).sub (hlint x hx)
          rw [integral_add (integrable_const _) hI2, integral_const_mul, integral_sub (integrable_const _) (hlint x hx), hℓx x hx]
          simp
  have hℓlim : Tendsto (fun n => ℓ (xs n)) atTop (𝓝 (ℓ y)) :=
    (ℓ.continuous.tendsto y).comp hlim
  have hev : ∀ᶠ n in atTop, c * (ℓ y - ℓ (xs n)) < ε / 2 := by
    have h1 : Tendsto (fun n => c * (ℓ y - ℓ (xs n))) atTop (𝓝 (c * (ℓ y - ℓ y))) :=
      (tendsto_const_nhds.sub hℓlim).const_mul c
    rw [sub_self, mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have := hest (xs n) (hxs n)
  have := hN n hn
  linarith
