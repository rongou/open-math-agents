import OMAStatements.S_mo_212581
import Mathlib

-- Problem: Are smooth solutions to a PDE dense in the space of L^2 solutions to the PDE?
-- Upstream: formal-conjectures statements/mo-212581.lean:0 (declaration OMA.S_mo_212581.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)
-- Counterexample: P u = x u' on [-1, 1] and the step function u = 1_{x > 0}.
-- Every smooth v in the kernel has x v' = 0, hence v is constant, and
-- the squared L^2 distance to a constant C is C^2 + (1 - C)^2 >= 1/2.

open MeasureTheory Set

namespace WL212581

/-- Coefficients of P u = 0 * u + x * u'. -/
noncomputable def cc : Fin (1 + 1) → ℝ → ℝ := fun k t => if (k : ℕ) = 0 then 0 else t

/-- The step function. -/
noncomputable def uu : ℝ → ℝ := fun x => if 0 < x then 1 else 0

lemma uu_mono : Monotone uu := by
  intro x y hxy
  unfold uu
  by_cases hx : 0 < x
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    rw [if_pos hx, if_pos hy]
  · rw [if_neg hx]
    by_cases hy : 0 < y
    · rw [if_pos hy]; norm_num
    · rw [if_neg hy]

lemma cc_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (cc k) := by
  intro k
  by_cases h : (k : ℕ) = 0
  · have e : cc k = fun _ => 0 := by
      funext t
      simp only [cc, if_pos h]
    rw [e]
    exact contDiff_const
  · have e : cc k = fun t => t := by
      funext t
      simp only [cc, if_neg h]
    rw [e]
    exact contDiff_id

lemma sum_cc (φ : ℝ → ℝ) (x : ℝ) :
    (∑ k : Fin (1 + 1), (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => cc k t * φ t) x)
      = -(deriv (fun t => t * φ t) x) := by
  simp [Fin.sum_univ_succ, cc, iteratedDeriv_one]

lemma uu_zero_left (f : ℝ → ℝ) : ∫ x in (-1:ℝ)..0, uu x * f x = 0 := by
  have e : ∫ x in (-1:ℝ)..0, uu x * f x = ∫ x in (-1:ℝ)..0, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le (show (-1:ℝ) ≤ 0 by norm_num)] at hx
    have hn : ¬ (0 < x) := not_lt.mpr hx.2
    simp only [uu, if_neg hn, zero_mul]
  rw [e, intervalIntegral.integral_zero]

lemma uu_one_right (f : ℝ → ℝ) : ∫ x in (0:ℝ)..1, uu x * f x = ∫ x in (0:ℝ)..1, f x := by
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun x hx => ?_)
  rw [Set.uIoc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hx
  simp only [uu, if_pos hx.1, one_mul]

lemma uu_split (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x in (-1:ℝ)..1, uu x * f x = ∫ x in (0:ℝ)..1, f x := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => uu x * f x) volume a b :=
    fun a b => (uu_mono.intervalIntegrable).mul_continuousOn hf.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1), uu_zero_left,
    uu_one_right, zero_add]

lemma uu_ker : OMA.S_mo_212581.InDistKer (-1) 1 cc uu := by
  refine ⟨?_, ?_⟩
  · refine MemLp.of_bound uu_mono.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => ?_))
    simp only [uu, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · intro φ hφ _ hφs
    simp only [sum_cc]
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun t => t * φ t) := contDiff_id.mul hφ
    have hgc : Continuous (deriv (fun t => t * φ t)) := hg.continuous_deriv (by simp)
    rw [uu_split (fun x => -(deriv (fun t => t * φ t) x)) hgc.neg, intervalIntegral.integral_neg,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => (hg.differentiable (by simp)) x)
        (hgc.intervalIntegrable _ _)]
    have h1 : φ 1 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have h2 := hφs h
      simp at h2
    simp [h1]

lemma v_const (v : ℝ → ℝ) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Icc (-1) 1))
    (hk : OMA.S_mo_212581.InDistKer (-1) 1 cc v) :
    ∀ x ∈ Icc (-1:ℝ) 1, v x = v (-1) := by
  have hs_ud : UniqueDiffOn ℝ (Icc (-1:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hvd : DifferentiableOn ℝ v (Icc (-1:ℝ) 1) := hv.differentiableOn (by simp)
  have hdvc : ContinuousOn (derivWithin v (Icc (-1:ℝ) 1)) (Icc (-1:ℝ) 1) :=
    hv.continuousOn_derivWithin hs_ud (by simp)
  have huIcc : Set.uIcc (-1:ℝ) 1 = Icc (-1:ℝ) 1 := Set.uIcc_of_le (by norm_num)
  -- weak form: the integral of x * v' against every test function vanishes
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (-1) 1 →
      ∫ x, φ x • (x * derivWithin v (Icc (-1:ℝ) 1) x) = 0 := by
    intro φ hφ hφc hφs
    have h0 := hk.2 φ hφ hφc hφs
    simp only [sum_cc, mul_neg, intervalIntegral.integral_neg, neg_eq_zero] at h0
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun t => t * φ t) := contDiff_id.mul hφ
    have hgc : Continuous (deriv (fun t => t * φ t)) := hg.continuous_deriv (by simp)
    have hφ1 : φ 1 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have h2 := hφs h
      simp at h2
    have hφm1 : φ (-1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have h2 := hφs h
      simp at h2
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (a := -1) (b := 1) (u := v) (u' := derivWithin v (Icc (-1:ℝ) 1))
      (v := fun t => t * φ t) (v' := deriv (fun t => t * φ t))
      (by
        rw [huIcc]
        intro x hx
        exact (hvd x hx).hasDerivWithinAt)
      (by
        intro x _
        exact ((hg.differentiable (by simp)) x).hasDerivAt.hasDerivWithinAt)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [huIcc]
        exact hdvc)
      (hgc.intervalIntegrable _ _)
    rw [h0] at hibp
    simp only [hφ1, hφm1, mul_zero, sub_zero, zero_sub] at hibp
    have hint0 : ∫ x in (-1:ℝ)..1, derivWithin v (Icc (-1:ℝ) 1) x * (x * φ x) = 0 := by
      linarith
    have hcompl : ∀ x, x ∉ Ioc (-1:ℝ) 1 →
        φ x • (x * derivWithin v (Icc (-1:ℝ) 1) x) = 0 := by
      intro x hx
      have hx' : x ∉ tsupport φ := fun h => hx (Ioo_subset_Ioc_self (hφs h))
      rw [image_eq_zero_of_notMem_tsupport hx', zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num)]
    have e : ∫ x in (-1:ℝ)..1, φ x • (x * derivWithin v (Icc (-1:ℝ) 1) x)
        = ∫ x in (-1:ℝ)..1, derivWithin v (Icc (-1:ℝ) 1) x * (x * φ x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [smul_eq_mul]
      ring
    rw [e, hint0]
  have hcontU : ContinuousOn (fun x => x * derivWithin v (Icc (-1:ℝ) 1) x) (Ioo (-1) 1) :=
    continuousOn_id.mul (hdvc.mono Ioo_subset_Icc_self)
  have hli : LocallyIntegrableOn (fun x => x * derivWithin v (Icc (-1:ℝ) 1) x)
      (Ioo (-1) 1) volume :=
    hcontU.locallyIntegrableOn measurableSet_Ioo
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli key
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ ({0} : Set ℝ)ᶜ :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  have hae2 : derivWithin v (Icc (-1:ℝ) 1) =ᵐ[volume.restrict (Ioo (-1) 1)] (fun _ => (0:ℝ)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae, hne] with x hx hx0 hxU
    have h3 := hx hxU
    have hx0' : x ≠ 0 := hx0
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hx0'
    · exact h
  have hEq : EqOn (derivWithin v (Icc (-1:ℝ) 1)) (fun _ => (0:ℝ)) (Ioo (-1) 1) :=
    Measure.eqOn_open_of_ae_eq hae2 isOpen_Ioo (hdvc.mono Ioo_subset_Icc_self) continuousOn_const
  have hderiv0 : ∀ y ∈ Ioo (-1:ℝ) 1, deriv v y = 0 := by
    intro y hy
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    exact hEq hy
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [h]
  · have hfc : ContinuousOn v (Icc (-1) x) := hvd.continuousOn.mono (Icc_subset_Icc le_rfl hx.2)
    have hfd : DifferentiableOn ℝ v (Ioo (-1) x) := by
      intro y hy
      have hy1 : y ∈ Ioo (-1:ℝ) 1 := ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩
      exact ((hvd y (Ioo_subset_Icc_self hy1)).differentiableAt
        (Icc_mem_nhds hy1.1 hy1.2)).differentiableWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope v h hfc hfd
    have hc1 : c ∈ Ioo (-1:ℝ) 1 := ⟨hc.1, lt_of_lt_of_le hc.2 hx.2⟩
    rw [hderiv0 c hc1] at hcd
    have hpos : x - (-1) ≠ 0 := by linarith
    rcases div_eq_zero_iff.mp hcd.symm with h4 | h4
    · linarith
    · exact absurd h4 hpos

end WL212581

open WL212581 in
theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro h
  obtain ⟨v, hvs, hvk, hlt⟩ := h (-1) 1 (by norm_num) 1 cc cc_smooth uu uu_ker (1/2) (by norm_num)
  have hconst := v_const v hvs hvk
  have hI : ∫ x in (-1:ℝ)..1, (uu x - v x) ^ 2
      = 2 * v (-1) ^ 2 + ((1 - v (-1)) ^ 2 - v (-1) ^ 2) := by
    have e1 : ∫ x in (-1:ℝ)..1, (uu x - v x) ^ 2
        = ∫ x in (-1:ℝ)..1, (uu x * ((1 - v (-1)) ^ 2 - v (-1) ^ 2) + v (-1) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (show (-1:ℝ) ≤ 1 by norm_num)] at hx
      show (uu x - v x) ^ 2 = uu x * ((1 - v (-1)) ^ 2 - v (-1) ^ 2) + v (-1) ^ 2
      rw [hconst x hx]
      unfold uu
      split_ifs <;> ring
    rw [e1, intervalIntegral.integral_add
      ((uu_mono.intervalIntegrable).mul_continuousOn continuousOn_const) intervalIntegrable_const,
      uu_split (fun _ => (1 - v (-1)) ^ 2 - v (-1) ^ 2) continuous_const, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hI] at hlt
  nlinarith [sq_nonneg (2 * v (-1) - 1)]
