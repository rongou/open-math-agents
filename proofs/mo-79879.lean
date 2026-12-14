import OMAStatements.S_mo_79879
-- Credit: @dynamicwebpaige

namespace Mo79879PNT

open Complex Real Set Filter MeasureTheory Topology
open ArithmeticFunction hiding log

/-!
## Part 1: Analytic continuation of -ζ'/ζ - 1/(s-1) and Laplace transform of ψ(e^t) e^{-t} - 1
-/

/-- The Chebyshev error function in logarithmic coordinates: f(t) = ψ(e^t) e^{-t} - 1. -/
noncomputable def psiErr (t : ℝ) : ℂ :=
  ((Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1 : ℝ) : ℂ)

/-- The holomorphic continuation of the Laplace transform of `psiErr` to `{z | 0 ≤ z.re}`. -/
noncomputable def newmanH (z : ℂ) : ℂ :=
  (-deriv riemannZeta₁ (z + 1) / riemannZeta₁ (z + 1) - 1) / (z + 1)

lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp
  · have h1 := riemannZeta_eq_inv_sub_mul hne
    have h2 := riemannZeta_ne_zero_of_one_le_re hs
    intro h0
    rw [h0, mul_zero] at h1
    exact h2 h1

lemma differentiableAt_newmanH {z : ℂ} (hz : 0 ≤ z.re) : DifferentiableAt ℂ newmanH z := by
  have hz1_re : 1 ≤ (z + 1).re := by simp [hz]
  have hzeta_ne : riemannZeta₁ (z + 1) ≠ 0 := riemannZeta₁_ne_zero_of_one_le_re hz1_re
  have hz1_ne : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hd1 : Differentiable ℂ riemannZeta₁ := differentiable_riemannZeta₁
  have hd2 : Differentiable ℂ (deriv riemannZeta₁) := hd1.deriv
  have hadd : DifferentiableAt ℂ (fun w : ℂ ↦ w + 1) z := differentiableAt_id.add (differentiableAt_const 1)
  have hnum1 : DifferentiableAt ℂ (fun w : ℂ ↦ -deriv riemannZeta₁ (w + 1)) z :=
    (hd2.differentiableAt.comp z hadd).neg
  have hden1 : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta₁ (w + 1)) z :=
    hd1.differentiableAt.comp z hadd
  exact ((hnum1.div hden1 hzeta_ne).sub (differentiableAt_const 1)).div hadd hz1_ne

lemma open_domain_newmanH :
    ∃ U : Set ℂ, IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ newmanH U := by
  let U := {z : ℂ | riemannZeta₁ (z + 1) ≠ 0 ∧ z + 1 ≠ 0}
  refine ⟨U, ?_, ?_, ?_⟩
  · have hc1 : Continuous (fun z : ℂ ↦ riemannZeta₁ (z + 1)) :=
      differentiable_riemannZeta₁.continuous.comp (continuous_id.add continuous_const)
    have hc2 : Continuous (fun z : ℂ ↦ z + 1) := continuous_id.add continuous_const
    exact (isOpen_ne_fun hc1 continuous_const).inter (isOpen_ne_fun hc2 continuous_const)
  · intro z hz
    change 0 ≤ z.re at hz
    refine ⟨riemannZeta₁_ne_zero_of_one_le_re (by simp [hz]), ?_⟩
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro z hz
    have hd1 : Differentiable ℂ riemannZeta₁ := differentiable_riemannZeta₁
    have hd2 : Differentiable ℂ (deriv riemannZeta₁) := hd1.deriv
    have hadd : DifferentiableAt ℂ (fun w : ℂ ↦ w + 1) z := differentiableAt_id.add (differentiableAt_const 1)
    have hnum1 : DifferentiableAt ℂ (fun w : ℂ ↦ -deriv riemannZeta₁ (w + 1)) z :=
      (hd2.differentiableAt.comp z hadd).neg
    have hden1 : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta₁ (w + 1)) z :=
      hd1.differentiableAt.comp z hadd
    exact (((hnum1.div hden1 hz.1).sub (differentiableAt_const 1)).div hadd hz.2).differentiableWithinAt

lemma newmanH_eq_LSeries {z : ℂ} (hz : 0 < z.re) :
    newmanH z = LSeries (fun n ↦ (Λ n : ℂ)) (z + 1) / (z + 1) - 1 / z := by
  have hs : 1 < (z + 1).re := by simp [hz]
  have hs1 : z + 1 ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hzeta_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hzeta1_ne : riemannZeta₁ (z + 1) ≠ 0 := riemannZeta₁_ne_zero_of_one_le_re hs.le
  have hL : LSeries (fun n ↦ (Λ n : ℂ)) (z + 1) =
      -deriv riemannZeta (z + 1) / riemannZeta (z + 1) := by
    simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [hL, newmanH]
  have h1 := riemannZeta_eq_inv_sub_mul hs1
  have h2 := deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1
  simp only [add_sub_cancel_right] at h1 h2
  rw [h1, h2]
  field_simp [hz0, hz1, hzeta1_ne]
  ring

lemma psiErr_bound (t : ℝ) : ‖psiErr t‖ ≤ Real.log 4 + 5 := by
  rw [psiErr, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 0 ≤ Chebyshev.psi (Real.exp t) * Real.exp (-t) :=
    mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_nonneg _)
  have h2 : Chebyshev.psi (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
    have hpsi := Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t)
    calc Chebyshev.psi (Real.exp t) * Real.exp (-t)
        ≤ ((Real.log 4 + 4) * Real.exp t) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hpsi (Real.exp_nonneg _)
      _ = Real.log 4 + 4 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [abs_le]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  constructor <;> linarith

lemma measurable_psi : Measurable Chebyshev.psi := by
  have hmono : Monotone Chebyshev.psi := by
    intro a b hab
    unfold Chebyshev.psi
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab))
      (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  exact hmono.measurable

lemma measurable_psiErr : Measurable psiErr := by
  unfold psiErr
  exact Complex.measurable_ofReal.comp
    (((measurable_psi.comp Real.measurable_exp).mul
      (Real.measurable_exp.comp measurable_neg)).sub measurable_const)

lemma integral_exp_neg_mul_Ioi_complex {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = 1 / z := by
  have hz_ne : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Complex.exp (-z * (x : ℂ)) / z) (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-z)) t := h1.cexp
    have h3 : HasDerivAt (fun x : ℝ ↦ -Complex.exp (-z * (x : ℂ)) / z)
        (-(Complex.exp (-z * (t : ℂ)) * (-z)) / z) t := (h2.neg).div_const z
    exact h3.congr_deriv (by rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hz_ne])
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
    refine Integrable.mono' (g := fun t : ℝ ↦ Real.exp (-z.re * t)) ?_ ?_ ?_
    · exact (integrableOn_exp_mul_Ioi (by linarith) 0)
    · exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
  have htend : Tendsto (fun x : ℝ ↦ -Complex.exp (-z * (x : ℂ)) / z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ x : ℝ, ‖-Complex.exp (-z * (x : ℂ)) / z‖ = Real.exp (-z.re * x) / ‖z‖ := by
      intro x
      rw [norm_div, norm_neg, Complex.norm_exp]
      have hre : (-z * (x : ℂ)).re = -z.re * x := by simp
      rw [hre]
    simp_rw [hnorm]
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-z.re * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa using h1.div_const ‖z‖
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hval]
  simp [neg_div]

lemma psiErr_integrableOn_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ psiErr t * Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
  refine Integrable.mono' (g := fun t : ℝ ↦ (Real.log 4 + 5) * Real.exp (-z.re * t)) ?_ ?_ ?_
  · exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  · exact (measurable_psiErr.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (psiErr_bound t) (Real.exp_nonneg _)

lemma integral_psiErr_eq_newmanH {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), psiErr t * Complex.exp (-z * (t : ℂ)) = newmanH z := by
  rw [newmanH_eq_LSeries hz]
  have hs : 1 < (z + 1).re := by simp [hz]
  have hz1_ne : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
    filter_upwards with n
    have hsum : ∑ k ∈ Finset.Icc 1 n, Λ k = Chebyshev.psi n := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast]
      rfl
    rw [hsum, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) (r := 1) zero_le_one hs hO
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hLdiv : LSeries (fun n ↦ (Λ n : ℂ)) (z + 1) / (z + 1) =
      ∫ x in Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-((z + 1) + 1)) := by
    rw [hL, mul_div_cancel_left₀ _ hz1_ne]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    congr 1
    unfold Chebyshev.psi
    rw [Complex.ofReal_sum]
    rfl
  -- Change variables x = Real.exp t on Ioi 0
  have hsub : ∫ x in Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-((z + 1) + 1)) =
      ∫ t in Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * (Real.exp (-t) : ℂ) *
        Complex.exp (-z * (t : ℂ)) := by
    have himg : Real.exp '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
      ext x
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact Real.one_lt_exp_iff.mpr ht
      · intro hx
        refine ⟨Real.log x, Real.log_pos hx, Real.exp_log (zero_lt_one.trans hx)⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos t), Complex.real_smul]
    have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (-((z + 1) + 1)) =
        Complex.exp (-((z + 1) + 1) * (t : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
      rw [Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), mul_comm]
    rw [hcpow, Complex.ofReal_exp, Complex.ofReal_exp]
    have hexp : Complex.exp (t : ℂ) * Complex.exp (-((z + 1) + 1) * (t : ℂ)) =
        Complex.exp (-(t : ℂ)) * Complex.exp (-z * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hneg : (↑(-t) : ℂ) = -(t : ℂ) := by simp
    rw [hneg]
    calc Complex.exp (t : ℂ) * ((Chebyshev.psi (Real.exp t) : ℂ) *
            Complex.exp (-((z + 1) + 1) * (t : ℂ)))
        = (Chebyshev.psi (Real.exp t) : ℂ) *
            (Complex.exp (t : ℂ) * Complex.exp (-((z + 1) + 1) * (t : ℂ))) := by ring
      _ = (Chebyshev.psi (Real.exp t) : ℂ) *
            (Complex.exp (-(t : ℂ)) * Complex.exp (-z * (t : ℂ))) := by rw [hexp]
      _ = (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(t : ℂ)) *
            Complex.exp (-z * (t : ℂ)) := by ring
  rw [hLdiv, hsub, ← integral_exp_neg_mul_Ioi_complex hz]
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ (Chebyshev.psi (Real.exp t) : ℂ) * (Real.exp (-t) : ℂ) *
        Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
    have h1 := psiErr_integrableOn_Ioi hz
    have h2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
      refine Integrable.mono' (g := fun t : ℝ ↦ Real.exp (-z.re * t))
        (integrableOn_exp_mul_Ioi (by linarith) 0)
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Complex.norm_exp]; simp
    refine (h1.add h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, psiErr, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
    ring
  have hint2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
    refine Integrable.mono' (g := fun t : ℝ ↦ Real.exp (-z.re * t))
      (integrableOn_exp_mul_Ioi (by linarith) 0)
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_exp]; simp
  rw [← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  unfold psiErr
  push_cast
  ring

end Mo79879PNT


namespace Mo79879Newman

open Complex Real Set Filter MeasureTheory Topology

/-!
## Part 1: Primitive of a holomorphic function on a convex open set in ℂ
-/

lemma exists_primitive_of_convex {U : Set ℂ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  let F : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, f (z₀ + (t : ℂ) * (z - z₀)) * (z - z₀)
  refine ⟨F, fun z hz ↦ ?_⟩
  let seg : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * (z - z₀)
  have hseg_cont : Continuous seg := by fun_prop
  have hseg_sub : seg '' Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    have hmem : (1 - t) • z₀ + t • z ∈ U :=
      hU_conv hz₀ hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert hmem using 1
    simp only [seg, Complex.real_smul]
    push_cast
    ring
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    (isCompact_Icc.image hseg_cont).exists_thickening_subset_open hU_open hseg_sub
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := half_pos hρ_pos
  have hball_sub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Metric.closedBall z r,
      z₀ + (t : ℂ) * (w - z₀) ∈ U := by
    intro t ht w hw
    apply hρ_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨seg t, mem_image_of_mem seg ht, ?_⟩
    rw [dist_eq_norm]
    have hsub : z₀ + (t : ℂ) * (w - z₀) - seg t = (t : ℂ) * (w - z) := by
      simp only [seg]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hw' : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using hw
    calc t * ‖w - z‖ ≤ 1 * r := mul_le_mul ht.2 hw' (norm_nonneg _) zero_le_one
      _ = r := one_mul r
      _ < ρ := half_lt_self hρ_pos
  let φ : ℝ × ℂ → ℂ := fun p ↦ z₀ + (p.1 : ℂ) * (p.2 - z₀)
  have hφ_cont : Continuous φ := by fun_prop
  have hS_comp : IsCompact (φ '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r)) :=
    (isCompact_Icc.prod (isCompact_closedBall z r)).image hφ_cont
  have hS_sub : φ '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r) ⊆ U := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    exact hball_sub t ht w hw
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hdf_cont : ContinuousOn (deriv f) U := (hf.deriv hU_open).continuousOn
  obtain ⟨M₀, hM₀⟩ := (hS_comp.image_of_continuousOn (hf_cont.mono hS_sub)).isBounded.subset_closedBall 0
  obtain ⟨M₁, hM₁⟩ := (hS_comp.image_of_continuousOn (hdf_cont.mono hS_sub)).isBounded.subset_closedBall 0
  have hM₀' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Metric.closedBall z r,
      ‖f (z₀ + (t : ℂ) * (w - z₀))‖ ≤ M₀ := by
    intro t ht w hw
    have hpair : (t, w) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r := ⟨ht, hw⟩
    have hmem := hM₀ (mem_image_of_mem f (mem_image_of_mem φ hpair))
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hM₁' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Metric.closedBall z r,
      ‖deriv f (z₀ + (t : ℂ) * (w - z₀))‖ ≤ M₁ := by
    intro t ht w hw
    have hpair : (t, w) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r := ⟨ht, hw⟩
    have hmem := hM₁ (mem_image_of_mem (deriv f) (mem_image_of_mem φ hpair))
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁' 0 ⟨le_rfl, zero_le_one⟩ z (Metric.mem_closedBall_self hr_pos.le))
  let Fp : ℂ → ℝ → ℂ := fun w t ↦ f (z₀ + (t : ℂ) * (w - z₀)) * (w - z₀)
  let Fp' : ℂ → ℝ → ℂ := fun w t ↦
    deriv f (z₀ + (t : ℂ) * (w - z₀)) * (t : ℂ) * (w - z₀) + f (z₀ + (t : ℂ) * (w - z₀))
  let B : ℝ := M₁ * (‖z - z₀‖ + r) + M₀
  have hFp'_cont : ContinuousOn (Fp' z) (Icc 0 1) := by
    intro t ht
    have h1 : ContinuousAt (fun s : ℝ ↦ z₀ + (s : ℂ) * (z - z₀)) t := by fun_prop
    have hU_mem := hU_open.mem_nhds (hball_sub t ht z (Metric.mem_closedBall_self hr_pos.le))
    have h2 : ContinuousAt (deriv f) (z₀ + (t : ℂ) * (z - z₀)) := hdf_cont.continuousAt hU_mem
    have h3 : ContinuousAt f (z₀ + (t : ℂ) * (z - z₀)) := hf_cont.continuousAt hU_mem
    have h2' : ContinuousAt (fun s : ℝ ↦ deriv f (z₀ + (s : ℂ) * (z - z₀))) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ z₀ + (s : ℂ) * (z - z₀)) h2 h1
    have h3' : ContinuousAt (fun s : ℝ ↦ f (z₀ + (s : ℂ) * (z - z₀))) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ z₀ + (s : ℂ) * (z - z₀)) h3 h1
    exact (((h2'.mul Complex.continuous_ofReal.continuousAt).mul
      continuousAt_const).add h3').continuousWithinAt
  have hderiv_param : HasDerivAt F (∫ t in (0 : ℝ)..1, Fp' z t) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball z r) (bound := fun _ ↦ B)
      (Metric.ball_mem_nhds z hr_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hr_pos] with w hw
      have hcont : ContinuousOn (Fp w) (Icc 0 1) := by
        intro t ht
        have h1 : ContinuousAt (fun s : ℝ ↦ z₀ + (s : ℂ) * (w - z₀)) t := by fun_prop
        have h2 : ContinuousAt f (z₀ + (t : ℂ) * (w - z₀)) :=
          hf_cont.continuousAt (hU_open.mem_nhds (hball_sub t ht w (Metric.ball_subset_closedBall hw)))
        have h2' : ContinuousAt (fun s : ℝ ↦ f (z₀ + (s : ℂ) * (w - z₀))) t :=
          ContinuousAt.comp (f := fun s : ℝ ↦ z₀ + (s : ℂ) * (w - z₀)) h2 h1
        exact (h2'.mul continuousAt_const).continuousWithinAt
      exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · have hcont : ContinuousOn (Fp z) (Icc 0 1) := by
        intro t ht
        have h1 : ContinuousAt (fun s : ℝ ↦ z₀ + (s : ℂ) * (z - z₀)) t := by fun_prop
        have h2 : ContinuousAt f (z₀ + (t : ℂ) * (z - z₀)) :=
          hf_cont.continuousAt (hU_open.mem_nhds (hball_sub t ht z (Metric.mem_closedBall_self hr_pos.le)))
        have h2' : ContinuousAt (fun s : ℝ ↦ f (z₀ + (s : ℂ) * (z - z₀))) t :=
          ContinuousAt.comp (f := fun s : ℝ ↦ z₀ + (s : ℂ) * (z - z₀)) h2 h1
        exact (h2'.mul continuousAt_const).continuousWithinAt
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    · exact (hFp'_cont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun t ht w hw ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hw' : w ∈ Metric.closedBall z r := Metric.ball_subset_closedBall hw
      have hwz : ‖w - z₀‖ ≤ ‖z - z₀‖ + r := by
        calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
          _ ≤ r + ‖z - z₀‖ := by gcongr; simpa [dist_eq_norm] using hw'
          _ = ‖z - z₀‖ + r := add_comm _ _
      calc ‖Fp' w t‖
          ≤ ‖deriv f (z₀ + (t : ℂ) * (w - z₀)) * (t : ℂ) * (w - z₀)‖ +
              ‖f (z₀ + (t : ℂ) * (w - z₀))‖ := norm_add_le _ _
        _ = ‖deriv f (z₀ + (t : ℂ) * (w - z₀))‖ * ‖(t : ℂ)‖ * ‖w - z₀‖ +
              ‖f (z₀ + (t : ℂ) * (w - z₀))‖ := by rw [norm_mul, norm_mul]
        _ ≤ M₁ * 1 * (‖z - z₀‖ + r) + M₀ := by
            have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]; exact ht'.2
            have hmul1 : ‖deriv f (z₀ + (t : ℂ) * (w - z₀))‖ * ‖(t : ℂ)‖ ≤ M₁ * 1 :=
              mul_le_mul (hM₁' t ht' w hw') ht_norm (norm_nonneg _) hM₁_nn
            have hmul2 : ‖deriv f (z₀ + (t : ℂ) * (w - z₀))‖ * ‖(t : ℂ)‖ * ‖w - z₀‖ ≤
                M₁ * 1 * (‖z - z₀‖ + r) :=
              mul_le_mul hmul1 hwz (norm_nonneg _) (by positivity)
            exact add_le_add hmul2 (hM₀' t ht' w hw')
        _ = B := by simp only [B, mul_one]
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun t ht w hw ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hU_mem := hU_open.mem_nhds (hball_sub t ht' w (Metric.ball_subset_closedBall hw))
      have hf_diff : HasDerivAt f (deriv f (z₀ + (t : ℂ) * (w - z₀))) (z₀ + (t : ℂ) * (w - z₀)) :=
        (hf.differentiableAt hU_mem).hasDerivAt
      have hlin : HasDerivAt (fun u : ℂ ↦ z₀ + (t : ℂ) * (u - z₀)) (t : ℂ) w := by
        simpa using ((hasDerivAt_id w).sub_const z₀).const_mul (t : ℂ) |>.const_add z₀
      have hcomp := hf_diff.comp w hlin
      have hsub : HasDerivAt (fun u : ℂ ↦ u - z₀) 1 w := (hasDerivAt_id w).sub_const z₀
      exact (hcomp.mul hsub).congr_deriv (by simp only [Fp', Function.comp_apply]; ring)
  have hftc : ∫ t in (0 : ℝ)..1, Fp' z t = f z := by
    let g : ℝ → ℂ := fun t ↦ (t : ℂ) * f (z₀ + (t : ℂ) * (z - z₀))
    have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (Fp' z t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hU_mem := hU_open.mem_nhds (hball_sub t ht z (Metric.mem_closedBall_self hr_pos.le))
      have hf_diff : HasDerivAt f (deriv f (z₀ + (t : ℂ) * (z - z₀))) (z₀ + (t : ℂ) * (z - z₀)) :=
        (hf.differentiableAt hU_mem).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ z₀ + (s : ℂ) * (z - z₀)) (z - z₀) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.mul_const (z - z₀)).const_add z₀
        exact h2.congr_deriv (one_mul _)
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (z₀ + (s : ℂ) * (z - z₀)))
          ((z - z₀) * deriv f (z₀ + (t : ℂ) * (z - z₀))) t := by
        have h1 := hf_diff.scomp t hlin
        exact h1.congr_deriv (smul_eq_mul _ _)
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      exact (hid.mul hcomp).congr_deriv (by simp only [Fp']; ring)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      (hFp'_cont.intervalIntegrable_of_Icc zero_le_one)
    simpa [g] using hval
  rwa [hftc] at hderiv_param

lemma integral_path_of_hasDerivAt {U : Set ℂ} {F f : ℂ → ℂ} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z)
    (hf_cont : ContinuousOn f U)
    (hγ_mem : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hγ_deriv : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (uIcc a b)) :
    ∫ t in a..b, f (γ t) * γ' t = F (γ b) - F (γ a) := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ F (γ s)) (f (γ t) * γ' t) t := by
    intro t ht
    have h1 := (hF (γ t) (hγ_mem t ht)).scomp t (hγ_deriv t ht)
    exact h1.congr_deriv (by rw [smul_eq_mul, mul_comm])
  have hγ_cont : ContinuousOn γ (uIcc a b) :=
    fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t ↦ f (γ t) * γ' t) volume a b := by
    have hcont : ContinuousOn (fun t ↦ f (γ t) * γ' t) (uIcc a b) :=
      (hf_cont.comp hγ_cont (fun t ht ↦ hγ_mem t ht)).mul hγ'_cont
    exact hcont.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-!
## Part 2: Finite Laplace transform g_T and truncated circle contour
-/

lemma differentiable_laplaceTrunc {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : Measurable f) (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) := by
  intro z
  let Fp : ℂ → ℝ → ℂ := fun w t ↦ f t * Complex.exp (-w * (t : ℂ))
  let Fp' : ℂ → ℝ → ℂ := fun w t ↦ f t * (-(t : ℂ) * Complex.exp (-w * (t : ℂ)))
  let B : ℝ := M * T * Real.exp ((‖z‖ + 1) * T)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Fp) (F' := Fp') (s := Metric.ball z 1) (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds z zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    exact (hf_meas.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Integrable.mono' (g := fun _ : ℝ ↦ M * Real.exp (‖z‖ * T))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · exact (hf_meas.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ ‖z‖ * T := by
        have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [h1]
        have h2 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
        calc -z.re * t ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right h2 ht.1.le
          _ ≤ ‖z‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z)
      exact mul_le_mul (hf_bound t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hM
  · exact (hf_meas.mul ((Complex.continuous_ofReal.neg).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht w hw ↦ ?_
    rw [Set.uIoc_of_le hT] at ht
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + ‖z‖ := by gcongr; exact le_of_lt (by simpa [dist_eq_norm] using hw)
        _ = ‖z‖ + 1 := add_comm _ _
    have hre : (-w * (t : ℂ)).re ≤ (‖z‖ + 1) * T := by
      have h1 : (-w * (t : ℂ)).re = -w.re * t := by simp
      rw [h1]
      have h2 : -w.re ≤ ‖w‖ := (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)
      calc -w.re * t ≤ ‖w‖ * t := mul_le_mul_of_nonneg_right h2 ht.1.le
        _ ≤ (‖z‖ + 1) * T := mul_le_mul hw' ht.2 ht.1.le (by positivity)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      Complex.norm_exp]
    have h1 : ‖f t‖ * t ≤ M * T := mul_le_mul (hf_bound t ht.1.le) ht.2 ht.1.le hM
    calc ‖f t‖ * (t * Real.exp (-w * (t : ℂ)).re)
        = (‖f t‖ * t) * Real.exp (-w * (t : ℂ)).re := by ring
      _ ≤ (M * T) * Real.exp ((‖z‖ + 1) * T) :=
        mul_le_mul h1 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (mul_nonneg hM hT)
      _ = B := rfl
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t _ w _ ↦ ?_
    have h1 : HasDerivAt (fun u : ℂ ↦ -u * (t : ℂ)) (-(t : ℂ)) w := by
      simpa using (hasDerivAt_id w).neg.mul_const (t : ℂ)
    have h2 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u * (t : ℂ)))
        (Complex.exp (-w * (t : ℂ)) * (-(t : ℂ))) w := h1.cexp
    exact (h2.const_mul (f t)).congr_deriv (by simp only [Fp']; ring)

lemma norm_laplaceTrunc_le {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖ ≤
      M * Real.exp (-T * z.re) / (-z.re) := by
  have hpos : 0 < -z.re := neg_pos.mpr hz
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ M * Real.exp (-z.re * t)) volume 0 T :=
    (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have hle : ‖∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖ ≤
      ∫ t in (0 : ℝ)..T, M * Real.exp (-z.re * t) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT ?_ hint_g
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bound t ht.1.le) (Real.exp_nonneg _)
  have heval : ∫ t in (0 : ℝ)..T, M * Real.exp (-z.re * t) =
      M * (Real.exp (-z.re * T) - 1) / (-z.re) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ ↦ M * Real.exp (-z.re * x) / (-z.re)) (M * Real.exp (-z.re * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -z.re * x) (-z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (-z.re)
      have h2 : HasDerivAt (fun x : ℝ ↦ M * Real.exp (-z.re * x) / (-z.re))
          (M * (Real.exp (-z.re * t) * -z.re) / (-z.re)) t :=
        ((h1.exp).const_mul M).div_const (-z.re)
      exact h2.congr_deriv (by rw [← mul_assoc, mul_div_cancel_right₀ _ hpos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    simp only [mul_zero, Real.exp_zero]
    ring
  calc ‖∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ M * (Real.exp (-z.re * T) - 1) / (-z.re) := hle.trans_eq heval
    _ ≤ M * Real.exp (-T * z.re) / (-z.re) := by
      have h1 : Real.exp (-z.re * T) - 1 ≤ Real.exp (-T * z.re) := by
        have heq : -z.re * T = -T * z.re := by ring
        rw [heq]; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM) hpos.le

lemma norm_laplaceTail_le {f : ℝ → ℂ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) -
      (∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ ≤
      M * Real.exp (-T * z.re) / z.re := by
  have hint_all : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
    refine Integrable.mono' (g := fun t : ℝ ↦ M * Real.exp (-z.re * t))
      ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul M)
      (hf_meas.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bound t ht.le) (Real.exp_nonneg _)
  have hunion : Ioc (0 : ℝ) T ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi hT
  have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Ioc_disjoint_Ioi_same
  have hsplit : (∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) -
      (∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) =
      ∫ t in Ioi T, f t * Complex.exp (-z * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le hT, ← hunion,
      setIntegral_union hdisj measurableSet_Ioi
        (hint_all.mono_set (hunion ▸ subset_union_left))
        (hint_all.mono_set (hunion ▸ subset_union_right))]
    ring
  rw [hsplit]
  have hint_g : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-z.re * t)) (Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (by linarith) T).const_mul M
  have hnorm_le : ‖∫ t in Ioi T, f t * Complex.exp (-z * (t : ℂ))‖ ≤
      ∫ t in Ioi T, M * Real.exp (-z.re * t) := by
    calc ‖∫ t in Ioi T, f t * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t in Ioi T, ‖f t * Complex.exp (-z * (t : ℂ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, M * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on (hint_all.mono_set (Ioi_subset_Ioi hT)).norm hint_g
          measurableSet_Ioi fun t ht ↦ ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bound t (hT.trans ht.le)) (Real.exp_nonneg _)
  have heval : ∫ t in Ioi T, M * Real.exp (-z.re * t) = M * Real.exp (-T * z.re) / z.re := by
    have hderiv : ∀ t ∈ Ici T,
        HasDerivAt (fun x : ℝ ↦ -M * Real.exp (-z.re * x) / z.re) (M * Real.exp (-z.re * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -z.re * x) (-z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (-z.re)
      have h2 : HasDerivAt (fun x : ℝ ↦ -M * Real.exp (-z.re * x) / z.re)
          (-M * (Real.exp (-z.re * t) * -z.re) / z.re) t :=
        ((h1.exp).const_mul (-M)).div_const z.re
      exact h2.congr_deriv (by
        have h : -M * (Real.exp (-z.re * t) * -z.re) = (M * Real.exp (-z.re * t)) * z.re := by ring
        rw [h, mul_div_cancel_right₀ _ hz.ne'])
    have htend : Tendsto (fun x : ℝ ↦ -M * Real.exp (-z.re * x) / z.re) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-z.re * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using (h1.const_mul (-M)).div_const z.re
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_g htend]
    have heq : -z.re * T = -T * z.re := by ring
    rw [heq]; ring
  exact hnorm_le.trans_eq heval

/-!
## Part 3: The truncated circle contour identity and Newman's Tauberian theorem
-/

lemma contour_inv_eq_two_pi_I {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R) :
    let α := Real.arccos (-δ / R)
    let Y := R * Real.sin α
    (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I))) * (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I))) +
    (∫ θ in (Real.pi / 2)..α,
        (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I))) * (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I))) +
    (∫ y in Y..(-Y), (1 / (-(δ : ℂ) + (y : ℂ) * I)) * I) +
    (∫ θ in (-α)..(-Real.pi / 2),
        (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I))) * (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I))) =
    2 * Real.pi * I := by
  intro α Y
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsimp : ∀ θ : ℝ,
      (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I))) * (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I)) = I := by
    intro θ
    have hexp : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hRne, hexp]
  simp_rw [hsimp, intervalIntegral.integral_const, Complex.real_smul]
  -- Evaluate the vertical segment integral using log(δ - y * I)
  have hRatio_gt : -1 < -δ / R := by rw [lt_div_iff₀ hR]; linarith
  have hRatio_lt : -δ / R < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hδ) hR
  have hα_gt : Real.pi / 2 < α := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos hRatio_gt.le hRatio_lt zero_le_one
  have hα_lt : α < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl hRatio_gt (hRatio_lt.le.trans zero_le_one)
  have hcosα : Real.cos α = -δ / R := Real.cos_arccos hRatio_gt.le (hRatio_lt.le.trans zero_le_one)
  have hRcosα : R * Real.cos α = -δ := by rw [hcosα]; field_simp [hR.ne']
  have hseg : ∫ y in Y..(-Y), (1 / (-(δ : ℂ) + (y : ℂ) * I)) * I =
      2 * ((Real.pi - α : ℝ) : ℂ) * I := by
    let F : ℝ → ℂ := fun y ↦ Complex.log ((δ : ℂ) - (y : ℂ) * I)
    have hF_deriv : ∀ y ∈ uIcc Y (-Y), HasDerivAt F ((1 / (-(δ : ℂ) + (y : ℂ) * I)) * I) y := by
      intro y _
      have hlin : HasDerivAt (fun x : ℝ ↦ (δ : ℂ) - (x : ℂ) * I) (-I) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I |>.const_sub (δ : ℂ)
      have hslit : (δ : ℂ) - (y : ℂ) * I ∈ Complex.slitPlane := by
        left; simp [hδ]
      have hlog := Complex.hasDerivAt_log hslit
      have hcomp : HasDerivAt F (-I * ((δ : ℂ) - (y : ℂ) * I)⁻¹) y := by
        simpa [F, Function.comp_def, smul_eq_mul] using hlog.scomp y hlin
      convert hcomp using 1
      have hne1 : -(δ : ℂ) + (y : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hne2 : (δ : ℂ) - (y : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hneg : -(δ : ℂ) + (y : ℂ) * I = -((δ : ℂ) - (y : ℂ) * I) := by ring
      rw [hneg]
      field_simp [hne2]
    have hint : IntervalIntegrable (fun y : ℝ ↦ (1 / (-(δ : ℂ) + (y : ℂ) * I)) * I) volume Y (-Y) := by
      refine ContinuousOn.intervalIntegrable fun y _ ↦ ?_
      have hne : -(δ : ℂ) + (y : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact (((continuousAt_const.div
        (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)) hne).mul
        continuousAt_const)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    have hplus : (δ : ℂ) - ((-Y : ℝ) : ℂ) * I =
        Complex.exp ((Real.log R : ℂ) + ((Real.pi - α : ℝ) : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
        Complex.ofReal_neg, Complex.ofReal_neg]
      have hRcosC : (R : ℂ) * (Real.cos α : ℂ) = -(δ : ℂ) := by exact_mod_cast hRcosα
      have hYC : (Y : ℂ) = (R : ℂ) * (Real.sin α : ℂ) := by simp [Y]
      rw [hYC]
      linear_combination hRcosC
    have hminus : (δ : ℂ) - (Y : ℂ) * I =
        Complex.exp ((Real.log R : ℂ) + ((-(Real.pi - α) : ℝ) : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.cos_pi_sub,
        Real.sin_neg, Real.sin_pi_sub, Complex.ofReal_neg, Complex.ofReal_neg]
      have hRcosC : (R : ℂ) * (Real.cos α : ℂ) = -(δ : ℂ) := by exact_mod_cast hRcosα
      have hYC : (Y : ℂ) = (R : ℂ) * (Real.sin α : ℂ) := by simp [Y]
      rw [hYC]
      linear_combination hRcosC
    simp only [F]
    rw [hplus, hminus]
    rw [Complex.log_exp (by simp; linarith) (by simp; linarith)]
    rw [Complex.log_exp (by simp; linarith) (by simp; linarith)]
    push_cast
    ring
  rw [hseg]
  push_cast
  ring

lemma kernel_on_circle (R : ℝ) (hR : 0 < R) (θ : ℝ) :
    (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / ((R : ℂ) ^ 2)) *
      (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I)) =
    2 * (Real.cos θ : ℂ) * I * Complex.exp ((θ : ℂ) * I) := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hexp : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hcos : 2 * (Real.cos θ : ℂ) = Complex.exp ((θ : ℂ) * I) + Complex.exp (-((θ : ℂ) * I)) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    ring
  have hprod : Complex.exp (-((θ : ℂ) * I)) * Complex.exp ((θ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hsq : Complex.exp ((θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) =
      Complex.exp ((θ : ℂ) * I) ^ 2 := by ring
  calc (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) +
          ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / ((R : ℂ) ^ 2)) *
        (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I))
      = I * (1 + Complex.exp ((θ : ℂ) * I) ^ 2) := by field_simp [hRne, hexp]
    _ = I * (Complex.exp (-((θ : ℂ) * I)) * Complex.exp ((θ : ℂ) * I) +
          Complex.exp ((θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I)) := by rw [hprod, hsq]
    _ = (Complex.exp ((θ : ℂ) * I) + Complex.exp (-((θ : ℂ) * I))) * I *
          Complex.exp ((θ : ℂ) * I) := by ring
    _ = 2 * (Real.cos θ : ℂ) * I * Complex.exp ((θ : ℂ) * I) := by rw [← hcos]

lemma exists_convex_domain_newman {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U) {R : ℝ} (hR : 0 < R) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < R ∧ 0 < η ∧
      Metric.ball (0 : ℂ) (R + η) ∩ {z : ℂ | -δ - η < z.re} ⊆ U := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re}
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hS_sub : S ⊆ U := fun z hz ↦ hU_sub hz.2
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hS_comp.exists_thickening_subset_open hU_open hS_sub
  let δ := min (ρ / 4) (R / 2)
  let η := min (ρ / 4) (R / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt : δ < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  refine ⟨δ, η, hδ_pos, hδ_lt, hη_pos, fun z hz ↦ ?_⟩
  apply hρ_sub
  rw [Metric.mem_thickening_iff]
  have hz_ball : ‖z‖ < R + η := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
  have hz_re : -δ - η < z.re := hz.2
  let z₁ : ℂ := ⟨max 0 z.re, z.im⟩
  have hz₁_re : 0 ≤ z₁.re := le_max_left 0 z.re
  have hdist1 : ‖z - z₁‖ < ρ / 2 := by
    have hre : (z - z₁).re = min 0 z.re := by
      simp only [Complex.sub_re, z₁]
      rcases le_total 0 z.re with h | h <;> simp [h]
    have him : (z - z₁).im = 0 := by simp [z₁]
    have hcz : z - z₁ = ((min 0 z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hre, him]
    have hnorm : ‖z - z₁‖ = |min 0 z.re| := by
      rw [hcz, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, abs_of_nonpos (min_le_left 0 z.re)]
    have hneg : -min 0 z.re ≤ δ + η := by
      rcases le_total 0 z.re with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hsum : δ + η ≤ ρ / 2 := by
      have h1 : δ ≤ ρ / 4 := min_le_left _ _
      have h2 : η ≤ ρ / 4 := min_le_left _ _
      linarith
    rcases le_total 0 z.re with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have h1 : -z.re < δ + η := by linarith
      linarith
  have hz₁_norm : ‖z₁‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [z₁]
    have hsq : max 0 z.re * max 0 z.re ≤ z.re * z.re := by
      rcases le_total 0 z.re with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, zero_mul]; exact mul_self_nonneg z.re
    linarith
  by_cases hle : ‖z₁‖ ≤ R
  · refine ⟨z₁, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hz₁_re⟩, ?_⟩
    rw [dist_eq_norm]
    linarith
  · push Not at hle
    have hz₁_pos : 0 < ‖z₁‖ := hR.trans hle
    let w : ℂ := ((R / ‖z₁‖ : ℝ) : ℂ) * z₁
    have hw_norm : ‖w‖ = R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR hz₁_pos),
        div_mul_cancel₀ _ hz₁_pos.ne']
    have hw_re : 0 ≤ w.re := by
      simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (div_nonneg hR.le hz₁_pos.le) hz₁_re
    have hdist2 : ‖z₁ - w‖ < ρ / 4 := by
      have hsub : z₁ - w = (((‖z₁‖ - R) / ‖z₁‖ : ℝ) : ℂ) * z₁ := by
        simp only [w]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz₁_pos.ne']
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (sub_pos.mpr hle) hz₁_pos), div_mul_cancel₀ _ hz₁_pos.ne']
      have hη_le : η ≤ ρ / 4 := min_le_left _ _
      linarith
    refine ⟨w, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm.le, hw_re⟩, ?_⟩
    rw [dist_eq_norm]
    calc ‖z - w‖ = ‖(z - z₁) + (z₁ - w)‖ := by ring_nf
      _ ≤ ‖z - z₁‖ + ‖z₁ - w‖ := norm_add_le _ _
      _ < ρ / 2 + ρ / 4 := add_lt_add hdist1 hdist2
      _ < ρ := by linarith

/-- Elementary exponential decay bound on an arc `θ ∈ [a, b]` where `cos θ < 0` on `(a, b]`
    (or `[a, b)`), avoiding Dominated Convergence boilerplate. -/
lemma tendsto_arc_exp_decay {g : ℝ → ℂ} {R a b : ℝ} (hR : 0 < R) (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b))
    (hcos_nonpos : ∀ θ ∈ Icc a b, Real.cos θ ≤ 0)
    (hcos_neg : ∀ θ ∈ Ioo a b, Real.cos θ < 0) :
    Tendsto (fun T : ℝ ↦ ∫ θ in a..b, g θ * Complex.exp ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hg_cont).isBounded.subset_closedBall 0
  have hB' : ∀ θ ∈ Icc a b, ‖g θ‖ ≤ B := fun θ hθ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hB (mem_image_of_mem g hθ)
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB' a ⟨le_rfl, hab.le⟩)
  let B' := B + 1
  have hB'_pos : 0 < B' := by linarith
  -- Choose small buffer η_cut at both ends of [a, b]
  let η := min ((b - a) / 4) (ε / (4 * B'))
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε (by linarith))
  have ha1 : a + η < b - η := by
    have h1 : η ≤ (b - a) / 4 := min_le_left _ _
    linarith
  have hmid_sub : Icc (a + η) (b - η) ⊆ Ioo a b := fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hmid_ne : (Icc (a + η) (b - η)).Nonempty := ⟨a + η, left_mem_Icc.mpr ha1.le⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hmid_ne Real.continuous_cos.continuousOn
  have hc_pos : 0 < -Real.cos θ₀ := neg_pos.mpr (hcos_neg θ₀ (hmid_sub hθ₀_mem))
  have hT_tend : Tendsto (fun T : ℝ ↦ B' * Real.exp (-T * (R * (-Real.cos θ₀))) * (b - a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ Real.exp (-(R * (-Real.cos θ₀)) * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id)
    have h2 : (fun T : ℝ ↦ B' * Real.exp (-T * (R * (-Real.cos θ₀))) * (b - a)) =
        (fun T : ℝ ↦ B' * Real.exp (-(R * (-Real.cos θ₀)) * T) * (b - a)) := by
      ext T; congr 3; ring
    rw [h2]
    simpa using (h1.const_mul B').mul_const (b - a)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hT_tend) (ε / 2) (half_pos hε)
  refine ⟨max T₀ 0, fun T hT ↦ ?_⟩
  have hT_ge : T₀ ≤ T := (le_max_left T₀ 0).trans hT
  have hT_nn : 0 ≤ T := (le_max_right T₀ 0).trans hT
  rw [dist_zero_right]
  let integrand : ℝ → ℂ := fun θ ↦ g θ * Complex.exp ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * I)))
  have hint_cont : ContinuousOn integrand (Icc a b) :=
    hg_cont.mul (by fun_prop)
  have hnorm_exp : ∀ θ : ℝ, ‖Complex.exp ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * I)))‖ =
      Real.exp (T * R * Real.cos θ) := by
    intro θ
    rw [Complex.norm_exp]
    have hre : ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))).re = T * R * Real.cos θ := by
      rw [Complex.exp_mul_I]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      ring
    rw [hre]
  have hsplit1 : ∫ θ in a..b, integrand θ =
      (∫ θ in a..(a + η), integrand θ) + (∫ θ in (a + η)..(b - η), integrand θ) +
      (∫ θ in (b - η)..b, integrand θ) := by
    have h1 : IntervalIntegrable integrand volume a (a + η) :=
      (hint_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have h2 : IntervalIntegrable integrand volume (a + η) (b - η) :=
      (hint_cont.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc ha1.le
    have h3 : IntervalIntegrable integrand volume (b - η) b :=
      (hint_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  have hbound_left : ‖∫ θ in a..(a + η), integrand θ‖ ≤ B' * η := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B') (a := a) (b := a + η)
      (f := integrand) (fun θ hθ ↦ ?_)
    · simpa [abs_of_pos hη_pos] using h
    · rw [Set.uIoc_of_le (by linarith)] at hθ
      have hθ' : θ ∈ Icc a b := ⟨hθ.1.le, hθ.2.trans (by linarith)⟩
      rw [norm_mul, hnorm_exp]
      have hexp1 : Real.exp (T * R * Real.cos θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hT_nn hR.le) (hcos_nonpos θ hθ'))
      calc ‖g θ‖ * Real.exp (T * R * Real.cos θ) ≤ B * 1 :=
            mul_le_mul (hB' θ hθ') hexp1 (Real.exp_nonneg _) hB_nn
        _ ≤ B' := by linarith
  have hbound_right : ‖∫ θ in (b - η)..b, integrand θ‖ ≤ B' * η := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B') (a := b - η) (b := b)
      (f := integrand) (fun θ hθ ↦ ?_)
    · simpa [abs_of_pos hη_pos] using h
    · rw [Set.uIoc_of_le (by linarith)] at hθ
      have hθ' : θ ∈ Icc a b := ⟨(by linarith : a ≤ b - η).trans hθ.1.le, hθ.2⟩
      rw [norm_mul, hnorm_exp]
      have hexp1 : Real.exp (T * R * Real.cos θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hT_nn hR.le) (hcos_nonpos θ hθ'))
      calc ‖g θ‖ * Real.exp (T * R * Real.cos θ) ≤ B * 1 :=
            mul_le_mul (hB' θ hθ') hexp1 (Real.exp_nonneg _) hB_nn
        _ ≤ B' := by linarith
  have hbound_mid : ‖∫ θ in (a + η)..(b - η), integrand θ‖ < ε / 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := B' * Real.exp (-T * (R * (-Real.cos θ₀)))) (a := a + η) (b := b - η)
      (f := integrand) (fun θ hθ ↦ ?_)
    · have hlen : |(b - η) - (a + η)| ≤ b - a := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hlt := hT₀ T hT_ge
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
      calc ‖∫ θ in (a + η)..(b - η), integrand θ‖
          ≤ B' * Real.exp (-T * (R * (-Real.cos θ₀))) * |(b - η) - (a + η)| := h
        _ ≤ B' * Real.exp (-T * (R * (-Real.cos θ₀))) * (b - a) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
        _ < ε / 2 := hlt
    · rw [Set.uIoc_of_le ha1.le] at hθ
      have hθ_mid : θ ∈ Icc (a + η) (b - η) := Ioc_subset_Icc_self hθ
      have hθ_ab : θ ∈ Icc a b :=
        ⟨(by linarith : a ≤ a + η).trans hθ_mid.1, hθ_mid.2.trans (by linarith : b - η ≤ b)⟩
      rw [norm_mul, hnorm_exp]
      have hcos_le : Real.cos θ ≤ Real.cos θ₀ := hθ₀_max hθ_mid
      have hexp_le : Real.exp (T * R * Real.cos θ) ≤ Real.exp (-T * (R * (-Real.cos θ₀))) := by
        apply Real.exp_le_exp.mpr
        have heq : -T * (R * (-Real.cos θ₀)) = T * R * Real.cos θ₀ := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hcos_le (mul_nonneg hT_nn hR.le)
      exact mul_le_mul ((hB' θ hθ_ab).trans (by linarith)) hexp_le (Real.exp_nonneg _) hB'_pos.le
  rw [hsplit1]
  have hη_eps : B' * η ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * B') := min_le_right _ _
    calc B' * η ≤ B' * (ε / (4 * B')) := mul_le_mul_of_nonneg_left h1 hB'_pos.le
      _ = ε / 4 := by field_simp [hB'_pos.ne']
  calc ‖(∫ θ in a..(a + η), integrand θ) + (∫ θ in (a + η)..(b - η), integrand θ) +
          (∫ θ in (b - η)..b, integrand θ)‖
      ≤ ‖(∫ θ in a..(a + η), integrand θ) + (∫ θ in (a + η)..(b - η), integrand θ)‖ +
          ‖∫ θ in (b - η)..b, integrand θ‖ := norm_add_le _ _
    _ ≤ ‖∫ θ in a..(a + η), integrand θ‖ + ‖∫ θ in (a + η)..(b - η), integrand θ‖ +
          ‖∫ θ in (b - η)..b, integrand θ‖ := by gcongr; exact norm_add_le _ _
    _ < B' * η + ε / 2 + B' * η := by linarith
    _ ≤ ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

/-- Newman's Analytic (Tauberian) Theorem: if `f` is bounded on `[0, ∞)` and its Laplace
    transform extends holomorphically to an open neighborhood of `{Re(z) ≥ 0}`, then
    `∫_0^T f(t) dt → H(0)` as `T → ∞`. -/
theorem newman_tauberian {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : Measurable f) (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M)
    {H : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hH_diff : DifferentiableOn ℂ H U)
    (hH_eq : ∀ z : ℂ, 0 < z.re → H z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (H 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose R > 0 large enough that 2 * M / R < ε / 2
  let R : ℝ := max 1 (4 * (M + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2MR : 2 * M / R < ε / 2 := by
    have h1 : 4 * (M + 1) / ε ≤ R := le_max_right _ _
    have h2 : 4 * M < 4 * (M + 1) := by linarith
    have h3 : 4 * M / ε < R := lt_of_lt_of_le (div_lt_div_of_pos_right h2 hε) h1
    rw [div_lt_iff₀ hε] at h3
    rw [div_lt_iff₀ hR_pos]
    linarith
  obtain ⟨δ, η, hδ_pos, hδR, hη_pos, hV_sub⟩ := exists_convex_domain_newman hU_open hU_sub hR_pos
  let V : Set ℂ := Metric.ball (0 : ℂ) (R + η) ∩ {z : ℂ | -δ - η < z.re}
  have hV_open : IsOpen V :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hV_conv : Convex ℝ V :=
    (convex_ball (0 : ℂ) (R + η)).inter (convex_halfSpace_re_gt (-δ - η))
  have h0V : (0 : ℂ) ∈ V := ⟨Metric.mem_ball_self (by linarith), by simp; linarith⟩
  let α : ℝ := Real.arccos (-δ / R)
  let Y : ℝ := R * Real.sin α
  have hRatio_gt : -1 < -δ / R := by rw [lt_div_iff₀ hR_pos]; linarith
  have hRatio_lt : -δ / R < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hδ_pos) hR_pos
  have hα_gt : Real.pi / 2 < α := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos hRatio_gt.le hRatio_lt zero_le_one
  have hα_lt : α < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl hRatio_gt (hRatio_lt.le.trans zero_le_one)
  have hcosα : Real.cos α = -δ / R := Real.cos_arccos hRatio_gt.le (hRatio_lt.le.trans zero_le_one)
  have hRcosα : R * Real.cos α = -δ := by rw [hcosα]; field_simp [hR_pos.ne']
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hα_lt
  have hY_pos : 0 < Y := mul_pos hR_pos hsinα_pos
  -- Parametrizations of contour pieces
  let circ : ℝ → ℂ := fun θ ↦ (R : ℂ) * Complex.exp ((θ : ℂ) * I)
  let circ' : ℝ → ℂ := fun θ ↦ I * (R : ℂ) * Complex.exp ((θ : ℂ) * I)
  have hcirc_deriv : ∀ θ : ℝ, HasDerivAt circ (circ' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
    exact ((h1.cexp).const_mul (R : ℂ)).congr_deriv (by simp only [circ']; ring)
  have hcirc_norm : ∀ θ : ℝ, ‖circ θ‖ = R := by
    intro θ
    dsimp only [circ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcirc_re : ∀ θ : ℝ, (circ θ).re = R * Real.cos θ := by
    intro θ
    simp only [circ, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, Complex.sin_ofReal_im, mul_one, add_zero]
  have hcirc_α : circ α = -(δ : ℂ) + (Y : ℂ) * I := by
    simp only [circ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hRcosC : (R : ℂ) * (Real.cos α : ℂ) = -(δ : ℂ) := by exact_mod_cast hRcosα
    have hYC : (Y : ℂ) = (R : ℂ) * (Real.sin α : ℂ) := by simp [Y]
    rw [hYC]; linear_combination hRcosC
  have hcirc_neg_α : circ (-α) = -(δ : ℂ) + ((-Y : ℝ) : ℂ) * I := by
    simp only [circ]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, Complex.ofReal_neg]
    have hRcosC : (R : ℂ) * (Real.cos α : ℂ) = -(δ : ℂ) := by exact_mod_cast hRcosα
    have hYC : (Y : ℂ) = (R : ℂ) * (Real.sin α : ℂ) := by simp [Y]
    rw [hYC]; linear_combination hRcosC
  have hcirc_two_pi_sub : circ (2 * Real.pi - α) = circ (-α) := by
    simp only [circ]
    congr 1
    have h : ((2 * Real.pi - α : ℝ) : ℂ) * I = ((-α : ℝ) : ℂ) * I + (2 * Real.pi : ℂ) * I := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- Check contour points lie in V
  have hcirc_mem_V : ∀ θ ∈ Icc (-α) α, circ θ ∈ V := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, hcirc_norm]; linarith
    · change -δ - η < (circ θ).re
      rw [hcirc_re]
      have hcos_ge : Real.cos α ≤ Real.cos θ := by
        rcases le_total 0 θ with h0 | h0
        · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 hα_lt.le hθ.2
        · rw [← Real.cos_neg θ]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h0) hα_lt.le (by linarith [hθ.1])
      have : -δ ≤ R * Real.cos θ := by rw [← hRcosα]; exact mul_le_mul_of_nonneg_left hcos_ge hR_pos.le
      linarith
  have hseg_mem_V : ∀ y ∈ uIcc Y (-Y), -(δ : ℂ) + (y : ℂ) * I ∈ V := by
    intro y hy
    rw [Set.uIcc_of_ge (by linarith : -Y ≤ Y)] at hy
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      have hsq : ‖-(δ : ℂ) + (y : ℂ) * I‖ ^ 2 = δ ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hy_sq : y ^ 2 ≤ Y ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hY_pos]; exact abs_le.mpr hy)
      have hRY : δ ^ 2 + Y ^ 2 = R ^ 2 := by
        have h1 : δ ^ 2 = R ^ 2 * Real.cos α ^ 2 := by
          have : (-δ) ^ 2 = (R * Real.cos α) ^ 2 := congrArg (· ^ 2) hRcosα.symm
          linarith
        have h2 : Y ^ 2 = R ^ 2 * Real.sin α ^ 2 := by simp only [Y]; ring
        rw [h1, h2, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      have hleR : ‖-(δ : ℂ) + (y : ℂ) * I‖ ≤ R := by
        rw [← sq_le_sq₀ (norm_nonneg _) hR_pos.le, hsq]; linarith
      linarith
    · simp; linarith
  -- Terms on left boundary for H tend to 0 as T → ∞
  let Kker : ℂ → ℂ := fun z ↦ 1 / z + z / ((R : ℂ) ^ 2)
  have hH_top_tend : Tendsto (fun T : ℝ ↦
      ∫ θ in (Real.pi / 2)..α,
        H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) atTop (𝓝 0) := by
    have hfun : (fun T : ℝ ↦ ∫ θ in (Real.pi / 2)..α,
          H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) =
        (fun T : ℝ ↦ ∫ θ in (Real.pi / 2)..α,
          (H (circ θ) * Kker (circ θ) * circ' θ) *
            Complex.exp ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * I)))) := by
      ext T; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; simp only [circ]; ring
    rw [hfun]
    refine tendsto_arc_exp_decay hR_pos hα_gt ?_ ?_ ?_
    · have hcirc_c : ContinuousOn circ (Icc (Real.pi / 2) α) := by fun_prop
      have hH_c : ContinuousOn (fun θ : ℝ ↦ H (circ θ)) (Icc (Real.pi / 2) α) :=
        (hH_diff.continuousOn.mono hV_sub).comp hcirc_c
          (fun θ hθ ↦ hcirc_mem_V θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
      have hK_cont : ContinuousOn (fun θ : ℝ ↦ Kker (circ θ)) (Icc (Real.pi / 2) α) := by
        intro θ _
        have hne : circ θ ≠ 0 := by
          intro h; have := hcirc_norm θ; rw [h, norm_zero] at this; linarith
        have hc : ContinuousAt circ θ := by fun_prop
        exact ((continuousAt_const.div hc hne).add (hc.div_const _)).continuousWithinAt
      exact (hH_c.mul hK_cont).mul (by fun_prop)
    · intro θ hθ
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (hθ.2.trans (by linarith))
    · intro θ hθ
      exact Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (hθ.2.trans (by linarith))
  have hH_bot_tend : Tendsto (fun T : ℝ ↦
      ∫ θ in (-α)..(-Real.pi / 2),
        H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) atTop (𝓝 0) := by
    have hfun : (fun T : ℝ ↦ ∫ θ in (-α)..(-Real.pi / 2),
          H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) =
        (fun T : ℝ ↦ ∫ θ in (-α)..(-Real.pi / 2),
          (H (circ θ) * Kker (circ θ) * circ' θ) *
            Complex.exp ((T : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * I)))) := by
      ext T; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; simp only [circ]; ring
    rw [hfun]
    refine tendsto_arc_exp_decay hR_pos (by linarith : -α < -Real.pi / 2) ?_ ?_ ?_
    · have hcirc_c : ContinuousOn circ (Icc (-α) (-Real.pi / 2)) := by fun_prop
      have hH_c : ContinuousOn (fun θ : ℝ ↦ H (circ θ)) (Icc (-α) (-Real.pi / 2)) :=
        (hH_diff.continuousOn.mono hV_sub).comp hcirc_c
          (fun θ hθ ↦ hcirc_mem_V θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)
      have hK_cont : ContinuousOn (fun θ : ℝ ↦ Kker (circ θ)) (Icc (-α) (-Real.pi / 2)) := by
        intro θ _
        have hne : circ θ ≠ 0 := by
          intro h; have := hcirc_norm θ; rw [h, norm_zero] at this; linarith
        have hc : ContinuousAt circ θ := by fun_prop
        exact ((continuousAt_const.div hc hne).add (hc.div_const _)).continuousWithinAt
      exact (hH_c.mul hK_cont).mul (by fun_prop)
    · intro θ hθ
      rw [← Real.cos_neg θ]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2]) (by linarith [hθ.1])
    · intro θ hθ
      rw [← Real.cos_neg θ]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.2]) (by linarith [hθ.1])
  have hH_seg_tend : Tendsto (fun T : ℝ ↦
      ∫ y in Y..(-Y), H (-(δ : ℂ) + (y : ℂ) * I) * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) *
        Kker (-(δ : ℂ) + (y : ℂ) * I) * I) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let gseg : ℝ → ℂ := fun y ↦ H (-(δ : ℂ) + (y : ℂ) * I) * Kker (-(δ : ℂ) + (y : ℂ) * I) * I
    have hgseg_cont : ContinuousOn gseg (Icc (-Y) Y) := by
      have hmem : ∀ y ∈ Icc (-Y) Y, -(δ : ℂ) + (y : ℂ) * I ∈ V :=
        fun y hy ↦ hseg_mem_V y (by rw [Set.uIcc_of_ge (by linarith : -Y ≤ Y)]; exact hy)
      have hseg_c : ContinuousOn (fun y : ℝ ↦ -(δ : ℂ) + (y : ℂ) * I) (Icc (-Y) Y) := by fun_prop
      have h1 : ContinuousOn (fun y : ℝ ↦ H (-(δ : ℂ) + (y : ℂ) * I)) (Icc (-Y) Y) :=
        (hH_diff.continuousOn.mono hV_sub).comp hseg_c hmem
      have h2 : ContinuousOn (fun y : ℝ ↦ Kker (-(δ : ℂ) + (y : ℂ) * I)) (Icc (-Y) Y) := by
        intro y _
        have hne : -(δ : ℂ) + (y : ℂ) * I ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        have hc : ContinuousAt (fun s : ℝ ↦ -(δ : ℂ) + (s : ℂ) * I) y := by fun_prop
        exact ((continuousAt_const.div hc hne).add (hc.div_const _)).continuousWithinAt
      exact (h1.mul h2).mul continuousOn_const
    obtain ⟨Bseg, hBseg⟩ := (isCompact_Icc.image_of_continuousOn hgseg_cont).isBounded.subset_closedBall 0
    have hBseg' : ∀ y ∈ Icc (-Y) Y, ‖gseg y‖ ≤ Bseg := fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hBseg (mem_image_of_mem gseg hy)
    refine squeeze_zero (g := fun T : ℝ ↦ Bseg * Real.exp (-T * δ) * -(-Y - Y))
      (fun _ ↦ norm_nonneg _) (fun T ↦ ?_) ?_
    · have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := Bseg * Real.exp (-T * δ))
        (a := Y) (b := -Y)
        (f := fun y : ℝ ↦ H (-(δ : ℂ) + (y : ℂ) * I) * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) *
          Kker (-(δ : ℂ) + (y : ℂ) * I) * I) (fun y hy ↦ ?_)
      · simpa [abs_of_neg (by linarith : -Y - Y < 0)] using h
      · rw [Set.uIoc_of_ge (by linarith : -Y ≤ Y)] at hy
        have hy' : y ∈ Icc (-Y) Y := Ioc_subset_Icc_self hy
        have heq : H (-(δ : ℂ) + (y : ℂ) * I) * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) *
            Kker (-(δ : ℂ) + (y : ℂ) * I) * I =
            gseg y * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) := by
          simp only [gseg]; ring
        rw [heq, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)).re = -T * δ := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hBseg' y hy') (Real.exp_nonneg _)
    · have h1 : Tendsto (fun T : ℝ ↦ Real.exp (-δ * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      have h2 : (fun T : ℝ ↦ Bseg * Real.exp (-T * δ) * -(-Y - Y)) =
          (fun T : ℝ ↦ Bseg * Real.exp (-δ * T) * (2 * Y)) := by
        ext T; congr 1; · congr 2; ring
        · ring
      rw [h2]
      simpa using (h1.const_mul Bseg).mul_const (2 * Y)
  have hH_left_tend : Tendsto (fun T : ℝ ↦
      ((2 * Real.pi * I : ℂ))⁻¹ *
        ((∫ θ in (Real.pi / 2)..α,
            H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) +
         (∫ y in Y..(-Y),
            H (-(δ : ℂ) + (y : ℂ) * I) * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) *
              Kker (-(δ : ℂ) + (y : ℂ) * I) * I) +
         (∫ θ in (-α)..(-Real.pi / 2),
            H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ))) atTop (𝓝 0) := by
    simpa using ((hH_top_tend.add hH_seg_tend).add hH_bot_tend).const_mul ((2 * Real.pi * I : ℂ))⁻¹
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hH_left_tend) (ε / 2) (half_pos hε)
  refine ⟨max T₀ 0, fun T hT ↦ ?_⟩
  have hT_ge : T₀ ≤ T := (le_max_left T₀ 0).trans hT
  have hT_nn : 0 ≤ T := (le_max_right T₀ 0).trans hT
  rw [dist_comm, dist_eq_norm]
  -- Define g_T(z) and φ(z) = (H z - g_T z) * exp(T * z)
  let gT : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))
  have hgT0 : gT 0 = ∫ t in (0 : ℝ)..T, f t := by simp [gT]
  rw [← hgT0]
  have hgT_diff : Differentiable ℂ gT := differentiable_laplaceTrunc hM hf_meas hf_bound hT_nn
  let φ : ℂ → ℂ := fun z ↦ (H z - gT z) * Complex.exp ((T : ℂ) * z)
  have hφ_diff : DifferentiableOn ℂ φ V :=
    ((hH_diff.mono hV_sub).sub hgT_diff.differentiableOn).mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
  have hφ0 : φ 0 = H 0 - gT 0 := by simp [φ]
  -- Holomorphic remainder q(z) = dslope φ 0 z + φ(z) * (z / R^2) on V
  let q : ℂ → ℂ := fun z ↦ dslope φ 0 z + φ z * (z / ((R : ℂ) ^ 2))
  have hq_diff : DifferentiableOn ℂ q V :=
    ((Complex.differentiableOn_dslope (hV_open.mem_nhds h0V)).mpr hφ_diff).add
      (hφ_diff.mul (differentiableOn_id.div_const _))
  obtain ⟨Fq, hFq⟩ := exists_primitive_of_convex hV_open hV_conv h0V hq_diff
  have hq_zero :
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), q (circ θ) * circ' θ) +
      (∫ θ in (Real.pi / 2)..α, q (circ θ) * circ' θ) +
      (∫ y in Y..(-Y), q (-(δ : ℂ) + (y : ℂ) * I) * I) +
      (∫ θ in (-α)..(-Real.pi / 2), q (circ θ) * circ' θ) = 0 := by
    have h1 := integral_path_of_hasDerivAt (a := -Real.pi / 2) (b := Real.pi / 2)
      hFq hq_diff.continuousOn
      (fun θ hθ ↦ hcirc_mem_V θ (by rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩))
      (fun θ _ ↦ hcirc_deriv θ) (by fun_prop)
    have h2 := integral_path_of_hasDerivAt (a := Real.pi / 2) (b := α)
      hFq hq_diff.continuousOn
      (fun θ hθ ↦ hcirc_mem_V θ (by rw [Set.uIcc_of_le hα_gt.le] at hθ; exact ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩))
      (fun θ _ ↦ hcirc_deriv θ) (by fun_prop)
    have h3 := integral_path_of_hasDerivAt (a := Y) (b := -Y)
      (γ := fun y : ℝ ↦ -(δ : ℂ) + (y : ℂ) * I) (γ' := fun _ ↦ I)
      hFq hq_diff.continuousOn hseg_mem_V
      (fun y _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I |>.const_add (-(δ : ℂ)))
      continuousOn_const
    have h4 := integral_path_of_hasDerivAt (a := -α) (b := -Real.pi / 2)
      hFq hq_diff.continuousOn
      (fun θ hθ ↦ hcirc_mem_V θ (by rw [Set.uIcc_of_le (by linarith : -α ≤ -Real.pi / 2)] at hθ; exact ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩))
      (fun θ _ ↦ hcirc_deriv θ) (by fun_prop)
    rw [h1, h2, h3, h4, hcirc_α, hcirc_neg_α]
    ring
  -- On every contour point z ≠ 0, φ(z) * Kker(z) = q(z) + φ(0) * (1 / z)
  have hφ_split : ∀ z : ℂ, z ≠ 0 → φ z * Kker z = q z + φ 0 * (1 / z) := by
    intro z hz
    simp only [q, Kker, dslope_of_ne _ hz, slope_def_field, sub_zero]
    field_simp [hz]
    ring
  -- Helper integrability for continuous functions on the 4 pieces
  have hint_circ : ∀ (a b : ℝ), a ≤ b → Icc a b ⊆ Icc (-α) α →
      ∀ (F : ℂ → ℂ), ContinuousOn F (V \ {0}) →
        IntervalIntegrable (fun θ ↦ F (circ θ) * circ' θ) volume a b := by
    intro a b hab hsub F hF
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    refine (hF.comp (by fun_prop) fun θ hθ ↦ ⟨hcirc_mem_V θ (hsub hθ), ?_⟩).mul (by fun_prop)
    intro h0; have := hcirc_norm θ; rw [h0, norm_zero] at this; linarith
  have hint_seg : ∀ (F : ℂ → ℂ), ContinuousOn F (V \ {0}) →
      IntervalIntegrable (fun y ↦ F (-(δ : ℂ) + (y : ℂ) * I) * I) volume Y (-Y) := by
    intro F hF
    refine ContinuousOn.intervalIntegrable ?_
    refine (hF.comp (by fun_prop) fun y hy ↦ ⟨hseg_mem_V y hy, ?_⟩).mul continuousOn_const
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hq_cont_sdiff : ContinuousOn q (V \ {0}) := hq_diff.continuousOn.mono sdiff_subset
  have hinv_cont_sdiff : ContinuousOn (fun z : ℂ ↦ φ 0 * (1 / z)) (V \ {0}) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id fun _ hz ↦ hz.2)
  have hK_cont_sdiff : ContinuousOn Kker (V \ {0}) :=
    (continuousOn_const.div continuousOn_id fun _ hz ↦ hz.2).add
      (continuousOn_id.div_const _)
  have hH_cont_sdiff : ContinuousOn (fun z ↦ H z * Complex.exp ((T : ℂ) * z) * Kker z) (V \ {0}) :=
    (((hH_diff.continuousOn.mono hV_sub).mono sdiff_subset).mul (by fun_prop)).mul hK_cont_sdiff
  have hgT_cont_sdiff : ContinuousOn (fun z ↦ gT z * Complex.exp ((T : ℂ) * z) * Kker z) (V \ {0}) :=
    ((hgT_diff.continuous.continuousOn).mul (by fun_prop)).mul hK_cont_sdiff
  -- Cauchy formula: 2πi * (H 0 - gT 0) = ∮_γ φ(z) * Kker(z) dz
  have hcauchy : (2 * Real.pi * I : ℂ) * (H 0 - gT 0) =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), φ (circ θ) * Kker (circ θ) * circ' θ) +
      (∫ θ in (Real.pi / 2)..α, φ (circ θ) * Kker (circ θ) * circ' θ) +
      (∫ y in Y..(-Y), φ (-(δ : ℂ) + (y : ℂ) * I) * Kker (-(δ : ℂ) + (y : ℂ) * I) * I) +
      (∫ θ in (-α)..(-Real.pi / 2), φ (circ θ) * Kker (circ θ) * circ' θ) := by
    have hsplit_arc : ∀ (a b : ℝ), a ≤ b → Icc a b ⊆ Icc (-α) α →
        ∫ θ in a..b, φ (circ θ) * Kker (circ θ) * circ' θ =
        (∫ θ in a..b, q (circ θ) * circ' θ) +
        φ 0 * ∫ θ in a..b, (1 / circ θ) * circ' θ := by
      intro a b hab hsub
      have hcongr : ∫ θ in a..b, φ (circ θ) * Kker (circ θ) * circ' θ =
          ∫ θ in a..b, (q (circ θ) * circ' θ + φ 0 * (1 / circ θ) * circ' θ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hne : circ θ ≠ 0 := by
          intro h; have := hcirc_norm θ; rw [h, norm_zero] at this; linarith
        rw [hφ_split (circ θ) hne]; ring
      rw [hcongr, intervalIntegral.integral_add (hint_circ a b hab hsub q hq_cont_sdiff)
        (hint_circ a b hab hsub (fun z ↦ φ 0 * (1 / z)) hinv_cont_sdiff)]
      congr 1
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    have hsplit_seg :
        ∫ y in Y..(-Y), φ (-(δ : ℂ) + (y : ℂ) * I) * Kker (-(δ : ℂ) + (y : ℂ) * I) * I =
        (∫ y in Y..(-Y), q (-(δ : ℂ) + (y : ℂ) * I) * I) +
        φ 0 * ∫ y in Y..(-Y), (1 / (-(δ : ℂ) + (y : ℂ) * I)) * I := by
      have hcongr : ∫ y in Y..(-Y), φ (-(δ : ℂ) + (y : ℂ) * I) * Kker (-(δ : ℂ) + (y : ℂ) * I) * I =
          ∫ y in Y..(-Y), (q (-(δ : ℂ) + (y : ℂ) * I) * I +
            φ 0 * (1 / (-(δ : ℂ) + (y : ℂ) * I)) * I) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hne : -(δ : ℂ) + (y : ℂ) * I ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        rw [hφ_split _ hne]; ring
      rw [hcongr, intervalIntegral.integral_add (hint_seg q hq_cont_sdiff)
        (hint_seg (fun z ↦ φ 0 * (1 / z)) hinv_cont_sdiff)]
      congr 1
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hsplit_arc (-Real.pi / 2) (Real.pi / 2) (by linarith [Real.pi_pos])
          (fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩),
        hsplit_arc (Real.pi / 2) α hα_gt.le
          (fun θ hθ ↦ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩),
        hsplit_seg,
        hsplit_arc (-α) (-Real.pi / 2) (by linarith)
          (fun θ hθ ↦ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)]
    have hinv := contour_inv_eq_two_pi_I hR_pos hδ_pos hδR
    dsimp only at hinv
    rw [← hφ0]
    linear_combination -hq_zero - φ 0 * hinv
  -- Split the left pieces of φ into H and -gT
  let I_right : ℂ := ∫ θ in (-Real.pi / 2)..(Real.pi / 2), φ (circ θ) * Kker (circ θ) * circ' θ
  let I_H_left : ℂ :=
    (∫ θ in (Real.pi / 2)..α, H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) +
    (∫ y in Y..(-Y), H (-(δ : ℂ) + (y : ℂ) * I) * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) *
      Kker (-(δ : ℂ) + (y : ℂ) * I) * I) +
    (∫ θ in (-α)..(-Real.pi / 2), H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ)
  let I_gT_left : ℂ :=
    (∫ θ in (Real.pi / 2)..α, gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) +
    (∫ y in Y..(-Y), gT (-(δ : ℂ) + (y : ℂ) * I) * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) *
      Kker (-(δ : ℂ) + (y : ℂ) * I) * I) +
    (∫ θ in (-α)..(-Real.pi / 2), gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ)
  have hsplit_left :
      (∫ θ in (Real.pi / 2)..α, φ (circ θ) * Kker (circ θ) * circ' θ) +
      (∫ y in Y..(-Y), φ (-(δ : ℂ) + (y : ℂ) * I) * Kker (-(δ : ℂ) + (y : ℂ) * I) * I) +
      (∫ θ in (-α)..(-Real.pi / 2), φ (circ θ) * Kker (circ θ) * circ' θ) =
      I_H_left - I_gT_left := by
    have h1 : ∫ θ in (Real.pi / 2)..α, φ (circ θ) * Kker (circ θ) * circ' θ =
        (∫ θ in (Real.pi / 2)..α, H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) -
        (∫ θ in (Real.pi / 2)..α, gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) := by
      rw [← intervalIntegral.integral_sub
        (hint_circ (Real.pi / 2) α hα_gt.le (fun θ hθ ↦ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) _ hH_cont_sdiff)
        (hint_circ (Real.pi / 2) α hα_gt.le (fun θ hθ ↦ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) _ hgT_cont_sdiff)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; simp only [φ]; ring
    have h2 : ∫ y in Y..(-Y), φ (-(δ : ℂ) + (y : ℂ) * I) * Kker (-(δ : ℂ) + (y : ℂ) * I) * I =
        (∫ y in Y..(-Y), H (-(δ : ℂ) + (y : ℂ) * I) * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) *
          Kker (-(δ : ℂ) + (y : ℂ) * I) * I) -
        (∫ y in Y..(-Y), gT (-(δ : ℂ) + (y : ℂ) * I) * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)) *
          Kker (-(δ : ℂ) + (y : ℂ) * I) * I) := by
      rw [← intervalIntegral.integral_sub (hint_seg _ hH_cont_sdiff) (hint_seg _ hgT_cont_sdiff)]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_; simp only [φ]; ring
    have h3 : ∫ θ in (-α)..(-Real.pi / 2), φ (circ θ) * Kker (circ θ) * circ' θ =
        (∫ θ in (-α)..(-Real.pi / 2), H (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) -
        (∫ θ in (-α)..(-Real.pi / 2), gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ) := by
      rw [← intervalIntegral.integral_sub
        (hint_circ (-α) (-Real.pi / 2) (by linarith) (fun θ hθ ↦ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩) _ hH_cont_sdiff)
        (hint_circ (-α) (-Real.pi / 2) (by linarith) (fun θ hθ ↦ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩) _ hgT_cont_sdiff)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; simp only [φ]; ring
    rw [h1, h2, h3]; ring
  -- Shift I_gT_left to the full left semicircle [π/2, 3π/2]
  have hI_gT_eq : I_gT_left =
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ := by
    let ψg : ℂ → ℂ := fun z ↦ gT z * Complex.exp ((T : ℂ) * z) * Kker z
    let W : Set ℂ := {z : ℂ | z.re < 0}
    have hW_open : IsOpen W := isOpen_lt Complex.continuous_re continuous_const
    have hW_conv : Convex ℝ W := convex_halfSpace_re_lt 0
    have hW_mem : (-(δ : ℂ)) ∈ W := by simp [W, hδ_pos]
    have hψg_diff : DifferentiableOn ℂ ψg W := by
      have hK_diff : DifferentiableOn ℂ Kker W := by
        refine ((differentiableOn_const (1 : ℂ)).div differentiableOn_id fun z hz ↦ ?_).add
          (differentiableOn_id.div_const _)
        intro h0
        change z.re < 0 at hz
        change z = 0 at h0
        rw [h0] at hz; simp at hz
      exact (hgT_diff.differentiableOn.mul
        (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn).mul hK_diff
    obtain ⟨Fg, hFg⟩ := exists_primitive_of_convex hW_open hW_conv hW_mem hψg_diff
    have hseg_eq_far :
        ∫ y in Y..(-Y), ψg (-(δ : ℂ) + (y : ℂ) * I) * I =
        ∫ θ in α..(2 * Real.pi - α), ψg (circ θ) * circ' θ := by
      have h1 := integral_path_of_hasDerivAt (a := Y) (b := -Y)
        (γ := fun y : ℝ ↦ -(δ : ℂ) + (y : ℂ) * I) (γ' := fun _ ↦ I)
        hFg hψg_diff.continuousOn
        (fun y _ ↦ by simp [W, hδ_pos])
        (fun y _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I |>.const_add (-(δ : ℂ)))
        continuousOn_const
      have h2 := integral_path_of_hasDerivAt (a := α) (b := 2 * Real.pi - α)
        hFg hψg_diff.continuousOn
        (fun θ hθ ↦ by
          rw [Set.uIcc_of_le (by linarith : α ≤ 2 * Real.pi - α)] at hθ
          change (circ θ).re < 0
          rw [hcirc_re]
          have hcos_neg : Real.cos θ < 0 := by
            rcases le_total θ Real.pi with hle | hle
            · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1]) (by linarith [Real.pi_pos])
            · have : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
                rw [Real.cos_two_pi_sub]
              rw [this]
              exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.2]) (by linarith [Real.pi_pos])
          exact mul_neg_of_pos_of_neg hR_pos hcos_neg)
        (fun θ _ ↦ hcirc_deriv θ) (by fun_prop)
      rw [h1, h2, hcirc_α, hcirc_two_pi_sub, hcirc_neg_α]
    have hbot_shift :
        ∫ θ in (-α)..(-Real.pi / 2), ψg (circ θ) * circ' θ =
        ∫ θ in (2 * Real.pi - α)..(3 * Real.pi / 2), ψg (circ θ) * circ' θ := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (f := fun θ ↦ ψg (circ θ) * circ' θ) (a := -α) (b := -Real.pi / 2) (d := 2 * Real.pi)
      have ha_eq : -α + 2 * Real.pi = 2 * Real.pi - α := by ring
      have hb_eq : -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 := by ring
      rw [ha_eq, hb_eq] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hper : circ (θ + 2 * Real.pi) = circ θ := by
        simp only [circ]; congr 1
        have : ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + (2 * Real.pi : ℂ) * I := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hper' : circ' (θ + 2 * Real.pi) = circ' θ := by
        simp only [circ']; congr 1
        have : ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + (2 * Real.pi : ℂ) * I := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hper, hper']
    have hint_gT_arc : ∀ (a b : ℝ), IntervalIntegrable (fun θ ↦ ψg (circ θ) * circ' θ) volume a b := by
      intro a b
      refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
      have hne : circ θ ≠ 0 := by
        intro h; have := hcirc_norm θ; rw [h, norm_zero] at this; linarith
      have hcirc_ca : ContinuousAt circ θ := by fun_prop
      have hK_c : ContinuousAt (fun s : ℝ ↦ Kker (circ s)) θ :=
        (continuousAt_const.div hcirc_ca hne).add (hcirc_ca.div_const _)
      have h1 : ContinuousAt (fun s : ℝ ↦ gT (circ s) * Complex.exp ((T : ℂ) * circ s)) θ :=
        (hgT_diff.continuous.continuousAt.comp hcirc_ca).mul (by fun_prop)
      exact ((h1.mul hK_c).mul (by fun_prop)).continuousWithinAt
    dsimp only [I_gT_left, ψg] at hseg_eq_far hbot_shift ⊢
    rw [hseg_eq_far, hbot_shift,
      intervalIntegral.integral_add_adjacent_intervals (hint_gT_arc _ _) (hint_gT_arc _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint_gT_arc _ _) (hint_gT_arc _ _)]
  -- Bound ‖I_right‖ ≤ 2 * π * M / R
  have hnorm_right : ‖I_right‖ ≤ 2 * Real.pi * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M / R)
      (a := -Real.pi / 2) (b := Real.pi / 2) (f := fun θ ↦ φ (circ θ) * Kker (circ θ) * circ' θ)
      (fun θ hθ ↦ ?_)
    · have hlen : |Real.pi / 2 - -Real.pi / 2| = Real.pi := by
        rw [abs_of_pos (by linarith [Real.pi_pos])]; ring
      calc ‖I_right‖ ≤ (2 * M / R) * |Real.pi / 2 - -Real.pi / 2| := h
        _ = 2 * Real.pi * M / R := by rw [hlen]; ring
    · rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      -- On (-π/2, π/2], cos θ > 0 except at θ = π/2 where kernel_on_circle = 0!
      have hker := kernel_on_circle R hR_pos θ
      have hmul : φ (circ θ) * Kker (circ θ) * circ' θ =
          (H (circ θ) - gT (circ θ)) * Complex.exp ((T : ℂ) * circ θ) *
            (2 * (Real.cos θ : ℂ) * I * Complex.exp ((θ : ℂ) * I)) := by
        simp only [φ, Kker, circ, circ'] at hker ⊢
        calc (H (circ θ) - gT (circ θ)) * Complex.exp ((T : ℂ) * circ θ) *
                (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) +
                  (R : ℂ) * Complex.exp ((θ : ℂ) * I) / (R : ℂ) ^ 2) *
                (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I))
            = (H (circ θ) - gT (circ θ)) * Complex.exp ((T : ℂ) * circ θ) *
                ((1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) +
                  (R : ℂ) * Complex.exp ((θ : ℂ) * I) / (R : ℂ) ^ 2) *
                (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I))) := by ring
          _ = (H (circ θ) - gT (circ θ)) * Complex.exp ((T : ℂ) * circ θ) *
                (2 * (Real.cos θ : ℂ) * I * Complex.exp ((θ : ℂ) * I)) := by rw [hker]
      rw [hmul]
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · simp [Real.cos_pi_div_two]; positivity
      · have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩
        have hre_pos : 0 < (circ θ).re := by rw [hcirc_re]; exact mul_pos hR_pos hcos_pos
        have htail : ‖H (circ θ) - gT (circ θ)‖ ≤ M * Real.exp (-T * (circ θ).re) / (circ θ).re := by
          rw [hH_eq (circ θ) hre_pos]
          exact norm_laplaceTail_le hf_meas hf_bound hT_nn hre_pos
        have hexp_norm : ‖Complex.exp ((T : ℂ) * circ θ)‖ = Real.exp (T * (circ θ).re) := by
          rw [Complex.norm_exp]; simp
        have hker_norm : ‖2 * (Real.cos θ : ℂ) * I * Complex.exp ((θ : ℂ) * I)‖ = 2 * Real.cos θ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hcos_pos]
        rw [norm_mul, norm_mul, hexp_norm, hker_norm]
        calc ‖H (circ θ) - gT (circ θ)‖ * Real.exp (T * (circ θ).re) * (2 * Real.cos θ)
            ≤ (M * Real.exp (-T * (circ θ).re) / (circ θ).re) * Real.exp (T * (circ θ).re) *
                (2 * Real.cos θ) := by
              gcongr
          _ = 2 * M / R := by
            rw [hcirc_re]
            field_simp [hR_pos.ne', hcos_pos.ne']
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- Bound ‖I_gT_left‖ ≤ 2 * π * M / R
  have hnorm_gT : ‖I_gT_left‖ ≤ 2 * Real.pi * M / R := by
    rw [hI_gT_eq]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M / R)
      (a := Real.pi / 2) (b := 3 * Real.pi / 2)
      (f := fun θ ↦ gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ)
      (fun θ hθ ↦ ?_)
    · have hlen : |3 * Real.pi / 2 - Real.pi / 2| = Real.pi := by
        rw [abs_of_pos (by linarith [Real.pi_pos])]; ring
      calc ‖∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
              gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ‖
          ≤ (2 * M / R) * |3 * Real.pi / 2 - Real.pi / 2| := h
        _ = 2 * Real.pi * M / R := by rw [hlen]; ring
    · rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      have hker := kernel_on_circle R hR_pos θ
      have hmul : gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) * Kker (circ θ) * circ' θ =
          gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) *
            (2 * (Real.cos θ : ℂ) * I * Complex.exp ((θ : ℂ) * I)) := by
        simp only [Kker, circ, circ'] at hker ⊢
        calc gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) *
                (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) +
                  (R : ℂ) * Complex.exp ((θ : ℂ) * I) / (R : ℂ) ^ 2) *
                (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I))
            = gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) *
                ((1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) +
                  (R : ℂ) * Complex.exp ((θ : ℂ) * I) / (R : ℂ) ^ 2) *
                (I * (R : ℂ) * Complex.exp ((θ : ℂ) * I))) := by ring
          _ = gT (circ θ) * Complex.exp ((T : ℂ) * circ θ) *
                (2 * (Real.cos θ : ℂ) * I * Complex.exp ((θ : ℂ) * I)) := by rw [hker]
      rw [hmul]
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
          have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
          rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
        simp [hcos3]; positivity
      · have hcos_neg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith)
        have hre_neg : (circ θ).re < 0 := by rw [hcirc_re]; exact mul_neg_of_pos_of_neg hR_pos hcos_neg
        have htrunc : ‖gT (circ θ)‖ ≤ M * Real.exp (-T * (circ θ).re) / (-(circ θ).re) :=
          norm_laplaceTrunc_le hM hf_bound hT_nn hre_neg
        have hexp_norm : ‖Complex.exp ((T : ℂ) * circ θ)‖ = Real.exp (T * (circ θ).re) := by
          rw [Complex.norm_exp]; simp
        have hker_norm : ‖2 * (Real.cos θ : ℂ) * I * Complex.exp ((θ : ℂ) * I)‖ = -2 * Real.cos θ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_neg hcos_neg]
          ring
        rw [norm_mul, norm_mul, hexp_norm, hker_norm]
        calc ‖gT (circ θ)‖ * Real.exp (T * (circ θ).re) * (-2 * Real.cos θ)
            ≤ (M * Real.exp (-T * (circ θ).re) / (-(circ θ).re)) * Real.exp (T * (circ θ).re) *
                (-2 * Real.cos θ) := by
              gcongr
              linarith
          _ = 2 * M / R := by
            rw [hcirc_re]
            field_simp [hR_pos.ne', hcos_neg.ne]
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- Combine everything
  have h2piI_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_pos.ne', Complex.I_ne_zero]
  have h2piI_norm : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hdiff_eq : H 0 - gT 0 =
      ((2 * Real.pi * I : ℂ))⁻¹ * I_right +
      ((2 * Real.pi * I : ℂ))⁻¹ * I_H_left -
      ((2 * Real.pi * I : ℂ))⁻¹ * I_gT_left := by
    have hcomb : (2 * Real.pi * I : ℂ) * (H 0 - gT 0) = I_right + I_H_left - I_gT_left := by
      rw [hcauchy]
      dsimp only [I_right]
      linear_combination hsplit_left
    rw [← inv_mul_cancel_left₀ h2piI_ne (H 0 - gT 0), hcomb]
    ring
  rw [hdiff_eq]
  have hleft_lt : ‖((2 * Real.pi * I : ℂ))⁻¹ * I_H_left‖ < ε / 2 := by
    have h := hT₀ T hT_ge
    rw [dist_zero_right] at h
    exact h
  have hr_bd : ‖((2 * Real.pi * I : ℂ))⁻¹ * I_right‖ ≤ M / R := by
    rw [norm_mul, norm_inv, h2piI_norm]
    calc (2 * Real.pi)⁻¹ * ‖I_right‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M / R) :=
          mul_le_mul_of_nonneg_left hnorm_right (by positivity)
      _ = M / R := by field_simp [Real.pi_pos.ne']
  have hg_bd : ‖((2 * Real.pi * I : ℂ))⁻¹ * I_gT_left‖ ≤ M / R := by
    rw [norm_mul, norm_inv, h2piI_norm]
    calc (2 * Real.pi)⁻¹ * ‖I_gT_left‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M / R) :=
          mul_le_mul_of_nonneg_left hnorm_gT (by positivity)
      _ = M / R := by field_simp [Real.pi_pos.ne']
  calc ‖((2 * Real.pi * I : ℂ))⁻¹ * I_right + ((2 * Real.pi * I : ℂ))⁻¹ * I_H_left -
          ((2 * Real.pi * I : ℂ))⁻¹ * I_gT_left‖
      ≤ ‖((2 * Real.pi * I : ℂ))⁻¹ * I_right + ((2 * Real.pi * I : ℂ))⁻¹ * I_H_left‖ +
          ‖((2 * Real.pi * I : ℂ))⁻¹ * I_gT_left‖ := norm_sub_le _ _
    _ ≤ ‖((2 * Real.pi * I : ℂ))⁻¹ * I_right‖ + ‖((2 * Real.pi * I : ℂ))⁻¹ * I_H_left‖ +
          ‖((2 * Real.pi * I : ℂ))⁻¹ * I_gT_left‖ := by gcongr; exact norm_add_le _ _
    _ < M / R + ε / 2 + M / R := by linarith
    _ = 2 * M / R + ε / 2 := by ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-!
## Part 4: From convergence of ∫_0^T (ψ(e^t)e^{-t} - 1) dt to ψ(x)/x → 1 and θ(x)/x → 1
-/

lemma psi_mono : Monotone Chebyshev.psi := by
  intro a b hab
  unfold Chebyshev.psi
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab))
    (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

lemma psi_div_tendsto_one_of_integral_tendsto {L : ℝ}
    (hL : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_eps : δ ≤ ε := min_le_left _ _
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  -- Constants c₁ = δ - log(1 + δ) > 0 and c₂ = -δ - log(1 - δ) > 0
  have hc1_pos : 0 < δ - Real.log (1 + δ) := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + δ) (by linarith : 1 + δ ≠ 1)
    linarith
  have hc2_pos : 0 < -δ - Real.log (1 - δ) := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - δ) (by linarith : 1 - δ ≠ 1)
    linarith
  let c := min (δ - Real.log (1 + δ)) (-δ - Real.log (1 - δ))
  have hc_pos : 0 < c := lt_min hc1_pos hc2_pos
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hL) (c / 2) (half_pos hc_pos)
  let X₀ := max (Real.exp (max T₀ 0) / (1 - δ)) 2
  refine ⟨X₀, fun x hx ↦ ?_⟩
  have hx_ge2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_ge : max T₀ 0 ≤ Real.log ((1 - δ) * x) := by
    have h1 : Real.exp (max T₀ 0) / (1 - δ) ≤ x := (le_max_left _ _).trans hx
    have h2 : Real.exp (max T₀ 0) ≤ (1 - δ) * x := by
      rwa [div_le_iff₀ (by linarith : 0 < 1 - δ), mul_comm] at h1
    rwa [← Real.exp_le_exp, Real.exp_log (mul_pos (by linarith) hx_pos)]
  have hlogx_ge : T₀ ≤ Real.log x := by
    have h1 : Real.log ((1 - δ) * x) ≤ Real.log x :=
      Real.log_le_log (mul_pos (by linarith) hx_pos) (by nlinarith)
    linarith [le_max_left T₀ 0]
  have hInt_psi : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1) volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmeas : Measurable (fun t : ℝ ↦ Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1) :=
      ((psi_mono.measurable.comp Real.measurable_exp).mul
        (Real.measurable_exp.comp measurable_neg)).sub measurable_const
    refine Integrable.mono' (g := fun _ : ℝ ↦ Real.log 4 + 5)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_le]
    have h1 : 0 ≤ Chebyshev.psi (Real.exp t) * Real.exp (-t) :=
      mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_nonneg _)
    have h2 : Chebyshev.psi (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
      calc Chebyshev.psi (Real.exp t) * Real.exp (-t)
          ≤ ((Real.log 4 + 4) * Real.exp t) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t)) (Real.exp_nonneg _)
        _ = Real.log 4 + 4 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    constructor <;> linarith
  have hcauchy_int : ∀ a b : ℝ, T₀ ≤ a → a ≤ b →
      |∫ t in a..b, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1)| < c := by
    intro a b ha hab
    have hsub : ∫ t in a..b, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1) =
        (∫ t in (0 : ℝ)..b, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1)) -
        (∫ t in (0 : ℝ)..a, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1)) := by
      have h1 : IntervalIntegrable (fun t ↦ Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1) volume 0 a := by
        rcases le_total 0 a with h | h
        · exact hInt_psi 0 a h
        · exact (hInt_psi a 0 h).symm
      have h2 := hInt_psi a b hab
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    rw [hsub]
    have ha_lt := hT₀ a ha
    have hb_lt := hT₀ b (ha.trans hab)
    rw [Real.dist_eq] at ha_lt hb_lt
    calc |(∫ t in (0 : ℝ)..b, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1)) -
            (∫ t in (0 : ℝ)..a, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1))|
        = |((∫ t in (0 : ℝ)..b, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1)) - L) -
            ((∫ t in (0 : ℝ)..a, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1)) - L)| := by ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..b, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1)) - L| +
            |(∫ t in (0 : ℝ)..a, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1)) - L| := abs_sub _ _
      _ < c / 2 + c / 2 := add_lt_add hb_lt ha_lt
      _ = c := add_halves c
  -- Upper bound: ψ(x) / x < 1 + δ
  have hupper : Chebyshev.psi x / x < 1 + δ := by
    by_contra hge
    push Not at hge
    have hpsi_ge : (1 + δ) * x ≤ Chebyshev.psi x := (le_div_iff₀ hx_pos).mp hge
    let a := Real.log x
    let b := Real.log ((1 + δ) * x)
    have hab : a ≤ b := Real.log_le_log hx_pos (by nlinarith)
    have hge_int : ∫ t in a..b, ((1 + δ) * x * Real.exp (-t) - 1) ≤
        ∫ t in a..b, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1) := by
      refine intervalIntegral.integral_mono_on hab
        (Continuous.intervalIntegrable (by fun_prop) a b) (hInt_psi a b hab) fun t ht ↦ ?_
      have hx_le : x ≤ Real.exp t := by
        rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr ht.1
      have h1 : (1 + δ) * x ≤ Chebyshev.psi (Real.exp t) := hpsi_ge.trans (psi_mono hx_le)
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-t))]
    have heval : ∫ t in a..b, ((1 + δ) * x * Real.exp (-t) - 1) = δ - Real.log (1 + δ) := by
      have hderiv : ∀ t ∈ uIcc a b,
          HasDerivAt (fun s : ℝ ↦ -(1 + δ) * x * Real.exp (-s) - s)
            ((1 + δ) * x * Real.exp (-t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        exact ((h1.const_mul (-(1 + δ) * x)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) a b)]
      have hexp_a : Real.exp (-a) = x⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hx_pos]
      have hexp_b : Real.exp (-b) = ((1 + δ) * x)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (mul_pos (by linarith) hx_pos)]
      have hsub_log : b - a = Real.log (1 + δ) := by
        simp only [a, b]
        rw [Real.log_mul (by linarith) hx_pos.ne']; ring
      rw [hexp_a, hexp_b]
      have h1 : -(1 + δ) * x * ((1 + δ) * x)⁻¹ = -1 := by
        have hne : (1 + δ) * x ≠ 0 := by positivity
        rw [show -(1 + δ) * x * ((1 + δ) * x)⁻¹ = -(((1 + δ) * x) * ((1 + δ) * x)⁻¹) by ring,
          mul_inv_cancel₀ hne]
      have h2 : -(1 + δ) * x * x⁻¹ = -(1 + δ) := by field_simp [hx_pos.ne']
      linarith
    have hlt := (le_abs_self _).trans_lt (hcauchy_int a b hlogx_ge hab)
    have hc_le : c ≤ δ - Real.log (1 + δ) := min_le_left _ _
    linarith
  -- Lower bound: 1 - δ < ψ(x) / x
  have hlower : 1 - δ < Chebyshev.psi x / x := by
    by_contra hle
    push Not at hle
    have hpsi_le : Chebyshev.psi x ≤ (1 - δ) * x := (div_le_iff₀ hx_pos).mp hle
    let a := Real.log ((1 - δ) * x)
    let b := Real.log x
    have hab : a ≤ b := Real.log_le_log (mul_pos (by linarith) hx_pos) (by nlinarith)
    have ha_ge : T₀ ≤ a := (le_max_left T₀ 0).trans hlog_ge
    have hle_int : ∫ t in a..b, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1) ≤
        ∫ t in a..b, ((1 - δ) * x * Real.exp (-t) - 1) := by
      refine intervalIntegral.integral_mono_on hab
        (hInt_psi a b hab) (Continuous.intervalIntegrable (by fun_prop) a b) fun t ht ↦ ?_
      have hle_x : Real.exp t ≤ x := by
        rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr ht.2
      have h1 : Chebyshev.psi (Real.exp t) ≤ (1 - δ) * x := (psi_mono hle_x).trans hpsi_le
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-t))]
    have heval : ∫ t in a..b, ((1 - δ) * x * Real.exp (-t) - 1) = -(-δ - Real.log (1 - δ)) := by
      have hderiv : ∀ t ∈ uIcc a b,
          HasDerivAt (fun s : ℝ ↦ -(1 - δ) * x * Real.exp (-s) - s)
            ((1 - δ) * x * Real.exp (-t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        exact ((h1.const_mul (-(1 - δ) * x)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) a b)]
      have hexp_a : Real.exp (-a) = ((1 - δ) * x)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (mul_pos (by linarith) hx_pos)]
      have hexp_b : Real.exp (-b) = x⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hx_pos]
      have hsub_log : b - a = -Real.log (1 - δ) := by
        simp only [a, b]
        rw [Real.log_mul (by linarith) hx_pos.ne']; ring
      rw [hexp_a, hexp_b]
      have h1 : -(1 - δ) * x * x⁻¹ = -(1 - δ) := by field_simp [hx_pos.ne']
      have h2 : -(1 - δ) * x * ((1 - δ) * x)⁻¹ = -1 := by
        have hne : (1 - δ) * x ≠ 0 := by positivity
        rw [show -(1 - δ) * x * ((1 - δ) * x)⁻¹ = -(((1 - δ) * x) * ((1 - δ) * x)⁻¹) by ring,
          mul_inv_cancel₀ hne]
      linarith
    have hlt := (neg_le_abs _).trans_lt (hcauchy_int a b ha_ge hab)
    have hc_le : c ≤ -δ - Real.log (1 - δ) := min_le_right _ _
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma theta_div_tendsto_one_of_psi_div_tendsto_one
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ ↦ (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ ↦ C / Real.sqrt x) atTop (𝓝 0) from ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc (Chebyshev.psi x - Chebyshev.theta x) / x
          ≤ (C * Real.sqrt x) / x := div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
          have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
          field_simp [hne, hx.ne']
          rw [Real.sq_sqrt hx.le]
    · have h1 : Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      simpa [div_eq_mul_inv] using h1.const_mul C
  have hsub := hpsi.sub hdiff
  simp only [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  ring

end Mo79879Newman


theorem chebyshev_theta_div_tendsto_one :
    Filter.Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) Filter.atTop (nhds 1) := by
  obtain ⟨U, hU_open, hU_sub, hH_diff⟩ := Mo79879PNT.open_domain_newmanH
  have hM : 0 ≤ Real.log 4 + 5 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hlimC := Mo79879Newman.newman_tauberian hM Mo79879PNT.measurable_psiErr
    (fun t _ ↦ Mo79879PNT.psiErr_bound t)
    hU_open hU_sub hH_diff (fun z hz ↦ (Mo79879PNT.integral_psiErr_eq_newmanH hz).symm)
  have hlimR : Filter.Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1))
      Filter.atTop (nhds (Mo79879PNT.newmanH 0).re) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hlimC
    refine hre.congr fun T ↦ ?_
    simp only [Function.comp_apply, Mo79879PNT.psiErr, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  exact Mo79879Newman.theta_div_tendsto_one_of_psi_div_tendsto_one
    (Mo79879Newman.psi_div_tendsto_one_of_integral_tendsto hlimR)

namespace Mo79879Mod

open Complex Real Set Filter Finset
open scoped Classical Topology

/-!
## Part 1: Additive characters on ZMod m and Gauss sum equidistribution on (ZMod p)ˣ
-/

/-- Standard additive character on `ZMod m`: x ↦ exp(2πi * x.val / m). -/
noncomputable def zmodChar (m : ℕ) (x : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (m : ℂ))

lemma zmodChar_zero (m : ℕ) : zmodChar m 0 = 1 := by
  simp [zmodChar]

lemma norm_zmodChar (m : ℕ) (x : ZMod m) : ‖zmodChar m x‖ = 1 := by
  unfold zmodChar
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ)).re = 0 := by
    have h : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ) =
        ((2 * Real.pi * (x.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h]; simp
  rw [hre, Real.exp_zero]

lemma zmodChar_add {m : ℕ} (hm : 0 < m) [NeZero m] (x y : ZMod m) :
    zmodChar m (x + y) = zmodChar m x * zmodChar m y := by
  unfold zmodChar
  rw [← Complex.exp_add]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hval : (x + y).val = (x.val + y.val) % m := ZMod.val_add x y
  have hdiv : (x.val + y.val : ℕ) = (x + y).val + m * ((x.val + y.val) / m) := by
    rw [hval]
    linarith [Nat.div_add_mod (x.val + y.val) m]
  have hdivC : ((x.val : ℂ) + (y.val : ℂ)) = ((x + y).val : ℂ) + (m : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have hexp_eq : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (m : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (m : ℂ) +
      (((x.val + y.val) / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    calc 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (m : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (m : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (m : ℂ) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            (((x + y).val : ℂ) + (m : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ)) / (m : ℂ) := by
          rw [hdivC]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (m : ℂ) +
            (((x.val + y.val) / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hmC]
  rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma zmodChar_nsmul {m : ℕ} (hm : 0 < m) [NeZero m] (n : ℕ) (x : ZMod m) :
    zmodChar m ((n : ZMod m) * x) = (zmodChar m x) ^ n := by
  induction n with
  | zero => simp [zmodChar_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, zmodChar_add hm, ih, pow_succ]

lemma star_zmodChar {m : ℕ} (hm : 0 < m) [NeZero m] (x : ZMod m) :
    star (zmodChar m x) = zmodChar m (-x) := by
  have h1 : zmodChar m x * zmodChar m (-x) = 1 := by
    rw [← zmodChar_add hm, add_neg_cancel, zmodChar_zero]
  have h2 : zmodChar m x * star (zmodChar m x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zmodChar]
    simp
  have hne : zmodChar m x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma zmodChar_ne_one {m : ℕ} (hm : 0 < m) [NeZero m] {a : ZMod m} (ha : a ≠ 0) :
    zmodChar m a ≠ 1 := by
  intro heq
  unfold zmodChar at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_pos.ne', Complex.I_ne_zero]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : ((a.val : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc ((a.val : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I)
        = 2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have h2 : (a.val : ℂ) / (m : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI h1
  have h3 : (a.val : ℂ) = (k : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp h2
  have h4 : (a.val : ℝ) = (k : ℝ) * (m : ℝ) := by
    have := congrArg Complex.re h3
    simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_im, mul_zero, sub_zero] at this
    exact this
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0))
  have hval_lt : a.val < m := ZMod.val_lt a
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    nlinarith [show (0 : ℝ) < a.val from Nat.cast_pos.mpr hval_pos]
  have hk_lt : (k : ℝ) < 1 := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    nlinarith [show (a.val : ℝ) < m from Nat.cast_lt.mpr hval_lt]
  have hk_int_pos : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
  have hk_int_lt : k < 1 := by exact_mod_cast hk_lt
  omega

lemma sum_zmodChar_mul {m : ℕ} (hm : 0 < m) [NeZero m] (a : ZMod m) :
    ∑ t : ZMod m, zmodChar m (t * a) = if a = 0 then (m : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [zmodChar_zero, ZMod.card]
  · have hshift : ∑ t : ZMod m, zmodChar m (t * a) =
        (∑ t : ZMod m, zmodChar m (t * a)) * zmodChar m a := by
      rw [Finset.sum_mul]
      refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod m))
        (fun t ↦ zmodChar m (t * a))).symm.trans ?_
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Equiv.coe_addRight, add_mul, one_mul, zmodChar_add hm]
    have hne : zmodChar m a - 1 ≠ 0 := sub_ne_zero.mpr (zmodChar_ne_one hm ha)
    have hzero : (∑ t : ZMod m, zmodChar m (t * a)) * (zmodChar m a - 1) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hzero).resolve_right hne

lemma harmonic_sum_le_log_add_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ Real.log m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
    linarith

lemma geom_sum_Icc_norm_le {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_ne : w ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Finset.Icc a b, w ^ n‖ ≤ 2 / ‖w - 1‖ := by
  have hmul : (∑ n ∈ Finset.Icc a b, w ^ n) * (w - 1) =
      if a ≤ b then w ^ (b + 1) - w ^ a else 0 := by
    split_ifs with hab
    · induction b, hab using Nat.le_induction with
      | base => simp; ring
      | succ k hak ih =>
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_mul, ih]
        rw [pow_succ (a := w) (n := k + 1)]
        ring
    · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, zero_mul]
  have hnorm_rhs : ‖(∑ n ∈ Finset.Icc a b, w ^ n) * (w - 1)‖ ≤ 2 := by
    rw [hmul]
    split_ifs
    · calc ‖w ^ (b + 1) - w ^ a‖ ≤ ‖w ^ (b + 1)‖ + ‖w ^ a‖ := norm_sub_le _ _
        _ = ‖w‖ ^ (b + 1) + ‖w‖ ^ a := by rw [norm_pow, norm_pow]
        _ = 2 := by rw [hw_norm]; norm_num
    · norm_num
  rw [norm_mul] at hnorm_rhs
  have hpos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
  exact (le_div_iff₀ hpos).mpr hnorm_rhs

lemma norm_exp_sub_one_eq_two_sin (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ 2 * Real.pi) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (θ / 2) := by
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
  simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
    Complex.mul_im, add_zero, zero_add, Complex.one_im, sub_zero]
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    linarith
  nlinarith

lemma gauss_sum_subgroup_norm_le {p : ℕ} [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ) {t : ZMod p} (ht : t ≠ 0) :
    ‖∑ u : H, zmodChar p (t * ((u : (ZMod p)ˣ) : ZMod p))‖ ≤ Real.sqrt p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  let F : ZMod p → ℂ := fun s ↦ ∑ u : H, zmodChar p (s * ((u : (ZMod p)ˣ) : ZMod p))
  have hF_inv : ∀ (s : ZMod p) (v : H), F (s * ((v : (ZMod p)ˣ) : ZMod p)) = F s := by
    intro s v
    dsimp only [F]
    calc ∑ u : H, zmodChar p (s * ((v : (ZMod p)ˣ) : ZMod p) * ((u : (ZMod p)ˣ) : ZMod p))
        = ∑ u : H, zmodChar p (s * (((v * u : H) : (ZMod p)ˣ) : ZMod p)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [Subgroup.coe_mul, Units.val_mul, mul_assoc]
      _ = ∑ u : H, zmodChar p (s * ((u : (ZMod p)ˣ) : ZMod p)) :=
          Equiv.sum_comp (Equiv.mulLeft v)
            (fun u : H ↦ zmodChar p (s * ((u : (ZMod p)ˣ) : ZMod p)))
  have hParseval : ∑ s : ZMod p, ‖F s‖ ^ 2 = (p : ℝ) * (Fintype.card H : ℝ) := by
    have hC : ∑ s : ZMod p, (F s * star (F s)) = (p : ℂ) * (Fintype.card H : ℂ) := by
      have hexp : ∀ s : ZMod p, F s * star (F s) =
          ∑ u : H, ∑ v : H, zmodChar p (s * (((u : (ZMod p)ˣ) : ZMod p) - ((v : (ZMod p)ˣ) : ZMod p))) := by
        intro s
        dsimp only [F]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [star_zmodChar hp_pos, ← zmodChar_add hp_pos]
        congr 1; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc ∑ u : H, ∑ s : ZMod p, ∑ v : H,
              zmodChar p (s * (((u : (ZMod p)ˣ) : ZMod p) - ((v : (ZMod p)ˣ) : ZMod p)))
          = ∑ u : H, ∑ v : H, ∑ s : ZMod p,
              zmodChar p (s * (((u : (ZMod p)ˣ) : ZMod p) - ((v : (ZMod p)ˣ) : ZMod p))) := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ u : H, ∑ v : H,
              (if (((u : (ZMod p)ˣ) : ZMod p) - ((v : (ZMod p)ˣ) : ZMod p)) = 0 then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
              sum_zmodChar_mul hp_pos _
        _ = ∑ u : H, (p : ℂ) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hcond : ∀ v : H,
                ((((u : (ZMod p)ˣ) : ZMod p) - ((v : (ZMod p)ˣ) : ZMod p)) = 0) ↔ v = u := by
              intro v
              rw [sub_eq_zero]
              constructor
              · intro h; exact Subtype.ext (Units.ext h.symm)
              · rintro rfl; rfl
            simp_rw [hcond]
            simp
        _ = (p : ℂ) * (Fintype.card H : ℂ) := by simp [mul_comm]
    have hre := congrArg Complex.re hC
    have hlhs : (∑ s : ZMod p, F s * star (F s)).re = ∑ s : ZMod p, ‖F s‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hlhs] at hre
    simpa using hre
  let φ : H → ZMod p := fun v ↦ t * ((v : (ZMod p)ˣ) : ZMod p)
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ h
    have h1 : ((v₁ : (ZMod p)ˣ) : ZMod p) = ((v₂ : (ZMod p)ˣ) : ZMod p) :=
      mul_left_cancel₀ ht h
    exact Subtype.ext (Units.ext h1)
  have hsum_le : (Fintype.card H : ℝ) * ‖F t‖ ^ 2 ≤ (p : ℝ) * (Fintype.card H : ℝ) := by
    calc (Fintype.card H : ℝ) * ‖F t‖ ^ 2
        = ∑ v : H, ‖F (φ v)‖ ^ 2 := by
          simp_rw [φ, hF_inv]; simp
      _ = ∑ x ∈ Finset.univ.image φ, ‖F x‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
      _ ≤ ∑ x : ZMod p, ‖F x‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
      _ = (p : ℝ) * (Fintype.card H : ℝ) := hParseval
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_le : ‖F t‖ ^ 2 ≤ (p : ℝ) := le_of_mul_le_mul_right (by linarith) hH_pos
  exact Real.le_sqrt_of_sq_le hsq_le

lemma sum_upper_half_char_norm_le {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ‖∑ n ∈ Finset.Icc ((p + 1) / 2) (p - 1), zmodChar p (-t * (n : ZMod p))‖ ≤
      (p : ℝ) * (Real.log p + 1) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let I : Finset ℕ := Finset.Icc ((p + 1) / 2) (p - 1)
  have herr_term : ∀ t : ZMod p, t ≠ 0 →
      ‖∑ n ∈ I, zmodChar p (-t * (n : ZMod p))‖ ≤
        (p : ℝ) / (2 * ((min t.val (p - t.val) : ℕ) : ℝ)) := by
    intro t ht
    have hneg_ne : -t ≠ 0 := neg_ne_zero.mpr ht
    let w : ℂ := zmodChar p (-t)
    have hpow : ∀ n : ℕ, zmodChar p (-t * (n : ZMod p)) = w ^ n := by
      intro n
      rw [mul_comm, zmodChar_nsmul hp_pos]
    simp_rw [hpow]
    have hgeom := geom_sum_Icc_norm_le (norm_zmodChar p (-t)) (zmodChar_ne_one hp_pos hneg_ne)
      ((p + 1) / 2) (p - 1)
    have hw_norm_eq : ‖w - 1‖ = 2 * Real.sin (Real.pi * (t.val : ℝ) / (p : ℝ)) := by
      have hconj : ‖w - 1‖ = ‖zmodChar p t - 1‖ := by
        have h1 : w - 1 = star (zmodChar p t - 1) := by
          rw [star_sub, star_one, star_zmodChar hp_pos]
        rw [h1, norm_star]
      rw [hconj]
      unfold zmodChar
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) / (p : ℂ) =
          (((2 * Real.pi * (t.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      have ht_lt : t.val < p := ZMod.val_lt t
      have hθ0 : 0 ≤ 2 * Real.pi * (t.val : ℝ) / (p : ℝ) := by positivity
      have hθ2pi : 2 * Real.pi * (t.val : ℝ) / (p : ℝ) ≤ 2 * Real.pi := by
        rw [div_le_iff₀ hpR_pos]
        have : (t.val : ℝ) ≤ p := Nat.cast_le.mpr ht_lt.le
        nlinarith [Real.pi_pos]
      rw [norm_exp_sub_one_eq_two_sin _ hθ0 hθ2pi]
      congr 2; ring
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 ↦ ht ((ZMod.val_eq_zero t).mp h0))
    have ht_lt : t.val < p := ZMod.val_lt t
    have hmin_pos : (0 : ℝ) < ((min t.val (p - t.val) : ℕ) : ℝ) := by
      have : 0 < min t.val (p - t.val) := lt_min ht_pos (Nat.sub_pos_of_lt ht_lt)
      exact Nat.cast_pos.mpr this
    have hjordan : 4 * ((min t.val (p - t.val) : ℕ) : ℝ) / (p : ℝ) ≤ ‖w - 1‖ := by
      rw [hw_norm_eq]
      have hsin_eq : Real.sin (Real.pi * (t.val : ℝ) / (p : ℝ)) =
          Real.sin (Real.pi * ((min t.val (p - t.val) : ℕ) : ℝ) / (p : ℝ)) := by
        rcases le_total t.val (p - t.val) with hle | hle
        · rw [min_eq_left hle]
        · rw [min_eq_right hle]
          have hsub : Real.pi * ((p - t.val : ℕ) : ℝ) / (p : ℝ) =
              Real.pi - Real.pi * (t.val : ℝ) / (p : ℝ) := by
            rw [Nat.cast_sub ht_lt.le]
            field_simp [hpR_pos.ne']
          rw [hsub, Real.sin_pi_sub]
      rw [hsin_eq]
      have hm_le : 2 * min t.val (p - t.val) ≤ p := by omega
      have harg_le : Real.pi * ((min t.val (p - t.val) : ℕ) : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hpR_pos two_pos]
        have hmR : 2 * ((min t.val (p - t.val) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hm_le
        nlinarith [Real.pi_pos]
      have hj := Real.mul_le_sin (by positivity) harg_le
      have hsimp : 2 / Real.pi * (Real.pi * ((min t.val (p - t.val) : ℕ) : ℝ) / (p : ℝ)) =
          2 * ((min t.val (p - t.val) : ℕ) : ℝ) / (p : ℝ) := by
        field_simp [Real.pi_pos.ne', hpR_pos.ne']
      have h2 : 2 * (2 * ((min t.val (p - t.val) : ℕ) : ℝ) / (p : ℝ)) =
          4 * ((min t.val (p - t.val) : ℕ) : ℝ) / (p : ℝ) := by ring
      linarith
    calc ‖∑ n ∈ I, w ^ n‖ ≤ 2 / ‖w - 1‖ := hgeom
      _ ≤ 2 / (4 * ((min t.val (p - t.val) : ℕ) : ℝ) / (p : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hjordan
      _ = (p : ℝ) / (2 * ((min t.val (p - t.val) : ℕ) : ℝ)) := by
        field_simp [hpR_pos.ne', hmin_pos.ne']
        ring
  calc ∑ t ∈ Finset.univ.erase (0 : ZMod p),
          ‖∑ n ∈ I, zmodChar p (-t * (n : ZMod p))‖
      ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p),
          (p : ℝ) / (2 * ((min t.val (p - t.val) : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun t ht ↦ herr_term t (Finset.mem_erase.mp ht).1
    _ = ((p : ℝ) / 2) *
          ∑ t ∈ Finset.univ.erase (0 : ZMod p), (1 : ℝ) / ((min t.val (p - t.val) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
    _ ≤ (p : ℝ) * (Real.log p + 1) := by
        have hsum_k : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
              (1 : ℝ) / ((min t.val (p - t.val) : ℕ) : ℝ) =
            ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / ((min k (p - k) : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun t _ ↦ t.val) ?_ ?_ ?_ ?_
          · intro t ht
            have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
            have hp1 : 0 < t.val := Nat.pos_of_ne_zero (fun h0 ↦ ht0 ((ZMod.val_eq_zero t).mp h0))
            have hp2' : t.val < p := ZMod.val_lt t
            exact Finset.mem_Icc.mpr ⟨hp1, by omega⟩
          · intro t₁ _ t₂ _ h; exact ZMod.val_injective p h
          · intro k hk
            rw [Finset.mem_Icc] at hk
            refine ⟨(k : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
              ZMod.val_natCast_of_lt (by omega)⟩
            intro h0
            have := ZMod.val_natCast_of_lt (a := k) (n := p) (by omega)
            rw [h0, ZMod.val_zero] at this
            omega
          · intro _ _; rfl
        have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
        let m := (p - 1) / 2
        have hm1 : 1 ≤ m := by omega
        have h2m : 2 * m = p - 1 := by omega
        have hIcc_split : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hIcc_disj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          rw [Finset.mem_Icc] at hk1 hk2; omega
        have hsum_half : ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℝ) / ((min k (p - k) : ℕ) : ℝ) =
            2 * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
          rw [hIcc_split, Finset.sum_union hIcc_disj]
          have hleft : ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((min k (p - k) : ℕ) : ℝ) =
              ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hle : k ≤ p - k := by omega
            rw [min_eq_left hle]
          have hright : ∑ k ∈ Finset.Icc (m + 1) (p - 1), (1 : ℝ) / ((min k (p - k) : ℕ) : ℝ) =
              ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_bij (fun k _ ↦ p - k) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
            · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
            · intro k hk; rw [Finset.mem_Icc] at hk
              exact ⟨p - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Icc] at hk
              have hle : p - k ≤ k := by omega
              rw [min_eq_right hle]
          rw [hleft, hright]; ring
        have hharm : ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ Real.log p + 1 := by
          have hm_le_p : m ≤ p := by omega
          calc ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)
              ≤ Real.log m + 1 := harmonic_sum_le_log_add_one m hm1
            _ ≤ Real.log p + 1 :=
              add_le_add (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm_le_p)) le_rfl
        rw [hsum_k, hsum_half]
        calc ((p : ℝ) / 2) * (2 * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ))
            = (p : ℝ) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by ring
          _ ≤ (p : ℝ) * (Real.log p + 1) := mul_le_mul_of_nonneg_left hharm hpR_pos.le

lemma card_subgroup_inter_upper_half_le {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (H : Subgroup (ZMod p)ˣ) :
    (((Finset.Icc ((p + 1) / 2) (p - 1)).filter
      (fun n : ℕ ↦ ∃ u : (ZMod p)ˣ, u ∈ H ∧ (u : ZMod p) = (n : ZMod p))).card : ℝ) ≤
    (Fintype.card H : ℝ) / 2 + Real.sqrt p * (Real.log p + 1) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let F : ZMod p → ℂ := fun t ↦ ∑ u : H, zmodChar p (t * ((u : (ZMod p)ˣ) : ZMod p))
  let I : Finset ℕ := Finset.Icc ((p + 1) / 2) (p - 1)
  let H_nat : Finset ℕ := I.filter (fun n ↦ ∃ u : (ZMod p)ˣ, u ∈ H ∧ (u : ZMod p) = (n : ZMod p))
  have hFourier : ((p : ℂ) * (H_nat.card : ℂ)) =
      ∑ t : ZMod p, F t * ∑ n ∈ I, zmodChar p (-t * (n : ZMod p)) := by
    have h1 : ∀ (u : H) (n : ℕ), n ∈ I →
        ∑ t : ZMod p, zmodChar p (t * (((u : (ZMod p)ˣ) : ZMod p) - (n : ZMod p))) =
        if ((u : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) then (p : ℂ) else 0 := by
      intro u n _
      rw [sum_zmodChar_mul hp_pos]
      simp [sub_eq_zero]
    have h2 : ∑ t : ZMod p, F t * ∑ n ∈ I, zmodChar p (-t * (n : ZMod p)) =
        ∑ n ∈ I, ∑ u : H, if ((u : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) then (p : ℂ) else 0 := by
      calc ∑ t : ZMod p, F t * ∑ n ∈ I, zmodChar p (-t * (n : ZMod p))
          = ∑ t : ZMod p, ∑ u : H, ∑ n ∈ I,
              zmodChar p (t * (((u : (ZMod p)ˣ) : ZMod p) - (n : ZMod p))) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            dsimp only [F]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [← zmodChar_add hp_pos]
            congr 1; ring
        _ = ∑ u : H, ∑ t : ZMod p, ∑ n ∈ I,
              zmodChar p (t * (((u : (ZMod p)ˣ) : ZMod p) - (n : ZMod p))) := Finset.sum_comm
        _ = ∑ u : H, ∑ n ∈ I, ∑ t : ZMod p,
              zmodChar p (t * (((u : (ZMod p)ˣ) : ZMod p) - (n : ZMod p))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ n ∈ I, ∑ u : H, ∑ t : ZMod p,
              zmodChar p (t * (((u : (ZMod p)ˣ) : ZMod p) - (n : ZMod p))) := Finset.sum_comm
        _ = ∑ n ∈ I, ∑ u : H,
              if ((u : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) then (p : ℂ) else 0 :=
            Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun u _ ↦ h1 u n hn
    rw [h2]
    have h3 : ∀ n ∈ I, (∑ u : H, if ((u : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) then (p : ℂ) else 0) =
        if n ∈ H_nat then (p : ℂ) else 0 := by
      intro n hn
      by_cases hmem : n ∈ H_nat
      · rw [if_pos hmem]
        have hex : ∃ u : (ZMod p)ˣ, u ∈ H ∧ (u : ZMod p) = (n : ZMod p) :=
          (Finset.mem_filter.mp hmem).2
        obtain ⟨u₀, hu₀H, hu₀eq⟩ := hex
        let u₀' : H := ⟨u₀, hu₀H⟩
        have huniq : ∀ u : H, (((u : (ZMod p)ˣ) : ZMod p) = (n : ZMod p)) ↔ u = u₀' := by
          intro u
          constructor
          · intro h; exact Subtype.ext (Units.ext (h.trans hu₀eq.symm))
          · rintro rfl; exact hu₀eq
        simp_rw [huniq]
        simp
      · rw [if_neg hmem]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [if_neg]
        intro heq
        exact hmem (Finset.mem_filter.mpr ⟨hn, u.1, u.2, heq⟩)
    rw [Finset.sum_congr rfl h3, ← Finset.sum_filter]
    have hfilt : I.filter (· ∈ H_nat) = H_nat := by
      ext n; simp [H_nat]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit : ((p : ℂ) * (H_nat.card : ℂ)) =
      (Fintype.card H : ℂ) * (I.card : ℂ) +
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), F t * ∑ n ∈ I, zmodChar p (-t * (n : ZMod p)) := by
    rw [hFourier, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    simp [F, zmodChar_zero]
  have hI_card : (I.card : ℝ) ≤ (p : ℝ) / 2 := by
    have hcard : I.card = p - 1 + 1 - (p + 1) / 2 := Nat.card_Icc _ _
    have hle : 2 * I.card ≤ p := by omega
    have hleR : (2 : ℝ) * (I.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
    linarith
  have herr_sum : ‖∑ t ∈ Finset.univ.erase (0 : ZMod p),
        F t * ∑ n ∈ I, zmodChar p (-t * (n : ZMod p))‖ ≤
      Real.sqrt p * (p : ℝ) * (Real.log p + 1) := by
    calc ‖∑ t ∈ Finset.univ.erase (0 : ZMod p),
            F t * ∑ n ∈ I, zmodChar p (-t * (n : ZMod p))‖
        ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p),
            ‖F t * ∑ n ∈ I, zmodChar p (-t * (n : ZMod p))‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p),
            Real.sqrt p * ‖∑ n ∈ I, zmodChar p (-t * (n : ZMod p))‖ := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (gauss_sum_subgroup_norm_le H (Finset.mem_erase.mp ht).1) (norm_nonneg _)
      _ = Real.sqrt p * ∑ t ∈ Finset.univ.erase (0 : ZMod p),
            ‖∑ n ∈ I, zmodChar p (-t * (n : ZMod p))‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt p * ((p : ℝ) * (Real.log p + 1)) :=
          mul_le_mul_of_nonneg_left (sum_upper_half_char_norm_le hp2) (Real.sqrt_nonneg _)
      _ = Real.sqrt p * (p : ℝ) * (Real.log p + 1) := by ring
  -- Take real parts of hsplit and divide by p
  have hre := congrArg Complex.re hsplit
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
    Complex.add_re] at hre
  have herr_re : (∑ t ∈ Finset.univ.erase (0 : ZMod p),
        F t * ∑ n ∈ I, zmodChar p (-t * (n : ZMod p))).re ≤
      Real.sqrt p * (p : ℝ) * (Real.log p + 1) :=
    (Complex.re_le_norm _).trans herr_sum
  have hmain : (p : ℝ) * (H_nat.card : ℝ) ≤
      (Fintype.card H : ℝ) * ((p : ℝ) / 2) + Real.sqrt p * (p : ℝ) * (Real.log p + 1) := by
    have h1 : (Fintype.card H : ℝ) * (I.card : ℝ) ≤ (Fintype.card H : ℝ) * ((p : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hI_card (Nat.cast_nonneg _)
    linarith
  have hdiv : (H_nat.card : ℝ) ≤
      (Fintype.card H : ℝ) / 2 + Real.sqrt p * (Real.log p + 1) := by
    have h2 : (p : ℝ) * (H_nat.card : ℝ) ≤
        (p : ℝ) * ((Fintype.card H : ℝ) / 2 + Real.sqrt p * (Real.log p + 1)) := by
      linarith
    exact le_of_mul_le_mul_left h2 hpR_pos
  exact hdiv

/-!
## Part 2: Cyclic group character decay and greedy subset-product covering
-/

lemma norm_one_add_exp_div_two_le {d r : ℕ} (hd : 0 < d) (hr : r < d) :
    ‖(1 + Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ))) / 2‖ ≤
      1 - 2 * (((min r (d - r) : ℕ) : ℝ) / (d : ℝ)) ^ 2 := by
  let m := min r (d - r)
  have hm_le : 2 * m ≤ d := by omega
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_div_le : (m : ℝ) / (d : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hdR_pos two_pos]
    have : 2 * (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm_le
    linarith
  have hrhs_nn : 0 ≤ 1 - 2 * ((m : ℝ) / (d : ℝ)) ^ 2 := by
    have hsq : ((m : ℝ) / (d : ℝ)) ^ 2 ≤ (1 / 2) ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg m) hdR_pos.le]
    linarith
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn]
  -- Compute ‖(1 + exp(i θ)) / 2‖^2 = 1 - sin(θ / 2)^2
  let θ : ℝ := 2 * Real.pi * (r : ℝ) / (d : ℝ)
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [harg]
  have hnorm_sq : ‖(1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ ^ 2 =
      1 - Real.sin (θ / 2) ^ 2 := by
    rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply,
      Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.one_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero, Complex.add_im, Complex.one_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add]
    have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    nlinarith
  rw [hnorm_sq]
  have hsin_eq : Real.sin (θ / 2) = Real.sin (Real.pi * (m : ℝ) / (d : ℝ)) := by
    have hθ2 : θ / 2 = Real.pi * (r : ℝ) / (d : ℝ) := by simp only [θ]; ring
    rw [hθ2]
    rcases le_total r (d - r) with hle | hle
    · simp only [m, min_eq_left hle]
    · simp only [m, min_eq_right hle]
      have hsub : Real.pi * ((d - r : ℕ) : ℝ) / (d : ℝ) =
          Real.pi - Real.pi * (r : ℝ) / (d : ℝ) := by
        rw [Nat.cast_sub hr.le]
        field_simp [hdR_pos.ne']
      rw [hsub, Real.sin_pi_sub]
  have harg_le : Real.pi * (m : ℝ) / (d : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hdR_pos two_pos]
    have : 2 * (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm_le
    nlinarith [Real.pi_pos]
  have hjordan : 2 * ((m : ℝ) / (d : ℝ)) ≤ Real.sin (θ / 2) := by
    rw [hsin_eq]
    have hj := Real.mul_le_sin (by positivity) harg_le
    have hsimp : 2 / Real.pi * (Real.pi * (m : ℝ) / (d : ℝ)) = 2 * ((m : ℝ) / (d : ℝ)) := by
      field_simp [Real.pi_pos.ne', hdR_pos.ne']
    linarith
  have hsin_sq : (2 * ((m : ℝ) / (d : ℝ))) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
    sq_le_sq' (by linarith [div_nonneg (Nat.cast_nonneg m) hdR_pos.le]) hjordan
  nlinarith

/-- Any finite cyclic commutative group `K` of order `h` admits a group isomorphism
    `φ : K → ZMod h` (in additive notation: `φ (x * y) = φ x + φ y`). -/
lemma exists_dlog_cyclic (K : Type*) [CommGroup K] [Fintype K] [IsCyclic K] :
    ∃ φ : K ≃ ZMod (Fintype.card K), ∀ x y : K, φ (x * y) = φ x + φ y := by
  have : NeZero (Fintype.card K) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  have hord : orderOf g = Fintype.card K := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    simpa [Nat.card_eq_fintype_card] using h1
  let f : ZMod (Fintype.card K) → K := fun m ↦ g ^ m.val
  have hf_add : ∀ a b : ZMod (Fintype.card K), f (a + b) = f a * f b := by
    intro a b
    dsimp only [f]
    rw [← pow_add, ZMod.val_add]
    have hpow : ∀ n : ℕ, g ^ (n % Fintype.card K) = g ^ n := fun n ↦ by
      rw [← hord]; exact pow_mod_orderOf g n
    exact hpow (a.val + b.val)
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have ha : a.val < orderOf g := by rw [hord]; exact ZMod.val_lt a
    have hb : b.val < orderOf g := by rw [hord]; exact ZMod.val_lt b
    have hval : a.val = b.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : g ^ (b.val - a.val) = 1 := by
          have : g ^ a.val * g ^ (b.val - a.val) = g ^ a.val * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le, hab, mul_one]
          exact mul_left_cancel this
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        have hpos : 0 < b.val - a.val := Nat.sub_pos_of_lt hlt
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · have hpow : g ^ (a.val - b.val) = 1 := by
          have : g ^ b.val * g ^ (a.val - b.val) = g ^ b.val * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hgt.le, ← hab, mul_one]
          exact mul_left_cancel this
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        have hpos : 0 < a.val - b.val := Nat.sub_pos_of_lt hgt
        have hle := Nat.le_of_dvd hpos hdvd
        omega
    exact ZMod.val_injective _ hval
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [ZMod.card]⟩
  let e : ZMod (Fintype.card K) ≃ K := Equiv.ofBijective f hf_bij
  refine ⟨e.symm, fun x y ↦ ?_⟩
  apply e.injective
  rw [Equiv.apply_symm_apply]
  change x * y = f (e.symm x + e.symm y)
  rw [hf_add]
  change x * y = e (e.symm x) * e (e.symm y)
  simp

/-- Uniform character decay + greedy subset-product covering of a finite cyclic group `K`. -/
theorem cyclic_subset_prod_cover {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
    [IsCyclic K] (B : Finset K) (Δ : ℕ) (n₀ : ℕ)
    (hB_pos : 0 < B.card) (hΔ_pos : 0 < Δ) (hΔ_le : 4 * Δ ≤ B.card)
    (hEsc : ∀ L : Subgroup K, L < ⊤ → Δ ≤ (B.filter (· ∉ L)).card)
    (hn₀_le : 2 * n₀ ≤ Δ)
    (hn₀_decay : ((Fintype.card K : ℝ) - 1) *
      (1 - ((B.card : ℝ) / (Fintype.card K : ℝ)) ^ 2 * (Δ : ℝ) / (16 * (B.card : ℝ))) ^ n₀ < 1) :
    ∃ S ⊆ B, S.card ≤ n₀ ∧ ∀ t : K, ∃ E ⊆ S, E.prod id = t := by
  let h : ℕ := Fintype.card K
  have hh_pos : 0 < h := Fintype.card_pos
  have : NeZero h := ⟨hh_pos.ne'⟩
  obtain ⟨φ, hφ_mul⟩ := exists_dlog_cyclic K
  have hφ_one : φ 1 = 0 := by
    have h1 := hφ_mul 1 1
    rw [mul_one] at h1
    have h2 : φ 1 + 0 = φ 1 + φ 1 := by rw [add_zero]; exact h1
    exact (add_left_cancel h2).symm
  have hφ_inv : ∀ x : K, φ x⁻¹ = -φ x := by
    intro x
    have h1 := hφ_mul x x⁻¹
    rw [mul_inv_cancel, hφ_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  let χ : ZMod h → K → ℂ := fun j x ↦ zmodChar h (j * φ x)
  have hχ_mul : ∀ j (x y : K), χ j (x * y) = χ j x * χ j y := by
    intro j x y
    simp only [χ, hφ_mul, mul_add, zmodChar_add hh_pos]
  have hχ_one : ∀ j, χ j 1 = 1 := by
    intro j; simp [χ, hφ_one, zmodChar_zero]
  have hχ_prod : ∀ j (E : Finset K), χ j (E.prod id) = ∏ x ∈ E, χ j x := by
    intro j E
    induction E using Finset.induction_on with
    | empty => simp [hχ_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, id_eq, hχ_mul, ih, Finset.prod_insert ha]
  let α : ℝ := (B.card : ℝ) / (h : ℝ)
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hB_pos) (Nat.cast_pos.mpr hh_pos)
  -- Step A: For every j ≠ 0, at least Δ elements b ∈ B satisfy ‖(1 + χ j b)/2‖ ≤ 1 - α^2 / 8
  have hdecay_set : ∀ j : ZMod h, j ≠ 0 →
      Δ ≤ (B.filter (fun b ↦ ‖(1 + χ j b) / 2‖ ≤ 1 - α ^ 2 / 8)).card := by
    intro j hj
    let g₀ : ℕ := Nat.gcd j.val h
    let d : ℕ := h / g₀
    have hg₀_dvd_h : g₀ ∣ h := Nat.gcd_dvd_right j.val h
    have hg₀_dvd_j : g₀ ∣ j.val := Nat.gcd_dvd_left j.val h
    have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right j.val hh_pos
    have hd_mul : g₀ * d = h := Nat.mul_div_cancel' hg₀_dvd_h
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 ↦ hj ((ZMod.val_eq_zero j).mp h0))
    have hj_lt : j.val < h := ZMod.val_lt j
    have hg₀_lt : g₀ < h := (Nat.le_of_dvd hj_pos hg₀_dvd_j).trans_lt hj_lt
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt; push Not at hlt
      have : g₀ * d ≤ g₀ * 1 := Nat.mul_le_mul_left g₀ (by omega)
      omega
    have hd_pos : 0 < d := by omega
    have : NeZero d := ⟨hd_pos.ne'⟩
    have hd_dvd_h : d ∣ h := ⟨g₀, by rw [mul_comm, hd_mul]⟩
    -- Define r(x) = ((j.val / g₀) * (φ x).val) % d
    let j' : ℕ := j.val / g₀
    have hj'_mul : g₀ * j' = j.val := Nat.mul_div_cancel' hg₀_dvd_j
    have hj'_coprime : Nat.Coprime j' d := Nat.coprime_div_gcd_div_gcd hg₀_pos
    let rmap : K → ℕ := fun x ↦ (j' * (φ x).val) % d
    have hrmap_lt : ∀ x : K, rmap x < d := fun x ↦ Nat.mod_lt _ hd_pos
    -- Relate χ j x to exp(2πi * rmap x / d)
    have hχ_eq : ∀ x : K, χ j x = Complex.exp (2 * Real.pi * Complex.I * (rmap x : ℂ) / (d : ℂ)) := by
      intro x
      dsimp only [χ, zmodChar]
      have hval : (j * φ x).val = (j.val * (φ x).val) % h := ZMod.val_mul j (φ x)
      have hdiv1 : j.val * (φ x).val = (j * φ x).val + h * ((j.val * (φ x).val) / h) := by
        rw [hval, add_comm]; exact (Nat.div_add_mod _ _).symm
      have hdiv2 : j' * (φ x).val = rmap x + d * ((j' * (φ x).val) / d) := by
        dsimp only [rmap]; rw [add_comm]; exact (Nat.div_add_mod _ _).symm
      have hdiv1' : (j.val * (φ x).val : ℂ) / (h : ℂ) =
          ((j * φ x).val : ℂ) / (h : ℂ) + (((j.val * (φ x).val) / h : ℕ) : ℂ) := by
        have hmC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
        have hC : ((j.val * (φ x).val : ℕ) : ℂ) =
            ((j * φ x).val : ℂ) + (h : ℂ) * (((j.val * (φ x).val) / h : ℕ) : ℂ) := by
          exact_mod_cast hdiv1
        rw [← Nat.cast_mul, hC]; field_simp [hmC]
      have hdiv2' : (j' * (φ x).val : ℂ) / (d : ℂ) =
          (rmap x : ℂ) / (d : ℂ) + (((j' * (φ x).val) / d : ℕ) : ℂ) := by
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hC : ((j' * (φ x).val : ℕ) : ℂ) =
            (rmap x : ℂ) + (d : ℂ) * (((j' * (φ x).val) / d : ℕ) : ℂ) := by
          exact_mod_cast hdiv2
        rw [← Nat.cast_mul, hC]; field_simp [hdC]
      have hcancel : (j.val * (φ x).val : ℂ) / (h : ℂ) = (j' * (φ x).val : ℂ) / (d : ℂ) := by
        have hg₀C : (g₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg₀_pos.ne'
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hhC : (h : ℂ) = (g₀ : ℂ) * (d : ℂ) := by exact_mod_cast hd_mul.symm
        have hjC : (j.val : ℂ) = (g₀ : ℂ) * (j' : ℂ) := by exact_mod_cast hj'_mul.symm
        rw [hhC, hjC]; field_simp [hg₀C, hdC]
      let q₁ : ℤ := ((j' * (φ x).val) / d : ℕ)
      let q₂ : ℤ := ((j.val * (φ x).val) / h : ℕ)
      have hdiff : 2 * (Real.pi : ℂ) * Complex.I * ((j * φ x).val : ℂ) / (h : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (rmap x : ℂ) / (d : ℂ) +
          ((q₁ - q₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hrat : ((j * φ x).val : ℂ) / (h : ℂ) - (rmap x : ℂ) / (d : ℂ) =
            (q₁ : ℂ) - (q₂ : ℂ) := by
          dsimp only [q₁, q₂]
          rw [Int.cast_natCast, Int.cast_natCast]
          linear_combination -hdiv1' + hcancel + hdiv2'
        rw [Int.cast_sub]
        linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hrat
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hnorm_bd : ∀ x : K,
        ‖(1 + χ j x) / 2‖ ≤ 1 - 2 * (((min (rmap x) (d - rmap x) : ℕ) : ℝ) / (d : ℝ)) ^ 2 := by
      intro x
      rw [hχ_eq x]
      exact norm_one_add_exp_div_two_le hd_pos (hrmap_lt x)
    -- Case split: d ≤ 4 / α vs 4 / α < d
    by_cases hd_le : (d : ℝ) ≤ 4 / α
    · -- Case 1: kernel L = {x : K | rmap x = 0} is a proper subgroup of K
      let L : Subgroup K :=
        { carrier := {x : K | rmap x = 0}
          mul_mem' := by
            intro a b ha hb
            change (j' * (φ (a * b)).val) % d = 0
            change (j' * (φ a).val) % d = 0 at ha
            change (j' * (φ b).val) % d = 0 at hb
            have hadd : (φ (a * b)).val % d = ((φ a).val + (φ b).val) % d := by
              rw [hφ_mul, ZMod.val_add]
              exact Nat.mod_mod_of_dvd _ hd_dvd_h
            have h1 : (j' * (φ (a * b)).val) % d = (j' * ((φ a).val + (φ b).val)) % d := by
              rw [Nat.mul_mod, hadd, ← Nat.mul_mod]
            rw [h1, mul_add, Nat.add_mod, ha, hb]; simp
          one_mem' := by change (j' * (φ 1).val) % d = 0; simp [hφ_one]
          inv_mem' := by
            intro a ha
            change (j' * (φ a⁻¹).val) % d = 0
            change (j' * (φ a).val) % d = 0 at ha
            have hsum : (φ a + φ a⁻¹).val = 0 := by rw [hφ_inv, add_neg_cancel, ZMod.val_zero]
            have hdvd_sum : d ∣ (φ a).val + (φ a⁻¹).val := by
              have h1 : h ∣ (φ a).val + (φ a⁻¹).val := by
                rw [Nat.dvd_iff_mod_eq_zero, ← ZMod.val_add, hsum]
              exact hd_dvd_h.trans h1
            have hdvd_a : d ∣ j' * (φ a).val := Nat.dvd_of_mod_eq_zero ha
            have hdvd_tot : d ∣ j' * (φ a).val + j' * (φ a⁻¹).val := by
              rw [← mul_add]; exact dvd_mul_of_dvd_right hdvd_sum j'
            have hdvd_inv : d ∣ j' * (φ a⁻¹).val := (Nat.dvd_add_right hdvd_a).mp hdvd_tot
            exact Nat.mod_eq_zero_of_dvd hdvd_inv }
      have hL_lt : L < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        let x₁ : K := φ.symm (1 : ZMod h)
        have hx₁ : x₁ ∈ L := by rw [htop]; trivial
        change (j' * (φ x₁).val) % d = 0 at hx₁
        have hval1 : (φ x₁).val = 1 := by
          simp only [x₁, Equiv.apply_symm_apply]
          have hh2 : 1 < h := by omega
          exact ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt hh2)
        rw [hval1, mul_one] at hx₁
        have hdvd : d ∣ j' := Nat.dvd_of_mod_eq_zero hx₁
        have hd1 : d = 1 := Nat.eq_one_of_dvd_one (hj'_coprime.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
        omega
      have hsub : B.filter (· ∉ L) ⊆ B.filter (fun b ↦ ‖(1 + χ j b) / 2‖ ≤ 1 - α ^ 2 / 8) := by
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        refine ⟨hb.1, ?_⟩
        have hr_ne : rmap b ≠ 0 := hb.2
        have hmin_ge1 : 1 ≤ min (rmap b) (d - rmap b) := by
          have hr_lt := hrmap_lt b; omega
        have hratio : α / 4 ≤ ((min (rmap b) (d - rmap b) : ℕ) : ℝ) / (d : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((min (rmap b) (d - rmap b) : ℕ) : ℝ) := by exact_mod_cast hmin_ge1
          have h2 : α / 4 ≤ 1 / (d : ℝ) := by
            rw [div_le_div_iff₀ four_pos (Nat.cast_pos.mpr hd_pos)]
            have := (le_div_iff₀ hα_pos).mp hd_le
            linarith
          exact h2.trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg d))
        have hsq : (α / 4) ^ 2 ≤ (((min (rmap b) (d - rmap b) : ℕ) : ℝ) / (d : ℝ)) ^ 2 := by
          have hnn : (0 : ℝ) ≤ ((min (rmap b) (d - rmap b) : ℕ) : ℝ) / (d : ℝ) := by positivity
          exact sq_le_sq' (by linarith) hratio
        calc ‖(1 + χ j b) / 2‖ ≤ 1 - 2 * (((min (rmap b) (d - rmap b) : ℕ) : ℝ) / (d : ℝ)) ^ 2 := hnorm_bd b
          _ ≤ 1 - 2 * (α / 4) ^ 2 := by linarith
          _ = 1 - α ^ 2 / 8 := by ring
      exact (hEsc L hL_lt).trans (Finset.card_le_card hsub)
    · -- Case 2: d > 4 / α; fiber counting!
      push Not at hd_le
      let m_cut : ℕ := Nat.floor (α * (d : ℝ) / 4)
      have hαd_gt : 4 < α * (d : ℝ) := by rwa [div_lt_iff₀ hα_pos, mul_comm] at hd_le
      have hm_cut_ge1 : 1 ≤ m_cut := Nat.le_floor (by linarith)
      have hm_cut_le : (m_cut : ℝ) ≤ α * (d : ℝ) / 4 := Nat.floor_le (by positivity)
      -- Count elements of K with rmap x = c for any fixed c < d: exactly g₀ elements!
      have hfiber : ∀ c : ℕ, c < d → (Finset.univ.filter (fun x : K ↦ rmap x = c)).card = g₀ := by
        intro c hc
        -- Bijection from Fin g₀ to the fiber:
        -- Since Coprime j' d, there is a unique c₀ : ZMod d with (j' : ZMod d) * c₀ = c
        let u : (ZMod d)ˣ := ZMod.unitOfCoprime j' hj'_coprime
        let c₀ : ℕ := ((u⁻¹ : (ZMod d)ˣ) * (c : ZMod d)).val
        have hc₀_lt : c₀ < d := ZMod.val_lt _
        have hc₀_mul : (j' * c₀) % d = c := by
          have h1 : ((j' * c₀ : ℕ) : ZMod d) = (c : ZMod d) := by
            push_cast
            have hu : (u : ZMod d) = (j' : ZMod d) := ZMod.coe_unitOfCoprime j' hj'_coprime
            rw [← hu, ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul]
          have h2 := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hc] at h2
          exact h2
        have hbij : (Finset.univ.filter (fun x : K ↦ rmap x = c)).card =
            (Finset.range g₀).card := by
          refine Finset.card_bij (fun x _ ↦ (φ x).val / d) ?_ ?_ ?_
          · intro x _
            rw [Finset.mem_range]
            have hx_lt : (φ x).val < h := ZMod.val_lt (φ x)
            rw [← hd_mul] at hx_lt
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          · intro x₁ hx₁ x₂ hx₂ hdiv_eq
            rw [Finset.mem_filter] at hx₁ hx₂
            have hmod : (φ x₁).val % d = (φ x₂).val % d := by
              have h1 : ((j' * (φ x₁).val : ℕ) : ZMod d) = ((j' * (φ x₂).val : ℕ) : ZMod d) := by
                have := congrArg (Nat.cast (R := ZMod d)) (hx₁.2.trans hx₂.2.symm)
                simpa only [rmap, ZMod.natCast_mod] using this
              have hu : (u : ZMod d) = (j' : ZMod d) := ZMod.coe_unitOfCoprime j' hj'_coprime
              push_cast at h1
              rw [← hu] at h1
              have h2 : ((φ x₁).val : ZMod d) = ((φ x₂).val : ZMod d) := by
                have := congrArg (fun z : ZMod d ↦ ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * z) h1
                simpa [← mul_assoc] using this
              have h3 := congrArg ZMod.val h2
              simpa only [ZMod.val_natCast] using h3
            have hval_eq : (φ x₁).val = (φ x₂).val := by
              rw [← Nat.div_add_mod (φ x₁).val d, ← Nat.div_add_mod (φ x₂).val d, hdiv_eq, hmod]
            exact φ.injective (ZMod.val_injective h hval_eq)
          · intro q hq
            rw [Finset.mem_range] at hq
            let m_nat : ℕ := d * q + c₀
            have hm_lt : m_nat < h := by
              rw [← hd_mul]
              have hle : d * (q + 1) ≤ g₀ * d := by
                rw [mul_comm g₀ d]; exact Nat.mul_le_mul_left d hq
              have hmul : d * (q + 1) = d * q + d := by ring
              omega
            let x : K := φ.symm (m_nat : ZMod h)
            have hφx_val : (φ x).val = m_nat := by
              simp only [x, Equiv.apply_symm_apply]
              exact ZMod.val_natCast_of_lt hm_lt
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only [rmap]
              rw [hφx_val]
              have h1 : (j' * (d * q + c₀)) % d = (j' * c₀) % d := by
                rw [mul_add, show j' * (d * q) = d * (j' * q) by ring, Nat.mul_add_mod]
              rw [h1, hc₀_mul]
            · rw [hφx_val]
              simp only [m_nat]
              rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hc₀_lt, add_zero]
        rw [hbij, Finset.card_range]
      -- The set of c < d with min c (d - c) ≤ m_cut has size ≤ 2 * m_cut + 1
      let badC : Finset ℕ := (Finset.range d).filter (fun c ↦ min c (d - c) ≤ m_cut)
      have hbadC_card : badC.card ≤ 2 * m_cut + 1 := by
        have hsub : badC ⊆ Finset.Icc 0 m_cut ∪ Finset.Icc (d - m_cut) (d - 1) := by
          intro c hc
          rw [Finset.mem_filter, Finset.mem_range] at hc
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
          rcases le_or_gt c m_cut with h1 | h1
          · left; omega
          · right
            have h2 : d - c ≤ m_cut := by
              have := hc.2
              rcases le_total c (d - c) with hle | hle
              · rw [min_eq_left hle] at this; omega
              · rw [min_eq_right hle] at this; exact this
            omega
        calc badC.card ≤ (Finset.Icc 0 m_cut ∪ Finset.Icc (d - m_cut) (d - 1)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Icc 0 m_cut).card + (Finset.Icc (d - m_cut) (d - 1)).card :=
              Finset.card_union_le _ _
          _ ≤ (m_cut + 1) + m_cut := by
              rw [Nat.card_Icc, Nat.card_Icc]; omega
          _ = 2 * m_cut + 1 := by ring
      -- Bad elements of B (with min (rmap b) (d - rmap b) ≤ m_cut) have size ≤ (2*m_cut + 1) * g₀
      let badB : Finset K := B.filter (fun b ↦ min (rmap b) (d - rmap b) ≤ m_cut)
      have hbadB_le : badB.card ≤ badC.card * g₀ := by
        have hsub : badB ⊆ badC.biUnion (fun c ↦ Finset.univ.filter (fun x : K ↦ rmap x = c)) := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [Finset.mem_biUnion]
          exact ⟨rmap b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrmap_lt b), hb.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        calc badB.card
            ≤ (badC.biUnion (fun c ↦ Finset.univ.filter (fun x : K ↦ rmap x = c))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ c ∈ badC, (Finset.univ.filter (fun x : K ↦ rmap x = c)).card :=
              Finset.card_biUnion_le
          _ = ∑ _c ∈ badC, g₀ :=
              Finset.sum_congr rfl fun c hc ↦ hfiber c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
          _ = badC.card * g₀ := by simp
      have hbadB_R : (badB.card : ℝ) ≤ (3 / 4) * (B.card : ℝ) := by
        have h1 : (badB.card : ℝ) ≤ (2 * (m_cut : ℝ) + 1) * (g₀ : ℝ) := by
          have : badB.card ≤ (2 * m_cut + 1) * g₀ :=
            hbadB_le.trans (Nat.mul_le_mul_right g₀ hbadC_card)
          exact_mod_cast this
        have h2 : 2 * (m_cut : ℝ) + 1 ≤ 3 * (m_cut : ℝ) := by
          have : (1 : ℝ) ≤ (m_cut : ℝ) := by exact_mod_cast hm_cut_ge1
          linarith
        have hgd : (g₀ : ℝ) * (d : ℝ) = (h : ℝ) := by exact_mod_cast hd_mul
        calc (badB.card : ℝ) ≤ (2 * (m_cut : ℝ) + 1) * (g₀ : ℝ) := h1
          _ ≤ (3 * (m_cut : ℝ)) * (g₀ : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
          _ ≤ (3 * (α * (d : ℝ) / 4)) * (g₀ : ℝ) := by gcongr
          _ = (3 / 4) * (α * ((g₀ : ℝ) * (d : ℝ))) := by ring
          _ = (3 / 4) * (B.card : ℝ) := by
            rw [hgd]; simp only [α]
            have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
            field_simp [hhR]
      -- Good elements of B: min (rmap b) (d - rmap b) > m_cut
      let goodB : Finset K := B.filter (fun b ↦ ¬(min (rmap b) (d - rmap b) ≤ m_cut))
      have hgood_card : Δ ≤ goodB.card := by
        have hsum : badB.card + goodB.card = B.card :=
          Finset.card_filter_add_card_filter_not _
        have hgood_R : (B.card : ℝ) / 4 ≤ (goodB.card : ℝ) := by
          have hsumR : (badB.card : ℝ) + (goodB.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsum
          linarith
        have hΔR : (Δ : ℝ) ≤ (B.card : ℝ) / 4 := by
          have : (4 : ℝ) * (Δ : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hΔ_le
          linarith
        exact_mod_cast hΔR.trans hgood_R
      have hgood_sub : goodB ⊆ B.filter (fun b ↦ ‖(1 + χ j b) / 2‖ ≤ 1 - α ^ 2 / 8) := by
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        refine ⟨hb.1, ?_⟩
        have hgt : m_cut < min (rmap b) (d - rmap b) := Nat.lt_of_not_ge hb.2
        have hgtR : α * (d : ℝ) / 4 < ((min (rmap b) (d - rmap b) : ℕ) : ℝ) := by
          have h1 : α * (d : ℝ) / 4 < (m_cut : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (m_cut : ℝ) + 1 ≤ ((min (rmap b) (d - rmap b) : ℕ) : ℝ) := by exact_mod_cast hgt
          linarith
        have hratio : α / 4 < ((min (rmap b) (d - rmap b) : ℕ) : ℝ) / (d : ℝ) := by
          rw [lt_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
          linarith
        have hsq : (α / 4) ^ 2 ≤ (((min (rmap b) (d - rmap b) : ℕ) : ℝ) / (d : ℝ)) ^ 2 :=
          sq_le_sq' (by
            have hnn : (0 : ℝ) ≤ ((min (rmap b) (d - rmap b) : ℕ) : ℝ) / (d : ℝ) := by positivity
            linarith) hratio.le
        calc ‖(1 + χ j b) / 2‖ ≤ 1 - 2 * (((min (rmap b) (d - rmap b) : ℕ) : ℝ) / (d : ℝ)) ^ 2 := hnorm_bd b
          _ ≤ 1 - 2 * (α / 4) ^ 2 := by linarith
          _ = 1 - α ^ 2 / 8 := by ring
      exact hgood_card.trans (Finset.card_le_card hgood_sub)
  -- Step B: Greedy potential induction
  let Φ : Finset K → ℝ := fun S ↦
    ∑ j ∈ Finset.univ.erase (0 : ZMod h), ‖∏ b ∈ S, ((1 + χ j b) / 2)‖
  let β : ℝ := α ^ 2 * (Δ : ℝ) / (16 * (B.card : ℝ))
  have hβ_pos : 0 < β := by positivity
  have hgreedy : ∀ n : ℕ, 2 * n ≤ Δ →
      ∃ S ⊆ B, S.card = n ∧ Φ S ≤ ((h : ℝ) - 1) * (1 - β) ^ n := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨∅, Finset.empty_subset _, Finset.card_empty, ?_⟩
      simp only [Φ, Finset.prod_empty, norm_one, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, pow_zero]
      have hh1 : 1 ≤ h := hh_pos
      rw [Nat.cast_sub hh1, Nat.cast_one]
    | succ k ih =>
      obtain ⟨S, hSB, hScard, hSΦ⟩ := ih (by omega)
      let U := B \ S
      have hUcard : U.card = B.card - k := by
        rw [Finset.card_sdiff_of_subset hSB, hScard]
      have hU_pos : 0 < U.card := by omega
      have hU_ne : U.Nonempty := Finset.card_pos.mp hU_pos
      -- Bound ∑ b ∈ U, ‖(1 + χ j b) / 2‖ ≤ |U| * (1 - β) for every j ≠ 0
      have hterm_avg : ∀ j ∈ Finset.univ.erase (0 : ZMod h),
          ∑ b ∈ U, ‖(1 + χ j b) / 2‖ ≤ (U.card : ℝ) * (1 - β) := by
        intro j hj
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        let G := B.filter (fun b ↦ ‖(1 + χ j b) / 2‖ ≤ 1 - α ^ 2 / 8)
        let GU := G \ S
        have hGU_sub : GU ⊆ U := Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl
        have hGU_card : Δ - k ≤ GU.card := by
          have h1 : G.card ≤ GU.card + S.card := by
            have : G ⊆ GU ∪ S := by
              intro x hx
              by_cases hxS : x ∈ S
              · exact Finset.mem_union_right _ hxS
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
            exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
          have hG : Δ ≤ G.card := hdecay_set j hj0
          omega
        have hnorm_le1 : ∀ b : K, ‖(1 + χ j b) / 2‖ ≤ 1 := by
          intro b
          rw [norm_div, Complex.norm_ofNat]
          have : ‖1 + χ j b‖ ≤ ‖(1 : ℂ)‖ + ‖χ j b‖ := norm_add_le _ _
          rw [norm_one, norm_zmodChar] at this
          linarith
        have hsplit_U : ∑ b ∈ U, ‖(1 + χ j b) / 2‖ =
            (∑ b ∈ GU, ‖(1 + χ j b) / 2‖) + (∑ b ∈ U \ GU, ‖(1 + χ j b) / 2‖) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hGU_sub]
        have hsum_GU : ∑ b ∈ GU, ‖(1 + χ j b) / 2‖ ≤ (GU.card : ℝ) * (1 - α ^ 2 / 8) := by
          calc ∑ b ∈ GU, ‖(1 + χ j b) / 2‖
              ≤ ∑ _b ∈ GU, (1 - α ^ 2 / 8) :=
                Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
            _ = (GU.card : ℝ) * (1 - α ^ 2 / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hsum_rest : ∑ b ∈ U \ GU, ‖(1 + χ j b) / 2‖ ≤ ((U \ GU).card : ℝ) := by
          calc ∑ b ∈ U \ GU, ‖(1 + χ j b) / 2‖ ≤ ∑ _b ∈ U \ GU, (1 : ℝ) :=
                Finset.sum_le_sum fun b _ ↦ hnorm_le1 b
            _ = ((U \ GU).card : ℝ) := by simp
        have hcard_add : (GU.card : ℝ) + ((U \ GU).card : ℝ) = (U.card : ℝ) := by
          exact_mod_cast (Finset.card_union_of_disjoint Finset.disjoint_sdiff).symm.trans
            (congrArg Finset.card (Finset.union_sdiff_of_subset hGU_sub))
        have hGU_half : (Δ : ℝ) / 2 ≤ (GU.card : ℝ) := by
          have h1 : Δ ≤ 2 * (Δ - k) := by omega
          have h2 : Δ ≤ 2 * GU.card := h1.trans (Nat.mul_le_mul_left 2 hGU_card)
          have h2R : (Δ : ℝ) ≤ 2 * (GU.card : ℝ) := by exact_mod_cast h2
          linarith
        have hU_le_B : (U.card : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset)
        have hβ_le : (U.card : ℝ) * β ≤ (GU.card : ℝ) * (α ^ 2 / 8) := by
          calc (U.card : ℝ) * β
              ≤ (B.card : ℝ) * (α ^ 2 * (Δ : ℝ) / (16 * (B.card : ℝ))) :=
                mul_le_mul_of_nonneg_right hU_le_B hβ_pos.le
            _ = ((Δ : ℝ) / 2) * (α ^ 2 / 8) := by
                have hBR : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
                field_simp [hBR]; ring
            _ ≤ (GU.card : ℝ) * (α ^ 2 / 8) :=
                mul_le_mul_of_nonneg_right hGU_half (by positivity)
        linarith
      -- Average Φ(insert b S) over b ∈ U
      have hsum_Φ : ∑ b ∈ U, Φ (insert b S) ≤ (U.card : ℝ) * ((1 - β) * Φ S) := by
        have hrew : ∑ b ∈ U, Φ (insert b S) =
            ∑ j ∈ Finset.univ.erase (0 : ZMod h),
              ‖∏ x ∈ S, ((1 + χ j x) / 2)‖ * ∑ b ∈ U, ‖(1 + χ j b) / 2‖ := by
          dsimp only [Φ]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
          rw [Finset.prod_insert hbS, norm_mul, mul_comm]
        rw [hrew]
        calc ∑ j ∈ Finset.univ.erase (0 : ZMod h),
                ‖∏ x ∈ S, ((1 + χ j x) / 2)‖ * ∑ b ∈ U, ‖(1 + χ j b) / 2‖
            ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod h),
                ‖∏ x ∈ S, ((1 + χ j x) / 2)‖ * ((U.card : ℝ) * (1 - β)) :=
              Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_left (hterm_avg j hj) (norm_nonneg _)
          _ = (U.card : ℝ) * ((1 - β) * Φ S) := by
              rw [← Finset.sum_mul]; dsimp only [Φ]; ring
      obtain ⟨b, hbU, hb_le⟩ := Finset.exists_le_of_sum_le (f := fun b ↦ Φ (insert b S))
        (g := fun _ ↦ (1 - β) * Φ S) hU_ne (by simpa [Finset.sum_const, nsmul_eq_mul] using hsum_Φ)
      have hbB : b ∈ B := (Finset.mem_sdiff.mp hbU).1
      have hbS : b ∉ S := (Finset.mem_sdiff.mp hbU).2
      have h1sub_nn : 0 ≤ 1 - β := by
        have hα1 : α ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr hh_pos)]
          exact_mod_cast Finset.card_le_univ B
        have hΔB : (Δ : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast (by omega : Δ ≤ B.card)
        have hβ1 : β ≤ 1 / 16 := by
          dsimp only [β]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hαsq : α ^ 2 ≤ 1 := by nlinarith
          nlinarith
        linarith
      refine ⟨insert b S, Finset.insert_subset hbB hSB, by rw [Finset.card_insert_of_notMem hbS, hScard], ?_⟩
      calc Φ (insert b S) ≤ (1 - β) * Φ S := hb_le
        _ ≤ (1 - β) * (((h : ℝ) - 1) * (1 - β) ^ k) := mul_le_mul_of_nonneg_left hSΦ h1sub_nn
        _ = ((h : ℝ) - 1) * (1 - β) ^ (k + 1) := by rw [pow_succ]; ring
  -- Step C: Take S of size n₀; Φ(S) < 1 implies every t ∈ K is a subset product of S
  obtain ⟨S, hSB, hScard, hSΦ⟩ := hgreedy n₀ hn₀_le
  have hΦ_lt1 : Φ S < 1 := hSΦ.trans_lt hn₀_decay
  refine ⟨S, hSB, hScard.le, fun t ↦ ?_⟩
  -- Character orthogonality for subset products of S hitting t
  have horth : ((S.powerset.filter (fun E ↦ E.prod id = t)).card : ℂ) / (2 : ℂ) ^ S.card =
      ((h : ℂ)⁻¹) * (1 + ∑ j ∈ Finset.univ.erase (0 : ZMod h),
        χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2)) := by
    have h1 : (h : ℂ) * ((S.powerset.filter (fun E ↦ E.prod id = t)).card : ℂ) =
        ∑ j : ZMod h, χ j t⁻¹ * ∏ b ∈ S, (1 + χ j b) := by
      have hpow_sum : ∀ j : ZMod h, ∏ b ∈ S, (1 + χ j b) =
          ∑ E ∈ S.powerset, χ j (E.prod id) := by
        intro j
        rw [Finset.prod_one_add]
        exact Finset.sum_congr rfl fun E _ ↦ (hχ_prod j E).symm
      simp_rw [hpow_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ E ∈ S.powerset,
          ∑ j : ZMod h, χ j t⁻¹ * χ j (E.prod id) = if E.prod id = t then (h : ℂ) else 0 := by
        intro E _
        have heq : ∀ j : ZMod h, χ j t⁻¹ * χ j (E.prod id) =
            zmodChar h (j * (φ (E.prod id) - φ t)) := by
          intro j
          rw [← hχ_mul]
          simp only [χ, hφ_mul, hφ_inv]
          congr 1; ring
        simp_rw [heq, sum_zmodChar_mul hh_pos, sub_eq_zero]
        have hiff : φ (E.prod id) = φ t ↔ E.prod id = t := φ.injective.eq_iff
        simp only [hiff]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsplit : ∑ j : ZMod h, χ j t⁻¹ * ∏ b ∈ S, (1 + χ j b) =
        (2 : ℂ) ^ S.card + ∑ j ∈ Finset.univ.erase (0 : ZMod h),
          χ j t⁻¹ * ∏ b ∈ S, (1 + χ j b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod h))]
      congr 1
      have h0 : ∀ x : K, χ 0 x = 1 := fun x ↦ by simp [χ, zmodChar_zero]
      simp [h0, one_add_one_eq_two]
    have hdiv2 : ∀ j : ZMod h,
        (∏ b ∈ S, (1 + χ j b)) / (2 : ℂ) ^ S.card = ∏ b ∈ S, ((1 + χ j b) / 2) := by
      intro j
      rw [Finset.prod_div_distrib, Finset.prod_const]
    have hhC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
    have h2C : (2 : ℂ) ^ S.card ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hsplit] at h1
    have h2 : ((S.powerset.filter (fun E ↦ E.prod id = t)).card : ℂ) / (2 : ℂ) ^ S.card =
        (h : ℂ)⁻¹ * (((2 : ℂ) ^ S.card + ∑ j ∈ Finset.univ.erase (0 : ZMod h),
          χ j t⁻¹ * ∏ b ∈ S, (1 + χ j b)) / (2 : ℂ) ^ S.card) := by
      rw [← h1]
      field_simp [hhC, h2C]
    rw [h2, add_div, div_self h2C, Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc, hdiv2]
  have hre := congrArg Complex.re horth
  have hlhs_re : (((S.powerset.filter (fun E ↦ E.prod id = t)).card : ℂ) / (2 : ℂ) ^ S.card).re =
      ((S.powerset.filter (fun E ↦ E.prod id = t)).card : ℝ) / (2 : ℝ) ^ S.card := by
    have : ((S.powerset.filter (fun E ↦ E.prod id = t)).card : ℂ) / (2 : ℂ) ^ S.card =
        ((((S.powerset.filter (fun E ↦ E.prod id = t)).card : ℝ) / (2 : ℝ) ^ S.card : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hrhs_re : (((h : ℂ)⁻¹) * (1 + ∑ j ∈ Finset.univ.erase (0 : ZMod h),
        χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2))).re =
      (h : ℝ)⁻¹ * (1 + (∑ j ∈ Finset.univ.erase (0 : ZMod h),
        χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2)).re) := by
    have hinv : ((h : ℂ)⁻¹) = (((h : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.re_ofReal_mul]
    simp
  have herr_re : |(∑ j ∈ Finset.univ.erase (0 : ZMod h),
        χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2)).re| ≤ Φ S := by
    calc |(∑ j ∈ Finset.univ.erase (0 : ZMod h),
            χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2)).re|
        ≤ ‖∑ j ∈ Finset.univ.erase (0 : ZMod h),
            χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod h),
            ‖χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2)‖ := norm_sum_le _ _
      _ = Φ S := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_zmodChar, one_mul]
  rw [hlhs_re, hrhs_re] at hre
  have hpos_rhs : 0 < ((S.powerset.filter (fun E ↦ E.prod id = t)).card : ℝ) / (2 : ℝ) ^ S.card := by
    rw [hre]
    have h1 : 0 < 1 + (∑ j ∈ Finset.univ.erase (0 : ZMod h),
        χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2)).re := by
      linarith [neg_abs_le (∑ j ∈ Finset.univ.erase (0 : ZMod h),
        χ j t⁻¹ * ∏ b ∈ S, ((1 + χ j b) / 2)).re]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hh_pos)) h1
  have hcard_pos : 0 < (S.powerset.filter (fun E ↦ E.prod id = t)).card := by
    by_contra h0; push Not at h0
    have h0' : (S.powerset.filter (fun E ↦ E.prod id = t)).card = 0 := Nat.eq_zero_of_le_zero h0
    rw [h0', Nat.cast_zero, zero_div] at hpos_rhs
    exact lt_irrefl 0 hpos_rhs
  obtain ⟨E, hE⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_powerset] at hE
  exact ⟨E, hE.1, hE.2⟩

/-!
## Part 3: Subgroup descent and main theorem assuming PNT
-/

lemma card_filter_add_not {α : Type*} (s : Finset α) (P : α → Prop) :
    (s.filter P).card + (s.filter (fun x ↦ ¬ P x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1; ext x; by_cases h : P x <;> simp [h]

/-- Subgroup descent starting from `(H, r)` with invariant `2^r * |H| ≤ p - 1`, `|A₀ \ H| ≤ r * Δ`,
    and stopping with `r < M`. -/
lemma subgroup_descent {p : ℕ} [Fact p.Prime]
    (A₀ : Finset (ZMod p)ˣ)
    (Δ M : ℕ)
    (hstep : ∀ H : Subgroup (ZMod p)ˣ, ∀ r : ℕ,
      2 ^ r * Fintype.card H ≤ p - 1 →
      (A₀.filter (· ∉ H)).card ≤ r * Δ →
      r ≤ M →
      ∀ L : Subgroup (ZMod p)ˣ, L < H →
      ((A₀.filter (· ∈ H)).filter (· ∉ L)).card < Δ →
      r + 1 < M) :
    ∀ k : ℕ, ∀ (H : Subgroup (ZMod p)ˣ) (r : ℕ),
      M - r ≤ k →
      2 ^ r * Fintype.card H ≤ p - 1 →
      (A₀.filter (· ∉ H)).card ≤ r * Δ →
      r ≤ M →
      ∃ K : Subgroup (ZMod p)ˣ, ∃ r' : ℕ,
        r' ≤ M ∧
        2 ^ r' * Fintype.card K ≤ p - 1 ∧
        (A₀.filter (· ∉ K)).card ≤ r' * Δ ∧
        ∀ L : Subgroup (ZMod p)ˣ, L < K → Δ ≤ ((A₀.filter (· ∈ K)).filter (· ∉ L)).card := by
  intro k
  induction k with
  | zero =>
    intro H r hMr hpow hdrop hrM
    have hr_eq : r = M := by omega
    refine ⟨H, r, hrM, hpow, hdrop, fun L hLH ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have := hstep H r hpow hdrop hrM L hLH hlt
    omega
  | succ k ih =>
    intro H r hMr hpow hdrop hrM
    by_cases hex : ∃ L : Subgroup (ZMod p)ˣ, L < H ∧ ((A₀.filter (· ∈ H)).filter (· ∉ L)).card < Δ
    · obtain ⟨L, hLH, hLsmall⟩ := hex
      have hr1_lt : r + 1 < M := hstep H r hpow hdrop hrM L hLH hLsmall
      -- 2 * |L| ≤ |H| because L < H is a proper subgroup of finite group
      have hcard_L_lt : Fintype.card L < Fintype.card H := by
        have hsub : (L : Set (ZMod p)ˣ).toFinset ⊂ (H : Set (ZMod p)ˣ).toFinset := by
          rw [Set.toFinset_ssubset_toFinset]
          exact hLH
        have hlt := Finset.card_lt_card hsub
        simpa [Set.toFinset_card] using hlt
      have hcard_dvd : Fintype.card L ∣ Fintype.card H := by
        let L' : Subgroup H := L.subgroupOf H
        have h1 : Fintype.card L' ∣ Fintype.card H := by
          simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card L'
        have heq : Fintype.card L' = Fintype.card L := by
          refine Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, hLH.le y.2⟩, y.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rwa [heq] at h1
      have h2L : 2 * Fintype.card L ≤ Fintype.card H := by
        obtain ⟨q, hq⟩ := hcard_dvd
        have hq2 : 2 ≤ q := by
          rcases eq_or_ne q 0 with rfl | hq0
          · simp [Fintype.card_ne_zero] at hq
          · rcases eq_or_ne q 1 with rfl | hq1
            · rw [mul_one] at hq; omega
            · omega
        calc 2 * Fintype.card L = Fintype.card L * 2 := mul_comm _ _
          _ ≤ Fintype.card L * q := Nat.mul_le_mul_left _ hq2
          _ = Fintype.card H := hq.symm
      have hpow' : 2 ^ (r + 1) * Fintype.card L ≤ p - 1 := by
        calc 2 ^ (r + 1) * Fintype.card L = 2 ^ r * (2 * Fintype.card L) := by ring
          _ ≤ 2 ^ r * Fintype.card H := Nat.mul_le_mul_left _ h2L
          _ ≤ p - 1 := hpow
      have hdrop' : (A₀.filter (· ∉ L)).card ≤ (r + 1) * Δ := by
        have hsub : A₀.filter (· ∉ L) ⊆ A₀.filter (· ∉ H) ∪ (A₀.filter (· ∈ H)).filter (· ∉ L) := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          by_cases hxH : x ∈ H
          · right; exact ⟨⟨hx.1, hxH⟩, hx.2⟩
          · left; exact ⟨hx.1, hxH⟩
        calc (A₀.filter (· ∉ L)).card
            ≤ (A₀.filter (· ∉ H)).card + ((A₀.filter (· ∈ H)).filter (· ∉ L)).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ r * Δ + Δ := Nat.add_le_add hdrop hLsmall.le
          _ = (r + 1) * Δ := by ring
      exact ih L (r + 1) (by omega) hpow' hdrop' hr1_lt.le
    · push Not at hex
      exact ⟨H, r, hrM, hpow, hdrop, hex⟩

/-- Helper: elementary asymptotic facts we need for large primes `p`. -/
lemma eventually_log_bounds :
    ∃ N₁ : ℕ, ∀ p : ℕ, N₁ ≤ p →
      100 ≤ p ∧
      (1000 : ℝ) ≤ Real.log p ∧
      Real.log (Real.log p) / Real.log p ≤ 1 / 1000 ∧
      2 * Real.sqrt p * (Real.log p + 1) ≤ (p : ℝ) / (100 * Real.log p) ∧
      ((Nat.log 2 (Nat.ceil (2 * Real.log p)) + 1 : ℕ) : ℝ) ≤ 10 * Real.log (Real.log p) + 10 ∧
      (1000 : ℝ) * (Real.log p) ^ 4 + 10 ≤ (p : ℝ) / (20 * (Real.log p) ^ 2) ∧
      (1.2 : ℝ) * Real.log p < (Nat.log 2 p : ℝ) := by
  have ht1 : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_log_atTop
      |>.congr (fun x ↦ by simp)
  have ht2 : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x * (Real.log x + 1) * (100 * Real.log x) / x)
      atTop (𝓝 0) := by
    have hlog2 : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [Real.rpow_two] using
        (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    have hlog1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    have hcomb := (hlog2.const_mul 200).add (hlog1.const_mul 200)
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsqrt : Real.sqrt x / x = (x ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow]
      have hsq : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
        rw [← Real.rpow_add hx]; norm_num
      have hne : x ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      field_simp [hne, hx.ne']
      linarith
    have hne : x ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    calc 200 * (Real.log x ^ 2 / x ^ ((1 : ℝ) / 2)) + 200 * (Real.log x / x ^ ((1 : ℝ) / 2))
        = (200 * Real.log x ^ 2 + 200 * Real.log x) * (x ^ ((1 : ℝ) / 2))⁻¹ := by ring
      _ = (200 * Real.log x ^ 2 + 200 * Real.log x) * (Real.sqrt x / x) := by rw [hsqrt]
      _ = 2 * Real.sqrt x * (Real.log x + 1) * (100 * Real.log x) / x := by ring
  have ht3 : Tendsto (fun x : ℝ ↦ (1000 * Real.log x ^ 4 + 10) * (20 * Real.log x ^ 2) / x)
      atTop (𝓝 0) := by
    have h6 : Tendsto (fun x : ℝ ↦ Real.log x ^ 6 / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (6 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have hcomb := (h6.const_mul 20000).add (h2.const_mul 200)
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    ring
  have hev : ∀ᶠ x : ℝ in atTop,
      100 ≤ x ∧
      1000 ≤ Real.log x ∧
      Real.log (Real.log x) / Real.log x ≤ 1 / 1000 ∧
      2 * Real.sqrt x * (Real.log x + 1) * (100 * Real.log x) / x ≤ 1 ∧
      (1000 * Real.log x ^ 4 + 10) * (20 * Real.log x ^ 2) / x ≤ 1 := by
    filter_upwards [eventually_ge_atTop (100 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (1000 : ℝ),
      (ht1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))),
      (ht2.eventually (gt_mem_nhds zero_lt_one)),
      (ht3.eventually (gt_mem_nhds zero_lt_one))] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3.le, h4.le, h5.le⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨Nat.ceil (max X₀ 100), fun p hp ↦ ?_⟩
  have hpX : X₀ ≤ (p : ℝ) := (le_max_left X₀ 100).trans (Nat.le_of_ceil_le hp)
  obtain ⟨h100, hlog10, hll, hsqrt, hpow4⟩ := hX₀ p hpX
  have hp_pos : (0 : ℝ) < p := by linarith
  have hlog_pos : 0 < Real.log p := by linarith
  have hlog2_lt : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  refine ⟨by exact_mod_cast h100, hlog10, hll, ?_, ?_, ?_, ?_⟩
  · have hmul := (div_le_one hp_pos).mp hsqrt
    exact (le_div_iff₀ (by positivity)).mpr hmul
  · -- Nat.log 2 (ceil (2 * log p)) + 1 ≤ 10 * log (log p) + 10
    let c : ℕ := Nat.ceil (2 * Real.log p)
    have hc_pos : 0 < c := Nat.ceil_pos.mpr (by linarith)
    have hc_le : (c : ℝ) ≤ 2 * Real.log p + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h2pow : (2 : ℝ) ^ (Nat.log 2 c) ≤ (c : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hc_pos.ne'
    have hlog_pow : (Nat.log 2 c : ℝ) * Real.log 2 ≤ Real.log (c : ℝ) := by
      have h := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at h
    have hlog_c : Real.log (c : ℝ) ≤ Real.log (3 * Real.log p) :=
      Real.log_le_log (Nat.cast_pos.mpr hc_pos) (by linarith)
    have hlog3 : Real.log (3 * Real.log p) = Real.log 3 + Real.log (Real.log p) :=
      Real.log_mul (by norm_num) hlog_pos.ne'
    have hlog3_le : Real.log 3 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hll_nn : 0 ≤ Real.log (Real.log p) := Real.log_nonneg (by linarith)
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hnat_le : (Nat.log 2 c : ℝ) ≤ (2 + Real.log (Real.log p)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    have hdiv_le : (2 + Real.log (Real.log p)) / Real.log 2 ≤ 10 * Real.log (Real.log p) + 9 := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    push_cast
    linarith
  · have hmul := (div_le_one hp_pos).mp hpow4
    exact (le_div_iff₀ (by positivity)).mpr hmul
  · -- 1.2 * log p < Nat.log 2 p
    have h2pow : (p : ℝ) < (2 : ℝ) ^ (Nat.log 2 p + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    have hlog_lt := Real.log_lt_log hp_pos h2pow
    rw [Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    nlinarith

lemma theta_diff_div_tendsto_one
    (hPNT : Filter.Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) Filter.atTop (nhds 1)) :
    Tendsto
      (fun p : ℕ ↦ (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) /
        ((p : ℝ) / 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℕ ↦ Chebyshev.theta ((p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ))
        atTop (𝓝 1) := by
      refine hPNT.comp ?_
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil (max b 0) + 1, fun n hn ↦ ?_⟩
      have hle : Nat.ceil (max b 0) ≤ n - 1 := by omega
      exact (le_max_left b 0).trans (Nat.le_of_ceil_le hle)
    have h2 : Tendsto (fun p : ℕ ↦ Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ) / (((p - 1) / 2 : ℕ) : ℝ))
        atTop (𝓝 1) := by
      refine hPNT.comp ?_
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨2 * Nat.ceil (max b 0) + 1, fun n hn ↦ ?_⟩
      have hle : Nat.ceil (max b 0) ≤ (n - 1) / 2 := by omega
      exact (le_max_left b 0).trans (Nat.le_of_ceil_le hle)
    have hr1 : Tendsto (fun p : ℕ ↦ ((p - 1 : ℕ) : ℝ) / ((p : ℝ) / 2)) atTop (𝓝 2) := by
      have ht : Tendsto (fun p : ℕ ↦ (2 : ℝ) - 2 / (p : ℝ)) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with p hp
      rw [Nat.cast_sub hp, Nat.cast_one]
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hpR]
    have hr2_sub : Tendsto (fun p : ℕ ↦ (((p - 1) / 2 : ℕ) : ℝ) / ((p : ℝ) / 2) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun p : ℕ ↦ (4 : ℝ) / (p : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with p hp
        rw [Real.norm_eq_abs, abs_le]
        have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hlo : (p : ℝ) - 2 ≤ 2 * (((p - 1) / 2 : ℕ) : ℝ) := by
          have : p - 2 ≤ 2 * ((p - 1) / 2) := by omega
          have hR : ((p - 2 : ℕ) : ℝ) ≤ (2 * ((p - 1) / 2) : ℕ) := by exact_mod_cast this
          rw [Nat.cast_sub hp, Nat.cast_mul] at hR; norm_num at hR ⊢; linarith
        have hhi : 2 * (((p - 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by
          have : 2 * ((p - 1) / 2) ≤ p := by omega
          exact_mod_cast this
        constructor
        · have hge : -(4 / (p : ℝ)) + 1 ≤ (((p - 1) / 2 : ℕ) : ℝ) / ((p : ℝ) / 2) := by
            rw [le_div_iff₀ (by positivity)]
            have h1' : (-(4 / (p : ℝ)) + 1) * ((p : ℝ) / 2) = (p : ℝ) / 2 - 2 := by
              field_simp [hpR.ne']; ring
            linarith
          linarith
        · have hle : (((p - 1) / 2 : ℕ) : ℝ) / ((p : ℝ) / 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have hnn : (0 : ℝ) ≤ 4 / (p : ℝ) := by positivity
          linarith
      · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hr2 : Tendsto (fun p : ℕ ↦ (((p - 1) / 2 : ℕ) : ℝ) / ((p : ℝ) / 2)) atTop (𝓝 1) := by
      have hadd := hr2_sub.add_const (1 : ℝ)
      rw [zero_add] at hadd
      exact hadd.congr (fun _ ↦ by ring)
    have hprod := (h1.mul hr1).sub (h2.mul hr2)
    have hlim : (1 : ℝ) * 2 - 1 * 1 = 1 := by norm_num
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with p hp
    have hp1 : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp2 : (((p - 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpR : (p : ℝ) / 2 ≠ 0 := by positivity
    field_simp [hp1, hp2, hpR]

noncomputable def toZModUnit (p : ℕ) [Fact p.Prime] (n : ℕ) : (ZMod p)ˣ :=
  if h : (n : ZMod p) ≠ 0 then Units.mk0 (n : ZMod p) h else 1

lemma toZModUnit_val {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {n : ℕ} (hn : n ∈ Finset.Icc ((p + 1) / 2) (p - 1)) :
    ((toZModUnit p n : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) := by
  rw [Finset.mem_Icc] at hn
  have hne : (n : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff n p).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  simp [toZModUnit, hne]

lemma toZModUnit_injOn {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    Set.InjOn (toZModUnit p) (Finset.Icc ((p + 1) / 2) (p - 1) : Set ℕ) := by
  intro a ha b hb hab
  have h1 := congrArg Units.val hab
  rw [toZModUnit_val hp2 ha, toZModUnit_val hp2 hb] at h1
  have h2 := congrArg ZMod.val h1
  rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2

lemma exists_good_subgroup {p : ℕ} [Fact p.Prime]
    (hp100 : 100 ≤ p)
    (hlog10 : (1000 : ℝ) ≤ Real.log p)
    (hll : Real.log (Real.log p) / Real.log p ≤ 1 / 1000)
    (hsqrt_bd : 2 * Real.sqrt p * (Real.log p + 1) ≤ (p : ℝ) / (100 * Real.log p))
    (hM_bd : ((Nat.log 2 (Nat.ceil (2 * Real.log p)) + 1 : ℕ) : ℝ) ≤ 10 * Real.log (Real.log p) + 10)
    (hIp_lo : (0.48 : ℝ) * (p : ℝ) / Real.log p ≤
      (((Finset.Icc ((p + 1) / 2) (p - 1)).filter Nat.Prime).card : ℝ)) :
    let A₀ : Finset (ZMod p)ˣ :=
      ((Finset.Icc ((p + 1) / 2) (p - 1)).filter Nat.Prime).image (toZModUnit p)
    let Δ : ℕ := Nat.floor ((A₀.card : ℝ) / Real.log p)
    let M : ℕ := Nat.log 2 (Nat.ceil (2 * Real.log p)) + 1
    ∃ K : Subgroup (ZMod p)ˣ, ∃ r' : ℕ,
      r' ≤ M ∧
      2 ^ r' * Fintype.card K ≤ p - 1 ∧
      (0.9 : ℝ) * (p : ℝ) / Real.log p ≤ (Fintype.card K : ℝ) ∧
      (A₀.filter (· ∉ K)).card ≤ r' * Δ ∧
      ∀ L : Subgroup (ZMod p)ˣ, L < K → Δ ≤ ((A₀.filter (· ∈ K)).filter (· ∉ L)).card := by
  intro A₀ Δ M
  have hp : p.Prime := Fact.out
  have hp2 : 2 < p := by omega
  have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog_pos : 0 < Real.log p := by linarith
  let I_primes : Finset ℕ := (Finset.Icc ((p + 1) / 2) (p - 1)).filter Nat.Prime
  have hA₀_card : A₀.card = I_primes.card :=
    Finset.card_image_of_injOn ((toZModUnit_injOn hp2).mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))
  have hΔ_le_R : (Δ : ℝ) ≤ (A₀.card : ℝ) / Real.log p := Nat.floor_le (by positivity)
  have hMΔ_small : ((M + 1 : ℕ) : ℝ) * (Δ : ℝ) ≤ (0.03 : ℝ) * (A₀.card : ℝ) := by
    have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 10 * Real.log (Real.log p) + 11 := by push_cast; linarith
    have hll_mul : Real.log (Real.log p) ≤ Real.log p / 1000 := by
      have := (div_le_iff₀ hlog_pos).mp hll
      linarith
    have hM_div : ((M + 1 : ℕ) : ℝ) / Real.log p ≤ 0.03 := by
      rw [div_le_iff₀ hlog_pos]
      linarith
    calc ((M + 1 : ℕ) : ℝ) * (Δ : ℝ)
        ≤ ((M + 1 : ℕ) : ℝ) * ((A₀.card : ℝ) / Real.log p) :=
          mul_le_mul_of_nonneg_left hΔ_le_R (Nat.cast_nonneg _)
      _ = (((M + 1 : ℕ) : ℝ) / Real.log p) * (A₀.card : ℝ) := by ring
      _ ≤ (0.03 : ℝ) * (A₀.card : ℝ) :=
          mul_le_mul_of_nonneg_right hM_div (Nat.cast_nonneg _)
  have hL_large : ∀ L : Subgroup (ZMod p)ˣ,
      (A₀.filter (· ∉ L)).card ≤ (M + 1) * Δ →
      (0.9 : ℝ) * (p : ℝ) / Real.log p ≤ (Fintype.card L : ℝ) := by
    intro L hLdrop
    have hcard_in : (0.97 : ℝ) * (A₀.card : ℝ) ≤ ((A₀.filter (· ∈ L)).card : ℝ) := by
      have hsum : (A₀.filter (· ∈ L)).card + (A₀.filter (· ∉ L)).card = A₀.card :=
        card_filter_add_not A₀ (· ∈ L)
      have hsumR : ((A₀.filter (· ∈ L)).card : ℝ) + ((A₀.filter (· ∉ L)).card : ℝ) = (A₀.card : ℝ) := by
        exact_mod_cast hsum
      have hdropR : ((A₀.filter (· ∉ L)).card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
        exact_mod_cast hLdrop
      linarith
    have hA₀_lo : (0.48 : ℝ) * (p : ℝ) / Real.log p ≤ (A₀.card : ℝ) := by
      rw [hA₀_card]; exact hIp_lo
    let I_L : Finset ℕ := (Finset.Icc ((p + 1) / 2) (p - 1)).filter
      (fun n ↦ ∃ u : (ZMod p)ˣ, u ∈ L ∧ (u : ZMod p) = (n : ZMod p))
    have hin_le_IL : (A₀.filter (· ∈ L)).card ≤ I_L.card := by
      have hcard_eq : (A₀.filter (· ∈ L)).card = (I_primes.filter (fun q ↦ toZModUnit p q ∈ L)).card := by
        symm
        refine Finset.card_bij (fun q _ ↦ toZModUnit p q) ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨Finset.mem_image_of_mem (toZModUnit p) hq.1, hq.2⟩
        · intro q₁ hq₁ q₂ hq₂ h
          exact toZModUnit_injOn hp2 (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1 h
        · intro u hu
          rw [Finset.mem_filter] at hu
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu.1
          exact ⟨q, Finset.mem_filter.mpr ⟨hq, hu.2⟩, rfl⟩
      rw [hcard_eq]
      refine Finset.card_le_card fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      have hqI := (Finset.mem_filter.mp hq.1).1
      exact Finset.mem_filter.mpr ⟨hqI, toZModUnit p q, hq.2, toZModUnit_val hp2 hqI⟩
    have hIL_R : (0.465 : ℝ) * ((p : ℝ) / Real.log p) ≤ (I_L.card : ℝ) := by
      have h1 : ((A₀.filter (· ∈ L)).card : ℝ) ≤ (I_L.card : ℝ) := Nat.cast_le.mpr hin_le_IL
      have h2 : (0.48 : ℝ) * ((p : ℝ) / Real.log p) ≤ (A₀.card : ℝ) := by
        simpa [mul_div_assoc] using hA₀_lo
      have h3 : (0 : ℝ) ≤ (p : ℝ) / Real.log p := by positivity
      linarith
    have hequid := card_subgroup_inter_upper_half_le hp2 L
    have hL_ge : 2 * (I_L.card : ℝ) - 2 * Real.sqrt p * (Real.log p + 1) ≤ (Fintype.card L : ℝ) := by
      dsimp only [I_L]; linarith
    have hsqrt_bd' : 2 * Real.sqrt p * (Real.log p + 1) ≤ (0.01 : ℝ) * ((p : ℝ) / Real.log p) := by
      have h1 : (p : ℝ) / (100 * Real.log p) = (0.01 : ℝ) * ((p : ℝ) / Real.log p) := by ring
      linarith
    have htarget : (0.9 : ℝ) * (p : ℝ) / Real.log p = (0.9 : ℝ) * ((p : ℝ) / Real.log p) := by ring
    have hp_div_nn : (0 : ℝ) ≤ (p : ℝ) / Real.log p := by positivity
    linarith
  have hstep : ∀ H : Subgroup (ZMod p)ˣ, ∀ r : ℕ,
      2 ^ r * Fintype.card H ≤ p - 1 →
      (A₀.filter (· ∉ H)).card ≤ r * Δ →
      r ≤ M →
      ∀ L : Subgroup (ZMod p)ˣ, L < H →
      ((A₀.filter (· ∈ H)).filter (· ∉ L)).card < Δ →
      r + 1 < M := by
    intro H r hpow hdrop hrM L hLH hLsmall
    have hdropL : (A₀.filter (· ∉ L)).card ≤ (M + 1) * Δ := by
      have hsub : A₀.filter (· ∉ L) ⊆ A₀.filter (· ∉ H) ∪ (A₀.filter (· ∈ H)).filter (· ∉ L) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        by_cases hxH : x ∈ H
        · right; exact ⟨⟨hx.1, hxH⟩, hx.2⟩
        · left; exact ⟨hx.1, hxH⟩
      calc (A₀.filter (· ∉ L)).card
          ≤ (A₀.filter (· ∉ H)).card + ((A₀.filter (· ∈ H)).filter (· ∉ L)).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ r * Δ + Δ := Nat.add_le_add hdrop hLsmall.le
        _ = (r + 1) * Δ := by ring
        _ ≤ (M + 1) * Δ := Nat.mul_le_mul_right Δ (by omega)
    have hL_card := hL_large L hdropL
    have hcard_L_lt : Fintype.card L < Fintype.card H := by
      have hsub : (L : Set (ZMod p)ˣ).toFinset ⊂ (H : Set (ZMod p)ˣ).toFinset := by
        rw [Set.toFinset_ssubset_toFinset]; exact hLH
      simpa [Set.toFinset_card] using Finset.card_lt_card hsub
    have hcard_dvd : Fintype.card L ∣ Fintype.card H := by
      let L' : Subgroup H := L.subgroupOf H
      have h1 : Fintype.card L' ∣ Fintype.card H := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card L'
      have heq : Fintype.card L' = Fintype.card L :=
        Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, hLH.le y.2⟩, y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rwa [heq] at h1
    have h2L : 2 * Fintype.card L ≤ Fintype.card H := by
      obtain ⟨q, hq⟩ := hcard_dvd
      have hq2 : 2 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp [Fintype.card_ne_zero] at hq
        · rcases eq_or_ne q 1 with rfl | hq1
          · rw [mul_one] at hq; omega
          · omega
      calc 2 * Fintype.card L = Fintype.card L * 2 := mul_comm _ _
        _ ≤ Fintype.card L * q := Nat.mul_le_mul_left _ hq2
        _ = Fintype.card H := hq.symm
    have hpow' : 2 ^ (r + 1) * Fintype.card L ≤ p - 1 := by
      calc 2 ^ (r + 1) * Fintype.card L = 2 ^ r * (2 * Fintype.card L) := by ring
        _ ≤ 2 ^ r * Fintype.card H := Nat.mul_le_mul_left _ h2L
        _ ≤ p - 1 := hpow
    have h2r1_lt : ((2 ^ (r + 1) : ℕ) : ℝ) < (2 ^ M : ℕ) := by
      have hpowR : ((2 ^ (r + 1) : ℕ) : ℝ) * (Fintype.card L : ℝ) ≤ (p : ℝ) := by
        have h1 : 2 ^ (r + 1) * Fintype.card L ≤ p := hpow'.trans (Nat.sub_le p 1)
        exact_mod_cast h1
      have h2r1_le : ((2 ^ (r + 1) : ℕ) : ℝ) ≤ (p : ℝ) / ((0.9 : ℝ) * (p : ℝ) / Real.log p) := by
        rw [le_div_iff₀ (by positivity)]
        calc ((2 ^ (r + 1) : ℕ) : ℝ) * ((0.9 : ℝ) * (p : ℝ) / Real.log p)
            ≤ ((2 ^ (r + 1) : ℕ) : ℝ) * (Fintype.card L : ℝ) :=
              mul_le_mul_of_nonneg_left hL_card (Nat.cast_nonneg _)
          _ ≤ (p : ℝ) := hpowR
      have hrat : (p : ℝ) / ((0.9 : ℝ) * (p : ℝ) / Real.log p) = (10 / 9 : ℝ) * Real.log p := by
        field_simp [hpR_pos.ne', hlog_pos.ne']; ring
      have hceil_lt : (2 * Real.log p) < ((2 ^ M : ℕ) : ℝ) := by
        have h1 : Nat.ceil (2 * Real.log p) < 2 ^ M :=
          Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
        have h2 : 2 * Real.log p ≤ (Nat.ceil (2 * Real.log p) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (2 * Real.log p) : ℝ) < ((2 ^ M : ℕ) : ℝ) := Nat.cast_lt.mpr h1
        linarith
      linarith
    have hpow_nat : 2 ^ (r + 1) < 2 ^ M := Nat.cast_lt.mp h2r1_lt
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_nat
  have htop_card : 2 ^ 0 * Fintype.card (⊤ : Subgroup (ZMod p)ˣ) ≤ p - 1 := by
    have h1 : Fintype.card (⊤ : Subgroup (ZMod p)ˣ) = Fintype.card (ZMod p)ˣ :=
      Fintype.card_congr (Subgroup.topEquiv.toEquiv)
    rw [pow_zero, one_mul, h1, ZMod.card_units]
  obtain ⟨K, r', hr'M, hKpow, hKdrop, hKesc⟩ :=
    subgroup_descent A₀ Δ M hstep M ⊤ 0 (by omega) htop_card (by simp) (Nat.zero_le M)
  have hK_card_ge : (0.9 : ℝ) * (p : ℝ) / Real.log p ≤ (Fintype.card K : ℝ) :=
    hL_large K (hKdrop.trans (Nat.mul_le_mul_right Δ (by omega)))
  exact ⟨K, r', hr'M, hKpow, hK_card_ge, hKdrop, hKesc⟩

lemma decay_lt_one_of_bounds {p Kcard Bcard Δ n₀ : ℕ}
    (hpR_pos : (0 : ℝ) < p) (hlog_pos : 0 < Real.log p)
    (hK_pos : 0 < Kcard) (hK_le_p : Kcard ≤ p)
    (hB_pos : 0 < Bcard)
    (hB_lo : (0.46 : ℝ) * (p : ℝ) / Real.log p ≤ (Bcard : ℝ))
    (hB_hi : (Bcard : ℝ) ≤ 2 * (p : ℝ) / Real.log p)
    (hΔ_lo : (0.45 : ℝ) * (p : ℝ) / Real.log p ^ 2 ≤ (Δ : ℝ))
    (hΔ_le_B : Δ ≤ Bcard)
    (hB_le_K : Bcard ≤ Kcard)
    (hn₀_ge : 500 * Real.log p ^ 4 ≤ (n₀ : ℝ)) :
    ((Kcard : ℝ) - 1) *
      (1 - ((Bcard : ℝ) / (Kcard : ℝ)) ^ 2 * (Δ : ℝ) / (16 * (Bcard : ℝ))) ^ n₀ < 1 := by
  let β := ((Bcard : ℝ) / (Kcard : ℝ)) ^ 2 * (Δ : ℝ) / (16 * (Bcard : ℝ))
  have hK_le_pR : (Kcard : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hK_le_p
  have hK_posR : (0 : ℝ) < (Kcard : ℝ) := Nat.cast_pos.mpr hK_pos
  have hB_posR : (0 : ℝ) < (Bcard : ℝ) := Nat.cast_pos.mpr hB_pos
  have hα_ge : (0.46 : ℝ) / Real.log p ≤ (Bcard : ℝ) / (Kcard : ℝ) := by
    calc (0.46 : ℝ) / Real.log p = ((0.46 : ℝ) * (p : ℝ) / Real.log p) / (p : ℝ) := by
          field_simp [hpR_pos.ne', hlog_pos.ne']
      _ ≤ (Bcard : ℝ) / (Kcard : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg Bcard) hB_lo hK_posR hK_le_pR
  have hΔ_div_B : (0.225 : ℝ) / Real.log p ≤ (Δ : ℝ) / (Bcard : ℝ) := by
    calc (0.225 : ℝ) / Real.log p =
          ((0.45 : ℝ) * (p : ℝ) / Real.log p ^ 2) / (2 * (p : ℝ) / Real.log p) := by
          field_simp [hpR_pos.ne', hlog_pos.ne']; ring
      _ ≤ (Δ : ℝ) / (Bcard : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg Δ) hΔ_lo hB_posR hB_hi
  have hβ_ge : 1 / (500 * Real.log p ^ 3) ≤ β := by
    have hβ_eq : β = ((Bcard : ℝ) / (Kcard : ℝ)) ^ 2 * ((Δ : ℝ) / (Bcard : ℝ)) / 16 := by
      dsimp only [β]; ring
    rw [hβ_eq]
    have hα_nn : (0 : ℝ) ≤ (Bcard : ℝ) / (Kcard : ℝ) := div_nonneg (Nat.cast_nonneg _) hK_posR.le
    have h046_nn : (0 : ℝ) ≤ 0.46 / Real.log p := by positivity
    have hα_sq : ((0.46 : ℝ) / Real.log p) ^ 2 ≤ ((Bcard : ℝ) / (Kcard : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) hα_ge
    have hprod : ((0.46 : ℝ) / Real.log p) ^ 2 * ((0.225 : ℝ) / Real.log p) / 16 ≤
        ((Bcard : ℝ) / (Kcard : ℝ)) ^ 2 * ((Δ : ℝ) / (Bcard : ℝ)) / 16 := by
      gcongr
    have hnum : 1 / (500 * Real.log p ^ 3) ≤
        ((0.46 : ℝ) / Real.log p) ^ 2 * ((0.225 : ℝ) / Real.log p) / 16 := by
      have h1 : ((0.46 : ℝ) / Real.log p) ^ 2 * ((0.225 : ℝ) / Real.log p) / 16 =
          (0.46 ^ 2 * 0.225 / 16) / Real.log p ^ 3 := by ring
      have h2 : 1 / (500 * Real.log p ^ 3) = (1 / 500 : ℝ) / Real.log p ^ 3 := by ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hlog_pos.le 3)
    exact hnum.trans hprod
  have h1sub_nn : 0 ≤ 1 - β := by
    have hα1 : (Bcard : ℝ) / (Kcard : ℝ) ≤ 1 := by
      rw [div_le_one hK_posR]; exact Nat.cast_le.mpr hB_le_K
    have hΔB : (Δ : ℝ) ≤ (Bcard : ℝ) := Nat.cast_le.mpr hΔ_le_B
    have hβ1 : β ≤ 1 / 16 := by
      dsimp only [β]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hαsq : ((Bcard : ℝ) / (Kcard : ℝ)) ^ 2 ≤ 1 :=
        pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) hK_posR.le) hα1
      have hprod1 : ((Bcard : ℝ) / (Kcard : ℝ)) ^ 2 * (Δ : ℝ) ≤ 1 * (Bcard : ℝ) :=
        mul_le_mul hαsq hΔB (Nat.cast_nonneg Δ) zero_le_one
      linarith
    linarith
  have hpow_le : (1 - β) ^ n₀ ≤ Real.exp (-(n₀ : ℝ) * β) := by
    calc (1 - β) ^ n₀ ≤ (Real.exp (-β)) ^ n₀ :=
          pow_le_pow_left₀ h1sub_nn (by linarith [Real.add_one_le_exp (-β)]) n₀
      _ = Real.exp ((n₀ : ℝ) * (-β)) := (Real.exp_nat_mul (-β) n₀).symm
      _ = Real.exp (-(n₀ : ℝ) * β) := by congr 1; ring
  have hn₀β_ge : Real.log p ≤ (n₀ : ℝ) * β := by
    calc Real.log p = (500 * Real.log p ^ 4) * (1 / (500 * Real.log p ^ 3)) := by
          field_simp [hlog_pos.ne']
      _ ≤ (n₀ : ℝ) * β := mul_le_mul hn₀_ge hβ_ge (by positivity) (Nat.cast_nonneg _)
  have hexp_le : Real.exp (-(n₀ : ℝ) * β) ≤ (p : ℝ)⁻¹ := by
    rw [← Real.exp_log hpR_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hK_sub_lt : (Kcard : ℝ) - 1 < (p : ℝ) := by linarith
  have hK_sub_nn : 0 ≤ (Kcard : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Kcard : ℝ) := Nat.one_le_cast.mpr hK_pos
    linarith
  calc ((Kcard : ℝ) - 1) * (1 - β) ^ n₀
      ≤ ((Kcard : ℝ) - 1) * (p : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (hpow_le.trans hexp_le) hK_sub_nn
    _ < (p : ℝ) * (p : ℝ)⁻¹ := mul_lt_mul_of_pos_right hK_sub_lt (inv_pos.mpr hpR_pos)
    _ = 1 := mul_inv_cancel₀ hpR_pos.ne'

lemma log_error_of_divisor {p a k M Δ n₀ : ℕ}
    (hlog10 : (1000 : ℝ) ≤ Real.log p)
    (ha_lt_k : a < k) (h2k_le : 2 ^ k ≤ p)
    (I_primes D_nat : Finset ℕ) (hD_sub : D_nat ⊆ I_primes)
    (hIp_sub : ∀ q ∈ I_primes, q.Prime ∧ q ≤ p)
    (hrem_card : (I_primes \ D_nat).card ≤ M * Δ + n₀)
    (hM_le : (M : ℝ) ≤ 10 * Real.log (Real.log p) + 10)
    (hΔlog : (Δ : ℝ) * Real.log p ≤ 2 * (p : ℝ) / Real.log p)
    (hn₀_le : (n₀ : ℝ) ≤ 1000 * Real.log p ^ 4 + 10) :
    |Real.log ((2 ^ a * D_nat.prod id : ℕ) : ℝ) - ∑ q ∈ I_primes, Real.log q| ≤
      Real.log p + (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) +
      (1000 * Real.log p ^ 4 + 10) * Real.log p := by
  have hlog_pos : 0 < Real.log p := by linarith
  have hD_pos : ∀ q ∈ D_nat, (q : ℝ) ≠ 0 := fun q hq ↦
    Nat.cast_ne_zero.mpr (hIp_sub q (hD_sub hq)).1.ne_zero
  have hD_prod_pos : 0 < D_nat.prod id :=
    Finset.prod_pos fun q hq ↦ (hIp_sub q (hD_sub hq)).1.pos
  have hlog_d : Real.log ((2 ^ a * D_nat.prod id : ℕ) : ℝ) =
      (a : ℝ) * Real.log 2 + ∑ q ∈ D_nat, Real.log q := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr hD_prod_pos.ne'),
      Real.log_pow, Nat.cast_prod]
    simp only [id_eq]
    rw [Real.log_prod hD_pos]
  rw [hlog_d]
  have hsum_diff : ∑ q ∈ I_primes, Real.log q - ∑ q ∈ D_nat, Real.log q =
      ∑ q ∈ I_primes \ D_nat, Real.log q := by
    rw [Finset.sum_sdiff_eq_sub hD_sub]
  have halog_le : (a : ℝ) * Real.log 2 ≤ Real.log p := by
    have h1 : (2 : ℝ) ^ a ≤ (p : ℝ) := by
      have : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right two_pos ha_lt_k.le
      exact_mod_cast this.trans h2k_le
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have halog_nn : 0 ≤ (a : ℝ) * Real.log 2 := by positivity
  have hrem_sum_le : ∑ q ∈ I_primes \ D_nat, Real.log q ≤
      (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) +
      (1000 * Real.log p ^ 4 + 10) * Real.log p := by
    have h1 : ∑ q ∈ I_primes \ D_nat, Real.log q ≤ ((I_primes \ D_nat).card : ℝ) * Real.log p := by
      calc ∑ q ∈ I_primes \ D_nat, Real.log q
          ≤ ∑ _q ∈ I_primes \ D_nat, Real.log p := Finset.sum_le_sum fun q hq ↦ by
            have hqp := hIp_sub q (Finset.mem_sdiff.mp hq).1
            exact Real.log_le_log (Nat.cast_pos.mpr hqp.1.pos) (Nat.cast_le.mpr hqp.2)
        _ = ((I_primes \ D_nat).card : ℝ) * Real.log p := by simp
    have h2 : ((I_primes \ D_nat).card : ℝ) * Real.log p ≤
        ((M : ℝ) * (Δ : ℝ) + (n₀ : ℝ)) * Real.log p := by
      have hcardR : ((I_primes \ D_nat).card : ℝ) ≤ (M : ℝ) * (Δ : ℝ) + (n₀ : ℝ) := by
        exact_mod_cast hrem_card
      exact mul_le_mul_of_nonneg_right hcardR hlog_pos.le
    have hMΔlog : (M : ℝ) * (Δ : ℝ) * Real.log p ≤
        (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) := by
      have hll_nn : 0 ≤ Real.log (Real.log p) := Real.log_nonneg (by linarith)
      calc (M : ℝ) * (Δ : ℝ) * Real.log p
          = (M : ℝ) * ((Δ : ℝ) * Real.log p) := by ring
        _ ≤ (10 * Real.log (Real.log p) + 10) * (2 * (p : ℝ) / Real.log p) :=
            mul_le_mul hM_le hΔlog (by positivity) (by linarith)
        _ = (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) := by ring
    have hn₀log : (n₀ : ℝ) * Real.log p ≤ (1000 * Real.log p ^ 4 + 10) * Real.log p :=
      mul_le_mul_of_nonneg_right hn₀_le hlog_pos.le
    linarith
  have hrem_sum_nn : 0 ≤ ∑ q ∈ I_primes \ D_nat, Real.log q :=
    Finset.sum_nonneg fun q hq ↦
      Real.log_nonneg (Nat.one_le_cast.mpr (hIp_sub q (Finset.mem_sdiff.mp hq).1).1.one_le)
  have hdiff_eq : ((a : ℝ) * Real.log 2 + ∑ q ∈ D_nat, Real.log q) - ∑ q ∈ I_primes, Real.log q =
      (a : ℝ) * Real.log 2 - ∑ q ∈ I_primes \ D_nat, Real.log q := by linarith [hsum_diff]
  rw [hdiff_eq]
  calc |(a : ℝ) * Real.log 2 - ∑ q ∈ I_primes \ D_nat, Real.log q|
      ≤ |(a : ℝ) * Real.log 2| + |∑ q ∈ I_primes \ D_nat, Real.log q| := abs_sub _ _
    _ = (a : ℝ) * Real.log 2 + ∑ q ∈ I_primes \ D_nat, Real.log q := by
        rw [abs_of_nonneg halog_nn, abs_of_nonneg hrem_sum_nn]
    _ ≤ Real.log p + (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) +
        (1000 * Real.log p ^ 4 + 10) * Real.log p := by linarith [halog_le, hrem_sum_le]

lemma exists_good_divisor {p : ℕ} (hp : p.Prime)
    (hp100 : 100 ≤ p)
    (hlog10 : (1000 : ℝ) ≤ Real.log p)
    (hll : Real.log (Real.log p) / Real.log p ≤ 1 / 1000)
    (hsqrt_bd : 2 * Real.sqrt p * (Real.log p + 1) ≤ (p : ℝ) / (100 * Real.log p))
    (hM_bd : ((Nat.log 2 (Nat.ceil (2 * Real.log p)) + 1 : ℕ) : ℝ) ≤ 10 * Real.log (Real.log p) + 10)
    (hpow4_bd : (1000 : ℝ) * (Real.log p) ^ 4 + 10 ≤ (p : ℝ) / (20 * (Real.log p) ^ 2))
    (hlog2_gt : (1.2 : ℝ) * Real.log p < (Nat.log 2 p : ℝ))
    (hθ_lo : (0.48 : ℝ) * (p : ℝ) ≤
      Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ))
    (hθ_hi : Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ) ≤
      (0.52 : ℝ) * (p : ℝ)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ ((Finset.Icc ((p + 1) / 2) p).filter IsPrimePow).prod id ∧
      Nat.ModEq p d ((p + 1) / 2) ∧
      |Real.log (d : ℝ) -
        (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ))| ≤
        Real.log p + (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) +
        (1000 * Real.log p ^ 4 + 10) * Real.log p := by
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 < p := by omega
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hlog_pos : 0 < Real.log p := by linarith
    -- Relate ∑ q ∈ I_primes, log q to θ(p-1) - θ((p-1)/2)
    let I_primes : Finset ℕ := (Finset.Icc ((p + 1) / 2) (p - 1)).filter Nat.Prime
    have hsum_I_primes : ∑ q ∈ I_primes, Real.log q =
        Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ) := by
      unfold Chebyshev.theta
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hsub : (Finset.Ioc 0 ((p - 1) / 2)).filter Nat.Prime ⊆
          (Finset.Ioc 0 (p - 1)).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.div_le_self _ _))
      have hsdiff : (Finset.Ioc 0 (p - 1)).filter Nat.Prime \
          (Finset.Ioc 0 ((p - 1) / 2)).filter Nat.Prime = I_primes := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, I_primes]
        constructor
        · rintro ⟨⟨⟨_, hq2⟩, hqp⟩, hnot⟩
          refine ⟨⟨?_, hq2⟩, hqp⟩
          by_contra hlt; push Not at hlt
          exact hnot ⟨⟨hqp.pos, by omega⟩, hqp⟩
        · rintro ⟨⟨hq1, hq2⟩, hqp⟩
          exact ⟨⟨⟨hqp.pos, hq2⟩, hqp⟩, fun h ↦ by omega⟩
      rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
    -- Card bounds on I_primes: 0.48 * p / log p ≤ |I_primes| ≤ 2 * p / log p
    have hIp_lo : (0.48 : ℝ) * (p : ℝ) / Real.log p ≤ (I_primes.card : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      calc (0.48 : ℝ) * (p : ℝ) ≤ ∑ q ∈ I_primes, Real.log q := hθ_lo.trans_eq hsum_I_primes.symm
        _ ≤ ∑ _q ∈ I_primes, Real.log p := Finset.sum_le_sum fun q hq ↦ by
            rw [Finset.mem_filter, Finset.mem_Icc] at hq
            exact Real.log_le_log (Nat.cast_pos.mpr hq.2.pos) (Nat.cast_le.mpr (by omega))
        _ = (I_primes.card : ℝ) * Real.log p := by simp
    have hIp_hi : (I_primes.card : ℝ) ≤ 2 * (p : ℝ) / Real.log p := by
      rw [le_div_iff₀ hlog_pos]
      have hlog_half : Real.log p / 2 ≤ Real.log ((p + 1) / 2 : ℕ) := by
        have h1 : (p : ℝ) / 2 ≤ (((p + 1) / 2 : ℕ) : ℝ) := by
          have : p ≤ 2 * ((p + 1) / 2) := by omega
          have hR : (p : ℝ) ≤ (2 * ((p + 1) / 2) : ℕ) := by exact_mod_cast this
          rw [Nat.cast_mul] at hR; norm_num at hR; linarith
        have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) / 2) h1
        rw [Real.log_div hpR_pos.ne' two_ne_zero] at h2
        have hlog2_lt : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        linarith
      have h3 : (I_primes.card : ℝ) * (Real.log p / 2) ≤ ∑ q ∈ I_primes, Real.log q := by
        calc (I_primes.card : ℝ) * (Real.log p / 2) = ∑ _q ∈ I_primes, (Real.log p / 2) := by simp
          _ ≤ ∑ q ∈ I_primes, Real.log q := Finset.sum_le_sum fun q hq ↦ by
              rw [Finset.mem_filter, Finset.mem_Icc] at hq
              exact hlog_half.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hq.1.1))
      linarith
    let toUnit : ℕ → (ZMod p)ˣ := toZModUnit p
    have htoUnit_val : ∀ n ∈ Finset.Icc ((p + 1) / 2) (p - 1),
        ((toUnit n : (ZMod p)ˣ) : ZMod p) = (n : ZMod p) := fun _ hn ↦ toZModUnit_val hp2 hn
    have htoUnit_inj : Set.InjOn toUnit (Finset.Icc ((p + 1) / 2) (p - 1) : Set ℕ) := toZModUnit_injOn hp2
    let A₀ : Finset (ZMod p)ˣ := I_primes.image toUnit
    have hA₀_card : A₀.card = I_primes.card :=
      Finset.card_image_of_injOn (htoUnit_inj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))
    let Δ : ℕ := Nat.floor ((A₀.card : ℝ) / Real.log p)
    let M : ℕ := Nat.log 2 (Nat.ceil (2 * Real.log p)) + 1
    have hM_le : (M : ℝ) ≤ 10 * Real.log (Real.log p) + 10 := hM_bd
    have hΔ_le_R : (Δ : ℝ) ≤ (A₀.card : ℝ) / Real.log p := Nat.floor_le (by positivity)
    have hΔ_ge_R : (A₀.card : ℝ) / Real.log p - 1 ≤ (Δ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((A₀.card : ℝ) / Real.log p)]
    have hMΔ_small : ((M + 1 : ℕ) : ℝ) * (Δ : ℝ) ≤ (0.03 : ℝ) * (A₀.card : ℝ) := by
      have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 10 * Real.log (Real.log p) + 11 := by push_cast; linarith
      have hll_mul : Real.log (Real.log p) ≤ Real.log p / 1000 := by
        have := (div_le_iff₀ hlog_pos).mp hll
        linarith
      have hM_div : ((M + 1 : ℕ) : ℝ) / Real.log p ≤ 0.03 := by
        rw [div_le_iff₀ hlog_pos]
        linarith
      calc ((M + 1 : ℕ) : ℝ) * (Δ : ℝ)
          ≤ ((M + 1 : ℕ) : ℝ) * ((A₀.card : ℝ) / Real.log p) :=
            mul_le_mul_of_nonneg_left hΔ_le_R (Nat.cast_nonneg _)
        _ = (((M + 1 : ℕ) : ℝ) / Real.log p) * (A₀.card : ℝ) := by ring
        _ ≤ (0.03 : ℝ) * (A₀.card : ℝ) :=
            mul_le_mul_of_nonneg_right hM_div (Nat.cast_nonneg _)
    obtain ⟨K, r', hr'M, hKpow, hK_card_ge, hKdrop, hKesc⟩ :=
      exists_good_subgroup hp100 hlog10 hll hsqrt_bd hM_bd hIp_lo
    -- Power of 2 in [(p+1)/2, p-1] and exponent a < k with 2^(a+1) ∈ K
    let k : ℕ := Nat.log 2 p
    have hk_ge6 : 6 ≤ k := by
      have : 2 ^ 6 ≤ p := by omega
      exact Nat.le_log_of_pow_le (by norm_num) this
    have h2k_le : 2 ^ k ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
    have h2k_lt_p : 2 ^ k < p := by
      rcases lt_or_eq_of_le h2k_le with hlt | heq
      · exact hlt
      · exfalso
        have h2dvd : 2 ∣ p := by
          rw [← heq]; exact dvd_pow_self 2 (by omega)
        have := (Nat.dvd_prime hp).mp h2dvd
        omega
    have h2k_ge : (p + 1) / 2 ≤ 2 ^ k := by
      have hlt : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
      rw [pow_succ] at hlt
      omega
    have hu2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) hu2_ne
    have hK_index_le : K.index ≤ k := by
      have hlag : Fintype.card K * K.index = p - 1 := by
        have h1 := Subgroup.card_mul_index K
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units] at h1
        exact h1
      have hidxR : (K.index : ℝ) < (k : ℝ) := by
        have h1 : (Fintype.card K : ℝ) * (K.index : ℝ) ≤ (p : ℝ) := by
          have : Fintype.card K * K.index ≤ p := hlag.le.trans (Nat.sub_le p 1)
          exact_mod_cast this
        have h2 : (K.index : ℝ) ≤ (p : ℝ) / ((0.9 : ℝ) * (p : ℝ) / Real.log p) := by
          rw [le_div_iff₀ (by positivity)]
          calc (K.index : ℝ) * ((0.9 : ℝ) * (p : ℝ) / Real.log p)
              ≤ (K.index : ℝ) * (Fintype.card K : ℝ) :=
                mul_le_mul_of_nonneg_left hK_card_ge (Nat.cast_nonneg _)
            _ = (Fintype.card K : ℝ) * (K.index : ℝ) := mul_comm _ _
            _ ≤ (p : ℝ) := h1
        have hrat : (p : ℝ) / ((0.9 : ℝ) * (p : ℝ) / Real.log p) = (10 / 9 : ℝ) * Real.log p := by
          field_simp [hpR_pos.ne', hlog_pos.ne']; ring
        linarith
      exact (Nat.cast_lt.mp hidxR).le
    have hK_index_pos : 0 < K.index := by
      have hlag : Fintype.card K * K.index = p - 1 := by
        have h1 := Subgroup.card_mul_index K
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units] at h1
        exact h1
      exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hlag; omega
    let ord2 : ℕ := orderOf (QuotientGroup.mk u₂ : (ZMod p)ˣ ⧸ K)
    have hord2_pos : 0 < ord2 := orderOf_pos _
    have hord2_le : ord2 ≤ K.index := by
      have hdvd : ord2 ∣ Nat.card ((ZMod p)ˣ ⧸ K) := orderOf_dvd_natCard _
      have hcard_eq : Nat.card ((ZMod p)ˣ ⧸ K) = K.index := rfl
      rw [hcard_eq] at hdvd
      exact Nat.le_of_dvd hK_index_pos hdvd
    let a : ℕ := ord2 - 1
    have ha_lt_k : a < k := by omega
    have ha1_mem_K : u₂ ^ (a + 1) ∈ K := by
      have ha1 : a + 1 = ord2 := by omega
      rw [ha1, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
    -- Apply cyclic_subset_prod_cover to K and B_K = {x : K | (x : (ZMod p)ˣ) ∈ A₀}
    let B_K : Finset K := Finset.univ.filter (fun x : K ↦ (x : (ZMod p)ˣ) ∈ A₀)
    have hBK_card_eq : B_K.card = (A₀.filter (· ∈ K)).card := by
      refine Finset.card_bij (fun x _ ↦ (x : (ZMod p)ˣ)) ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.2, x.2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro u hu; rw [Finset.mem_filter] at hu
        exact ⟨⟨u, hu.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩, rfl⟩
    have hBK_lo : (0.46 : ℝ) * (p : ℝ) / Real.log p ≤ (B_K.card : ℝ) := by
      have hsum : (A₀.filter (· ∈ K)).card + (A₀.filter (· ∉ K)).card = A₀.card :=
        card_filter_add_not A₀ (· ∈ K)
      have hsumR : (B_K.card : ℝ) + ((A₀.filter (· ∉ K)).card : ℝ) = (A₀.card : ℝ) := by
        rw [hBK_card_eq]; exact_mod_cast hsum
      have hdropR : ((A₀.filter (· ∉ K)).card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
        have : (A₀.filter (· ∉ K)).card ≤ (M + 1) * Δ :=
          hKdrop.trans (Nat.mul_le_mul_right Δ (by omega))
        exact_mod_cast this
      have hA₀_lo : (0.48 : ℝ) * ((p : ℝ) / Real.log p) ≤ (A₀.card : ℝ) := by
        rw [hA₀_card]; simpa [mul_div_assoc] using hIp_lo
      have hBK_ge : (0.97 : ℝ) * (A₀.card : ℝ) ≤ (B_K.card : ℝ) := by linarith [hsumR, hdropR, hMΔ_small]
      have hdiv_nn : (0 : ℝ) ≤ (p : ℝ) / Real.log p := by positivity
      have hgoal : (0.46 : ℝ) * (p : ℝ) / Real.log p = (0.46 : ℝ) * ((p : ℝ) / Real.log p) := by ring
      linarith [hA₀_lo, hBK_ge, hdiv_nn, hgoal]
    have hBK_hi : (B_K.card : ℝ) ≤ 2 * (p : ℝ) / Real.log p := by
      have h1 : B_K.card ≤ A₀.card := by rw [hBK_card_eq]; exact Finset.card_filter_le _ _
      have h2 : (B_K.card : ℝ) ≤ (I_primes.card : ℝ) := by
        rw [← hA₀_card]; exact_mod_cast h1
      exact h2.trans hIp_hi
    have hBK_pos : 0 < B_K.card := by
      have : (0 : ℝ) < (B_K.card : ℝ) := lt_of_lt_of_le (by positivity) hBK_lo
      exact Nat.cast_pos.mp this
    have hΔ_lo : (0.45 : ℝ) * (p : ℝ) / Real.log p ^ 2 ≤ (Δ : ℝ) := by
      have hA₀_lo : (0.48 : ℝ) * (p : ℝ) / Real.log p ≤ (A₀.card : ℝ) := by
        rw [hA₀_card]; exact hIp_lo
      have h1 : (0.48 : ℝ) * (p : ℝ) / Real.log p ^ 2 ≤ (A₀.card : ℝ) / Real.log p := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlog_pos) hlog_pos]
        have hmul := (div_le_iff₀ hlog_pos).mp hA₀_lo
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmul hlog_pos.le
      have h2 : (1 : ℝ) ≤ (0.03 : ℝ) * (p : ℝ) / Real.log p ^ 2 := by
        have h3 : (1000 : ℝ) * (1000 : ℝ) ^ 4 + 10 ≤ (p : ℝ) / (20 * Real.log p ^ 2) := by
          have : (1000 : ℝ) ^ 4 ≤ Real.log p ^ 4 := pow_le_pow_left₀ (by norm_num) hlog10 4
          linarith
        have h4 : (20 : ℝ) * (1000 * 1000 ^ 4 + 10) ≤ (p : ℝ) / Real.log p ^ 2 := by
          have : (p : ℝ) / (20 * Real.log p ^ 2) = ((p : ℝ) / Real.log p ^ 2) / 20 := by ring
          linarith
        have : (0.03 : ℝ) * (p : ℝ) / Real.log p ^ 2 = 0.03 * ((p : ℝ) / Real.log p ^ 2) := by ring
        linarith
      have hring : (0.48 : ℝ) * (p : ℝ) / Real.log p ^ 2 - (0.03 : ℝ) * (p : ℝ) / Real.log p ^ 2 =
          (0.45 : ℝ) * (p : ℝ) / Real.log p ^ 2 := by ring
      linarith [hΔ_ge_R, h1, h2, hring]
    have hΔ_pos : 0 < Δ := by
      have : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (by positivity) hΔ_lo
      exact Nat.cast_pos.mp this
    have h4Δ_le : 4 * Δ ≤ B_K.card := by
      have hR : (4 : ℝ) * (Δ : ℝ) ≤ (B_K.card : ℝ) := by
        have hA₀_le : (A₀.card : ℝ) ≤ 2 * (p : ℝ) / Real.log p := by rw [hA₀_card]; exact hIp_hi
        have h1 : (Δ : ℝ) ≤ 2 * (p : ℝ) / (Real.log p ^ 2) := by
          calc (Δ : ℝ) ≤ (A₀.card : ℝ) / Real.log p := hΔ_le_R
            _ ≤ (2 * (p : ℝ) / Real.log p) / Real.log p :=
                div_le_div_of_nonneg_right hA₀_le hlog_pos.le
            _ = 2 * (p : ℝ) / Real.log p ^ 2 := by ring
        have h2 : 8 * (p : ℝ) / Real.log p ^ 2 ≤ (0.46 : ℝ) * (p : ℝ) / Real.log p := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlog_pos) hlog_pos]
          have hcoef : (8 : ℝ) ≤ (0.46 : ℝ) * Real.log p := by linarith
          calc 8 * (p : ℝ) * Real.log p
              = 8 * ((p : ℝ) * Real.log p) := by ring
            _ ≤ ((0.46 : ℝ) * Real.log p) * ((p : ℝ) * Real.log p) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = (0.46 : ℝ) * (p : ℝ) * Real.log p ^ 2 := by ring
        have hring : 4 * (2 * (p : ℝ) / Real.log p ^ 2) = 8 * (p : ℝ) / Real.log p ^ 2 := by ring
        linarith [h1, h2, hBK_lo, hring]
      exact_mod_cast hR
    have hBK_esc : ∀ L : Subgroup K, L < ⊤ → Δ ≤ (B_K.filter (· ∉ L)).card := by
      intro L hLtop
      let L' : Subgroup (ZMod p)ˣ := L.map K.subtype
      have hL'_lt : L' < K := by
        refine lt_of_le_of_ne ?_ ?_
        · rintro x ⟨y, _, rfl⟩; exact y.2
        · intro heq
          apply hLtop.ne
          rw [eq_top_iff]
          intro x _
          have hx : (x : (ZMod p)ˣ) ∈ L' := by rw [heq]; exact x.2
          obtain ⟨y, hyL, hyx⟩ := hx
          have : y = x := Subtype.ext hyx
          rwa [← this]
      have hcard_eq : (B_K.filter (· ∉ L)).card = ((A₀.filter (· ∈ K)).filter (· ∉ L')).card := by
        refine Finset.card_bij (fun x _ ↦ (x : (ZMod p)ˣ)) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_filter] at hx ⊢
          refine ⟨⟨hx.1.2, x.2⟩, ?_⟩
          rintro ⟨y, hyL, hyx⟩
          have : y = x := Subtype.ext hyx
          exact hx.2 (this ▸ hyL)
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro u hu
          rw [Finset.mem_filter, Finset.mem_filter] at hu
          refine ⟨⟨u, hu.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1.1⟩, ?_⟩, rfl⟩
          intro hmem
          exact hu.2 ⟨⟨u, hu.1.2⟩, hmem, rfl⟩
      rw [hcard_eq]
      exact hKesc L' hL'_lt
    let n₀ : ℕ := Nat.ceil (500 * Real.log p ^ 4) + 1
    have hn₀_le_bound : (n₀ : ℝ) ≤ 1000 * Real.log p ^ 4 + 10 := by
      have h1 : (Nat.ceil (500 * Real.log p ^ 4) : ℝ) ≤ 500 * Real.log p ^ 4 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (n₀ : ℝ) = (Nat.ceil (500 * Real.log p ^ 4) : ℝ) + 1 := by simp [n₀]
      have h3 : (0 : ℝ) ≤ Real.log p ^ 4 := by positivity
      linarith
    have h2n₀_le_Δ : 2 * n₀ ≤ Δ := by
      have hR : (2 : ℝ) * (n₀ : ℝ) ≤ (Δ : ℝ) := by
        have h1 : (p : ℝ) / (20 * Real.log p ^ 2) = 0.05 * ((p : ℝ) / Real.log p ^ 2) := by ring
        have h2 : (0.45 : ℝ) * (p : ℝ) / Real.log p ^ 2 = 0.45 * ((p : ℝ) / Real.log p ^ 2) := by ring
        linarith
      exact_mod_cast hR
    have hn₀_decay : ((Fintype.card K : ℝ) - 1) *
        (1 - ((B_K.card : ℝ) / (Fintype.card K : ℝ)) ^ 2 * (Δ : ℝ) / (16 * (B_K.card : ℝ))) ^ n₀ < 1 := by
      have hK_le_p : Fintype.card K ≤ p := by
        have h1 : Fintype.card K ≤ p - 1 := by
          have : 1 * Fintype.card K ≤ 2 ^ r' * Fintype.card K :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow r' 2 two_pos)
          linarith
        exact h1.trans (Nat.sub_le p 1)
      have hn₀_ge : 500 * Real.log p ^ 4 ≤ (n₀ : ℝ) := by
        have h1 : 500 * Real.log p ^ 4 ≤ (Nat.ceil (500 * Real.log p ^ 4) : ℝ) := Nat.le_ceil _
        have h2 : (n₀ : ℝ) = (Nat.ceil (500 * Real.log p ^ 4) : ℝ) + 1 := by simp [n₀]
        linarith
      exact decay_lt_one_of_bounds hpR_pos hlog_pos Fintype.card_pos hK_le_p hBK_pos
        hBK_lo hBK_hi hΔ_lo (by omega) (Finset.card_le_univ B_K) hn₀_ge
    have : IsCyclic (ZMod p)ˣ := inferInstance
    have : IsCyclic K := isCyclic_of_injective K.subtype Subtype.val_injective
    obtain ⟨S, hSB, hScard, hScover⟩ :=
      cyclic_subset_prod_cover B_K Δ n₀ hBK_pos hΔ_pos h4Δ_le hBK_esc h2n₀_le_Δ hn₀_decay
    -- Pull back to natural numbers B_nat ⊆ I_primes and construct d
    let B_nat : Finset ℕ := I_primes.filter (fun q ↦ toUnit q ∈ K)
    let M_B_K : K := B_nat.prod (fun q ↦ if h : toUnit q ∈ K then ⟨toUnit q, h⟩ else 1)
    let t₀ : K := ⟨u₂ ^ (a + 1), ha1_mem_K⟩ * M_B_K
    obtain ⟨E_K, hES, hEprod⟩ := hScover t₀
    have hE_card_le : E_K.card ≤ n₀ := (Finset.card_le_card hES).trans hScard
    let E_nat : Finset ℕ := B_nat.filter (fun q ↦ ∃ x ∈ E_K, (x : (ZMod p)ˣ) = toUnit q)
    have hE_nat_sub : E_nat ⊆ B_nat := Finset.filter_subset _ _
    have hE_nat_card : E_nat.card = E_K.card := by
      refine Finset.card_bij (fun q hq ↦ ⟨toUnit q, (Finset.mem_filter.mp (hE_nat_sub hq)).2⟩) ?_ ?_ ?_
      · intro q hq
        obtain ⟨x, hxE, hxq⟩ := (Finset.mem_filter.mp hq).2
        have : (⟨toUnit q, (Finset.mem_filter.mp (hE_nat_sub hq)).2⟩ : K) = x := Subtype.ext hxq.symm
        rwa [this]
      · intro q₁ hq₁ q₂ hq₂ h
        have h1 : toUnit q₁ = toUnit q₂ := congrArg Subtype.val h
        have hq₁I := (Finset.mem_filter.mp (Finset.mem_filter.mp (hE_nat_sub hq₁)).1).1
        have hq₂I := (Finset.mem_filter.mp (Finset.mem_filter.mp (hE_nat_sub hq₂)).1).1
        exact htoUnit_inj hq₁I hq₂I h1
      · intro x hxE
        have hxBK : x ∈ B_K := hSB (hES hxE)
        have hxA₀ : (x : (ZMod p)ˣ) ∈ A₀ := (Finset.mem_filter.mp hxBK).2
        obtain ⟨q, hqIp, hqx⟩ := Finset.mem_image.mp hxA₀
        have hqK : toUnit q ∈ K := hqx.symm ▸ x.2
        have hqB : q ∈ B_nat := Finset.mem_filter.mpr ⟨hqIp, hqK⟩
        refine ⟨q, Finset.mem_filter.mpr ⟨hqB, x, hxE, hqx.symm⟩, Subtype.ext hqx⟩
    have hE_nat_prod_ZMod : ((E_nat.prod id : ℕ) : ZMod p) = ((t₀ : (ZMod p)ˣ) : ZMod p) := by
      have hprod_K : E_nat.prod (fun q ↦ if h : toUnit q ∈ K then (⟨toUnit q, h⟩ : K) else 1) = E_K.prod id := by
        refine Finset.prod_bij (fun q hq ↦ (⟨toUnit q, (Finset.mem_filter.mp (hE_nat_sub hq)).2⟩ : K)) ?_ ?_ ?_ ?_
        · intro q hq
          obtain ⟨x, hxE, hxq⟩ := (Finset.mem_filter.mp hq).2
          have : (⟨toUnit q, (Finset.mem_filter.mp (hE_nat_sub hq)).2⟩ : K) = x := Subtype.ext hxq.symm
          rwa [this]
        · intro q₁ hq₁ q₂ hq₂ h
          have h1 : toUnit q₁ = toUnit q₂ := congrArg Subtype.val h
          have hq₁I := (Finset.mem_filter.mp (Finset.mem_filter.mp (hE_nat_sub hq₁)).1).1
          have hq₂I := (Finset.mem_filter.mp (Finset.mem_filter.mp (hE_nat_sub hq₂)).1).1
          exact htoUnit_inj hq₁I hq₂I h1
        · intro x hxE
          have hxA₀ : (x : (ZMod p)ˣ) ∈ A₀ := (Finset.mem_filter.mp (hSB (hES hxE))).2
          obtain ⟨q, hqIp, hqx⟩ := Finset.mem_image.mp hxA₀
          have hqK : toUnit q ∈ K := hqx.symm ▸ x.2
          have hqB : q ∈ B_nat := Finset.mem_filter.mpr ⟨hqIp, hqK⟩
          exact ⟨q, Finset.mem_filter.mpr ⟨hqB, x, hxE, hqx.symm⟩, Subtype.ext hqx⟩
        · intro q hq
          have hqK : toUnit q ∈ K := (Finset.mem_filter.mp (hE_nat_sub hq)).2
          simp [hqK]
      rw [← hEprod, ← hprod_K]
      rw [Nat.cast_prod, Subgroup.val_finsetProd, ← Units.coeHom_apply, map_prod]
      simp only [Units.coeHom_apply]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqB := hE_nat_sub hq
      have hqK : toUnit q ∈ K := (Finset.mem_filter.mp hqB).2
      have hqI := (Finset.mem_filter.mp (Finset.mem_filter.mp hqB).1).1
      simp only [hqK, ↓reduceDIte, id_eq]
      exact (htoUnit_val q hqI).symm
    have hM_B_ZMod : ((M_B_K : (ZMod p)ˣ) : ZMod p) = ((B_nat.prod id : ℕ) : ZMod p) := by
      dsimp only [M_B_K]
      rw [Nat.cast_prod, Subgroup.val_finsetProd, ← Units.coeHom_apply, map_prod]
      simp only [Units.coeHom_apply]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqK : toUnit q ∈ K := (Finset.mem_filter.mp hq).2
      have hqI := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      simp only [hqK, ↓reduceDIte, id_eq]
      exact htoUnit_val q hqI
    -- Define d = 2^a * ∏_{q ∈ B_nat \ E_nat} q
    let D_nat : Finset ℕ := B_nat \ E_nat
    let d : ℕ := 2 ^ a * D_nat.prod id
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · -- 1. 0 < d
      apply Nat.mul_pos (pow_pos two_pos a)
      exact Finset.prod_pos fun q hq ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).2.pos
    · -- 2. d ∣ primePowerProduct p
      have h2k_not_mem : 2 ^ k ∉ B_nat := by
        intro hmem
        have hprime : (2 ^ k).Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
        have hnot : ¬ (2 ^ k).Prime := Nat.Prime.not_prime_pow (by omega)
        exact hnot hprime
      have hins_sub : insert (2 ^ k) B_nat ⊆ (Finset.Icc ((p + 1) / 2) p).filter IsPrimePow := by
        intro n hn
        rw [Finset.mem_insert] at hn
        rw [Finset.mem_filter, Finset.mem_Icc]
        rcases hn with rfl | hnB
        · refine ⟨⟨h2k_ge, h2k_le⟩, ?_⟩
          exact Nat.Prime.isPrimePow Nat.prime_two |>.pow (by omega)
        · have hq := Finset.mem_filter.mp (Finset.mem_filter.mp hnB).1
          rw [Finset.mem_Icc] at hq
          exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.sub_le p 1)⟩, hq.2.isPrimePow⟩
      have hdvd1 : 2 ^ a ∣ 2 ^ k := Nat.pow_dvd_pow 2 ha_lt_k.le
      have hdvd2 : D_nat.prod id ∣ B_nat.prod id :=
        Finset.prod_dvd_prod_of_subset D_nat B_nat id Finset.sdiff_subset
      have hdvd3 : 2 ^ k * B_nat.prod id ∣ ((Finset.Icc ((p + 1) / 2) p).filter IsPrimePow).prod id := by
        have hins_prod : (insert (2 ^ k) B_nat).prod id = 2 ^ k * B_nat.prod id := by
          rw [Finset.prod_insert h2k_not_mem]; rfl
        rw [← hins_prod]
        exact Finset.prod_dvd_prod_of_subset _ _ id hins_sub
      exact (mul_dvd_mul hdvd1 hdvd2).trans hdvd3
    · -- 3. Nat.ModEq p d ((p + 1) / 2)
      rw [← ZMod.natCast_eq_natCast_iff]
      have hMB_split : B_nat.prod id = D_nat.prod id * E_nat.prod id := by
        dsimp only [D_nat]
        rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hE_nat_sub]
      have hE_ne : ((E_nat.prod id : ℕ) : ZMod p) ≠ 0 := by
        rw [hE_nat_prod_ZMod]; exact Units.ne_zero _
      have ht0_ZMod : ((t₀ : (ZMod p)ˣ) : ZMod p) =
          (2 : ZMod p) ^ (a + 1) * ((B_nat.prod id : ℕ) : ZMod p) := by
        dsimp only [t₀]
        rw [Subgroup.coe_mul, Units.val_mul, hM_B_ZMod]
        simp [u₂]
      have h2dE : (2 : ZMod p) * (d : ZMod p) * ((E_nat.prod id : ℕ) : ZMod p) =
          ((E_nat.prod id : ℕ) : ZMod p) := by
        dsimp only [d]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hMB_C : ((B_nat.prod id : ℕ) : ZMod p) =
            ((D_nat.prod id : ℕ) : ZMod p) * ((E_nat.prod id : ℕ) : ZMod p) := by
          rw [hMB_split, Nat.cast_mul]
        calc (2 : ZMod p) * ((2 : ZMod p) ^ a * ((D_nat.prod id : ℕ) : ZMod p)) *
                ((E_nat.prod id : ℕ) : ZMod p)
            = (2 : ZMod p) ^ (a + 1) *
                (((D_nat.prod id : ℕ) : ZMod p) * ((E_nat.prod id : ℕ) : ZMod p)) := by
              rw [pow_succ']; ring
          _ = (2 : ZMod p) ^ (a + 1) * ((B_nat.prod id : ℕ) : ZMod p) := by rw [← hMB_C]
          _ = ((t₀ : (ZMod p)ˣ) : ZMod p) := ht0_ZMod.symm
          _ = ((E_nat.prod id : ℕ) : ZMod p) := hE_nat_prod_ZMod.symm
      have h2d : (2 : ZMod p) * (d : ZMod p) = 1 :=
        mul_right_cancel₀ hE_ne (by rw [one_mul]; exact h2dE)
      have h2half : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
        have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
        have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
        push_cast at hcast
        simpa [ZMod.natCast_self] using hcast
      exact mul_left_cancel₀ hu2_ne (h2d.trans h2half.symm)
    · -- 4. Log error bound
      rw [← hsum_I_primes]
      have hD_sub_Ip : D_nat ⊆ I_primes := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
      have hsdiff_sub : I_primes \ D_nat ⊆ (I_primes \ B_nat) ∪ E_nat := by
        intro q hq
        rw [Finset.mem_sdiff] at hq
        rw [Finset.mem_union, Finset.mem_sdiff]
        by_cases hqB : q ∈ B_nat
        · right
          by_contra hqE
          exact hq.2 (Finset.mem_sdiff.mpr ⟨hqB, hqE⟩)
        · left; exact ⟨hq.1, hqB⟩
      have hIp_sdiff_B : (I_primes \ B_nat).card = (A₀.filter (· ∉ K)).card := by
        refine Finset.card_bij (fun q _ ↦ toUnit q) ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_sdiff] at hq
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_image_of_mem toUnit hq.1, fun hqK ↦ hq.2 (Finset.mem_filter.mpr ⟨hq.1, hqK⟩)⟩
        · intro q₁ hq₁ q₂ hq₂ h
          exact htoUnit_inj (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq₁).1).1
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq₂).1).1 h
        · intro u hu
          rw [Finset.mem_filter] at hu
          obtain ⟨q, hqIp, rfl⟩ := Finset.mem_image.mp hu.1
          exact ⟨q, Finset.mem_sdiff.mpr ⟨hqIp, fun hqB ↦ hu.2 (Finset.mem_filter.mp hqB).2⟩, rfl⟩
      have hrem_card : (I_primes \ D_nat).card ≤ M * Δ + n₀ := by
        calc (I_primes \ D_nat).card
            ≤ ((I_primes \ B_nat) ∪ E_nat).card := Finset.card_le_card hsdiff_sub
          _ ≤ (I_primes \ B_nat).card + E_nat.card := Finset.card_union_le _ _
          _ ≤ r' * Δ + n₀ := by
              rw [hIp_sdiff_B, hE_nat_card]
              exact Nat.add_le_add hKdrop hE_card_le
          _ ≤ M * Δ + n₀ := Nat.add_le_add_right (Nat.mul_le_mul_right Δ hr'M) _
      have hΔlog : (Δ : ℝ) * Real.log p ≤ 2 * (p : ℝ) / Real.log p := by
        have hA₀_hi : (A₀.card : ℝ) ≤ 2 * (p : ℝ) / Real.log p := by rw [hA₀_card]; exact hIp_hi
        calc (Δ : ℝ) * Real.log p ≤ ((A₀.card : ℝ) / Real.log p) * Real.log p :=
              mul_le_mul_of_nonneg_right hΔ_le_R hlog_pos.le
          _ = (A₀.card : ℝ) := div_mul_cancel₀ _ hlog_pos.ne'
          _ ≤ 2 * (p : ℝ) / Real.log p := hA₀_hi
      have hIp_sub : ∀ q ∈ I_primes, q.Prime ∧ q ≤ p := fun q hq ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        exact ⟨hq.2, by omega⟩
      exact log_error_of_divisor hlog10 ha_lt_k h2k_le I_primes D_nat hD_sub_Ip hIp_sub
        hrem_card hM_le hΔlog hn₀_le_bound

/-- Main Part 2 theorem: assuming the Prime Number Theorem `θ(x)/x → 1`, construct the
    required divisor sequence `d : ℕ → ℕ` for `mo-79879`. -/
theorem mo_79879_of_pnt
    (hPNT : Filter.Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) Filter.atTop (nhds 1)) :
    ∃ d : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
      0 < d p ∧ d p ∣ ((Finset.Icc ((p + 1) / 2) p).filter IsPrimePow).prod id ∧
      Nat.ModEq p (d p) ((p + 1) / 2) ∧
      |Real.log (d p : ℝ) / ((p : ℝ) / 2) - 1| < ε := by
  have htheta_diff := theta_diff_div_tendsto_one hPNT
  obtain ⟨N₁, hN₁⟩ := eventually_log_bounds
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htheta_diff) (1 / 25) (by norm_num)
  let N₀ : ℕ := max N₁ N₂
  have hexists_good : ∀ p : ℕ, N₀ ≤ p → p.Prime →
      ∃ d : ℕ, 0 < d ∧ d ∣ ((Finset.Icc ((p + 1) / 2) p).filter IsPrimePow).prod id ∧
        Nat.ModEq p d ((p + 1) / 2) ∧
        |Real.log (d : ℝ) -
          (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ))| ≤
          Real.log p + (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) +
          (1000 * Real.log p ^ 4 + 10) * Real.log p := by
    intro p hpN hp
    obtain ⟨hp100, hlog10, hll, hsqrt_bd, hM_bd, hpow4_bd, hlog2_gt⟩ :=
      hN₁ p ((le_max_left N₁ N₂).trans hpN)
    have hθ_close := hN₂ p ((le_max_right N₁ N₂).trans hpN)
    rw [Real.dist_eq, abs_lt] at hθ_close
    have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hθ_lo : (0.48 : ℝ) * (p : ℝ) ≤
        Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ) := by
      have h1 : (24 / 25 : ℝ) <
          (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) / ((p : ℝ) / 2) := by
        linarith
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) / 2)).mp h1
      linarith
    have hθ_hi : Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ) ≤
        (0.52 : ℝ) * (p : ℝ) := by
      have h1 : (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) /
          ((p : ℝ) / 2) < (26 / 25 : ℝ) := by
        linarith
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) / 2)).mp h1
      linarith
    exact exists_good_divisor hp hp100 hlog10 hll hsqrt_bd hM_bd hpow4_bd hlog2_gt hθ_lo hθ_hi
  -- Step 3: Assemble the single sequence d : ℕ → ℕ via Classical.choose
  classical
  let d : ℕ → ℕ := fun p ↦
    if h : N₀ ≤ p ∧ p.Prime then (hexists_good p h.1 h.2).choose else 1
  refine ⟨d, fun ε hε ↦ ?_⟩
  -- Show the normalized error bound tends to 0 as p → ∞
  have herr_tend : Tendsto (fun p : ℕ ↦
      (Real.log p + (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) +
        (1000 * Real.log p ^ 4 + 10) * Real.log p) / ((p : ℝ) / 2)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have hlog5_div : Tendsto (fun x : ℝ ↦ Real.log x ^ 5 / x) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (5 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have hll_div : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_log_atTop
        |>.congr (fun x ↦ by simp)
    have hinv_log : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hR : Tendsto (fun x : ℝ ↦
        2 * (Real.log x / x) + 40 * (Real.log (Real.log x) / Real.log x) + 40 * (Real.log x)⁻¹ +
        2000 * (Real.log x ^ 5 / x) + 20 * (Real.log x / x)) atTop (𝓝 0) := by
      simpa using ((((hlog_div.const_mul 2).add (hll_div.const_mul 40)).add
        (hinv_log.const_mul 40)).add (hlog5_div.const_mul 2000)).add (hlog_div.const_mul 20)
    refine (hR.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with p hp
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlogR : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
    simp only [Function.comp_apply]
    field_simp [hpR, hlogR]
    ring
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp htheta_diff) (ε / 2) (half_pos hε)
  obtain ⟨N₄, hN₄⟩ := (Metric.tendsto_atTop.mp herr_tend) (ε / 2) (half_pos hε)
  refine ⟨max N₀ (max N₃ N₄), fun p hpN hp ↦ ?_⟩
  have hp0 : N₀ ≤ p := (le_max_left _ _).trans hpN
  have hp3 : N₃ ≤ p := (le_max_left N₃ N₄).trans ((le_max_right _ _).trans hpN)
  have hp4 : N₄ ≤ p := (le_max_right N₃ N₄).trans ((le_max_right _ _).trans hpN)
  have hspec := (hexists_good p hp0 hp).choose_spec
  have hdp : d p = (hexists_good p hp0 hp).choose := by simp [d, hp0, hp]
  rw [hdp]
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
  have hpR_pos : (0 : ℝ) < (p : ℝ) / 2 := by
    have : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    linarith
  have h1 : |Real.log ((hexists_good p hp0 hp).choose : ℝ) / ((p : ℝ) / 2) -
      (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) / ((p : ℝ) / 2)| <
      ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hpR_pos]
    have hlt := hN₄ p hp4
    rw [Real.dist_eq, sub_zero] at hlt
    calc |Real.log ((hexists_good p hp0 hp).choose : ℝ) -
            (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ))| /
            ((p : ℝ) / 2)
        ≤ (Real.log p + (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) +
            (1000 * Real.log p ^ 4 + 10) * Real.log p) / ((p : ℝ) / 2) :=
          div_le_div_of_nonneg_right hspec.2.2.2 hpR_pos.le
      _ ≤ |(Real.log p + (20 * Real.log (Real.log p) + 20) * ((p : ℝ) / Real.log p) +
            (1000 * Real.log p ^ 4 + 10) * Real.log p) / ((p : ℝ) / 2)| := le_abs_self _
      _ < ε / 2 := hlt
  have h2 : |(Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) /
      ((p : ℝ) / 2) - 1| < ε / 2 := by
    simpa [Real.dist_eq] using hN₃ p hp3
  calc |Real.log ((hexists_good p hp0 hp).choose : ℝ) / ((p : ℝ) / 2) - 1|
      = |(Real.log ((hexists_good p hp0 hp).choose : ℝ) / ((p : ℝ) / 2) -
          (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) / ((p : ℝ) / 2)) +
          ((Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) / ((p : ℝ) / 2) - 1)| := by
        congr 1; ring
    _ ≤ |Real.log ((hexists_good p hp0 hp).choose : ℝ) / ((p : ℝ) / 2) -
          (Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) / ((p : ℝ) / 2)| +
        |(Chebyshev.theta ((p - 1 : ℕ) : ℝ) - Chebyshev.theta (((p - 1) / 2 : ℕ) : ℝ)) / ((p : ℝ) / 2) - 1| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end Mo79879Mod

theorem OMA.solution : type_of% @OMA.S_mo_79879.main :=
  Mo79879Mod.mo_79879_of_pnt chebyshev_theta_div_tendsto_one
