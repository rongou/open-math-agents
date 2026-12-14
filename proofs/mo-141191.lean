import OMAStatements.S_mo_141191
import Mathlib.Analysis.Real.Pi.Bounds

open OMA.S_mo_141191

namespace OMA.P_mo_141191

open MeasureTheory ProbabilityTheory Real Set Filter Topology

lemma half_int : ∫ y in Ioi (0 : ℝ), y * rexp (-y ^ 2 / 2) = 1 := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -rexp (-y ^ 2 / 2))
      (x * rexp (-x ^ 2 / 2)) x := by
    intro x _
    have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-(2 * x) / 2) x := h0.neg.div_const 2
    have h2 : HasDerivAt (fun y : ℝ => -rexp (-y ^ 2 / 2))
        (-(rexp (-x ^ 2 / 2) * (-(2 * x) / 2))) x := h1.exp.neg
    convert h2 using 1
    ring
  have hi : IntegrableOn (fun x : ℝ => x * rexp (-x ^ 2 / 2)) (Ioi 0) := by
    have := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      (s := Ioi (0 : ℝ))
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only
    congr 2
    ring
  have ht : Tendsto (fun y : ℝ => -rexp (-y ^ 2 / 2)) atTop (𝓝 (-0)) := by
    refine Tendsto.neg ?_
    refine tendsto_exp_atBot.comp ?_
    have : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have := this.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    simpa [neg_div] using this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  simp

lemma abs_int : ∫ x, |x| ∂(gaussianReal 0 1) < 1 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun y : ℝ => (√(2 * π))⁻¹ * (y * rexp (-y ^ 2 / 2))) |x| := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, sq_abs, NNReal.coe_one, mul_one, sub_zero]
    ring
  have hc : ∫ x : ℝ, (fun y : ℝ => (√(2 * π))⁻¹ * (y * rexp (-y ^ 2 / 2))) |x| =
      2 * ∫ x in Ioi (0 : ℝ), (fun y : ℝ => (√(2 * π))⁻¹ * (y * rexp (-y ^ 2 / 2))) x :=
    integral_comp_abs (f := fun y : ℝ => (√(2 * π))⁻¹ * (y * rexp (-y ^ 2 / 2)))
  rw [h, hc]
  simp only
  rw [integral_const_mul, half_int, mul_one]
  have hpi : (2 : ℝ) < √(2 * π) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have hpos : 0 < √(2 * π) := by linarith
  rw [← div_eq_mul_inv, div_lt_one hpos]
  exact hpi

lemma std_eq : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  simp only [Real.norm_eq_abs, NNReal.coe_one, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, Complex.ofReal_one, one_mul]
  rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  ring

end OMA.P_mo_141191

open MeasureTheory ProbabilityTheory OMA.P_mo_141191 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141191.main) := by
  intro h
  have key := h ℝ (Metric.closedBall 0 1) 1 (fun _ => ⊤) (by simp) one_pos
    (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; simp)
    (fun x hx => by simpa using hx)
  dsimp only at key
  have hA : (Metric.closedBall (0 : ℝ) 1 ∩ ⋃ _i : Fin 1, ((⊤ : Submodule ℝ ℝ) : Set ℝ)) =
      Metric.closedBall 0 1 := by
    apply Set.inter_eq_left.mpr
    intro x _
    simp
  rw [hA] at key
  have hv : (MeasureTheory.volume (Metric.closedBall (0 : ℝ) 1)).toReal = 2 := by
    rw [Real.volume_closedBall]; norm_num
  rw [hv, Module.finrank_self] at key
  have hb : ∀ g : ℝ, sSup ((fun y => inner ℝ g y) '' Metric.closedBall (0 : ℝ) 1) ≤ ‖g‖ := by
    intro g
    apply csSup_le
    · exact ⟨_, Set.mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)⟩
    · rintro _ ⟨y, hy, rfl⟩
      have := real_inner_le_norm g y
      have hy' : ‖y‖ ≤ 1 := by simpa using hy
      nlinarith [norm_nonneg g]
  have hn : ∀ g : ℝ, 0 ≤ sSup ((fun y => inner ℝ g y) '' Metric.closedBall (0 : ℝ) 1) := by
    intro g
    have h0 : (0 : ℝ) ∈ (fun y => inner ℝ g y) '' Metric.closedBall (0 : ℝ) 1 :=
      ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    refine le_trans (le_of_eq rfl) (le_csSup ?_ h0)
    refine ⟨‖g‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := real_inner_le_norm g y
    have hy' : ‖y‖ ≤ 1 := by simpa using hy
    nlinarith [norm_nonneg g]
  have hint : ∫ g, sSup ((fun y => inner ℝ g y) '' Metric.closedBall (0 : ℝ) 1)
      ∂(stdGaussian ℝ) ≤ ∫ g, ‖g‖ ∂(stdGaussian ℝ) := by
    refine integral_mono_of_nonneg (ae_of_all _ hn) ?_ (ae_of_all _ hb)
    exact (IsGaussian.integrable_id (μ := stdGaussian ℝ)).norm
  have hlt : ∫ g, ‖g‖ ∂(stdGaussian ℝ) < 1 := by
    rw [std_eq]
    simpa [Real.norm_eq_abs] using abs_int
  have hk : ((2 : ℝ) / 2) ^ (1 / ((1 : ℕ) : ℝ)) = 1 := by norm_num
  have hk2 : (1 : ℝ) / √((1 : ℕ) : ℝ) = 1 := by simp
  rw [hk, hk2, one_mul] at key
  linarith
