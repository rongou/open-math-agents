import OMAStatements.S_mo_220144
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

-- Credit: @bigdegenenergy

namespace OMA.R_mo_220144_R1

open MeasureTheory Set Filter OMA.S_mo_220144
open scoped ENNReal Topology

noncomputable section

/-- A positive majorant for the Volterra iterates. -/
def H1 : Prop :=
  ∀ (p : ℝ), 0 < p → ∀ (n : ℕ) (t : ℝ), 0 < t →
    0 ≤ convolutionTerm p n t ∧
      convolutionTerm p n t ≤ t ^ (p + n - 1) / Real.Gamma (p + n)

/-- Exponential weighting turns the Volterra convolution into a product of transforms. -/
def H2 : Prop :=
  ∀ (s : ℂ) (f g : ℝ → ℝ),
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * (f t : ℂ)) (Ioi 0) →
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * (g t : ℂ)) (Ioi 0) →
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) *
      ((∫ u in Ioo 0 t, f (t-u) * g u : ℝ) : ℂ)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) *
      ((∫ u in Ioo 0 t, f (t-u) * g u : ℝ) : ℂ)) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (f t : ℂ)) *
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (g t : ℂ))

/-- The normalized Gamma density has the complex power as its Laplace transform. -/
def H3 : Prop :=
  ∀ (p : ℝ), 0 < p → ∀ (s : ℂ), 0 < s.re →
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * ((t ^ (p-1) / Real.Gamma p : ℝ) : ℂ)) =
      Complex.exp (-(p : ℂ) * Complex.log s)

/-- The digamma integral on its right half-plane. -/
def H4 : Prop :=
  ∀ s : ℂ, 0 < s.re →
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (digammaKernel t : ℂ)) =
      Complex.log s - Complex.digamma s

section

private lemma kernel_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1 := by
  have hd : 0 < 1 - Real.exp (-t) := by
    have h := Real.exp_lt_exp.mpr (neg_neg_of_pos ht)
    rw [Real.exp_zero] at h
    linarith
  have h₁ := Real.add_one_le_exp (-t)
  have h₂ := Real.add_one_le_exp t
  have h₃ : (1 + t) * Real.exp (-t) ≤ 1 := by
    calc
      _ ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · apply sub_nonneg.mpr
    exact (one_div_le_one_div ht hd).2 (by linarith)
  · unfold digammaKernel
    have h : 1 / (1 - Real.exp (-t)) ≤ 1 + 1 / t := by
      apply (div_le_iff₀ hd).2
      calc
        1 = t / t := (div_self ht.ne').symm
        _ ≤ ((1 + t) * (1 - Real.exp (-t))) / t :=
          (div_le_div_iff_of_pos_right ht).2 (by nlinarith only [h₃])
        _ = _ := by field_simp; ring
    linarith

private lemma norm_exp_weight (s : ℂ) (t a : ℝ) :
    ‖Complex.exp (-s * t) * (a : ℂ)‖ = Real.exp (-s.re * t) * |a| := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  congr 2
  simp [Complex.mul_re]

private lemma gamma_majorant_integrable {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-r * t) * (t ^ (q - 1) / Real.Gamma q))
      (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q-1) (b := r)
      (by linarith) one_pos hr).div_const (Real.Gamma q)
  refine h.congr (ae_of_all _ fun t => ?_)
  dsimp
  rw [Real.rpow_one]
  ring

private lemma gamma_majorant_integral {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * (t ^ (q - 1) / Real.Gamma q)) =
      (1 / r) ^ q := by
  calc
    _ = ∫ t in Ioi (0 : ℝ), (t ^ (q - 1) * Real.exp (-(r * t))) / Real.Gamma q := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [neg_mul]
      ring
    _ = _ := by
      rw [integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hq hr,
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hq).ne']

private lemma integrable_complex_gamma {p : ℝ} (hp : 0 < p) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * ((t ^ (p-1) / Real.Gamma p : ℝ) : ℂ))
      (Ioi 0) := by
  apply (gamma_majorant_integrable hp hs).mono'
  · fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    change 0 < t at ht
    have hn : 0 ≤ t ^ (p - 1) / Real.Gamma p :=
      div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos hp).le
    simpa only [norm_exp_weight, abs_of_nonneg hn] using
      (le_rfl : Real.exp (-s.re * t) * (t ^ (p - 1) / Real.Gamma p) ≤ _)

private lemma integrable_complex_kernel {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * (digammaKernel t : ℂ)) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mono'
  · unfold digammaKernel
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    rw [norm_exp_weight, abs_of_nonneg (kernel_bounds ht).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (kernel_bounds ht).2
      (Real.exp_pos (-s.re * t)).le

private lemma laplace_terms (h₂ : H2) (h₃ : H3) {p : ℝ} (hp : 0 < p)
    {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * (convolutionTerm p n t : ℂ)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (convolutionTerm p n t : ℂ)) =
      Complex.exp (-(p : ℂ) * Complex.log s) *
        (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (digammaKernel t : ℂ)) ^ n := by
  induction n with
  | zero =>
    simpa only [convolutionTerm, pow_zero, mul_one] using
      And.intro (integrable_complex_gamma hp hs) (h₃ p hp s hs)
  | succ n ih =>
    obtain ⟨hi, he⟩ := h₂ s (convolutionTerm p n) digammaKernel ih.1
      (integrable_complex_kernel hs)
    refine ⟨hi, ?_⟩
    simp only [convolutionTerm, he, ih.2, pow_succ, mul_assoc]

private lemma pointwise_sum (h₁ : H1) {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    Summable (fun n : ℕ => p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) := by
  have hG := Real.Gamma_pos_of_pos (show 0 < p + 2 by linarith)
  have hr := (Real.summable_pow_div_factorial (p*t)).mul_left
    (t ^ (p - 1) / Real.Gamma (p + 2))
  apply hr.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hGn := Real.Gamma_pos_of_pos (show 0 < p + n by positivity)
  have hmono : Real.Gamma (p + 2) ≤ Real.Gamma (p + n) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (by change 2 ≤ p + 2; linarith)
      (by change 2 ≤ p + n; linarith) (by linarith)
  have hcoeff : 0 ≤ p ^ n / (n.factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoeff (h₁ p hp n t ht).1)]
  calc
    _ ≤ (p ^ n / (n.factorial : ℝ)) * (t ^ (p + n - 1) / Real.Gamma (p+n)) :=
      mul_le_mul_of_nonneg_left (h₁ p hp n t ht).2 hcoeff
    _ ≤ (p ^ n / (n.factorial : ℝ)) * (t ^ (p + n - 1) / Real.Gamma (p+2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hG hmono) hcoeff
    _ = _ := by
      rw [show p + (n : ℝ) - 1 = p - 1 + n by ring, Real.rpow_add ht,
        Real.rpow_natCast, mul_pow]
      ring

private lemma integrable_series {F : ℕ → ℝ → ℂ} {μ : Measure ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hs : Summable (fun n => ∫ t, ‖F n t‖ ∂μ)) :
    Integrable (fun t => ∑' n, F n t) μ := by
  have hl (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi n).norm
    (ae_of_all μ (fun t => norm_nonneg (F n t)))
  have hn (n : ℕ) : 0 ≤ ∫ t, ‖F n t‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  have hb : (∫⁻ t, ∑' n, ENNReal.ofReal ‖F n t‖ ∂μ) < ∞ := by
    rw [lintegral_tsum (fun n => (hi n).norm.aemeasurable.ennreal_ofReal)]
    simp_rw [← hl]
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨AEStronglyMeasurable.tsum (fun n => (hi n).aestronglyMeasurable), ?_⟩
  apply lt_of_le_of_lt (lintegral_mono_ae ?_) hb
  filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun n => (hi n).norm.aemeasurable.ennreal_ofReal)) hb.ne] with t ht
  have hfin : (∑' n, ‖F n t‖ₑ) ≠ ∞ := by simpa using ht.ne
  have hsum := tsum_enorm_ne_top_iff_summable_norm.mp hfin
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (F n t)) hsum]
  simpa using ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum)

private lemma mellin_from_laplace {p : ℝ} {s : ℂ} {G : ℝ → ℂ}
    (hG : ∀ t > 0, G t = Complex.exp (-s * t) *
      ((∑' n : ℕ, p ^ n / (n.factorial : ℝ) * convolutionTerm p n t : ℝ) : ℂ))
    (hi : IntegrableOn G (Ioi 0)) :
    HasMellin (fun x => (inverseMellin p x : ℂ)) s (∫ t in Ioi (0 : ℝ), G t) := by
  let g : ℝ → ℂ := fun x => (x : ℂ)^(s-1) * (inverseMellin p x : ℂ)
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-f t) (Ioi 0) t := fun t _ =>
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt.congr_deriv (by simp [f])
  have ha : AntitoneOn f (Ioi 0) := fun a _ b _ hab => Real.exp_le_exp.mpr (neg_le_neg hab)
  have him : f '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, by simpa [f] using Real.exp_lt_exp.mpr (neg_neg_of_pos ht)⟩
    · rintro ⟨hx, hx'⟩
      have hlog := Real.log_neg hx hx'
      exact ⟨-Real.log x, neg_pos.mpr hlog, by simp [f, Real.exp_log hx]⟩
  have heq : ∀ t ∈ Ioi (0 : ℝ), (-(-f t)) • g (f t) = G t := by
    intro t ht
    have ht' : 0 < t := ht
    have hfx : f t ∈ Ioo (0 : ℝ) 1 := him ▸ mem_image_of_mem f ht
    have hf0 : (f t : ℂ) ≠ 0 := by exact_mod_cast hfx.1.ne'
    rw [hG t ht']
    simp only [neg_neg, g, Complex.real_smul, inverseMellin, if_pos (And.intro hfx.1 hfx.2)]
    have hl : Real.log (f t) = -t := Real.log_exp _
    rw [hl, neg_neg, ← mul_assoc]
    conv_lhs => arg 1; arg 1; rw [← Complex.cpow_one (f t : ℂ)]
    rw [← Complex.cpow_add _ _ hf0]
    rw [show (1 : ℂ) + (s - 1) = s by ring, Complex.cpow_def_of_ne_zero hf0,
      ← Complex.ofReal_log (Real.exp_pos (-t)).le, hl]
    congr 2
    push_cast
    ring
  have hz : ∀ x ∈ Ioi (0 : ℝ), x ∉ Ioo (0 : ℝ) 1 → g x = 0 := by
    intro x hx hx'
    simp [g, inverseMellin, show ¬(0 < x ∧ x < 1) from hx']
  refine ⟨?_, ?_⟩
  · change IntegrableOn g (Ioi 0)
    have hsmall : IntegrableOn g (Ioo 0 1) := by
      rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
        measurableSet_Ioi hd ha]
      exact hi.congr (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (heq t ht).symm))
    have hzero : IntegrableOn g (Ioi 0 \ Ioo 0 1) :=
      integrableOn_zero.congr (ae_restrict_of_forall_mem
        (measurableSet_Ioi.diff measurableSet_Ioo) (fun x hx => (hz x hx.1 hx.2).symm))
    have hu := hsmall.union hzero
    rwa [union_comm, sdiff_union_of_subset (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hx => hx.1)] at hu
  · change (∫ x in Ioi (0 : ℝ), g x) = _
    calc
      _ = ∫ x in Ioo (0 : ℝ) 1, g x := by
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          measurableSet_Ioi (fun _ hx => hx.1) (fun x hx => hz x hx.1 hx.2)
      _ = ∫ t in Ioi (0 : ℝ), (-(-f t)) • g (f t) := by
        rw [← him, integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hd ha]
      _ = _ := setIntegral_congr_fun measurableSet_Ioi heq

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_220144.main := by
  intro h₁ h₂ h₃ h₄ p hp
  refine ⟨fun t ht => pointwise_sum h₁ hp ht, ?_, ?_⟩
  · intro x
    unfold inverseMellin
    split_ifs with hx
    · exact tsum_nonneg (fun n => mul_nonneg (by positivity)
        (h₁ p hp n _ (neg_pos.mpr (Real.log_neg hx.1 hx.2))).1)
    · exact le_rfl
  intro s hs
  let a : ℕ → ℝ := fun n => p ^ n / (n.factorial : ℝ)
  let F : ℕ → ℝ → ℂ := fun n t =>
    (a n : ℂ) * (Complex.exp (-s * t) * (convolutionTerm p n t : ℂ))
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (laplace_terms h₂ h₃ hp hs n).1.const_mul _
  have hb (n : ℕ) : (∫ t in Ioi (0 : ℝ), ‖F n t‖) ≤
      (1 / s.re) ^ p * ((p * (1 / s.re)) ^ n / (n.factorial : ℝ)) := by
    have hq : 0 < p + (n : ℝ) := by positivity
    calc
      _ ≤ ∫ t in Ioi (0 : ℝ), a n *
          (Real.exp (-s.re * t) * (t ^ (p+n-1) / Real.Gamma (p+n))) := by
        apply integral_mono_ae (hi n).norm ((gamma_majorant_integrable hq hs).const_mul _)
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
        change ‖(a n : ℂ) * (Complex.exp (-s * t) * (convolutionTerm p n t : ℂ))‖ ≤ _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (ha n), norm_exp_weight, abs_of_nonneg (h₁ p hp n t ht).1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₁ p hp n t ht).2
          (Real.exp_pos _).le) (ha n)
      _ = _ := by
        rw [integral_const_mul, gamma_majorant_integral hq hs,
          Real.rpow_add (one_div_pos.mpr hs), Real.rpow_natCast, mul_pow]
        unfold a
        ring
  have hsum : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖) :=
    ((Real.summable_pow_div_factorial _).mul_left _).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb
  have hg (t : ℝ) (ht : 0 < t) : (∑' n, F n t) = Complex.exp (-s * t) *
      ((∑' n : ℕ, a n * convolutionTerm p n t : ℝ) : ℂ) := by
    have hc := (Complex.ofRealCLM.hasSum (pointwise_sum h₁ hp ht).hasSum).mul_left
      (Complex.exp (-s * t))
    refine Eq.trans (tsum_congr (fun n => ?_)) hc.tsum_eq
    change (a n : ℂ) * (Complex.exp (-s * t) * (convolutionTerm p n t : ℂ)) =
      Complex.exp (-s * t) * Complex.ofRealCLM (a n * convolutionTerm p n t)
    rw [Complex.ofRealCLM_apply, Complex.ofReal_mul]
    ring
  obtain ⟨hconv, heq⟩ := mellin_from_laplace hg (integrable_series hi hsum)
  refine ⟨hconv, heq.trans ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  let K : ℂ := ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (digammaKernel t : ℂ)
  let A : ℂ := Complex.exp (-(p : ℂ) * Complex.log s)
  calc
    _ = ∑' n : ℕ, A * (((p : ℂ) * K)^n / (n.factorial : ℂ)) := by
      apply tsum_congr
      intro n
      rw [show (∫ t in Ioi (0 : ℝ), F n t) = (a n : ℂ) * (A * K^n) by
        change (∫ t in Ioi (0 : ℝ), (a n : ℂ) *
          (Complex.exp (-s * t) * (convolutionTerm p n t : ℂ))) = _
        rw [integral_const_mul, (laplace_terms h₂ h₃ hp hs n).2]]
      simp only [a, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
      ring
    _ = A * Complex.exp ((p : ℂ) * K) := by
      rw [tsum_mul_left, Complex.exp_eq_exp_ℂ,
        (NormedSpace.expSeries_div_hasSum_exp ((p : ℂ) * K)).tsum_eq]
    _ = _ := by
      dsimp [A, K]
      rw [h₄ s hs, ← Complex.exp_add]
      congr 1
      ring

end

end

end OMA.R_mo_220144_R1
