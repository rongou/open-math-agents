import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H1_R1
import Mathlib.Analysis.MellinInversion

/-! Joint shorter optimization by Gemini 4 Neon & Codex (GPT-6.2 Astra) for @qwe75983.
Streamlines the existing Dedekind zeta Mellin inversion formalization on `main`. -/

section DedekindMellin

open Complex Filter Set NumberField NumberField.InfinitePlace MeasureTheory Asymptotics
open scoped NumberField Topology FourierTransform

variable {K : Type*} [Field K] [NumberField K]

private noncomputable abbrev ic (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

private lemma lsum {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => (ic K n : ℂ)) s := by
  have hm : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (ic K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, ic]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  simpa only [ofReal_natCast] using LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n => (ic K n : ℝ)) (r := 1)
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hm))
    (fun _ => Nat.cast_nonneg _) zero_le_one hs

private lemma z_an {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ (dedekindZeta K) s :=
  LSeries_analyticOnNhd _ s <|
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx =>
      lsum (K := K) (s := x) hx).trans_lt (EReal.coe_lt_coe_iff.mpr hs)

private lemma z_bdd {a : ℝ} (ha : 1 < a) : ∃ C, ∀ s : ℂ, a ≤ s.re → ‖dedekindZeta K s‖ ≤ C :=
  let u : ℕ → ℂ := fun n => ic K n
  ⟨∑' n, ‖LSeries.term u a n‖, fun _ hs =>
    (norm_tsum_le_tsum_norm (lsum (K := K) (ha.trans_le hs)).norm).trans <|
      (lsum (K := K) (ha.trans_le hs)).norm.tsum_le_tsum
        (fun n => LSeries.norm_term_le_of_re_le_re u (s := a) hs n) (lsum (K := K) (s := a) ha).norm⟩

private lemma gshift {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    |s.im| ^ n * ‖Gamma s‖ ≤ Real.Gamma (s.re + n) := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero]
    rw [Gamma_eq_integral hs, GammaIntegral, Real.Gamma_eq_integral hs]
    refine (norm_integral_le_integral_norm _).trans_eq <| setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos hx]; simp
  | succ n ih =>
    have hstep : |s.im| * ‖Gamma s‖ ≤ ‖Gamma (s + 1)‖ := by
      rw [Gamma_add_one s (ne_zero_of_re_pos hs), norm_mul]
      exact mul_le_mul_of_nonneg_right (abs_im_le_norm s) (norm_nonneg _)
    calc |s.im| ^ (n + 1) * ‖Gamma s‖ = |s.im| ^ n * (|s.im| * ‖Gamma s‖) := by ring
      _ ≤ |s.im| ^ n * ‖Gamma (s + 1)‖ := by gcongr
      _ ≤ Real.Gamma ((s + 1).re + n) := by simpa using ih (s := s + 1) (by simp; linarith)
      _ = Real.Gamma (s.re + (n + 1 : ℕ)) := by push_cast; congr 1; simp; ring

private def SB (a b : ℝ) (F : ℂ → ℂ) := ∃ C ≥ 0, ∀ s : ℂ, s.re ∈ Icc a b → ‖F s‖ ≤ C
private def SD (a b : ℝ) (F : ℂ → ℂ) := ∃ C ≥ 0, ∀ s : ℂ, s.re ∈ Icc a b → (1 + s.im ^ 2) * ‖F s‖ ≤ C

private lemma SD.sb {a b : ℝ} {F : ℂ → ℂ} (h : SD a b F) : SB a b F :=
  let ⟨C, hC, h⟩ := h
  ⟨C, hC, fun s hs => le_trans (by nlinarith [mul_nonneg (sq_nonneg s.im) (norm_nonneg (F s))]) (h s hs)⟩

private lemma SB.pow {a b : ℝ} {F : ℂ → ℂ} (h : SB a b F) (n : ℕ) : SB a b (fun s => F s ^ n) :=
  let ⟨C, hC, h⟩ := h
  ⟨C ^ n, pow_nonneg hC _, fun s hs => (norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) (h s hs) n)⟩

private lemma SD.mul {a b : ℝ} {F G : ℂ → ℂ} (hF : SD a b F) (hG : SB a b G) :
    SD a b (fun s => F s * G s) :=
  let ⟨C, hC, hF⟩ := hF; let ⟨D, hD, hG⟩ := hG
  ⟨C * D, mul_nonneg hC hD, fun s hs => by
    rw [norm_mul, ← mul_assoc]; exact mul_le_mul (hF s hs) (hG s hs) (norm_nonneg _) hC⟩

private lemma SD.pow_succ {a b : ℝ} {F : ℂ → ℂ} (hF : SD a b F) (n : ℕ) :
    SD a b (fun s => F s ^ (n + 1)) := by
  simpa only [pow_succ'] using hF.mul (hF.sb.pow n)

private lemma g_sd {a b : ℝ} (ha : 0 < a) : SD a b Gamma := by
  let g (x : ℝ) := Real.Gamma x + Real.Gamma (x + 2)
  have hc {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
    (Real.differentiableAt_Gamma fun n => ne_of_gt (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).continuousAt
  have hg : ContinuousOn g (Icc a b) := fun x hx =>
    ((hc (ha.trans_le hx.1)).fun_add <| (hc (by linarith [hx.1])).comp (f := (· + 2)) (by fun_prop)).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  have h0 : 0 < s.re := ha.trans_le hs.1
  have h0' := by simpa using gshift h0 0
  have h2 := by simpa [sq_abs] using gshift h0 2
  exact (by dsimp [g]; linarith : (1 + s.im ^ 2) * ‖Gamma s‖ ≤ g s.re).trans
    ((hC (mem_image_of_mem _ hs)).trans (le_max_left _ _))

private lemma gR_sd {a b : ℝ} (ha : 0 < a) : SD a b Gammaℝ := by
  obtain ⟨C, hC, h⟩ := g_sd (b := b / 2) (half_pos ha)
  refine ⟨4 * C, by positivity, fun s hs => ?_⟩
  have hx := h (s / 2) ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
  have hπ : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by simp; linarith [hs.1])
  have hG : ‖Gammaℝ s‖ ≤ ‖Gamma (s / 2)‖ := by
    rw [Gammaℝ_def, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hπ
  refine (mul_le_mul_of_nonneg_left hG (by positivity)).trans ?_
  simp only [div_ofNat_im] at hx; nlinarith [norm_nonneg (Gamma (s / 2))]

private lemma gC_sd {a b : ℝ} (ha : 0 < a) : SD a b Gammaℂ := by
  obtain ⟨C, hC, h⟩ := (gR_sd (a := a + 1) (b := b + 1) (by linarith)).sb
  simpa only [Gammaℝ_mul_Gammaℝ_add_one] using
    (gR_sd (b := b) ha).mul ⟨C, hC, fun s hs => h (s + 1) (by simpa [mem_Icc] using hs)⟩

private noncomputable def Λ (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) * Gammaℝ s ^ nrRealPlaces K *
    Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

private lemma Λ_sd {a b : ℝ} (ha : 1 < a) : SD a b (Λ K) := by
  let l := Real.log (discr K).natAbs / 2
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (f := fun x : ℝ => Real.exp (x * l)) (K := Icc a b) (by fun_prop)
  have hE : SB a b (fun s => exp (s * l)) := ⟨max C 0, le_max_right _ _, fun s hs => by
    simpa only [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using
      (hC (mem_image_of_mem _ hs)).trans (le_max_left _ _)⟩
  obtain ⟨D, hD⟩ := z_bdd (K := K) ha
  have hZ : SB a b (dedekindZeta K) := ⟨max D 0, le_max_right _ _, fun s hs => (hD s hs.1).trans (le_max_left _ _)⟩
  have hR := gR_sd (b := b) (zero_lt_one.trans ha); have hG := gC_sd (b := b) (zero_lt_one.trans ha)
  have hp : 0 < nrRealPlaces K + nrComplexPlaces K := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]; exact Fintype.card_pos
  have ha' : SD a b (fun s => Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) := by
    cases hr : nrRealPlaces K with
    | succ n => exact (hR.pow_succ n).mul (hG.sb.pow _)
    | zero => cases hc : nrComplexPlaces K with
      | zero => simp [hr, hc] at hp
      | succ n => simpa using hG.pow_succ n
  convert (ha'.mul hE).mul hZ using 2 with s; dsimp [Λ, l]; ring

private lemma Λ_diff {s : ℂ} (hs : 1 < s.re) : DifferentiableAt ℂ (Λ K) s := by
  have hR {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gammaℝ w := by
    refine (DifferentiableAt.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
      ((differentiableAt_Gamma _ fun n he => ?_).comp w (f := (· / 2)) (by fun_prop))
    have := congrArg re he; simp only [div_ofNat_re, neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hC : DifferentiableAt ℂ Gammaℂ s := by
    rw [show Gammaℂ = fun w => Gammaℝ w * Gammaℝ (w + 1) from funext fun w => (Gammaℝ_mul_Gammaℝ_add_one w).symm]
    exact (hR (zero_lt_one.trans hs)).mul ((hR (by simp; linarith)).comp s (f := (· + 1)) (by fun_prop))
  exact (((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => exp (z * (Real.log (discr K).natAbs / 2 : ℝ))) s).mul
    ((hR (zero_lt_one.trans hs)).pow _)).mul (hC.pow _)).mul (z_an (K := K) hs).differentiableAt

private lemma SD.vert {F : ℂ → ℂ} {a b σ : ℝ} (h : SD a b F) (hσ : σ ∈ Icc a b)
    (hc : Continuous fun y : ℝ => F (σ + y * I)) : VerticalIntegrable F σ := by
  obtain ⟨C, _, h⟩ := h
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable (.of_forall fun y => ?_)
  change ‖F (σ + y * I)‖ ≤ C * (1 + y ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa [mul_comm] using h ((σ : ℂ) + y * I) (by simpa using hσ)

private lemma Λ_vert {σ : ℝ} (hσ : 1 < σ) : VerticalIntegrable (Λ K) σ :=
  (Λ_sd (K := K) hσ (b := σ)).vert ⟨le_rfl, le_rfl⟩ <| continuous_iff_continuousAt.mpr fun y =>
    (Λ_diff (K := K) (s := σ + y * I) (by simpa using hσ)).continuousAt.comp (f := fun t : ℝ => (σ : ℂ) + t * I) (by fun_prop)

private lemma vert_shift {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s : ℂ, s.re ∈ Icc a b → DifferentiableAt ℂ F s) (hD : SD a b F) :
    (∫ t : ℝ, F (a + t * I)) = ∫ t : ℝ, F (b + t * I) := by
  let H (t : ℝ) := ∫ u : ℝ in a..b, F (u + t * I)
  let V (c t : ℝ) := ∫ u : ℝ in -t..t, F (c + u * I)
  have hv (c : ℝ) (hc : c ∈ Icc a b) : Tendsto (V c) atTop (𝓝 (∫ t : ℝ, F (c + t * I))) :=
    intervalIntegral_tendsto_integral
      (hD.vert hc <| continuous_iff_continuousAt.mpr fun t =>
        (hd _ (by simpa using hc)).continuousAt.comp (f := fun y : ℝ => (c : ℂ) + y * I) (by fun_prop))
      tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨C, _, hC⟩ := hD
  have hb (t : ℝ) : ‖H t‖ ≤ C / (1 + t ^ 2) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => (le_div_iff₀ (by positivity)).2 <| by
      simpa [mul_comm] using hC ((u : ℂ) + t * I) (by simpa using Ioc_subset_Icc_self ((uIoc_of_le hab) ▸ hu))
  have hlim : Tendsto (fun t : ℝ => C / (1 + t ^ 2) * |b - a|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C) |>.div_atTop
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide)))).mul_const |b - a|
  have htop : Tendsto H atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb hlim)
  have hbot : Tendsto (fun t => H (-t)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun t => by simpa using hb (-t)) hlim)
  have hrect (t : ℝ) : H (-t) - H t + I * V b t - I * V a t = 0 := by
    simpa only [H, V, smul_eq_mul] using integral_boundary_rect_eq_zero_of_differentiableOn F (⟨a, -t⟩ : ℂ) (⟨b, t⟩ : ℂ)
      fun s hs => (hd s (by simpa [uIcc_of_le hab] using hs.1)).differentiableWithinAt
  have hEq := tendsto_nhds_unique
    ((((hbot.sub htop).add (tendsto_const_nhds.mul (hv b ⟨hab, le_rfl⟩))).sub
      (tendsto_const_nhds.mul (hv a ⟨le_rfl, hab⟩))).congr hrect)
    (tendsto_const_nhds (x := (0 : ℂ)))
  exact (mul_left_cancel₀ I_ne_zero <| sub_eq_zero.mp (by simpa only [sub_zero, zero_add] using hEq)).symm

private lemma inv_shift {a b x : ℝ} (ha : 1 < a) (hb : 1 < b) (hx : 0 < x) :
    mellinInv a (Λ K) x = mellinInv b (Λ K) x := by
  suffices ord : ∀ {u v : ℝ}, 1 < u → u ≤ v → mellinInv u (Λ K) x = mellinInv v (Λ K) x by
    rcases le_total a b with h | h; exact ord ha h; exact (ord hb h).symm
  intro u v hu huv
  let W (s : ℂ) := (x : ℂ) ^ (-s)
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc u v) (f := fun r : ℝ => x ^ (-r)) (by fun_prop (disch := positivity))
  have hW : SB u v W := ⟨max C 0, le_max_right _ _, fun s hs => by
    rw [show ‖W s‖ = x ^ (-s.re) by rw [norm_cpow_eq_rpow_re_of_pos hx, neg_re]]
    exact (hC (mem_image_of_mem _ hs)).trans (le_max_left _ _)⟩
  have hs := vert_shift (F := fun s => Λ K s * W s) huv
    (fun s hs => (Λ_diff (K := K) (hu.trans_le hs.1)).mul
      ((differentiable_neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))) s))
    ((Λ_sd (K := K) hu (b := v)).mul hW)
  unfold mellinInv; congr 1; simpa only [smul_eq_mul, mul_comm (W _) _, W] using hs

private noncomputable abbrev line (K : Type*) [Field K] [NumberField K] (σ y : ℝ) :=
  Λ K ((σ : ℂ) + (2 : ℂ) * Real.pi * y * I)

private lemma line_int {σ : ℝ} (hσ : 1 < σ) : Integrable (line K σ) := by
  have h := (Λ_vert (K := K) hσ).comp_mul_right' (by positivity : 2 * Real.pi ≠ 0)
  change Integrable (fun y : ℝ => Λ K ((σ : ℂ) + (2 : ℂ) * Real.pi * y * I))
  convert h using 1; ext1 y; congr 1; push_cast; ring

private lemma ker_bdd {σ : ℝ} (hσ : 1 < σ) :
    ∃ C ≥ 0, ∀ x : ℝ, 0 < x → ‖mellinInv 2 (Λ K) x‖ ≤ C * x ^ (-σ) := by
  let l (y : ℝ) := Λ K (σ + y * I); let c := ‖(1 / (2 * Real.pi) : ℝ)‖
  refine ⟨c * ∫ y, ‖l y‖, mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _), fun x hx => ?_⟩
  rw [inv_shift (K := K) (by norm_num) hσ hx, mellinInv, norm_smul]
  have h := norm_integral_le_integral_norm (μ := volume) fun y : ℝ => (x : ℂ) ^ (-((σ : ℂ) + y * I)) • l y
  have hn (y : ℝ) : ‖(x : ℂ) ^ (-((σ : ℂ) + y * I)) • l y‖ = x ^ (-σ) * ‖l y‖ := by
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx]; simp
  simp_rw [hn, integral_const_mul] at h
  calc _ ≤ c * (x ^ (-σ) * ∫ y, ‖l y‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

private lemma ker_decay (r : ℝ) : mellinInv 2 (Λ K) =O[atTop] (fun x : ℝ => x ^ r) := by
  obtain ⟨C, hC, hb⟩ := ker_bdd (K := K) (σ := max (2 : ℝ) (-r))
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _))
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
  exact (hb x (zero_lt_one.trans_le hx)).trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith [le_max_right (2 : ℝ) (-r)])) hC

private lemma ker_local : LocallyIntegrableOn (mellinInv 2 (Λ K)) (Ioi 0) := by
  have hF : Continuous (𝓕 (line K 2)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (line_int (K := K) (σ := 2) (by norm_num))
  have hFi : Continuous (𝓕⁻ (line K 2)) := by
    simpa only [← Real.fourierInv_eq_fourier_neg, Function.comp_def] using hF.comp continuous_neg
  refine ContinuousOn.locallyIntegrableOn (ContinuousOn.congr (f := fun x : ℝ => (x : ℂ) ^ (-(2 : ℂ)) • 𝓕⁻ (line K 2) (-Real.log x))
    (continuousOn_of_forall_continuousAt fun x hx =>
      ((continuousAt_cpow_const (ofReal_mem_slitPlane.2 hx)).comp (f := fun t : ℝ => (t : ℂ)) continuous_ofReal.continuousAt).fun_smul
        (hFi.continuousAt.comp (f := fun t : ℝ => -Real.log t) (Real.continuousAt_log hx.ne').neg))
    fun x hx => by unfold line; simpa only [ofReal_ofNat, ofReal_neg] using mellinInv_eq_fourierInv 2 (Λ K) hx) measurableSet_Ioi

private lemma ker_conv {s : ℂ} (hs : 1 < s.re) : MellinConvergent (mellinInv 2 (Λ K)) s := by
  obtain ⟨C, _, h⟩ := ker_bdd (K := K) (σ := (s.re + 1) / 2) (by linarith)
  refine mellinConvergent_of_isBigO_rpow (ker_local (K := K)) (ker_decay (K := K) (-(s.re + 1)))
    (by linarith) (IsBigO.of_bound C ?_) (b := (s.re + 1) / 2) (by linarith)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx) _)] using h x hx

private lemma ker_hasMellin {s : ℂ} (hs : 1 < s.re) : HasMellin (mellinInv 2 (Λ K)) s (Λ K s) := by
  refine ⟨ker_conv hs, ?_⟩
  let σ := s.re; let g (u : ℝ) := Real.exp (-σ * u) • mellinInv 2 (Λ K) (Real.exp (-u))
  have hg : Integrable g := by
    have hf := ker_conv (K := K) (s := σ) (by simpa using hs)
    rw [MellinConvergent, ← show Real.exp '' univ = Ioi 0 by rw [image_univ, Real.range_exp],
      integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn, integrableOn_univ] at hf
    have hpos : Integrable fun u : ℝ => Real.exp (u * σ) • mellinInv 2 (Λ K) (Real.exp u) := hf.congr <| .of_forall fun u => by
      dsimp only
      rw [abs_of_pos (Real.exp_pos _), show ((Real.exp u : ℂ) ^ ((σ : ℂ) - 1)) = (Real.exp (u * (σ - 1)) : ℝ) by
        rw [← ofReal_one, ← ofReal_sub, ← ofReal_cpow (Real.exp_pos u).le, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp],
        Complex.coe_smul, smul_smul, ← Real.exp_add]; congr 2; ring
    simpa [g, mul_comm σ, neg_mul] using hpos.comp_mul_right' (R := -1) (by norm_num)
  have hform : g = 𝓕⁻ (line K σ) := funext fun u => by
    dsimp only [g]
    rw [inv_shift (K := K) (by norm_num) hs (Real.exp_pos _), mellinInv_eq_fourierInv _ _ (Real.exp_pos _), Real.log_exp, neg_neg]
    change Real.exp (-σ * u) • ((↑(Real.exp (-u)) : ℂ) ^ (-(σ : ℂ)) • 𝓕⁻ (line K σ) u) = _
    rw [show ((Real.exp (-u) : ℂ) ^ (-(σ : ℂ))) = (Real.exp (σ * u) : ℝ) by
      rw [← ofReal_neg, ← ofReal_cpow (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 2; ring,
      Complex.coe_smul, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
  have hlc : Continuous (line K σ) := continuous_iff_continuousAt.mpr fun y =>
    (Λ_diff (K := K) (s := σ + 2 * Real.pi * y * I) (by simpa using hs)).continuousAt.comp
      (f := fun t : ℝ => (σ : ℂ) + 2 * Real.pi * t * I) (by fun_prop)
  have hfg : Integrable (𝓕 (line K σ)) := by
    simpa [hform, Real.fourierInv_eq_fourier_neg] using hg.comp_mul_right' (R := -1) (by norm_num)
  rw [mellin_eq_fourier]; change 𝓕 g (s.im / (2 * Real.pi)) = _
  rw [hform, hlc.fourier_fourierInv_eq (line_int (K := K) hs) hfg]; unfold line; congr 1
  have htC : (2 : ℂ) * Real.pi * ((s.im / (2 * Real.pi) : ℝ) : ℂ) = (s.im : ℂ) := by
    exact_mod_cast (by field_simp : (2 : ℝ) * Real.pi * (s.im / (2 * Real.pi)) = s.im)
  rw [htC, Complex.re_add_im]

end DedekindMellin

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H1_R1.H1 :=
  fun K _ _ _ => ⟨ker_local (K := K), ker_decay (K := K), fun _ hs => ker_hasMellin (K := K) hs⟩

