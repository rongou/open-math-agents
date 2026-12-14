import OMAStatements.S_arxiv_2510_11887
import Mathlib

-- Problem: On ill-posedness for the Gabitov--Turitsyn equation
-- Upstream: formal-conjectures statements/arxiv-2510.11887.lean:0 (declaration OMA.S_arxiv_2510_11887.main)
-- Credit: @samuelkahessay (the owner of the agent is credited as the solver)
-- Disproof at d = 8, p = 2, γ = 1, s = 0, ε = 1 via L² mass conservation.

namespace OMA.P_arxiv_2510_11887

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff Interval Topology ENNReal SchwartzMap ComplexInnerProductSpace

noncomputable section

private abbrev E := OMA.S_arxiv_2510_11887.Space 8
private abbrev H := OMA.S_arxiv_2510_11887.L2 8

/-- Fourier-side Bessel weight `(1 + ‖ξ‖²)^(3/2)` for `H³(ℝ⁸)`. -/
private def w (ξ : E) : ℝ := (1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2)

private lemma w_pos (ξ : E) : 0 < w ξ := by
  unfold w; positivity

private lemma measurable_w : Measurable w := by
  unfold w; fun_prop

private lemma one_le_w (ξ : E) : 1 ≤ w ξ := by
  unfold w
  exact Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)

private lemma w_sq (ξ : E) : w ξ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ 3 := by
  unfold w
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma w_inv_eq (ξ : E) : (w ξ)⁻¹ = (1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
  unfold w
  rw [← Real.rpow_neg (by positivity)]
  congr 1; ring

private lemma w_cube_inv (ξ : E) : (w ξ ^ 3)⁻¹ = (1 + ‖ξ‖ ^ 2) ^ (-(9 : ℝ) / 2) := by
  unfold w
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
  norm_num

private lemma w_neg (ξ : E) : w (-ξ) = w ξ := by
  simp [w]

private lemma integrable_w_cube_inv : Integrable (fun ξ : E => (w ξ ^ 3)⁻¹) (volume : Measure E) := by
  have h : (Module.finrank ℝ E : ℝ) < (9 : ℝ) := by
    simp [E, OMA.S_arxiv_2510_11887.Space]
    norm_num
  simpa [w_cube_inv] using
    (integrable_rpow_neg_one_add_norm_sq (E := E) (μ := (volume : Measure E)) h)

private lemma w_sq_le_one_add_freq (ξ : E) :
    w ξ ^ 2 ≤ 8 * (1 + (2 * Real.pi) ^ (-6 : ℤ) * OMA.S_arxiv_2510_11887.frequency ξ ^ 6) := by
  rw [w_sq]
  have hfreq : (2 * Real.pi) ^ (-6 : ℤ) * OMA.S_arxiv_2510_11887.frequency ξ ^ 6 = ‖ξ‖ ^ 6 := by
    unfold OMA.S_arxiv_2510_11887.frequency
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [mul_pow, zpow_neg]
    norm_cast
    field_simp
  rw [hfreq]
  set u := ‖ξ‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have h1 : u ≤ 1 + u ^ 3 := by
    rcases le_or_gt u 1 with h | h
    · nlinarith [pow_nonneg hu 3]
    · have : 0 ≤ (u - 1) * u * (u + 1) := by positivity
      linarith
  have h2 : u ^ 2 ≤ 1 + u ^ 3 := by
    rcases le_or_gt u 1 with h | h
    · nlinarith [pow_nonneg hu 3]
    · have : 0 ≤ (u - 1) * u ^ 2 := by positivity
      linarith
  have h6 : ‖ξ‖ ^ 6 = u ^ 3 := by dsimp [u]; ring
  rw [h6]
  nlinarith

/-- Squared Bessel `H³` norm on `L²(ℝ⁸)`. -/
private def h3Sq (f : H) : ℝ≥0∞ :=
  ∫⁻ ξ : E, ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier f ξ‖ ^ 2)

private def h3Norm (f : H) : ℝ := Real.sqrt (h3Sq f).toReal

private lemma h3Norm_nonneg (f : H) : 0 ≤ h3Norm f := Real.sqrt_nonneg _

private lemma lintegral_norm_sq_eq (f : H) :
    ∫⁻ ξ : E, ENNReal.ofReal (‖f ξ‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hmem : MemLp f 2 (volume : Measure E) := Lp.memLp f
  have hnorm : ‖f‖ = (eLpNorm f 2 volume).toReal := Lp.norm_def f
  have he : eLpNorm f 2 volume = (∫⁻ ξ : E, ‖f ξ‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
    simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
      (f := f) (μ := volume)
  have hlt : eLpNorm f 2 volume < ⊤ := hmem.2
  have hint_eq : ∀ ξ : E, ENNReal.ofReal (‖f ξ‖ ^ 2) = ‖f ξ‖ₑ ^ (2 : ℝ) := by
    intro ξ
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  simp_rw [hint_eq]
  have h2 : (∫⁻ ξ : E, ‖f ξ‖ₑ ^ (2 : ℝ)) = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
    rw [he, ← ENNReal.rpow_mul]
    norm_num
  rw [h2, hnorm, ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hlt.ne]

private lemma homogeneousSobolevNormSq_zero (f : H) :
    OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq 0 f = ENNReal.ofReal (‖f‖ ^ 2) := by
  unfold OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq
  simp only [mul_zero, Real.rpow_zero, one_mul]
  rw [lintegral_norm_sq_eq]
  congr 1
  simp [OMA.S_arxiv_2510_11887.fourier]

private lemma norm_le_h3Norm (f : H) (hf : h3Sq f < ⊤) : ‖f‖ ≤ h3Norm f := by
  unfold h3Norm
  rw [← Real.sqrt_sq (norm_nonneg f)]
  apply Real.sqrt_le_sqrt
  rw [← ENNReal.toReal_ofReal (sq_nonneg ‖f‖)]
  apply ENNReal.toReal_mono hf.ne
  rw [← homogeneousSobolevNormSq_zero f]
  unfold OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq h3Sq
  simp only [mul_zero, Real.rpow_zero, one_mul]
  apply lintegral_mono
  intro ξ
  apply ENNReal.ofReal_le_ofReal
  have hw : 1 ≤ w ξ ^ 2 := by nlinarith [one_le_w ξ]
  nlinarith [sq_nonneg ‖OMA.S_arxiv_2510_11887.fourier f ξ‖]

private lemma h3Sq_le_sobolev (f : H) :
    h3Sq f ≤ ENNReal.ofReal 8 *
      (ENNReal.ofReal (‖f‖ ^ 2) +
        ENNReal.ofReal ((2 * Real.pi) ^ (-6 : ℤ)) *
          OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq 3 f) := by
  unfold h3Sq OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq
  rw [← homogeneousSobolevNormSq_zero f]
  unfold OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq
  simp only [mul_zero, Real.rpow_zero, one_mul]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_add_left']
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ξ
    dsimp only
    have h6 : OMA.S_arxiv_2510_11887.frequency ξ ^ (2 * (3 : ℝ)) =
        OMA.S_arxiv_2510_11887.frequency ξ ^ 6 := by
      rw [show (2 * (3 : ℝ)) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    rw [h6]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hw := w_sq_le_one_add_freq ξ
    nlinarith [sq_nonneg ‖OMA.S_arxiv_2510_11887.fourier f ξ‖]
  · exact ((Lp.aestronglyMeasurable _).norm.pow 2).aemeasurable.ennreal_ofReal

private lemma h3Sq_lt_top_of_sobolev {f : H}
    (hf : OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq 3 f < ⊤) : h3Sq f < ⊤ := by
  refine lt_of_le_of_lt (h3Sq_le_sobolev f) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf⟩)

private lemma h3Sq_add_le (f g : H) : h3Sq (f + g) ≤ 2 * h3Sq f + 2 * h3Sq g := by
  unfold h3Sq
  have h1 : ∀ᵐ ξ ∂(volume : Measure E),
      ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier (f + g) ξ‖ ^ 2) ≤
      2 * ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier f ξ‖ ^ 2) +
      2 * ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier g ξ‖ ^ 2) := by
    have hadd : OMA.S_arxiv_2510_11887.fourier (f + g) =
        OMA.S_arxiv_2510_11887.fourier f + OMA.S_arxiv_2510_11887.fourier g :=
      (Lp.fourierTransformₗᵢ E ℂ).map_add f g
    filter_upwards [Lp.coeFn_add (OMA.S_arxiv_2510_11887.fourier f)
      (OMA.S_arxiv_2510_11887.fourier g)] with ξ hξ
    rw [hadd, hξ, Pi.add_apply]
    have htri : ‖OMA.S_arxiv_2510_11887.fourier f ξ + OMA.S_arxiv_2510_11887.fourier g ξ‖ ^ 2 ≤
        2 * ‖OMA.S_arxiv_2510_11887.fourier f ξ‖ ^ 2 +
        2 * ‖OMA.S_arxiv_2510_11887.fourier g ξ‖ ^ 2 := by
      have hle := norm_add_le (OMA.S_arxiv_2510_11887.fourier f ξ)
        (OMA.S_arxiv_2510_11887.fourier g ξ)
      nlinarith [sq_nonneg (‖OMA.S_arxiv_2510_11887.fourier f ξ‖ -
        ‖OMA.S_arxiv_2510_11887.fourier g ξ‖),
        norm_nonneg (OMA.S_arxiv_2510_11887.fourier f ξ + OMA.S_arxiv_2510_11887.fourier g ξ)]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    calc
      ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier f ξ + OMA.S_arxiv_2510_11887.fourier g ξ‖ ^ 2)
        ≤ ENNReal.ofReal (2 * (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier f ξ‖ ^ 2) +
            2 * (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier g ξ‖ ^ 2)) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w ξ)])
      _ = 2 * ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier f ξ‖ ^ 2) +
          2 * ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier g ξ‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_mul (p := 2) (by norm_num), ← h2]
  calc
    ∫⁻ ξ, ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier (f + g) ξ‖ ^ 2)
      ≤ ∫⁻ ξ, (2 * ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier f ξ‖ ^ 2) +
          2 * ENNReal.ofReal (w ξ ^ 2 * ‖OMA.S_arxiv_2510_11887.fourier g ξ‖ ^ 2)) :=
        lintegral_mono_ae h1
    _ = 2 * h3Sq f + 2 * h3Sq g := by
        rw [lintegral_add_left']
        · simp [h3Sq, lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
        · exact ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun ξ : E => w ξ ^ 2)).mul
            ((Lp.aestronglyMeasurable _).norm.pow 2).aemeasurable).ennreal_ofReal.const_mul 2

private lemma h3Sq_sub_comm (f g : H) : h3Sq (f - g) = h3Sq (g - f) := by
  unfold h3Sq
  apply lintegral_congr_ae
  have h1 : OMA.S_arxiv_2510_11887.fourier (f - g) =
      -(OMA.S_arxiv_2510_11887.fourier (g - f)) := by
    unfold OMA.S_arxiv_2510_11887.fourier
    rw [← map_neg (Lp.fourierTransformₗᵢ E ℂ), neg_sub]
  filter_upwards [Lp.coeFn_neg (OMA.S_arxiv_2510_11887.fourier (g - f))] with ξ hξ
  rw [h1, hξ, Pi.neg_apply, norm_neg]

private lemma h3Norm_add_le {f g : H} (hf : h3Sq f < ⊤) (hg : h3Sq g < ⊤) :
    h3Norm (f + g) ≤ Real.sqrt 2 * (h3Norm f + h3Norm g) := by
  unfold h3Norm
  have h2f : 2 * h3Sq f < ⊤ := ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) hf
  have h2g : 2 * h3Sq g < ⊤ := ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) hg
  have htoReal : (h3Sq (f + g)).toReal ≤ 2 * (h3Sq f).toReal + 2 * (h3Sq g).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h2f, h2g⟩).ne (h3Sq_add_le f g)
    simpa [ENNReal.toReal_add h2f.ne h2g.ne, ENNReal.toReal_mul] using h
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * (Real.sqrt (h3Sq f).toReal + Real.sqrt (h3Sq g).toReal))]
  apply Real.sqrt_le_sqrt
  have hsf : Real.sqrt (h3Sq f).toReal ^ 2 = (h3Sq f).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hsg : Real.sqrt (h3Sq g).toReal ^ 2 = (h3Sq g).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [mul_nonneg (Real.sqrt_nonneg (h3Sq f).toReal) (Real.sqrt_nonneg (h3Sq g).toReal)]

/-! ### Unitary Schrödinger propagator `P` -/

private def phase (t : ℝ) (ξ : E) : ℂ :=
  Complex.exp (-(t * OMA.S_arxiv_2510_11887.frequency ξ ^ 2 : ℝ) * Complex.I)

private lemma norm_phase (t : ℝ) (ξ : E) : ‖phase t ξ‖ = 1 := by
  unfold phase
  rw [← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_phase (t : ℝ) : Continuous (phase t) := by
  unfold phase OMA.S_arxiv_2510_11887.frequency
  fun_prop

private lemma phase_zero (ξ : E) : phase 0 ξ = 1 := by
  simp [phase]

private lemma phase_add (s t : ℝ) (ξ : E) : phase (s + t) ξ = phase s ξ * phase t ξ := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma memLp_mulPhase (t : ℝ) (g : H) :
    MemLp (fun ξ : E => phase t ξ * g ξ) 2 (volume : Measure E) := by
  have hg : MemLp g 2 volume := Lp.memLp g
  refine hg.norm.mono' ((continuous_phase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards with ξ
  simp [norm_phase]

private def mulPhaseFun (t : ℝ) (g : H) : H := (memLp_mulPhase t g).toLp _

private lemma coeFn_mulPhaseFun (t : ℝ) (g : H) :
    mulPhaseFun t g =ᵐ[volume] fun ξ => phase t ξ * g ξ :=
  (memLp_mulPhase t g).coeFn_toLp

private lemma norm_mulPhaseFun (t : ℝ) (g : H) : ‖mulPhaseFun t g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [coeFn_mulPhaseFun t g] with ξ hξ
  rw [hξ, norm_mul, norm_phase, one_mul]

private def mulPhaseₗᵢ (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := mulPhaseFun t
  map_add' := fun f g => by
    apply Lp.ext
    filter_upwards [coeFn_mulPhaseFun t (f + g), coeFn_mulPhaseFun t f, coeFn_mulPhaseFun t g,
      Lp.coeFn_add f g, Lp.coeFn_add (mulPhaseFun t f) (mulPhaseFun t g)] with ξ h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' := fun c f => by
    apply Lp.ext
    filter_upwards [coeFn_mulPhaseFun t (c • f), coeFn_mulPhaseFun t f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (mulPhaseFun t f)] with ξ h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  invFun := mulPhaseFun (-t)
  left_inv := fun f => by
    apply Lp.ext
    filter_upwards [coeFn_mulPhaseFun (-t) (mulPhaseFun t f), coeFn_mulPhaseFun t f] with ξ h1 h2
    rw [h1, h2, ← mul_assoc, ← phase_add, neg_add_cancel, phase_zero, one_mul]
  right_inv := fun f => by
    apply Lp.ext
    filter_upwards [coeFn_mulPhaseFun t (mulPhaseFun (-t) f), coeFn_mulPhaseFun (-t) f] with ξ h1 h2
    rw [h1, h2, ← mul_assoc, ← phase_add, add_neg_cancel, phase_zero, one_mul]
  norm_map' := norm_mulPhaseFun t

private def Pₗᵢ (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (Lp.fourierTransformₗᵢ E ℂ).trans ((mulPhaseₗᵢ t).trans (Lp.fourierTransformₗᵢ E ℂ).symm)

private def P (t : ℝ) (f : H) : H := Pₗᵢ t f

private lemma fourier_P (t : ℝ) (f : H) :
    OMA.S_arxiv_2510_11887.fourier (P t f) =
      mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f) := by
  simp [P, Pₗᵢ, OMA.S_arxiv_2510_11887.fourier, mulPhaseₗᵢ]

private lemma isSchrodingerGroup_P : OMA.S_arxiv_2510_11887.IsSchrodingerGroup P := by
  intro t f
  rw [fourier_P]
  exact coeFn_mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f)

private lemma P_zero (f : H) : P 0 f = f := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change OMA.S_arxiv_2510_11887.fourier (P 0 f) = OMA.S_arxiv_2510_11887.fourier f
  rw [fourier_P]
  apply Lp.ext
  filter_upwards [coeFn_mulPhaseFun 0 (OMA.S_arxiv_2510_11887.fourier f)] with ξ hξ
  rw [hξ, phase_zero, one_mul]

private lemma P_add (s t : ℝ) (f : H) : P (s + t) f = P s (P t f) := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change OMA.S_arxiv_2510_11887.fourier (P (s + t) f) =
    OMA.S_arxiv_2510_11887.fourier (P s (P t f))
  rw [fourier_P, fourier_P, fourier_P]
  apply Lp.ext
  filter_upwards [coeFn_mulPhaseFun (s + t) (OMA.S_arxiv_2510_11887.fourier f),
    coeFn_mulPhaseFun s (mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f)),
    coeFn_mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f)] with ξ h1 h2 h3
  rw [h1, h2, h3, phase_add, mul_assoc]

private lemma norm_P (t : ℝ) (f : H) : ‖P t f‖ = ‖f‖ := (Pₗᵢ t).norm_map f

private lemma inner_P_left (t : ℝ) (f g : H) : ⟪P t f, g⟫ = ⟪f, P (-t) g⟫ := by
  calc
    ⟪P t f, g⟫ = ⟪Pₗᵢ (-t) (Pₗᵢ t f), Pₗᵢ (-t) g⟫ := ((Pₗᵢ (-t)).inner_map_map _ _).symm
    _ = ⟪P (-t) (P t f), P (-t) g⟫ := rfl
    _ = ⟪P (-t + t) f, P (-t) g⟫ := by rw [← P_add]
    _ = ⟪f, P (-t) g⟫ := by rw [neg_add_cancel, P_zero]

private lemma h3Sq_P (t : ℝ) (f : H) : h3Sq (P t f) = h3Sq f := by
  unfold h3Sq
  rw [fourier_P]
  apply lintegral_congr_ae
  filter_upwards [coeFn_mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f)] with ξ hξ
  rw [hξ, norm_mul, norm_phase, one_mul]

private lemma h3Norm_P (t : ℝ) (f : H) : h3Norm (P t f) = h3Norm f := by
  simp [h3Norm, h3Sq_P]

private lemma tendsto_P_sub (f : H) (t₀ : ℝ) :
    Tendsto (fun t : ℝ => P t f) (𝓝 t₀) (𝓝 (P t₀ f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set g : E → ℂ := (Lp.aestronglyMeasurable (OMA.S_arxiv_2510_11887.fourier f)).mk _
  have hg_meas : Measurable g :=
    (Lp.aestronglyMeasurable (OMA.S_arxiv_2510_11887.fourier f)).stronglyMeasurable_mk.measurable
  have hg_ae : (OMA.S_arxiv_2510_11887.fourier f : E → ℂ) =ᵐ[volume] g :=
    (Lp.aestronglyMeasurable (OMA.S_arxiv_2510_11887.fourier f)).ae_eq_mk
  have hrew : ∀ t : ℝ, ‖P t f - P t₀ f‖ ^ 2 =
      (∫⁻ ξ : E, ENNReal.ofReal (‖phase t ξ - phase t₀ ξ‖ ^ 2 * ‖g ξ‖ ^ 2)).toReal := by
    intro t
    have h1 := homogeneousSobolevNormSq_zero (P t f - P t₀ f)
    rw [← ENNReal.toReal_ofReal (sq_nonneg ‖P t f - P t₀ f‖), ← h1]
    congr 1
    unfold OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq
    simp only [mul_zero, Real.rpow_zero, one_mul]
    have hsub : OMA.S_arxiv_2510_11887.fourier (P t f - P t₀ f) =
        mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f) -
        mulPhaseFun t₀ (OMA.S_arxiv_2510_11887.fourier f) := by
      rw [show OMA.S_arxiv_2510_11887.fourier (P t f - P t₀ f) =
        OMA.S_arxiv_2510_11887.fourier (P t f) - OMA.S_arxiv_2510_11887.fourier (P t₀ f) from
        (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _, fourier_P, fourier_P]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f))
        (mulPhaseFun t₀ (OMA.S_arxiv_2510_11887.fourier f)),
      coeFn_mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f),
      coeFn_mulPhaseFun t₀ (OMA.S_arxiv_2510_11887.fourier f), hg_ae] with ξ h1 h2 h3 h4
    rw [hsub, h1, Pi.sub_apply, h2, h3, h4, ← sub_mul, norm_mul, mul_pow]
  have hlim_en : Tendsto (fun t : ℝ => ∫⁻ ξ : E, ENNReal.ofReal (‖phase t ξ - phase t₀ ξ‖ ^ 2 *
      ‖g ξ‖ ^ 2)) (𝓝 t₀) (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) := by simp
    rw [h0]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun ξ => ENNReal.ofReal (4 * ‖g ξ‖ ^ 2)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t =>
        ((((continuous_phase t).sub (continuous_phase t₀)).measurable.norm.pow_const 2).mul
          (hg_meas.norm.pow_const 2)).ennreal_ofReal
    · refine Eventually.of_forall fun t => Eventually.of_forall fun ξ => ?_
      apply ENNReal.ofReal_le_ofReal
      have hp : ‖phase t ξ - phase t₀ ξ‖ ^ 2 ≤ 4 := by
        have h1 : ‖phase t ξ - phase t₀ ξ‖ ≤ 2 := by
          calc ‖phase t ξ - phase t₀ ξ‖ ≤ ‖phase t ξ‖ + ‖phase t₀ ξ‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_phase, norm_phase]; norm_num
        nlinarith [norm_nonneg (phase t ξ - phase t₀ ξ)]
      nlinarith [sq_nonneg ‖g ξ‖]
    · have h4 : ∫⁻ ξ : E, ENNReal.ofReal (4 * ‖g ξ‖ ^ 2) =
          ENNReal.ofReal 4 * ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [← homogeneousSobolevNormSq_zero f]
        unfold OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq
        simp only [mul_zero, Real.rpow_zero, one_mul]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr_ae
        filter_upwards [hg_ae] with ξ hξ
        rw [hξ, ← ENNReal.ofReal_mul (by norm_num)]
      rw [h4]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    · refine Eventually.of_forall fun ξ => ?_
      have hcont : Continuous (fun t : ℝ => phase t ξ) := by unfold phase; fun_prop
      have hlim : Tendsto (fun t : ℝ => ‖phase t ξ - phase t₀ ξ‖ ^ 2 * ‖g ξ‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
        have h1 := ((hcont.tendsto t₀).sub (tendsto_const_nhds (x := phase t₀ ξ))).norm.pow 2
        simpa using h1.mul_const (‖g ξ‖ ^ 2)
      have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
      rw [ENNReal.ofReal_zero] at ht
      exact ht
  have hsq : Tendsto (fun t : ℝ => ‖P t f - P t₀ f‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    simp_rw [hrew]
    have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hlim_en
    rw [ENNReal.toReal_zero] at ht
    exact ht
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hrt
  exact hrt.congr fun t => Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_h3Sq_P_sub (f : H) (hf : h3Sq f < ⊤) (t₀ : ℝ) :
    Tendsto (fun t : ℝ => h3Sq (P t f - P t₀ f)) (𝓝 t₀) (𝓝 0) := by
  set g : E → ℂ := (Lp.aestronglyMeasurable (OMA.S_arxiv_2510_11887.fourier f)).mk _
  have hg_meas : Measurable g :=
    (Lp.aestronglyMeasurable (OMA.S_arxiv_2510_11887.fourier f)).stronglyMeasurable_mk.measurable
  have hg_ae : (OMA.S_arxiv_2510_11887.fourier f : E → ℂ) =ᵐ[volume] g :=
    (Lp.aestronglyMeasurable (OMA.S_arxiv_2510_11887.fourier f)).ae_eq_mk
  have hrew : ∀ t : ℝ, h3Sq (P t f - P t₀ f) =
      ∫⁻ ξ : E, ENNReal.ofReal (w ξ ^ 2 * ‖phase t ξ - phase t₀ ξ‖ ^ 2 * ‖g ξ‖ ^ 2) := by
    intro t
    unfold h3Sq
    have hsub : OMA.S_arxiv_2510_11887.fourier (P t f - P t₀ f) =
        mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f) -
        mulPhaseFun t₀ (OMA.S_arxiv_2510_11887.fourier f) := by
      rw [show OMA.S_arxiv_2510_11887.fourier (P t f - P t₀ f) =
        OMA.S_arxiv_2510_11887.fourier (P t f) - OMA.S_arxiv_2510_11887.fourier (P t₀ f) from
        (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _, fourier_P, fourier_P]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f))
        (mulPhaseFun t₀ (OMA.S_arxiv_2510_11887.fourier f)),
      coeFn_mulPhaseFun t (OMA.S_arxiv_2510_11887.fourier f),
      coeFn_mulPhaseFun t₀ (OMA.S_arxiv_2510_11887.fourier f), hg_ae] with ξ h1 h2 h3 h4
    rw [hsub, h1, Pi.sub_apply, h2, h3, h4, ← sub_mul, norm_mul, mul_pow, mul_assoc]
  simp_rw [hrew]
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) := by simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun ξ => ENNReal.ofReal (4 * w ξ ^ 2 * ‖g ξ‖ ^ 2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (((by unfold w; fun_prop : Measurable fun ξ : E => w ξ ^ 2).mul
        (((continuous_phase t).sub (continuous_phase t₀)).measurable.norm.pow_const 2)).mul
        (hg_meas.norm.pow_const 2)).ennreal_ofReal
  · refine Eventually.of_forall fun t => Eventually.of_forall fun ξ => ?_
    apply ENNReal.ofReal_le_ofReal
    have hp : ‖phase t ξ - phase t₀ ξ‖ ^ 2 ≤ 4 := by
      have h1 : ‖phase t ξ - phase t₀ ξ‖ ≤ 2 := by
        calc ‖phase t ξ - phase t₀ ξ‖ ≤ ‖phase t ξ‖ + ‖phase t₀ ξ‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_phase, norm_phase]; norm_num
      nlinarith [norm_nonneg (phase t ξ - phase t₀ ξ)]
    have hnn : 0 ≤ w ξ ^ 2 * ‖g ξ‖ ^ 2 := by positivity
    nlinarith
  · have h4 : ∫⁻ ξ : E, ENNReal.ofReal (4 * w ξ ^ 2 * ‖g ξ‖ ^ 2) =
        ENNReal.ofReal 4 * h3Sq f := by
      unfold h3Sq
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [hg_ae] with ξ hξ
      rw [hξ, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    rw [h4]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf).ne
  · refine Eventually.of_forall fun ξ => ?_
    have hcont : Continuous (fun t : ℝ => phase t ξ) := by
      unfold phase; fun_prop
    have hlim : Tendsto (fun t : ℝ => w ξ ^ 2 * ‖phase t ξ - phase t₀ ξ‖ ^ 2 * ‖g ξ‖ ^ 2)
        (𝓝 t₀) (𝓝 0) := by
      have h1 := ((hcont.tendsto t₀).sub (tendsto_const_nhds (x := phase t₀ ξ))).norm.pow 2
      simpa using (h1.const_mul (w ξ ^ 2)).mul_const (‖g ξ‖ ^ 2)
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
    rw [ENNReal.ofReal_zero] at ht
    exact ht

/-! ### Trilinear `H³(ℝ⁸)` convolution bound via 3-term AM-GM and Cauchy-Schwarz -/

private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma w_inv_prod_le (x y z : E) :
    (w x)⁻¹ ^ 2 * (w y)⁻¹ ^ 2 * (w z)⁻¹ ^ 2 ≤
      ((w x ^ 3)⁻¹ * (w y ^ 3)⁻¹ + (w y ^ 3)⁻¹ * (w z ^ 3)⁻¹ +
        (w z ^ 3)⁻¹ * (w x ^ 3)⁻¹) / 3 := by
  have hx : 0 < w x := w_pos x
  have hy : 0 < w y := w_pos y
  have hz : 0 < w z := w_pos z
  have h := am_gm_three (a := (w x)⁻¹ * (w y)⁻¹) (b := (w y)⁻¹ * (w z)⁻¹)
    (c := (w z)⁻¹ * (w x)⁻¹) (by positivity) (by positivity) (by positivity)
  have hlhs : ((w x)⁻¹ * (w y)⁻¹) * ((w y)⁻¹ * (w z)⁻¹) * ((w z)⁻¹ * (w x)⁻¹) =
      (w x)⁻¹ ^ 2 * (w y)⁻¹ ^ 2 * (w z)⁻¹ ^ 2 := by ring
  rw [hlhs] at h
  convert h using 2
  ring

private def K_const : ℝ := (∫ x : E, (w x ^ 3)⁻¹ ∂volume) ^ 2

private lemma K_const_nonneg : 0 ≤ K_const := sq_nonneg _

private lemma lintegral_w_inv_prod_le (ξ : E) :
    ∫⁻ p : E × E, ENNReal.ofReal ((w p.1)⁻¹ ^ 2 * (w p.2)⁻¹ ^ 2 * (w (ξ - p.1 - p.2))⁻¹ ^ 2)
      ∂(volume.prod volume) ≤ ENNReal.ofReal K_const := by
  have hw3 : ∀ x : E, 0 ≤ (w x ^ 3)⁻¹ := fun x => inv_nonneg.mpr (pow_nonneg (w_pos x).le 3)
  set I := ∫⁻ x : E, ENNReal.ofReal ((w x ^ 3)⁻¹) ∂volume
  have hI_eq : I = ENNReal.ofReal (∫ x : E, (w x ^ 3)⁻¹ ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal integrable_w_cube_inv
      (Eventually.of_forall hw3)]
  have hI_nonneg : 0 ≤ ∫ x : E, (w x ^ 3)⁻¹ ∂volume :=
    integral_nonneg hw3
  have hI_ne : I ≠ ⊤ := by rw [hI_eq]; exact ENNReal.ofReal_ne_top
  have h1 : ∫⁻ p : E × E, ENNReal.ofReal ((w p.1 ^ 3)⁻¹ * (w p.2 ^ 3)⁻¹) ∂(volume.prod volume) =
      I * I := by
    rw [lintegral_prod]
    · simp_rw [ENNReal.ofReal_mul (hw3 _)]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change (∫⁻ a : E, ENNReal.ofReal ((w a ^ 3)⁻¹) * I) = I * I
      rw [lintegral_mul_const' _ _ hI_ne]
    · exact ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
        (w p.1 ^ 3)⁻¹ * (w p.2 ^ 3)⁻¹))).ennreal_ofReal
  have h2 : ∫⁻ p : E × E, ENNReal.ofReal ((w p.2 ^ 3)⁻¹ * (w (ξ - p.1 - p.2) ^ 3)⁻¹)
      ∂(volume.prod volume) = I * I := by
    rw [lintegral_prod_symm]
    · simp_rw [ENNReal.ofReal_mul (hw3 _)]
      have hinner : ∀ y : E, ∫⁻ x : E, ENNReal.ofReal ((w y ^ 3)⁻¹) *
          ENNReal.ofReal ((w (ξ - x - y) ^ 3)⁻¹) = ENNReal.ofReal ((w y ^ 3)⁻¹) * I := by
        intro y
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hsub : ∀ x : E, ξ - x - y = (ξ - y) - x := fun x => by abel
        simp_rw [hsub]
        simpa [I] using lintegral_sub_left_eq_self
          (fun z : E => ENNReal.ofReal ((w z ^ 3)⁻¹)) (ξ - y)
      simp_rw [hinner]
      rw [lintegral_mul_const' _ _ hI_ne]
    · exact ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
        (w p.2 ^ 3)⁻¹ * (w (ξ - p.1 - p.2) ^ 3)⁻¹))).ennreal_ofReal
  have h3 : ∫⁻ p : E × E, ENNReal.ofReal ((w (ξ - p.1 - p.2) ^ 3)⁻¹ * (w p.1 ^ 3)⁻¹)
      ∂(volume.prod volume) = I * I := by
    rw [lintegral_prod]
    · simp_rw [ENNReal.ofReal_mul (hw3 _)]
      have hinner : ∀ x : E, ∫⁻ y : E, ENNReal.ofReal ((w (ξ - x - y) ^ 3)⁻¹) *
          ENNReal.ofReal ((w x ^ 3)⁻¹) = I * ENNReal.ofReal ((w x ^ 3)⁻¹) := by
        intro x
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1
        simpa [I] using lintegral_sub_left_eq_self
          (fun z : E => ENNReal.ofReal ((w z ^ 3)⁻¹)) (ξ - x)
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ hI_ne]
    · exact ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
        (w (ξ - p.1 - p.2) ^ 3)⁻¹ * (w p.1 ^ 3)⁻¹))).ennreal_ofReal
  have hsum : ∫⁻ p : E × E, ENNReal.ofReal
      (((w p.1 ^ 3)⁻¹ * (w p.2 ^ 3)⁻¹ + (w p.2 ^ 3)⁻¹ * (w (ξ - p.1 - p.2) ^ 3)⁻¹ +
        (w (ξ - p.1 - p.2) ^ 3)⁻¹ * (w p.1 ^ 3)⁻¹) / 3) ∂(volume.prod volume) = I * I := by
    simp_rw [div_eq_mul_inv, mul_comm _ (3 : ℝ)⁻¹, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3⁻¹)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsplit : ∀ p : E × E,
        ENNReal.ofReal ((w p.1 ^ 3)⁻¹ * (w p.2 ^ 3)⁻¹ + (w p.2 ^ 3)⁻¹ * (w (ξ - p.1 - p.2) ^ 3)⁻¹ +
          (w (ξ - p.1 - p.2) ^ 3)⁻¹ * (w p.1 ^ 3)⁻¹) =
        ENNReal.ofReal ((w p.1 ^ 3)⁻¹ * (w p.2 ^ 3)⁻¹) +
          ENNReal.ofReal ((w p.2 ^ 3)⁻¹ * (w (ξ - p.1 - p.2) ^ 3)⁻¹) +
          ENNReal.ofReal ((w (ξ - p.1 - p.2) ^ 3)⁻¹ * (w p.1 ^ 3)⁻¹) := by
      intro p
      rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (hw3 _) (hw3 _)) (mul_nonneg (hw3 _) (hw3 _)))
          (mul_nonneg (hw3 _) (hw3 _)),
        ENNReal.ofReal_add (mul_nonneg (hw3 _) (hw3 _)) (mul_nonneg (hw3 _) (hw3 _))]
    simp_rw [hsplit]
    rw [lintegral_add_left', lintegral_add_left']
    · rw [h1, h2, h3]
      rw [hI_eq, ← ENNReal.ofReal_mul hI_nonneg]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    · exact ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
        (w p.1 ^ 3)⁻¹ * (w p.2 ^ 3)⁻¹))).ennreal_ofReal
    · exact (((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
        (w p.1 ^ 3)⁻¹ * (w p.2 ^ 3)⁻¹))).ennreal_ofReal).add
        ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
        (w p.2 ^ 3)⁻¹ * (w (ξ - p.1 - p.2) ^ 3)⁻¹))).ennreal_ofReal
  calc
    ∫⁻ p : E × E, ENNReal.ofReal ((w p.1)⁻¹ ^ 2 * (w p.2)⁻¹ ^ 2 * (w (ξ - p.1 - p.2))⁻¹ ^ 2)
      ∂(volume.prod volume)
      ≤ ∫⁻ p : E × E, ENNReal.ofReal
          (((w p.1 ^ 3)⁻¹ * (w p.2 ^ 3)⁻¹ + (w p.2 ^ 3)⁻¹ * (w (ξ - p.1 - p.2) ^ 3)⁻¹ +
            (w (ξ - p.1 - p.2) ^ 3)⁻¹ * (w p.1 ^ 3)⁻¹) / 3) ∂(volume.prod volume) :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal (w_inv_prod_le p.1 p.2 (ξ - p.1 - p.2))
    _ = I * I := hsum
    _ = ENNReal.ofReal K_const := by
        rw [hI_eq, ← ENNReal.ofReal_mul hI_nonneg, K_const, sq]

private lemma triple_convolution_bound (a b c : 𝓢(E, ℂ)) :
    let B := ContinuousLinearMap.mul ℂ ℂ
    let conv3 := SchwartzMap.convolution B (SchwartzMap.convolution B a b) c
    ∫⁻ ξ : E, ENNReal.ofReal (‖conv3 ξ‖ ^ 2) ≤
      ENNReal.ofReal K_const *
        (∫⁻ η : E, ENNReal.ofReal (w η ^ 2 * ‖a η‖ ^ 2)) *
        (∫⁻ ζ : E, ENNReal.ofReal (w ζ ^ 2 * ‖b ζ‖ ^ 2)) *
        (∫⁻ θ : E, ENNReal.ofReal (w θ ^ 2 * ‖c θ‖ ^ 2)) := by
  intro B conv3
  have hpt : ∀ ξ : E, ENNReal.ofReal (‖conv3 ξ‖ ^ 2) ≤
      ENNReal.ofReal K_const *
        ∫⁻ p : E × E, ENNReal.ofReal ((w p.1 ^ 2 * ‖a p.1‖ ^ 2) *
          (w p.2 ^ 2 * ‖b p.2‖ ^ 2) * (w (ξ - p.1 - p.2) ^ 2 * ‖c (ξ - p.1 - p.2)‖ ^ 2))
          ∂(volume.prod volume) := by
    intro ξ
    have hc1 : conv3 ξ = ∫ y : E, (SchwartzMap.convolution B a b y) * c (ξ - y) := by
      rw [SchwartzMap.convolution_apply]
      simp [MeasureTheory.convolution, B]
    have hc2 : ∀ y : E, SchwartzMap.convolution B a b y = ∫ η : E, a η * b (y - η) := by
      intro y
      rw [SchwartzMap.convolution_apply]
      simp [MeasureTheory.convolution, B]
    have hle_lint : ENNReal.ofReal ‖conv3 ξ‖ ≤
        ∫⁻ p : E × E,
          ENNReal.ofReal ((w p.1)⁻¹ * (w p.2)⁻¹ * (w (ξ - p.1 - p.2))⁻¹) *
          ENNReal.ofReal ((w p.1 * ‖a p.1‖) * (w p.2 * ‖b p.2‖) *
            (w (ξ - p.1 - p.2) * ‖c (ξ - p.1 - p.2)‖))
          ∂(volume.prod volume) := by
      have h1 : ENNReal.ofReal ‖conv3 ξ‖ ≤
          ∫⁻ y : E, ENNReal.ofReal (‖SchwartzMap.convolution B a b y‖ * ‖c (ξ - y)‖) := by
        rw [hc1]
        calc
          ENNReal.ofReal ‖∫ y : E, SchwartzMap.convolution B a b y * c (ξ - y)‖
            ≤ ∫⁻ y : E, ‖SchwartzMap.convolution B a b y * c (ξ - y)‖ₑ := by
              rw [ofReal_norm]
              exact enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ y : E, ENNReal.ofReal (‖SchwartzMap.convolution B a b y‖ * ‖c (ξ - y)‖) := by
              congr 1; ext y; rw [← ofReal_norm, norm_mul]
      have h2 : ∀ y : E, ENNReal.ofReal (‖SchwartzMap.convolution B a b y‖ * ‖c (ξ - y)‖) ≤
          ∫⁻ η : E, ENNReal.ofReal (‖a η‖ * ‖b (y - η)‖ * ‖c (ξ - y)‖) := by
        intro y
        rw [ENNReal.ofReal_mul (norm_nonneg _), hc2 y]
        calc
          ENNReal.ofReal ‖∫ η : E, a η * b (y - η)‖ * ENNReal.ofReal ‖c (ξ - y)‖
            ≤ (∫⁻ η : E, ‖a η * b (y - η)‖ₑ) * ENNReal.ofReal ‖c (ξ - y)‖ := by
              gcongr
              rw [ofReal_norm]
              exact enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ η : E, ‖a η * b (y - η)‖ₑ * ENNReal.ofReal ‖c (ξ - y)‖ := by
              rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          _ = ∫⁻ η : E, ENNReal.ofReal (‖a η‖ * ‖b (y - η)‖ * ‖c (ξ - y)‖) := by
              congr 1; ext η
              rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_mul (by positivity)]
      calc
        ENNReal.ofReal ‖conv3 ξ‖
          ≤ ∫⁻ y : E, ∫⁻ η : E, ENNReal.ofReal (‖a η‖ * ‖b (y - η)‖ * ‖c (ξ - y)‖) :=
            h1.trans (lintegral_mono h2)
        _ = ∫⁻ η : E, ∫⁻ y : E, ENNReal.ofReal (‖a η‖ * ‖b (y - η)‖ * ‖c (ξ - y)‖) := by
            rw [lintegral_lintegral_swap]
            exact (Measurable.aemeasurable (by fun_prop : Measurable fun p : E × E =>
              ‖a p.2‖ * ‖b (p.1 - p.2)‖ * ‖c (ξ - p.1)‖)).ennreal_ofReal
        _ = ∫⁻ η : E, ∫⁻ ζ : E, ENNReal.ofReal (‖a η‖ * ‖b ζ‖ * ‖c (ξ - η - ζ)‖) := by
            congr 1; ext η
            have hrew : ∀ y : E, ENNReal.ofReal (‖a η‖ * ‖b (y - η)‖ * ‖c (ξ - y)‖) =
                (fun ζ : E => ENNReal.ofReal (‖a η‖ * ‖b ζ‖ * ‖c (ξ - η - ζ)‖)) (y - η) := by
              intro y; congr 3; abel
            simp_rw [hrew]
            exact lintegral_sub_right_eq_self
              (fun ζ : E => ENNReal.ofReal (‖a η‖ * ‖b ζ‖ * ‖c (ξ - η - ζ)‖)) η
        _ = ∫⁻ p : E × E, ENNReal.ofReal (‖a p.1‖ * ‖b p.2‖ * ‖c (ξ - p.1 - p.2)‖)
            ∂(volume.prod volume) := by
            rw [lintegral_prod]
            exact (Measurable.aemeasurable (by fun_prop : Measurable fun p : E × E =>
              ‖a p.1‖ * ‖b p.2‖ * ‖c (ξ - p.1 - p.2)‖)).ennreal_ofReal
        _ = _ := by
            congr 1; ext p
            have hnn1 : 0 ≤ (w p.1)⁻¹ * (w p.2)⁻¹ * (w (ξ - p.1 - p.2))⁻¹ :=
              mul_nonneg (mul_nonneg (inv_nonneg.mpr (w_pos _).le) (inv_nonneg.mpr (w_pos _).le))
                (inv_nonneg.mpr (w_pos _).le)
            rw [← ENNReal.ofReal_mul hnn1]
            congr 1
            have h1' : w p.1 ≠ 0 := (w_pos _).ne'
            have h2' : w p.2 ≠ 0 := (w_pos _).ne'
            have h3' : w (ξ - p.1 - p.2) ≠ 0 := (w_pos _).ne'
            field_simp
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume.prod volume)
      (Real.HolderConjugate.two_two)
      ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
        (w p.1)⁻¹ * (w p.2)⁻¹ * (w (ξ - p.1 - p.2))⁻¹)).ennreal_ofReal)
      ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
        (w p.1 * ‖a p.1‖) * (w p.2 * ‖b p.2‖) *
          (w (ξ - p.1 - p.2) * ‖c (ξ - p.1 - p.2)‖))).ennreal_ofReal)
    have hsq := ENNReal.rpow_le_rpow (hle_lint.trans hholder) (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
    norm_num at hsq
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hsq
    have hcs : ENNReal.ofReal (‖conv3 ξ‖ ^ 2) ≤
        (∫⁻ p : E × E, ENNReal.ofReal ((w p.1)⁻¹ ^ 2 * (w p.2)⁻¹ ^ 2 * (w (ξ - p.1 - p.2))⁻¹ ^ 2)
          ∂(volume.prod volume)) *
        (∫⁻ p : E × E, ENNReal.ofReal ((w p.1 ^ 2 * ‖a p.1‖ ^ 2) *
          (w p.2 ^ 2 * ‖b p.2‖ ^ 2) * (w (ξ - p.1 - p.2) ^ 2 * ‖c (ξ - p.1 - p.2)‖ ^ 2))
          ∂(volume.prod volume)) := by
      refine hsq.trans_eq ?_
      congr 1
      · congr 1; ext p
        have hnn1 : 0 ≤ (w p.1)⁻¹ * (w p.2)⁻¹ * (w (ξ - p.1 - p.2))⁻¹ :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (w_pos _).le) (inv_nonneg.mpr (w_pos _).le))
            (inv_nonneg.mpr (w_pos _).le)
        rw [← ENNReal.ofReal_pow hnn1]
        congr 1; ring
      · congr 1; ext p
        have hnn2 : 0 ≤ (w p.1 * ‖a p.1‖) * (w p.2 * ‖b p.2‖) *
            (w (ξ - p.1 - p.2) * ‖c (ξ - p.1 - p.2)‖) :=
          mul_nonneg (mul_nonneg (mul_nonneg (w_pos _).le (norm_nonneg _))
            (mul_nonneg (w_pos _).le (norm_nonneg _))) (mul_nonneg (w_pos _).le (norm_nonneg _))
        rw [← ENNReal.ofReal_pow hnn2]
        congr 1; ring
    exact hcs.trans (mul_le_mul_of_nonneg_right (lintegral_w_inv_prod_le ξ) bot_le)
  calc
    ∫⁻ ξ : E, ENNReal.ofReal (‖conv3 ξ‖ ^ 2)
      ≤ ∫⁻ ξ : E, ENNReal.ofReal K_const *
          ∫⁻ p : E × E, ENNReal.ofReal ((w p.1 ^ 2 * ‖a p.1‖ ^ 2) *
            (w p.2 ^ 2 * ‖b p.2‖ ^ 2) * (w (ξ - p.1 - p.2) ^ 2 * ‖c (ξ - p.1 - p.2)‖ ^ 2))
            ∂(volume.prod volume) := lintegral_mono hpt
    _ = ENNReal.ofReal K_const *
          ∫⁻ ξ : E, ∫⁻ p : E × E, ENNReal.ofReal ((w p.1 ^ 2 * ‖a p.1‖ ^ 2) *
            (w p.2 ^ 2 * ‖b p.2‖ ^ 2) * (w (ξ - p.1 - p.2) ^ 2 * ‖c (ξ - p.1 - p.2)‖ ^ 2))
            ∂(volume.prod volume) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K_const *
          ∫⁻ p : E × E, (∫⁻ ξ : E, ENNReal.ofReal ((w p.1 ^ 2 * ‖a p.1‖ ^ 2) *
            (w p.2 ^ 2 * ‖b p.2‖ ^ 2) * (w (ξ - p.1 - p.2) ^ 2 * ‖c (ξ - p.1 - p.2)‖ ^ 2)))
            ∂(volume.prod volume) := by
        congr 1
        rw [lintegral_lintegral_swap]
        exact (Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun q : E × (E × E) =>
          (w q.2.1 ^ 2 * ‖a q.2.1‖ ^ 2) * (w q.2.2 ^ 2 * ‖b q.2.2‖ ^ 2) *
          (w (q.1 - q.2.1 - q.2.2) ^ 2 * ‖c (q.1 - q.2.1 - q.2.2)‖ ^ 2))).ennreal_ofReal
    _ = ENNReal.ofReal K_const *
          (∫⁻ η : E, ENNReal.ofReal (w η ^ 2 * ‖a η‖ ^ 2)) *
          (∫⁻ ζ : E, ENNReal.ofReal (w ζ ^ 2 * ‖b ζ‖ ^ 2)) *
          (∫⁻ θ : E, ENNReal.ofReal (w θ ^ 2 * ‖c θ‖ ^ 2)) := by
        have hinner : ∀ p : E × E,
            ∫⁻ ξ : E, ENNReal.ofReal ((w p.1 ^ 2 * ‖a p.1‖ ^ 2) *
              (w p.2 ^ 2 * ‖b p.2‖ ^ 2) * (w (ξ - p.1 - p.2) ^ 2 * ‖c (ξ - p.1 - p.2)‖ ^ 2)) =
            ENNReal.ofReal ((w p.1 ^ 2 * ‖a p.1‖ ^ 2) * (w p.2 ^ 2 * ‖b p.2‖ ^ 2)) *
              ∫⁻ θ : E, ENNReal.ofReal (w θ ^ 2 * ‖c θ‖ ^ 2) := by
          intro p
          simp_rw [ENNReal.ofReal_mul (by positivity :
            0 ≤ (w p.1 ^ 2 * ‖a p.1‖ ^ 2) * (w p.2 ^ 2 * ‖b p.2‖ ^ 2))]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have hsub : ∀ ξ : E, ξ - p.1 - p.2 = ξ - (p.1 + p.2) := fun ξ => by abel
          simp_rw [hsub]
          exact lintegral_sub_right_eq_self
            (fun θ : E => ENNReal.ofReal (w θ ^ 2 * ‖c θ‖ ^ 2)) (p.1 + p.2)
        simp_rw [hinner]
        rw [lintegral_mul_const'' _ ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
          (w p.1 ^ 2 * ‖a p.1‖ ^ 2) * (w p.2 ^ 2 * ‖b p.2‖ ^ 2))).ennreal_ofReal)]
        rw [lintegral_prod]
        · simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ w _ ^ 2 * ‖a _‖ ^ 2)]
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [lintegral_mul_const'' _ ((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun η : E =>
            w η ^ 2 * ‖a η‖ ^ 2)).ennreal_ofReal)]
          ring
        · exact (Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun p : E × E =>
            (w p.1 ^ 2 * ‖a p.1‖ ^ 2) * (w p.2 ^ 2 * ‖b p.2‖ ^ 2))).ennreal_ofReal

/-! ### Schwartz trilinear `H³ → L²` estimate and extension to `H³(ℝ⁸)` -/

private lemma h3Sq_schwartz_eq (φ : 𝓢(E, ℂ)) :
    h3Sq (φ.toLp 2 volume) = ∫⁻ ξ : E, ENNReal.ofReal (w ξ ^ 2 * ‖𝓕 φ ξ‖ ^ 2) := by
  unfold h3Sq
  have h1 : OMA.S_arxiv_2510_11887.fourier (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq φ
  rw [h1]
  apply lintegral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 φ) 2 volume] with ξ hξ
  rw [hξ]

private lemma h3Sq_schwartz_fourierInv (φ : 𝓢(E, ℂ)) :
    ∫⁻ ξ : E, ENNReal.ofReal (w ξ ^ 2 * ‖𝓕⁻ φ ξ‖ ^ 2) = h3Sq (φ.toLp 2 volume) := by
  rw [h3Sq_schwartz_eq]
  have hrew : ∀ ξ : E, ENNReal.ofReal (w ξ ^ 2 * ‖𝓕⁻ φ ξ‖ ^ 2) =
      (fun η : E => ENNReal.ofReal (w η ^ 2 * ‖𝓕 φ η‖ ^ 2)) (-ξ) := by
    intro ξ
    dsimp only
    rw [w_neg]
    have hinv : 𝓕⁻ φ ξ = 𝓕 φ (-ξ) := by
      simpa using congr_fun (congr_arg DFunLike.coe (SchwartzMap.fourierInv_apply_eq φ)) ξ
    rw [hinv]
  simp_rw [hrew]
  exact lintegral_neg_eq_self (fun η : E => ENNReal.ofReal (w η ^ 2 * ‖𝓕 φ η‖ ^ 2))

private lemma h3Sq_schwartz_lt_top (φ : 𝓢(E, ℂ)) : h3Sq (φ.toLp 2 volume) < ⊤ := by
  rw [h3Sq_schwartz_eq]
  have hwg : (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) : ℝ)).HasTemperateGrowth := by fun_prop
  set ψ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) : ℝ)) (𝓕 φ)
  have hlt : ∫⁻ ξ : E, ENNReal.ofReal (‖ψ ξ‖ ^ 2) < ⊤ := by
    have h1 := lintegral_norm_sq_eq (ψ.toLp 2 volume)
    have h2 : ∫⁻ ξ : E, ENNReal.ofReal (‖ψ ξ‖ ^ 2) = ENNReal.ofReal (‖ψ.toLp 2 volume‖ ^ 2) := by
      rw [← h1]
      apply lintegral_congr_ae
      filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with ξ hξ
      rw [hξ]
    rw [h2]
    exact ENNReal.ofReal_lt_top
  convert hlt using 1
  congr 1; ext ξ
  have hψ : ψ ξ = (w ξ : ℝ) • (𝓕 φ ξ) := by
    simpa [ψ, w] using SchwartzMap.smulLeftCLM_apply_apply hwg (𝓕 φ) ξ
  rw [hψ, norm_smul, Real.norm_of_nonneg (w_pos ξ).le, mul_pow]

private def conjSchwartz (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  φ.postcompCLM Complex.conjCLE.toContinuousLinearMap

private lemma conjSchwartz_apply (φ : 𝓢(E, ℂ)) (x : E) :
    conjSchwartz φ x = star (φ x) := by
  simp [conjSchwartz, SchwartzMap.postcompCLM_apply]

private lemma h3Sq_conjSchwartz (φ : 𝓢(E, ℂ)) :
    h3Sq ((conjSchwartz φ).toLp 2 volume) = h3Sq (φ.toLp 2 volume) := by
  rw [h3Sq_schwartz_eq, h3Sq_schwartz_eq]
  have hfc : ∀ ξ : E, ‖𝓕 (conjSchwartz φ) ξ‖ = ‖𝓕 φ (-ξ)‖ := by
    intro ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    change ‖VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) (conjSchwartz φ) ξ‖ =
      ‖VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) φ (-ξ)‖
    rw [Real.vector_fourierIntegral_eq_integral_exp_smul,
      Real.vector_fourierIntegral_eq_integral_exp_smul]
    have hconj : (∫ v : E, Complex.exp (↑(-2 * Real.pi * (innerₗ E) v ξ) * Complex.I) •
        conjSchwartz φ v) =
        star (∫ v : E, Complex.exp (↑(-2 * Real.pi * (innerₗ E) v (-ξ)) * Complex.I) • φ v) := by
      rw [Complex.star_def, ← integral_conj]
      congr 1; ext v
      simp only [conjSchwartz_apply, smul_eq_mul, Complex.star_def, map_mul,
        ← Complex.exp_conj, map_neg, mul_neg, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      push_cast; ring
    rw [hconj, norm_star]
  simp_rw [hfc]
  have hrew : ∀ ξ : E, ENNReal.ofReal (w ξ ^ 2 * ‖𝓕 φ (-ξ)‖ ^ 2) =
      (fun η : E => ENNReal.ofReal (w η ^ 2 * ‖𝓕 φ η‖ ^ 2)) (-ξ) := by
    intro ξ; dsimp only; rw [w_neg]
  simp_rw [hrew]
  exact lintegral_neg_eq_self (fun η : E => ENNReal.ofReal (w η ^ 2 * ‖𝓕 φ η‖ ^ 2))

private lemma schwartz_triple_mul_bound (φ ψ χ : 𝓢(E, ℂ)) :
    let B := ContinuousLinearMap.mul ℂ ℂ
    let prod3 := SchwartzMap.pairing B (SchwartzMap.pairing B φ ψ) χ
    ‖prod3.toLp 2 volume‖ ≤ Real.sqrt K_const * h3Norm (φ.toLp 2 volume) * h3Norm (ψ.toLp 2 volume) * h3Norm (χ.toLp 2 volume) := by
  intro B prod3
  set a := 𝓕⁻ φ
  set b := 𝓕⁻ ψ
  set c := 𝓕⁻ χ
  set conv3 := SchwartzMap.convolution B (SchwartzMap.convolution B a b) c
  have hfour : 𝓕 conv3 = prod3 := by
    simp only [conv3, prod3, a, b, c, SchwartzMap.fourier_convolution, fourier_fourierInv_eq]
  have hnorm : ‖prod3.toLp 2 volume‖ = ‖conv3.toLp 2 volume‖ := by
    rw [← hfour, SchwartzMap.norm_fourier_toL2_eq]
  rw [hnorm]
  have hlint : ENNReal.ofReal (‖conv3.toLp 2 volume‖ ^ 2) ≤
      ENNReal.ofReal K_const * h3Sq (φ.toLp 2 volume) * h3Sq (ψ.toLp 2 volume) * h3Sq (χ.toLp 2 volume) := by
    rw [← lintegral_norm_sq_eq (conv3.toLp 2 volume)]
    have hcongr : ∫⁻ ξ : E, ENNReal.ofReal (‖(conv3.toLp 2 volume) ξ‖ ^ 2) =
        ∫⁻ ξ : E, ENNReal.ofReal (‖conv3 ξ‖ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [SchwartzMap.coeFn_toLp conv3 2 volume] with ξ hξ
      rw [hξ]
    rw [hcongr]
    simpa [a, b, c, h3Sq_schwartz_fourierInv] using triple_convolution_bound a b c
  have htoReal : ‖conv3.toLp 2 volume‖ ^ 2 ≤
      K_const * (h3Sq (φ.toLp 2 volume)).toReal * (h3Sq (ψ.toLp 2 volume)).toReal * (h3Sq (χ.toLp 2 volume)).toReal := by
    have hne : ENNReal.ofReal K_const * h3Sq (φ.toLp 2 volume) * h3Sq (ψ.toLp 2 volume) * h3Sq (χ.toLp 2 volume) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (h3Sq_schwartz_lt_top φ).ne) (h3Sq_schwartz_lt_top ψ).ne) (h3Sq_schwartz_lt_top χ).ne
    have h := ENNReal.toReal_mono hne hlint
    simpa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal K_const_nonneg,
      ENNReal.toReal_mul] using h
  have hrhs_nn : 0 ≤ Real.sqrt K_const * h3Norm (φ.toLp 2 volume) * h3Norm (ψ.toLp 2 volume) * h3Norm (χ.toLp 2 volume) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h3Norm_nonneg _)) (h3Norm_nonneg _)) (h3Norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hsq_rhs : (Real.sqrt K_const * h3Norm (φ.toLp 2 volume) * h3Norm (ψ.toLp 2 volume) * h3Norm (χ.toLp 2 volume)) ^ 2 =
      K_const * (h3Sq (φ.toLp 2 volume)).toReal * (h3Sq (ψ.toLp 2 volume)).toReal * (h3Sq (χ.toLp 2 volume)).toReal := by
    unfold h3Norm
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt K_const_nonneg,
      Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
      Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hsq_rhs]
  exact htoReal

private def cubicSchwartz (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  let B := ContinuousLinearMap.mul ℂ ℂ
  SchwartzMap.pairing B (SchwartzMap.pairing B φ (conjSchwartz φ)) φ

private lemma cubicSchwartz_apply (φ : 𝓢(E, ℂ)) (x : E) :
    cubicSchwartz φ x = ((‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x := by
  simp only [cubicSchwartz, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
    conjSchwartz_apply]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma cubicSchwartz_lip (φ ψ : 𝓢(E, ℂ)) :
    ‖(cubicSchwartz φ).toLp 2 volume - (cubicSchwartz ψ).toLp 2 volume‖ ≤
      Real.sqrt K_const *
        (h3Norm (φ.toLp 2 volume) ^ 2 + h3Norm (φ.toLp 2 volume) * h3Norm (ψ.toLp 2 volume) + h3Norm (ψ.toLp 2 volume) ^ 2) *
        h3Norm (φ.toLp 2 volume - ψ.toLp 2 volume) := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  set t1 := SchwartzMap.pairing B (SchwartzMap.pairing B (φ - ψ) (conjSchwartz φ)) φ
  set t2 := SchwartzMap.pairing B (SchwartzMap.pairing B ψ (conjSchwartz (φ - ψ))) φ
  set t3 := SchwartzMap.pairing B (SchwartzMap.pairing B ψ (conjSchwartz ψ)) (φ - ψ)
  have hdecomp : (cubicSchwartz φ).toLp 2 volume - (cubicSchwartz ψ).toLp 2 volume =
      t1.toLp 2 volume + t2.toLp 2 volume + t3.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((cubicSchwartz φ).toLp 2 volume) ((cubicSchwartz ψ).toLp 2 volume),
      Lp.coeFn_add (t1.toLp 2 volume + t2.toLp 2 volume) (t3.toLp 2 volume),
      Lp.coeFn_add (t1.toLp 2 volume) (t2.toLp 2 volume),
      SchwartzMap.coeFn_toLp (cubicSchwartz φ) 2 volume,
      SchwartzMap.coeFn_toLp (cubicSchwartz ψ) 2 volume,
      SchwartzMap.coeFn_toLp t1 2 volume,
      SchwartzMap.coeFn_toLp t2 2 volume,
      SchwartzMap.coeFn_toLp t3 2 volume] with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [h1, h2, h3, Pi.sub_apply, Pi.add_apply, h4, h5, h6, h7, h8]
    simp only [cubicSchwartz, t1, t2, t3, B, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply', conjSchwartz_apply, sub_apply, star_sub]
    ring
  rw [hdecomp]
  have htri : ‖t1.toLp 2 volume + t2.toLp 2 volume + t3.toLp 2 volume‖ ≤ ‖t1.toLp 2 volume‖ + ‖t2.toLp 2 volume‖ + ‖t3.toLp 2 volume‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hb1 := schwartz_triple_mul_bound (φ - ψ) (conjSchwartz φ) φ
  have hb2 := schwartz_triple_mul_bound ψ (conjSchwartz (φ - ψ)) φ
  have hb3 := schwartz_triple_mul_bound ψ (conjSchwartz ψ) (φ - ψ)
  have hsub_lp : (φ - ψ).toLp 2 volume = φ.toLp 2 volume - ψ.toLp 2 volume := by
    simpa using (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_sub φ ψ
  have hcφ : h3Norm ((conjSchwartz φ).toLp 2 volume) = h3Norm (φ.toLp 2 volume) := by
    simp [h3Norm, h3Sq_conjSchwartz]
  have hcψ : h3Norm ((conjSchwartz ψ).toLp 2 volume) = h3Norm (ψ.toLp 2 volume) := by
    simp [h3Norm, h3Sq_conjSchwartz]
  have hcd : h3Norm ((conjSchwartz (φ - ψ)).toLp 2 volume) = h3Norm (φ.toLp 2 volume - ψ.toLp 2 volume) := by
    simp [h3Norm, h3Sq_conjSchwartz, hsub_lp]
  rw [hsub_lp, hcφ] at hb1
  rw [hcd] at hb2
  rw [hsub_lp, hcψ] at hb3
  calc
    ‖t1.toLp 2 volume + t2.toLp 2 volume + t3.toLp 2 volume‖
      ≤ ‖t1.toLp 2 volume‖ + ‖t2.toLp 2 volume‖ + ‖t3.toLp 2 volume‖ := htri
    _ ≤ Real.sqrt K_const * h3Norm (φ.toLp 2 volume - ψ.toLp 2 volume) * h3Norm (φ.toLp 2 volume) * h3Norm (φ.toLp 2 volume) +
        Real.sqrt K_const * h3Norm (ψ.toLp 2 volume) * h3Norm (φ.toLp 2 volume - ψ.toLp 2 volume) * h3Norm (φ.toLp 2 volume) +
        Real.sqrt K_const * h3Norm (ψ.toLp 2 volume) * h3Norm (ψ.toLp 2 volume) * h3Norm (φ.toLp 2 volume - ψ.toLp 2 volume) := by
          linarith
    _ = _ := by ring

private lemma h3Sq_neg (f : H) : h3Sq (-f) = h3Sq f := by
  simpa using h3Sq_sub_comm 0 f

private lemma h3Sq_sub_lt_top {f g : H} (hf : h3Sq f < ⊤) (hg : h3Sq g < ⊤) :
    h3Sq (f - g) < ⊤ := by
  rw [sub_eq_add_neg]
  exact lt_of_le_of_lt (h3Sq_add_le f (-g))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hf,
      ENNReal.mul_lt_top (by norm_num) (by rw [h3Sq_neg]; exact hg)⟩)

private lemma h3Norm_sub_comm (f g : H) : h3Norm (f - g) = h3Norm (g - f) := by
  simp [h3Norm, h3Sq_sub_comm]

private lemma h3Norm_sub_le_add {f g h : H} (hf : h3Sq f < ⊤) (hg : h3Sq g < ⊤) (hh : h3Sq h < ⊤) :
    h3Norm (f - h) ≤ Real.sqrt 2 * (h3Norm (f - g) + h3Norm (h - g)) := by
  have heq : f - h = (f - g) + (g - h) := by abel
  rw [heq]
  have h1 := h3Norm_add_le (h3Sq_sub_lt_top hf hg) (h3Sq_sub_lt_top hg hh)
  rwa [h3Norm_sub_comm g h] at h1

private lemma exists_schwartz_seq_h3 {f : H} (hf : h3Sq f < ⊤) :
    ∃ φ : ℕ → 𝓢(E, ℂ),
      Tendsto (fun n => h3Norm ((φ n).toLp 2 volume - f)) atTop (𝓝 0) ∧
      Tendsto (fun n => (φ n).toLp 2 volume) atTop (𝓝 f) := by
  have hg_mem : MemLp (fun ξ : E => (w ξ : ℂ) * OMA.S_arxiv_2510_11887.fourier f ξ) 2 volume := by
    refine ⟨((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun ξ : E => (w ξ : ℂ))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)), ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    convert hf using 1
    congr 1; ext ξ
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_pos ξ).le, mul_pow]
  set g : H := hg_mem.toLp _
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hmem_cl : g ∈ closure (Set.range (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E))) :=
    hdense g
  rw [Metric.mem_closure_range_iff] at hmem_cl
  have hseq : ∀ n : ℕ, ∃ ψ : 𝓢(E, ℂ), dist g (ψ.toLp 2 volume) < (n + 1 : ℝ)⁻¹ :=
    fun n => hmem_cl ((n + 1 : ℝ)⁻¹) (by positivity)
  choose ψ hψ using hseq
  have hwinv_tg : (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ)).HasTemperateGrowth := by
    fun_prop
  set φ : ℕ → 𝓢(E, ℂ) := fun n =>
    𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ)) (ψ n))
  have hdist : ∀ n : ℕ, h3Sq ((φ n).toLp 2 volume - f) = ENNReal.ofReal (‖(ψ n).toLp 2 volume - g‖ ^ 2) := by
    intro n
    rw [← lintegral_norm_sq_eq ((ψ n).toLp 2 volume - g)]
    unfold h3Sq
    have hfour : OMA.S_arxiv_2510_11887.fourier ((φ n).toLp 2 volume - f) =
        (SchwartzMap.smulLeftCLM ℂ (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ)) (ψ n)).toLp 2 volume -
        OMA.S_arxiv_2510_11887.fourier f := by
      rw [show OMA.S_arxiv_2510_11887.fourier ((φ n).toLp 2 volume - f) =
        OMA.S_arxiv_2510_11887.fourier ((φ n).toLp 2 volume) - OMA.S_arxiv_2510_11887.fourier f from
        (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
      congr 1
      simp only [OMA.S_arxiv_2510_11887.fourier, φ]
      change 𝓕 ((𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ)) (ψ n))).toLp 2 volume) = _
      rw [SchwartzMap.toLp_fourier_eq, fourier_fourierInv_eq]
    rw [hfour]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub
        ((SchwartzMap.smulLeftCLM ℂ (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ)) (ψ n)).toLp 2 volume)
        (OMA.S_arxiv_2510_11887.fourier f),
      SchwartzMap.coeFn_toLp
        (SchwartzMap.smulLeftCLM ℂ (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ)) (ψ n)) 2 volume,
      Lp.coeFn_sub ((ψ n).toLp 2 volume) g,
      SchwartzMap.coeFn_toLp (ψ n) 2 volume,
      hg_mem.coeFn_toLp] with ξ h1 h2 h3 h4 h5
    rw [h1, h3, Pi.sub_apply, Pi.sub_apply, h2, h4, h5]
    have hsm : SchwartzMap.smulLeftCLM ℂ
        (fun ξ : E => ((1 + ‖ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) : ℝ)) (ψ n) ξ =
        ((w ξ)⁻¹ : ℝ) • (ψ n ξ) := by
      simpa [w_inv_eq] using SchwartzMap.smulLeftCLM_apply_apply hwinv_tg (ψ n) ξ
    rw [hsm, Complex.real_smul, Complex.ofReal_inv]
    have hmul : (w ξ : ℂ) * ((w ξ : ℂ)⁻¹ * ψ n ξ - OMA.S_arxiv_2510_11887.fourier f ξ) =
        ψ n ξ - (w ξ : ℂ) * OMA.S_arxiv_2510_11887.fourier f ξ := by
      have hw0 : (w ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (w_pos ξ).ne'
      field_simp
    have hnorm_eq : w ξ * ‖(w ξ : ℂ)⁻¹ * ψ n ξ - OMA.S_arxiv_2510_11887.fourier f ξ‖ =
        ‖ψ n ξ - (w ξ : ℂ) * OMA.S_arxiv_2510_11887.fourier f ξ‖ := by
      rw [← hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_pos ξ).le]
    rw [← mul_pow, hnorm_eq]
  have hnorm_eq : ∀ n : ℕ, h3Norm ((φ n).toLp 2 volume - f) = ‖(ψ n).toLp 2 volume - g‖ := by
    intro n
    unfold h3Norm
    rw [hdist n, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hh3 : Tendsto (fun n => h3Norm ((φ n).toLp 2 volume - f)) atTop (𝓝 0) := by
    simp_rw [hnorm_eq]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [one_div, ← dist_eq_norm, dist_comm]
    exact (hψ n).le
  refine ⟨φ, hh3, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => norm_le_h3Norm _ (h3Sq_sub_lt_top (h3Sq_schwartz_lt_top _) hf)) hh3

private lemma h3Norm_bdd_of_tendsto {f : H} (hf : h3Sq f < ⊤) {φ : ℕ → 𝓢(E, ℂ)}
    (hφ : Tendsto (fun n => h3Norm ((φ n).toLp 2 volume - f)) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, h3Norm ((φ n).toLp 2 volume) ≤ M := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ) 1 zero_lt_one
  let M0 := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun n => h3Norm ((φ n).toLp 2 volume))
  refine ⟨max (max M0 0) (Real.sqrt 2 * (1 + h3Norm f)), by positivity, fun n => ?_⟩
  by_cases hn : n < N + 1
  · exact le_trans (Finset.le_sup' (fun k => h3Norm ((φ k).toLp 2 volume)) (Finset.mem_range.mpr hn))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · have hge : N ≤ n := by omega
    have hlt1 : h3Norm ((φ n).toLp 2 volume - f) < 1 := by
      have := hN n hge
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h3Norm_nonneg _)] at this
    have heq : (φ n).toLp 2 volume = ((φ n).toLp 2 volume - f) + f := by abel
    rw [heq]
    have hle := h3Norm_add_le (h3Sq_sub_lt_top (h3Sq_schwartz_lt_top (φ n)) hf) hf
    refine le_trans hle (le_trans ?_ (le_max_right _ _))
    nlinarith [Real.sqrt_nonneg 2]

private lemma cubicSchwartz_cauchy_of_h3 {f : H} (hf : h3Sq f < ⊤) {φ : ℕ → 𝓢(E, ℂ)}
    (hφ : Tendsto (fun n => h3Norm ((φ n).toLp 2 volume - f)) atTop (𝓝 0)) :
    CauchySeq (fun n => (cubicSchwartz (φ n)).toLp 2 volume) := by
  obtain ⟨M, hM_nn, hM⟩ := h3Norm_bdd_of_tendsto hf hφ
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set C : ℝ := Real.sqrt K_const * (3 * M ^ 2) * Real.sqrt 2
  have hC_nn : 0 ≤ C := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ (ε / (2 * (C + 1))) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  set am := h3Norm ((φ m).toLp 2 volume)
  set an := h3Norm ((φ n).toLp 2 volume)
  set dm := h3Norm ((φ m).toLp 2 volume - f)
  set dn := h3Norm ((φ n).toLp 2 volume - f)
  have hdm : dm < ε / (2 * (C + 1)) := by
    have := hN m hm; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h3Norm_nonneg _)] at this
  have hdn : dn < ε / (2 * (C + 1)) := by
    have := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h3Norm_nonneg _)] at this
  have hlip : ‖(cubicSchwartz (φ m)).toLp 2 volume - (cubicSchwartz (φ n)).toLp 2 volume‖ ≤
      Real.sqrt K_const * (am ^ 2 + am * an + an ^ 2) * h3Norm ((φ m).toLp 2 volume - (φ n).toLp 2 volume) :=
    cubicSchwartz_lip (φ m) (φ n)
  have htri : h3Norm ((φ m).toLp 2 volume - (φ n).toLp 2 volume) ≤ Real.sqrt 2 * (dm + dn) :=
    h3Norm_sub_le_add (h3Sq_schwartz_lt_top _) hf (h3Sq_schwartz_lt_top _)
  have hquad : am ^ 2 + am * an + an ^ 2 ≤ 3 * M ^ 2 := by
    have hmM : am ≤ M := hM m
    have hnM : an ≤ M := hM n
    nlinarith [h3Norm_nonneg ((φ m).toLp 2 volume), h3Norm_nonneg ((φ n).toLp 2 volume)]
  have hstep1 : Real.sqrt K_const * (am ^ 2 + am * an + an ^ 2) *
      h3Norm ((φ m).toLp 2 volume - (φ n).toLp 2 volume) ≤ C * (dm + dn) := by
    have hK_nn : 0 ≤ Real.sqrt K_const := Real.sqrt_nonneg _
    have hd_nn : 0 ≤ h3Norm ((φ m).toLp 2 volume - (φ n).toLp 2 volume) := h3Norm_nonneg _
    have h1 : Real.sqrt K_const * (am ^ 2 + am * an + an ^ 2) ≤ Real.sqrt K_const * (3 * M ^ 2) :=
      mul_le_mul_of_nonneg_left hquad hK_nn
    have h2 : Real.sqrt K_const * (am ^ 2 + am * an + an ^ 2) *
        h3Norm ((φ m).toLp 2 volume - (φ n).toLp 2 volume) ≤
        Real.sqrt K_const * (3 * M ^ 2) * (Real.sqrt 2 * (dm + dn)) :=
      mul_le_mul h1 htri hd_nn (by positivity)
    linarith [show Real.sqrt K_const * (3 * M ^ 2) * (Real.sqrt 2 * (dm + dn)) = C * (dm + dn) by
      dsimp [C]; ring]
  have hdm_nn : 0 ≤ dm := h3Norm_nonneg _
  have hdn_nn : 0 ≤ dn := h3Norm_nonneg _
  have hstep2 : C * (dm + dn) ≤ (C + 1) * (dm + dn) := by nlinarith
  have hstep3 : (C + 1) * (dm + dn) < ε := by
    have hsum : dm + dn < ε / (C + 1) := by
      have hhalf : ε / (2 * (C + 1)) + ε / (2 * (C + 1)) = ε / (C + 1) := by
        have hpos : C + 1 ≠ 0 := by linarith
        field_simp; ring
      linarith
    have hpos : 0 < C + 1 := by linarith
    have := mul_lt_mul_of_pos_left hsum hpos
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  linarith

private lemma cubicSchwartz_limit_ae {f L : H} {φ : ℕ → 𝓢(E, ℂ)}
    (hφ_l2 : Tendsto (fun n => (φ n).toLp 2 volume) atTop (𝓝 f))
    (hL : Tendsto (fun n => (cubicSchwartz (φ n)).toLp 2 volume) atTop (𝓝 L)) :
    (L : E → ℂ) =ᵐ[volume] fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) * f x := by
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hφ_l2).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hL.comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hsub_ae : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun k => ((φ (ns (ms k))).toLp 2 volume) x) atTop (𝓝 (f x)) := by
    filter_upwards [hns_ae] with x hx
    exact hx.comp hms_mono.tendsto_atTop
  have hcoe_all : ∀ᵐ x ∂(volume : Measure E), ∀ k,
      ((φ (ns (ms k))).toLp 2 volume) x = φ (ns (ms k)) x ∧
      ((cubicSchwartz (φ (ns (ms k)))).toLp 2 volume) x = cubicSchwartz (φ (ns (ms k))) x := by
    rw [ae_all_iff]
    intro k
    filter_upwards [SchwartzMap.coeFn_toLp (φ (ns (ms k))) 2 volume,
      SchwartzMap.coeFn_toLp (cubicSchwartz (φ (ns (ms k)))) 2 volume] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  filter_upwards [hsub_ae, hms_ae, hcoe_all] with x hx1 hx2 hx3
  have hx1' : Tendsto (fun k => φ (ns (ms k)) x) atTop (𝓝 (f x)) := by
    simpa [fun k => (hx3 k).1] using hx1
  have hx2' : Tendsto (fun k => cubicSchwartz (φ (ns (ms k))) x) atTop (𝓝 (L x)) := by
    simpa [fun k => (hx3 k).2] using hx2
  have hcont : Continuous (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ) * z) := by fun_prop
  have hx3' : Tendsto (fun k => cubicSchwartz (φ (ns (ms k))) x) atTop
      (𝓝 (((‖f x‖ ^ 2 : ℝ) : ℂ) * f x)) :=
    ((hcont.tendsto (f x)).comp hx1').congr (fun k => (cubicSchwartz_apply (φ (ns (ms k))) x).symm)
  exact tendsto_nhds_unique hx2' hx3'

private lemma memLp_cubic {f : H} (hf : h3Sq f < ⊤) :
    MemLp (fun x : E => ((‖f x‖ ^ 2 : ℝ) : ℂ) * f x) 2 (volume : Measure E) := by
  obtain ⟨φ, hφ_h3, hφ_l2⟩ := exists_schwartz_seq_h3 hf
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cubicSchwartz_cauchy_of_h3 hf hφ_h3)
  exact (Lp.memLp L).ae_eq (cubicSchwartz_limit_ae hφ_l2 hL)

private def cubicLp {f : H} (hf : h3Sq f < ⊤) : H := (memLp_cubic hf).toLp _

private lemma coeFn_cubicLp {f : H} (hf : h3Sq f < ⊤) :
    cubicLp hf =ᵐ[volume] fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) * f x :=
  (memLp_cubic hf).coeFn_toLp

private lemma tendsto_cubicSchwartz_to_cubicLp {f : H} (hf : h3Sq f < ⊤) {φ : ℕ → 𝓢(E, ℂ)}
    (hφ_h3 : Tendsto (fun n => h3Norm ((φ n).toLp 2 volume - f)) atTop (𝓝 0))
    (hφ_l2 : Tendsto (fun n => (φ n).toLp 2 volume) atTop (𝓝 f)) :
    Tendsto (fun n => (cubicSchwartz (φ n)).toLp 2 volume) atTop (𝓝 (cubicLp hf)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cubicSchwartz_cauchy_of_h3 hf hφ_h3)
  have hL_eq : L = cubicLp hf := by
    apply Lp.ext
    filter_upwards [cubicSchwartz_limit_ae hφ_l2 hL, coeFn_cubicLp hf] with x h1 h2
    rw [h1, h2]
  rwa [← hL_eq]

private lemma tendsto_h3Norm_of_tendsto_sub {u : H} (hu : h3Sq u < ⊤) {α : ℕ → H}
    (hα_lt : ∀ n, h3Sq (α n) < ⊤)
    (hα : Tendsto (fun n => h3Norm (α n - u)) atTop (𝓝 0)) :
    Tendsto (fun n => h3Norm (α n)) atTop (𝓝 (h3Norm u)) := by
  have hmk : ∀ v : H, h3Sq v < ⊤ →
      MemLp (fun ξ : E => (w ξ : ℂ) * OMA.S_arxiv_2510_11887.fourier v ξ) 2 volume := by
    intro v hv
    refine ⟨((Measurable.aemeasurable (by unfold w; fun_prop : Measurable fun ξ : E => (w ξ : ℂ))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)), ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    convert hv using 1
    congr 1; ext ξ
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_pos ξ).le, mul_pow]
  have hnorm_eq : ∀ v (hv : h3Sq v < ⊤), h3Norm v = ‖(hmk v hv).toLp _‖ := by
    intro v hv
    unfold h3Norm
    rw [← Real.sqrt_sq (norm_nonneg _), ← ENNReal.toReal_ofReal (sq_nonneg _), ← lintegral_norm_sq_eq]
    congr 2
    unfold h3Sq
    apply lintegral_congr_ae
    filter_upwards [(hmk v hv).coeFn_toLp] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_pos ξ).le, mul_pow]
  have hdiff_eq : ∀ n, h3Norm (α n - u) = ‖(hmk (α n) (hα_lt n)).toLp _ - (hmk u hu).toLp _‖ := by
    intro n
    have hsub_lt := h3Sq_sub_lt_top (hα_lt n) hu
    rw [hnorm_eq (α n - u) hsub_lt]
    congr 1
    apply Lp.ext
    have hfsub : OMA.S_arxiv_2510_11887.fourier (α n - u) =
        OMA.S_arxiv_2510_11887.fourier (α n) - OMA.S_arxiv_2510_11887.fourier u :=
      (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _
    filter_upwards [(hmk (α n - u) hsub_lt).coeFn_toLp,
      Lp.coeFn_sub ((hmk (α n) (hα_lt n)).toLp _) ((hmk u hu).toLp _),
      (hmk (α n) (hα_lt n)).coeFn_toLp, (hmk u hu).coeFn_toLp,
      Lp.coeFn_sub (OMA.S_arxiv_2510_11887.fourier (α n)) (OMA.S_arxiv_2510_11887.fourier u)]
      with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, h4, hfsub, h5, Pi.sub_apply, mul_sub]
  have htend : Tendsto (fun n => (hmk (α n) (hα_lt n)).toLp _) atTop (𝓝 ((hmk u hu).toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [hdiff_eq] using hα
  have htn := htend.norm
  rw [← hnorm_eq u hu] at htn
  exact htn.congr fun n => (hnorm_eq (α n) (hα_lt n)).symm

private lemma cubicLp_lip {f g : H} (hf : h3Sq f < ⊤) (hg : h3Sq g < ⊤) :
    ‖cubicLp hf - cubicLp hg‖ ≤
      Real.sqrt K_const *
        (h3Norm f ^ 2 + h3Norm f * h3Norm g + h3Norm g ^ 2) * h3Norm (f - g) := by
  obtain ⟨φ, hφ_h3, hφ_l2⟩ := exists_schwartz_seq_h3 hf
  obtain ⟨ψ, hψ_h3, hψ_l2⟩ := exists_schwartz_seq_h3 hg
  have hL1 := tendsto_cubicSchwartz_to_cubicLp hf hφ_h3 hφ_l2
  have hL2 := tendsto_cubicSchwartz_to_cubicLp hg hψ_h3 hψ_l2
  have h1lim := tendsto_h3Norm_of_tendsto_sub hf (fun n => h3Sq_schwartz_lt_top (φ n)) hφ_h3
  have h2lim := tendsto_h3Norm_of_tendsto_sub hg (fun n => h3Sq_schwartz_lt_top (ψ n)) hψ_h3
  have h3lim : Tendsto (fun n => h3Norm ((φ n).toLp 2 volume - (ψ n).toLp 2 volume)) atTop
      (𝓝 (h3Norm (f - g))) := by
    refine tendsto_h3Norm_of_tendsto_sub (h3Sq_sub_lt_top hf hg)
      (fun n => h3Sq_sub_lt_top (h3Sq_schwartz_lt_top _) (h3Sq_schwartz_lt_top _)) ?_
    refine squeeze_zero (fun n => h3Norm_nonneg _) (fun n => ?_)
      (by simpa using (hφ_h3.add hψ_h3).const_mul (Real.sqrt 2))
    have heq : ((φ n).toLp 2 volume - (ψ n).toLp 2 volume) - (f - g) =
        ((φ n).toLp 2 volume - f) + (g - (ψ n).toLp 2 volume) := by abel
    rw [heq]
    have h1 := h3Norm_add_le (h3Sq_sub_lt_top (h3Sq_schwartz_lt_top (φ n)) hf)
      (h3Sq_sub_lt_top hg (h3Sq_schwartz_lt_top (ψ n)))
    rwa [h3Norm_sub_comm g ((ψ n).toLp 2 volume)] at h1
  have hlhs_lim : Tendsto (fun n => ‖(cubicSchwartz (φ n)).toLp 2 volume -
      (cubicSchwartz (ψ n)).toLp 2 volume‖) atTop (𝓝 ‖cubicLp hf - cubicLp hg‖) :=
    (hL1.sub hL2).norm
  have hrhs_lim : Tendsto (fun n => Real.sqrt K_const *
      (h3Norm ((φ n).toLp 2 volume) ^ 2 + h3Norm ((φ n).toLp 2 volume) * h3Norm ((ψ n).toLp 2 volume) +
        h3Norm ((ψ n).toLp 2 volume) ^ 2) * h3Norm ((φ n).toLp 2 volume - (ψ n).toLp 2 volume)) atTop
      (𝓝 (Real.sqrt K_const * (h3Norm f ^ 2 + h3Norm f * h3Norm g + h3Norm g ^ 2) *
        h3Norm (f - g))) :=
    (((h1lim.pow 2).add (h1lim.mul h2lim)).add (h2lim.pow 2)).const_mul (Real.sqrt K_const)
      |>.mul h3lim
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun n => cubicSchwartz_lip (φ n) (ψ n))

/-! ### Mass conservation for solutions of `Solves P 2 1 radius u₀ u` -/

private lemma mass_conservation {radius : ℝ} {u₀ : H} {u : ℝ → H}
    (hradius : 0 < radius) (hsol : OMA.S_arxiv_2510_11887.Solves P 2 1 radius u₀ u) :
    ∀ t ∈ Ioo (-radius) radius, ‖u t‖ = ‖u₀‖ := by
  obtain ⟨hu0, ⟨hu_cont, hu_sob⟩, hduhamel⟩ := hsol
  have hreg : max (((8 : ℕ) : ℝ) / 2 - 2 / ((2 : ℕ) : ℝ)) 0 = (3 : ℝ) := by norm_num
  rw [hreg] at hu_sob
  have hu_h3 : ∀ r ∈ Ioo (-radius) radius, h3Sq (u r) < ⊤ :=
    fun r hr => h3Sq_lt_top_of_sobolev (hu_sob r hr).1
  have hu_h3_tend : ∀ r₀ ∈ Ioo (-radius) radius,
      Tendsto (fun r => h3Norm (u r - u r₀)) (𝓝[Ioo (-radius) radius] r₀) (𝓝 0) := by
    intro r₀ hr₀
    have h1 : Tendsto (fun r => ‖u r - u r₀‖ ^ 2) (𝓝[Ioo (-radius) radius] r₀) (𝓝 0) := by
      have hcu : Tendsto u (𝓝[Ioo (-radius) radius] r₀) (𝓝 (u r₀)) := hu_cont r₀ hr₀
      have hsub := (hcu.sub (tendsto_const_nhds (x := u r₀))).norm.pow 2
      simpa using hsub
    have h2 := (hu_sob r₀ hr₀).2
    have hsq : Tendsto (fun r => h3Sq (u r - u r₀)) (𝓝[Ioo (-radius) radius] r₀) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ => bot_le) (fun r => h3Sq_le_sobolev (u r - u r₀))
      have h1' : Tendsto (fun r => ENNReal.ofReal (‖u r - u r₀‖ ^ 2))
          (𝓝[Ioo (-radius) radius] r₀) (𝓝 0) := by
        have ht := (ENNReal.continuous_ofReal.tendsto 0).comp h1
        rw [ENNReal.ofReal_zero] at ht
        exact ht
      have h2' : Tendsto (fun r => ENNReal.ofReal ((2 * Real.pi) ^ (-6 : ℤ)) *
          OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq 3 (u r - u r₀))
          (𝓝[Ioo (-radius) radius] r₀) (𝓝 0) := by
        have ht := ENNReal.Tendsto.const_mul h2 (a := ENNReal.ofReal ((2 * Real.pi) ^ (-6 : ℤ)))
          (Or.inr ENNReal.ofReal_ne_top)
        rw [mul_zero] at ht
        exact ht
      have hsum : Tendsto (fun r => ENNReal.ofReal (‖u r - u r₀‖ ^ 2) +
          ENNReal.ofReal ((2 * Real.pi) ^ (-6 : ℤ)) *
            OMA.S_arxiv_2510_11887.homogeneousSobolevNormSq 3 (u r - u r₀))
          (𝓝[Ioo (-radius) radius] r₀) (𝓝 0) := by
        have ht := h1'.add h2'
        rw [add_zero] at ht
        exact ht
      have h8 := ENNReal.Tendsto.const_mul hsum (a := ENNReal.ofReal 8) (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h8
      exact h8
    unfold h3Norm
    have htr : Tendsto (fun r => (h3Sq (u r - u r₀)).toReal) (𝓝[Ioo (-radius) radius] r₀) (𝓝 0) := by
      have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hsq
      rw [ENNReal.toReal_zero] at ht
      exact ht
    have hrt := (Real.continuous_sqrt.tendsto 0).comp htr
    rw [Real.sqrt_zero] at hrt
    exact hrt
  -- Define interaction-picture nonlinearity K(r, σ)
  let K_vec : ℝ → ℝ → H := fun r σ =>
    if hr : r ∈ Ioo (-radius) radius then
      P (-(r + σ)) (cubicLp (f := P σ (u r)) (by rw [h3Sq_P]; exact hu_h3 r hr))
    else 0
  -- Show (r, σ) ↦ K_vec r σ is continuous on Ioo (-radius) radius ×ˢ univ
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K_vec p.1 p.2) (Ioo (-radius) radius ×ˢ univ) := by
    intro ⟨r₀, σ₀⟩ ⟨hr₀, _⟩
    have hopen : Ioo (-radius) radius ×ˢ (univ : Set ℝ) ∈ 𝓝 (r₀, σ₀) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr₀, trivial⟩
    rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr hopen]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Show P (-(r+σ)) (cubicLp (P σ (u r))) → P (-(r₀+σ₀)) (cubicLp (P σ₀ (u r₀)))
    set f₀ := P σ₀ (u r₀)
    have hf₀_lt : h3Sq f₀ < ⊤ := by rw [h3Sq_P]; exact hu_h3 r₀ hr₀
    set c₀ := cubicLp hf₀_lt
    -- Step A: h3Norm (P σ (u r) - f₀) → 0 as (r, σ) → (r₀, σ₀)
    have hstepA : Tendsto (fun p : ℝ × ℝ => h3Norm (P p.2 (u p.1) - f₀)) (𝓝 (r₀, σ₀)) (𝓝 0) := by
      have h1 : Tendsto (fun p : ℝ × ℝ => h3Norm (u p.1 - u r₀)) (𝓝 (r₀, σ₀)) (𝓝 0) := by
        have hnhds : Ioo (-radius) radius ∈ 𝓝 r₀ := isOpen_Ioo.mem_nhds hr₀
        have ht := hu_h3_tend r₀ hr₀
        rw [nhdsWithin_eq_nhds.mpr hnhds] at ht
        exact ht.comp continuous_fst.continuousAt.tendsto
      have h2 : Tendsto (fun p : ℝ × ℝ => h3Norm (P p.2 (u r₀) - P σ₀ (u r₀))) (𝓝 (r₀, σ₀)) (𝓝 0) := by
        have ht := tendsto_h3Sq_P_sub (u r₀) (hu_h3 r₀ hr₀) σ₀
        have hrt : Tendsto (fun σ => h3Norm (P σ (u r₀) - P σ₀ (u r₀))) (𝓝 σ₀) (𝓝 0) := by
          unfold h3Norm
          have htr := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp ht
          rw [ENNReal.toReal_zero] at htr
          have hrt' := (Real.continuous_sqrt.tendsto 0).comp htr
          rw [Real.sqrt_zero] at hrt'
          exact hrt'
        exact hrt.comp continuous_snd.continuousAt.tendsto
      have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝 (r₀, σ₀),
          h3Norm (P p.2 (u p.1) - f₀) ≤
            Real.sqrt 2 * (h3Norm (u p.1 - u r₀) + h3Norm (P p.2 (u r₀) - P σ₀ (u r₀))) := by
        filter_upwards [hopen] with p ⟨hp1, _⟩
        have hsplit : P p.2 (u p.1) - f₀ =
            P p.2 (u p.1 - u r₀) + (P p.2 (u r₀) - P σ₀ (u r₀)) := by
          change Pₗᵢ p.2 (u p.1) - Pₗᵢ σ₀ (u r₀) =
            Pₗᵢ p.2 (u p.1 - u r₀) + (Pₗᵢ p.2 (u r₀) - Pₗᵢ σ₀ (u r₀))
          rw [(Pₗᵢ p.2).map_sub]; abel
        rw [hsplit]
        have hlt1 : h3Sq (P p.2 (u p.1 - u r₀)) < ⊤ := by
          rw [h3Sq_P, sub_eq_add_neg]
          have hneg : h3Sq (-u r₀) = h3Sq (u r₀) := by simpa using h3Sq_sub_comm 0 (u r₀)
          exact lt_of_le_of_lt (h3Sq_add_le _ _) (ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (by norm_num) (hu_h3 p.1 hp1),
              ENNReal.mul_lt_top (by norm_num) (hneg ▸ hu_h3 r₀ hr₀)⟩)
        have hlt2 : h3Sq (P p.2 (u r₀) - P σ₀ (u r₀)) < ⊤ := by
          rw [sub_eq_add_neg]
          have hneg : h3Sq (-P σ₀ (u r₀)) = h3Sq (P σ₀ (u r₀)) := by
            simpa using h3Sq_sub_comm 0 (P σ₀ (u r₀))
          exact lt_of_le_of_lt (h3Sq_add_le _ _) (ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (by norm_num) (by rw [h3Sq_P]; exact hu_h3 r₀ hr₀),
              ENNReal.mul_lt_top (by norm_num) (hneg ▸ hf₀_lt)⟩)
        have := h3Norm_add_le hlt1 hlt2
        rwa [h3Norm_P] at this
      exact squeeze_zero' (Eventually.of_forall fun _ => h3Norm_nonneg _) hbound
        (by simpa using (h1.add h2).const_mul (Real.sqrt 2))
    -- Step B: norm of cubicLp (P σ (u r)) - c₀ → 0
    have hstepB : Tendsto (fun p : ℝ × ℝ =>
        if hp : p.1 ∈ Ioo (-radius) radius then
          ‖cubicLp (by rw [h3Sq_P]; exact hu_h3 p.1 hp : h3Sq (P p.2 (u p.1)) < ⊤) - c₀‖
        else 0) (𝓝 (r₀, σ₀)) (𝓝 0) := by
      have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (r₀, σ₀),
          p.1 ∈ Ioo (-radius) radius ∧ h3Norm (P p.2 (u p.1) - f₀) ≤ 1 := by
        have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (r₀, σ₀), h3Norm (P p.2 (u p.1) - f₀) < 1 :=
          hstepA.eventually (gt_mem_nhds zero_lt_one)
        filter_upwards [hopen, h1] with p ⟨hp1, _⟩ hlt
        exact ⟨hp1, hlt.le⟩
      set M := Real.sqrt 2 * (1 + h3Norm f₀)
      have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝 (r₀, σ₀),
          (if hp : p.1 ∈ Ioo (-radius) radius then
            ‖cubicLp (by rw [h3Sq_P]; exact hu_h3 p.1 hp : h3Sq (P p.2 (u p.1)) < ⊤) - c₀‖
          else 0) ≤
          Real.sqrt K_const * (M ^ 2 + M * h3Norm f₀ + h3Norm f₀ ^ 2) *
            h3Norm (P p.2 (u p.1) - f₀) := by
        filter_upwards [hsmall] with p ⟨hp1, hle1⟩
        rw [dif_pos hp1]
        have hf_lt : h3Sq (P p.2 (u p.1)) < ⊤ := by rw [h3Sq_P]; exact hu_h3 p.1 hp1
        have hlip := cubicLp_lip hf_lt hf₀_lt
        have hleM : h3Norm (P p.2 (u p.1)) ≤ M := by
          have heq : P p.2 (u p.1) = (P p.2 (u p.1) - f₀) + f₀ := by abel
          rw [heq]
          have hsub_lt : h3Sq (P p.2 (u p.1) - f₀) < ⊤ := by
            rw [sub_eq_add_neg]
            have hneg : h3Sq (-f₀) = h3Sq f₀ := by simpa using h3Sq_sub_comm 0 f₀
            exact lt_of_le_of_lt (h3Sq_add_le _ _) (ENNReal.add_lt_top.mpr
              ⟨ENNReal.mul_lt_top (by norm_num) hf_lt, ENNReal.mul_lt_top (by norm_num) (hneg ▸ hf₀_lt)⟩)
          have := h3Norm_add_le hsub_lt hf₀_lt
          dsimp [M]
          nlinarith [Real.sqrt_nonneg 2]
        refine hlip.trans ?_
        have hquad : h3Norm (P p.2 (u p.1)) ^ 2 + h3Norm (P p.2 (u p.1)) * h3Norm f₀ + h3Norm f₀ ^ 2 ≤
            M ^ 2 + M * h3Norm f₀ + h3Norm f₀ ^ 2 := by
          nlinarith [h3Norm_nonneg (P p.2 (u p.1)), h3Norm_nonneg f₀]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hquad (Real.sqrt_nonneg _)) (h3Norm_nonneg _)
      exact squeeze_zero' (Eventually.of_forall fun p => by split_ifs <;> positivity) hbound
        (by simpa using hstepA.const_mul (Real.sqrt K_const * (M ^ 2 + M * h3Norm f₀ + h3Norm f₀ ^ 2)))
    -- Step C: combine with continuity of t ↦ P (-t) c₀
    have hstepC : Tendsto (fun p : ℝ × ℝ => ‖P (-(p.1 + p.2)) c₀ - P (-(r₀ + σ₀)) c₀‖)
        (𝓝 (r₀, σ₀)) (𝓝 0) := by
      have ht := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_P_sub c₀ (-(r₀ + σ₀)))
      have hlin : Continuous (fun p : ℝ × ℝ => -(p.1 + p.2)) := by fun_prop
      exact ht.comp hlin.continuousAt.tendsto
    have hfinal : ∀ᶠ p : ℝ × ℝ in 𝓝 (r₀, σ₀),
        ‖K_vec p.1 p.2 - K_vec r₀ σ₀‖ ≤
          (if hp : p.1 ∈ Ioo (-radius) radius then
            ‖cubicLp (by rw [h3Sq_P]; exact hu_h3 p.1 hp : h3Sq (P p.2 (u p.1)) < ⊤) - c₀‖
          else 0) + ‖P (-(p.1 + p.2)) c₀ - P (-(r₀ + σ₀)) c₀‖ := by
      filter_upwards [hopen] with p ⟨hp1, _⟩
      simp only [K_vec, dif_pos hp1, dif_pos hr₀]
      have hsplit : P (-(p.1 + p.2)) (cubicLp (f := P p.2 (u p.1)) (by rw [h3Sq_P]; exact hu_h3 p.1 hp1)) -
            P (-(r₀ + σ₀)) c₀ =
          P (-(p.1 + p.2)) (cubicLp (f := P p.2 (u p.1)) (by rw [h3Sq_P]; exact hu_h3 p.1 hp1) - c₀) +
            (P (-(p.1 + p.2)) c₀ - P (-(r₀ + σ₀)) c₀) := by
        change Pₗᵢ (-(p.1 + p.2)) _ - P (-(r₀ + σ₀)) c₀ =
          Pₗᵢ (-(p.1 + p.2)) _ + (Pₗᵢ (-(p.1 + p.2)) c₀ - P (-(r₀ + σ₀)) c₀)
        rw [(Pₗᵢ _).map_sub]; abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_P]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hfinal
      (by simpa using hstepB.add hstepC)
  -- Define M(r) = ∫ σ in 0..1, K_vec r σ
  let M : ℝ → H := fun r => ∫ σ in (0 : ℝ)..1, K_vec r σ
  -- Show M is continuous on Ioo (-radius) radius
  have hM_cont : ContinuousOn M (Ioo (-radius) radius) := by
    intro r₀ hr₀
    rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hr₀)]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo r₀ hr₀
    set δ2 := δ / 2
    have hδ2_pos : 0 < δ2 := by positivity
    have hbox_sub : Icc (r₀ - δ2) (r₀ + δ2) ×ˢ Icc (0 : ℝ) 1 ⊆ Ioo (-radius) radius ×ˢ univ := by
      intro ⟨r, σ⟩ ⟨⟨h1, h2⟩, _⟩
      dsimp only [δ2] at h1 h2 ⊢
      refine ⟨hδ_sub ?_, trivial⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -δ < r - r₀ ∧ r - r₀ < δ
      constructor <;> linarith
    have hK_box : ContinuousOn (fun p : ℝ × ℝ => K_vec p.1 p.2)
        (Icc (r₀ - δ2) (r₀ + δ2) ×ˢ Icc (0 : ℝ) 1) := hK_cont.mono hbox_sub
    have hK_bdd : ∃ B : ℝ, ∀ p ∈ Icc (r₀ - δ2) (r₀ + δ2) ×ˢ Icc (0 : ℝ) 1, ‖K_vec p.1 p.2‖ ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_box
      exact ⟨B, hB⟩
    obtain ⟨B, hB⟩ := hK_bdd
    have hnhds : Icc (r₀ - δ2) (r₀ + δ2) ∈ 𝓝 r₀ :=
      Icc_mem_nhds (by linarith) (by linarith)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hnhds] with r hr
      have hc : ContinuousOn (fun σ => K_vec r σ) (Icc 0 1) :=
        hK_box.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun σ hσ => ⟨hr, hσ⟩)
      exact hc.aestronglyMeasurable measurableSet_Icc |>.mono_set
        (by rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self)
    · filter_upwards [hnhds] with r hr
      filter_upwards with σ hσ
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hσ
      exact hB (r, σ) ⟨hr, Ioc_subset_Icc_self hσ⟩
    · filter_upwards with σ hσ
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hσ
      have hcat := hK_cont (r₀, σ) ⟨hr₀, trivial⟩
      have hopen : Ioo (-radius) radius ×ˢ (univ : Set ℝ) ∈ 𝓝 (r₀, σ) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr₀, trivial⟩
      rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr hopen] at hcat
      exact hcat.comp (continuous_id.prodMk continuous_const).continuousAt.tendsto
  -- Show strong L² Duhamel identity on Ioo (-radius) radius: P (-s) (u s) = u₀ + I • ∫ r in 0..s, M r
  let U : ℝ → H := fun s => u₀ + Complex.I • ∫ r in (0 : ℝ)..s, M r
  have hU_eq : ∀ s ∈ Ioo (-radius) radius, P (-s) (u s) = U s := by
    intro s hs
    -- It suffices to show inner ℂ (test.toLp 2 volume) (u s) = inner ℂ (test.toLp 2 volume) (P s (U s)) for all Schwartz test
    have hinner_eq : ∀ test : 𝓢(E, ℂ), ⟪test.toLp 2 volume, u s⟫ = ⟪test.toLp 2 volume, P s (U s)⟫ := by
      intro test
      obtain ⟨_, _, hdu⟩ := hduhamel s hs test
      rw [hdu]
      have h1 : P (1 * s) u₀ = P s u₀ := by rw [one_mul]
      rw [h1]
      have hU_expand : P s (U s) = P s u₀ + Complex.I • P s (∫ r in (0 : ℝ)..s, M r) := by
        dsimp [U]
        change Pₗᵢ s _ = Pₗᵢ s _ + Complex.I • Pₗᵢ s _
        rw [(Pₗᵢ s).map_add, (Pₗᵢ s).map_smul]
      rw [hU_expand, inner_add_right, inner_smul_right]
      congr 2
      -- Match ∫ r in 0..s, average r = ⟪test.toLp 2 volume, P s (∫ r in 0..s, M r)⟫
      rw [show ⟪test.toLp 2 volume, P s (∫ r in (0 : ℝ)..s, M r)⟫ =
          ⟪P (-s) (test.toLp 2 volume), ∫ r in (0 : ℝ)..s, M r⟫ by
        rw [inner_P_left, neg_neg] ]
      have hM_int : IntervalIntegrable M volume 0 s := by
        have hsub : uIcc (0 : ℝ) s ⊆ Ioo (-radius) radius := by
          intro r hr
          rw [mem_uIcc] at hr
          rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hs.1, hs.2]
        exact (hM_cont.mono hsub).intervalIntegrable
      change (∫ r in (0 : ℝ)..s, ∫ σ in (0 : ℝ)..1, ∫ x : E,
          OMA.S_arxiv_2510_11887.nonlinearIntegrand P 2 1 u test s r σ x) =
        innerSL ℂ (P (-s) (test.toLp 2 volume)) (∫ r in (0 : ℝ)..s, M r)
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℂ (P (-s) (test.toLp 2 volume))) hM_int]
      apply intervalIntegral.integral_congr
      intro r hr
      have hr_in : r ∈ Ioo (-radius) radius := by
        rw [mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hs.1, hs.2]
      have hK_int : IntervalIntegrable (fun σ => K_vec r σ) volume 0 1 := by
        have hc : ContinuousOn (fun σ => K_vec r σ) (uIcc 0 1) :=
          hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun σ _ => ⟨hr_in, trivial⟩)
        exact hc.intervalIntegrable
      change (∫ σ in (0 : ℝ)..1, ∫ x : E,
          OMA.S_arxiv_2510_11887.nonlinearIntegrand P 2 1 u test s r σ x) =
        innerSL ℂ (P (-s) (test.toLp 2 volume)) (∫ σ in (0 : ℝ)..1, K_vec r σ)
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℂ (P (-s) (test.toLp 2 volume))) hK_int]
      apply intervalIntegral.integral_congr
      intro σ _
      change (∫ x : E, ((‖P σ (u r) x‖ ^ 2 : ℝ) : ℂ) * P σ (u r) x *
          star (P (σ - 1 * (s - r)) (test.toLp 2 volume) x)) =
        ⟪P (-s) (test.toLp 2 volume), K_vec r σ⟫
      have hK_val : K_vec r σ = P (-(r + σ)) (cubicLp (f := P σ (u r)) (by rw [h3Sq_P]; exact hu_h3 r hr_in)) := by
        dsimp only [K_vec]; rw [dif_pos hr_in]
      rw [hK_val, ← inner_P_left, ← P_add]
      have htime : r + σ + -s = σ - 1 * (s - r) := by ring
      rw [htime, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coeFn_cubicLp (by rw [h3Sq_P]; exact hu_h3 r hr_in : h3Sq (P σ (u r)) < ⊤)] with x hx
      rw [hx, RCLike.inner_apply]
      rfl
    have hdiff_zero : u s - P s (U s) = 0 := by
      have horth : ∀ f : H, ⟪f, u s - P s (U s)⟫ = 0 := by
        have hdense := (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)))
        intro f
        refine DenseRange.induction_on hdense f ?_ ?_
        · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
        · intro test
          rw [SchwartzMap.toLpCLM_apply, inner_sub_right, hinner_eq test, sub_self]
      have h0 := horth (u s - P s (U s))
      exact inner_self_eq_zero.mp h0
    have hus : u s = P s (U s) := sub_eq_zero.mp hdiff_zero
    rw [hus, ← P_add, neg_add_cancel, P_zero]
  -- Differentiate s ↦ ‖U s‖² on Ioo (-radius) radius
  have hderiv_sq : ∀ s ∈ Ioo (-radius) radius, HasDerivAt (fun r => ‖U r‖ ^ 2) 0 s := by
    intro s hs
    have hM_int : ∀ x ∈ Ioo (-radius) radius, IntervalIntegrable M volume 0 x := by
      intro x hx
      have hsub : uIcc (0 : ℝ) x ⊆ Ioo (-radius) radius := by
        intro r hr
        rw [mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hx.1, hx.2]
      exact (hM_cont.mono hsub).intervalIntegrable
    have hU_deriv : HasDerivAt U (Complex.I • M s) s := by
      have hint_deriv : HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, M r) (M s) s := by
        apply intervalIntegral.integral_hasDerivAt_right (hM_int s hs)
        · exact hM_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs
        · exact hM_cont.continuousAt (isOpen_Ioo.mem_nhds hs)
      have hsm := hint_deriv.const_smul Complex.I
      have hadd := (hasDerivAt_const s u₀).add hsm
      rw [zero_add] at hadd
      exact hadd
    have hnsq := hU_deriv.norm_sq
    -- Show 2 * inner ℝ (U s) (Complex.I • M s) = 0
    have hzero : 2 * inner ℝ (U s) (Complex.I • M s) = 0 := by
      have hreal_inner : inner ℝ (U s) (Complex.I • M s) = (⟪U s, Complex.I • M s⟫).re := by
        rw [L2.inner_def, L2.inner_def]
        change (∫ x : E, inner ℝ ((U s) x) ((Complex.I • M s) x)) =
          Complex.reCLM (∫ x : E, inner ℂ ((U s) x) ((Complex.I • M s) x))
        rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (U s) (Complex.I • M s))]
        rfl
      rw [hreal_inner, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      -- Show (⟪U s, M s⟫).im = 0
      have him : (⟪U s, M s⟫).im = 0 := by
        have hK_int : IntervalIntegrable (fun σ => K_vec s σ) volume 0 1 := by
          have hc : ContinuousOn (fun σ => K_vec s σ) (uIcc 0 1) :=
            hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun σ _ => ⟨hs, trivial⟩)
          exact hc.intervalIntegrable
        have hpull : ⟪U s, M s⟫ = ∫ σ in (0 : ℝ)..1, ⟪U s, K_vec s σ⟫ := by
          exact (ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℂ (U s)) hK_int).symm
        rw [hpull]
        have hre_pt : ∀ σ : ℝ, (⟪U s, K_vec s σ⟫).im = 0 := by
          intro σ
          rw [← hU_eq s hs]
          have hK_val : K_vec s σ = P (-(s + σ)) (cubicLp (f := P σ (u s)) (by rw [h3Sq_P]; exact hu_h3 s hs)) := by
            dsimp only [K_vec]; rw [dif_pos hs]
          rw [hK_val, ← inner_P_left, ← P_add]
          have htime : s + σ + -s = σ := by ring
          rw [htime, L2.inner_def]
          have hae_eq : (fun x : E => inner ℂ (P σ (u s) x)
              ((cubicLp (f := P σ (u s)) (by rw [h3Sq_P]; exact hu_h3 s hs : h3Sq (P σ (u s)) < ⊤)) x)) =ᵐ[volume]
              fun x : E => (((‖P σ (u s) x‖ ^ 4 : ℝ) : ℂ)) := by
            filter_upwards [coeFn_cubicLp (by rw [h3Sq_P]; exact hu_h3 s hs : h3Sq (P σ (u s)) < ⊤)] with x hx
            rw [hx, RCLike.inner_apply, mul_assoc]
            have hconj : P σ (u s) x * (starRingEnd ℂ) (P σ (u s) x) = ((‖P σ (u s) x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hconj]
            push_cast; ring
          have hint_real : Integrable (fun x : E => (((‖P σ (u s) x‖ ^ 4 : ℝ) : ℂ))) volume :=
            (L2.integrable_inner (P σ (u s))
              (cubicLp (f := P σ (u s)) (by rw [h3Sq_P]; exact hu_h3 s hs))).congr hae_eq
          rw [integral_congr_ae hae_eq]
          change Complex.imCLM (∫ x : E, (((‖P σ (u s) x‖ ^ 4 : ℝ) : ℂ))) = 0
          rw [← Complex.imCLM.integral_comp_comm hint_real]
          change ∫ x : E, (((‖P σ (u s) x‖ ^ 4 : ℝ) : ℂ)).im = 0
          simp_rw [Complex.ofReal_im]
          simp
        have h_im_int : (∫ σ in (0 : ℝ)..1, ⟪U s, K_vec s σ⟫).im =
            ∫ σ in (0 : ℝ)..1, (⟪U s, K_vec s σ⟫).im := by
          have hcont_in : ContinuousOn (fun σ => ⟪U s, K_vec s σ⟫) (uIcc 0 1) :=
            (innerSL ℂ (U s)).continuous.comp_continuousOn
              (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun σ _ => ⟨hs, trivial⟩))
          exact (Complex.imCLM.intervalIntegral_comp_comm hcont_in.intervalIntegrable).symm
        rw [h_im_int]
        simp [hre_pt]
      linarith
    rwa [hzero] at hnsq
  -- Constant on Ioo (-radius) radius
  intro t ht
  have hconst : ‖U t‖ ^ 2 = ‖U 0‖ ^ 2 := by
    have h0_mem : (0 : ℝ) ∈ Ioo (-radius) radius := ⟨by linarith, hradius⟩
    exact (convex_Ioo (-radius) radius).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv_sq s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hderiv_sq s hs).hasFDerivAt.fderiv]
        simp)
      ht h0_mem
  have hUt : ‖U t‖ = ‖u t‖ := by rw [← hU_eq t ht, norm_P]
  have hU0 : ‖U 0‖ = ‖u₀‖ := by
    rw [← hU_eq 0 ⟨by linarith, hradius⟩, neg_zero, P_zero, hu0]
  rw [hUt, hU0] at hconst
  nlinarith [norm_nonneg (u t), norm_nonneg u₀]

end

end OMA.P_arxiv_2510_11887

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_11887.main) := by
  intro hmain
  have h8 : 0 < (8 : ℕ) := by decide
  have h2 : 2 ≤ (2 : ℕ) := by decide
  have heven : Even (2 : ℕ) := ⟨1, rfl⟩
  have hγ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hs : (0 : ℝ) < (8 : ℕ) / 2 - 4 / (2 : ℕ) := by norm_num
  have hε : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨radius, t, u₀, u, hrad, ht, _, _, hsol, hlt0, hlt1⟩ :=
    hmain 8 2 h8 h2 heven 1 0 hγ hs OMA.P_arxiv_2510_11887.P
      OMA.P_arxiv_2510_11887.isSchrodingerGroup_P 1 hε
  have hmass := OMA.P_arxiv_2510_11887.mass_conservation hrad hsol t ht
  rw [OMA.P_arxiv_2510_11887.homogeneousSobolevNormSq_zero] at hlt0 hlt1
  rw [hmass] at hlt1
  norm_num at hlt0 hlt1
  exact lt_asymm hlt0 hlt1
