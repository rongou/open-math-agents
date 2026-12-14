import OMAStatements.S_mo_255436
import Mathlib

/-!
Pointwise, `(x - clip x t)^2 = max (x - t) 0 ^ 2 + max (-x - t) 0 ^ 2`. For the standard Gaussian,
`E[max (Z - τ) 0 ^ 2] = (1 + τ^2) Q(τ) - τ φ(τ)`, from `(z - τ)^2 φ = F' + (1 + τ^2) φ` with
`F z = (2τ - z) φ z` and the improper fundamental theorem of calculus on `(τ, ∞)`. Scaling by
`s = √v` and the symmetry `Z ↦ -Z` give `E[(X - clip X t)^2] = clippingRMS s t ^ 2`.
Then `c - α = -(E[(X - cX) Y] + E[cX (Y - cY)])`, and Cauchy-Schwarz (from the discriminant of
`λ ↦ E[(λ f - g)^2]`) together with `E[cX^2] ≤ E[X^2] = v1` gives the bound. The bound
`|c| ≤ t^2` comes from `|clip x t| ≤ t`.
-/

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_255436 in
theorem OMA.solution : type_of% @OMA.S_mo_255436.main := by
  intro mu v1 v2 alpha t hmu ht h1 h2 hα
  dsimp only
  -- pointwise facts about clip
  have P3 : ∀ y : ℝ, |clip y t| ≤ t := fun y =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hsplit : ∀ x : ℝ, (x - clip x t) ^ 2 = max (x - t) 0 ^ 2 + max (-x - t) 0 ^ 2 := by
    intro x
    simp only [clip]
    by_cases hx1 : t ≤ x
    · rw [min_eq_right hx1, max_eq_right (by linarith : -t ≤ t),
        max_eq_left (by linarith : (0:ℝ) ≤ x - t), max_eq_right (by linarith : -x - t ≤ 0)]
      ring
    · by_cases hx2 : x ≤ -t
      · rw [min_eq_left (by linarith), max_eq_left hx2, max_eq_right (by linarith : x - t ≤ 0),
          max_eq_left (by linarith : (0:ℝ) ≤ -x - t)]
        ring
      · rw [min_eq_left (by linarith), max_eq_right (by linarith : -t ≤ x),
          max_eq_right (by linarith : x - t ≤ 0), max_eq_right (by linarith : -x - t ≤ 0)]
        ring
  have P1 : ∀ y : ℝ, (y - clip y t) ^ 2 ≤ y ^ 2 := by
    intro y
    rw [hsplit]
    by_cases hx1 : t ≤ y
    · rw [max_eq_right (by linarith : -y - t ≤ 0)]
      rw [max_eq_left (by linarith : (0:ℝ) ≤ y - t)]
      nlinarith
    · rw [max_eq_right (by linarith : y - t ≤ 0)]
      by_cases hx2 : y ≤ -t
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ -y - t)]
        nlinarith
      · rw [max_eq_right (by linarith : -y - t ≤ 0)]
        nlinarith
  have P2 : ∀ y : ℝ, clip y t ^ 2 ≤ y ^ 2 := by
    intro y
    simp only [clip]
    by_cases hx1 : t ≤ y
    · rw [min_eq_right hx1, max_eq_right (by linarith : -t ≤ t)]
      nlinarith
    · by_cases hx2 : y ≤ -t
      · rw [min_eq_left (by linarith), max_eq_left hx2]
        nlinarith
      · rw [min_eq_left (by linarith), max_eq_right (by linarith : -t ≤ y)]
  have hclip : Continuous (fun y : ℝ => clip y t) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hcf : Continuous (fun y : ℝ => (y - clip y t) ^ 2) := (continuous_id.sub hclip).pow 2
  -- Gaussian moments
  have gI : ∀ v : NNReal, Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v) := fun v =>
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have gIf : ∀ v : NNReal, Integrable (fun y : ℝ => (y - clip y t) ^ 2) (gaussianReal 0 v) :=
    fun v => (gI v).mono' hcf.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P1 y)
  have gIc : ∀ v : NNReal, Integrable (fun y : ℝ => clip y t ^ 2) (gaussianReal 0 v) :=
    fun v => (gI v).mono' (hclip.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P2 y)
  have hV : ∀ v : NNReal, ∫ y, y ^ 2 ∂gaussianReal 0 v = v := by
    intro v
    have := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at this
    simpa [integral_id_gaussianReal] using this
  -- the standard Gaussian computation
  have hφ : ∀ z : ℝ, gaussianPDFReal 0 1 z = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * z ^ 2) := by
    intro z
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  have I0 : Integrable (fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
  have I1 : Integrable (fun z : ℝ => z * Real.exp (-(1 / 2) * z ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  have I2 : Integrable (fun z : ℝ => z ^ 2 * Real.exp (-(1 / 2) * z ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Real.rpow_two]
  have T0 : Tendsto (fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) (by norm_num) 0).mono_left
      atTop_le_cocompact
    simpa using this
  have T1 : Tendsto (fun z : ℝ => z * Real.exp (-(1 / 2) * z ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) (by norm_num) 1).mono_left
      atTop_le_cocompact
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with z hz
    rw [Real.rpow_one, abs_of_nonneg hz]
  have hK : ∀ τ : ℝ, ∫ z, max (z - τ) 0 ^ 2 ∂gaussianReal 0 1
      = (1 + τ ^ 2) * tail τ - τ * gaussianPDFReal 0 1 τ := by
    intro τ
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hind : (fun z => gaussianPDFReal 0 1 z • max (z - τ) 0 ^ 2)
        = Set.indicator (Set.Ioi τ) (fun z => (z - τ) ^ 2 * gaussianPDFReal 0 1 z) := by
      funext z
      by_cases hz : τ < z
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz), max_eq_left (by linarith), smul_eq_mul,
          mul_comm]
      · rw [Set.indicator_of_notMem (fun h => hz (Set.mem_Ioi.mp h)), max_eq_right (by linarith),
          smul_eq_mul]
        ring
    rw [hind, integral_indicator measurableSet_Ioi]
    have IF' : Integrable (fun z => (z ^ 2 - 2 * τ * z - 1) * gaussianPDFReal 0 1 z) := by
      have : (fun z => (z ^ 2 - 2 * τ * z - 1) * gaussianPDFReal 0 1 z)
          = fun z => (√(2 * Real.pi))⁻¹ * (z ^ 2 * Real.exp (-(1 / 2) * z ^ 2))
            - (2 * τ * (√(2 * Real.pi))⁻¹) * (z * Real.exp (-(1 / 2) * z ^ 2))
            - (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * z ^ 2) := by
        funext z
        rw [hφ]
        ring
      rw [this]
      exact ((I2.const_mul _).sub (I1.const_mul _)).sub (I0.const_mul _)
    have hFeq : (fun z => (2 * τ - z) * gaussianPDFReal 0 1 z)
        = fun z => (2 * τ - z) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * z ^ 2)) := by
      funext z
      rw [hφ]
    have hder : ∀ z ∈ Set.Ici τ, HasDerivAt (fun z => (2 * τ - z) * gaussianPDFReal 0 1 z)
        ((z ^ 2 - 2 * τ * z - 1) * gaussianPDFReal 0 1 z) z := by
      intro z _
      rw [hFeq, hφ]
      have e1 : HasDerivAt (fun z : ℝ => -(1 / 2) * z ^ 2) (-(1 / 2) * (2 * z)) z := by
        have := (hasDerivAt_pow 2 z).const_mul (-(1 / 2) : ℝ)
        exact this.congr_deriv (by norm_num)
      have e3 := ((hasDerivAt_id' z).const_sub (2 * τ)).mul
        (e1.exp.const_mul (√(2 * Real.pi))⁻¹)
      exact e3.congr_deriv (by ring)
    have hT : Tendsto (fun z => (2 * τ - z) * gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
      have e : (fun z => (2 * τ - z) * gaussianPDFReal 0 1 z)
          = fun z => (√(2 * Real.pi))⁻¹ * (2 * τ * Real.exp (-(1 / 2) * z ^ 2)
            - z * Real.exp (-(1 / 2) * z ^ 2)) := by
        funext z
        rw [hφ]
        ring
      have := ((T0.const_mul (2 * τ)).sub T1).const_mul (√(2 * Real.pi))⁻¹
      rw [show ((√(2 * Real.pi))⁻¹ * (2 * τ * 0 - 0) : ℝ) = 0 by ring] at this
      rw [e]
      exact this
    have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hder IF'.integrableOn hT
    have htail : ∫ z in Set.Ioi τ, gaussianPDFReal 0 1 z = tail τ := by
      rw [tail, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioi (fun z _ => gaussianPDFReal_nonneg 0 1 z))]
    have e : (fun z => (z - τ) ^ 2 * gaussianPDFReal 0 1 z)
        = fun z => (z ^ 2 - 2 * τ * z - 1) * gaussianPDFReal 0 1 z
          + (1 + τ ^ 2) * gaussianPDFReal 0 1 z := by
      funext z
      ring
    rw [e, integral_add IF'.integrableOn ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _),
      integral_const_mul, hFTC, htail]
    ring
  -- integrability of the positive part squared under the standard Gaussian
  have hKI : ∀ τ : ℝ, Integrable (fun z : ℝ => max (z - τ) 0 ^ 2) (gaussianReal 0 1) := by
    intro τ
    refine (((gI 1).const_mul 2).add (integrable_const (2 * τ ^ 2))).mono'
      ((continuous_id.sub continuous_const).max continuous_const |>.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show max (z - τ) 0 ^ 2 ≤ 2 * z ^ 2 + 2 * τ ^ 2
    rcases le_total (z - τ) 0 with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg z, sq_nonneg τ]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (z + τ)]
  have hKneg : ∀ τ : ℝ, ∫ z, max (-z - τ) 0 ^ 2 ∂gaussianReal 0 1
      = ∫ z, max (z - τ) 0 ^ 2 ∂gaussianReal 0 1 := by
    intro τ
    have := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => -x)
      (f := fun z : ℝ => max (z - τ) 0 ^ 2) measurable_neg.aemeasurable
      ((continuous_id.sub continuous_const).max continuous_const |>.pow 2).aestronglyMeasurable
    rw [gaussianReal_map_neg, neg_zero] at this
    exact this.symm
  -- the clipping error for a centred Gaussian of variance v
  have hE : ∀ v : NNReal, v ≠ 0 → ∫ y, (y - clip y t) ^ 2 ∂gaussianReal 0 v
      = 2 * ((√(v : ℝ) ^ 2 + t ^ 2) * tail (t / √(v : ℝ))
        - √(v : ℝ) * t * gaussianPDFReal 0 1 (t / √(v : ℝ))) := by
    intro v hv
    have hs : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    have hmap : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.eq
      simp only [NNReal.coe_mk, mul_one]
      exact Real.sq_sqrt (NNReal.coe_nonneg v)
    rw [← hmap, integral_map (by fun_prop) hcf.aestronglyMeasurable]
    have hmx : ∀ a : ℝ, max (√(v : ℝ) * a) 0 = √(v : ℝ) * max a 0 := by
      intro a
      rcases le_total a 0 with h | h
      · rw [max_eq_right h, max_eq_right (by nlinarith), mul_zero]
      · rw [max_eq_left h, max_eq_left (by nlinarith)]
    have hτ : √(v : ℝ) * (t / √(v : ℝ)) = t := mul_div_cancel₀ t hs.ne'
    have hpt : (fun z => (√(v : ℝ) * z - clip (√(v : ℝ) * z) t) ^ 2)
        = fun z => √(v : ℝ) ^ 2 * max (z - t / √(v : ℝ)) 0 ^ 2
          + √(v : ℝ) ^ 2 * max (-z - t / √(v : ℝ)) 0 ^ 2 := by
      funext z
      have e1 : √(v : ℝ) * z - t = √(v : ℝ) * (z - t / √(v : ℝ)) := by rw [mul_sub, hτ]
      have e2 : -(√(v : ℝ) * z) - t = √(v : ℝ) * (-z - t / √(v : ℝ)) := by
        rw [mul_sub, hτ, mul_neg]
      rw [hsplit, e1, e2, hmx, hmx]
      ring
    have hKI' : Integrable (fun z : ℝ => max (-z - t / √(v : ℝ)) 0 ^ 2) (gaussianReal 0 1) := by
      refine (((gI 1).const_mul 2).add (integrable_const (2 * (t / √(v : ℝ)) ^ 2))).mono'
        ((continuous_neg.sub continuous_const).max continuous_const |>.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      show max (-z - t / √(v : ℝ)) 0 ^ 2 ≤ 2 * z ^ 2 + 2 * (t / √(v : ℝ)) ^ 2
      rcases le_total (-z - t / √(v : ℝ)) 0 with h | h
      · rw [max_eq_right h]
        nlinarith [sq_nonneg z, sq_nonneg (t / √(v : ℝ))]
      · rw [max_eq_left h]
        nlinarith [sq_nonneg (z - t / √(v : ℝ))]
    rw [hpt, integral_add ((hKI _).const_mul _) (hKI'.const_mul _), integral_const_mul,
      integral_const_mul, hKneg, hK]
    linear_combination (2 * tail (t / √(v : ℝ)) * (√(v : ℝ) * (t / √(v : ℝ)) + t)
      - 2 * gaussianPDFReal 0 1 (t / √(v : ℝ)) * √(v : ℝ)) * hτ
  have hR : ∀ v : NNReal, √(∫ y, (y - clip y t) ^ 2 ∂gaussianReal 0 v) = clippingRMS √(v : ℝ) t := by
    intro v
    by_cases hv : v = 0
    · subst hv
      rw [gaussianReal_zero_var, integral_dirac]
      simp [clippingRMS, clip, ht]
    · have hs : √(v : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
      rw [clippingRMS, if_neg hs, hE v hv]
  -- transfer to mu
  have pull1 : ∀ g : ℝ → ℝ, Continuous g → ∫ x, g x.1 ∂mu = ∫ y, g y ∂gaussianReal 0 v1 := by
    intro g hg
    rw [← h1, integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  have pull2 : ∀ g : ℝ → ℝ, Continuous g → ∫ x, g x.2 ∂mu = ∫ y, g y ∂gaussianReal 0 v2 := by
    intro g hg
    rw [← h2, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  have pullI1 : ∀ g : ℝ → ℝ, Continuous g → Integrable g (gaussianReal 0 v1) →
      Integrable (fun x : ℝ × ℝ => g x.1) mu := by
    intro g hg hi
    rw [← h1] at hi
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).mp hi
  have pullI2 : ∀ g : ℝ → ℝ, Continuous g → Integrable g (gaussianReal 0 v2) →
      Integrable (fun x : ℝ × ℝ => g x.2) mu := by
    intro g hg hi
    rw [← h2] at hi
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable).mp hi
  have prodI : ∀ f g : ℝ × ℝ → ℝ, Continuous f → Continuous g →
      Integrable (fun x => f x ^ 2) mu → Integrable (fun x => g x ^ 2) mu →
      Integrable (fun x => f x * g x) mu := by
    intro f g hf hg i1 i2
    refine (i1.add i2).mono' (hf.mul hg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    show |f x| * |g x| ≤ f x ^ 2 + g x ^ 2
    nlinarith [abs_nonneg (f x), abs_nonneg (g x), sq_abs (f x), sq_abs (g x),
      mul_self_nonneg (|f x| - |g x|)]
  have CS : ∀ f g : ℝ × ℝ → ℝ, Integrable (fun x => f x ^ 2) mu →
      Integrable (fun x => g x ^ 2) mu → Integrable (fun x => f x * g x) mu →
      |∫ x, f x * g x ∂mu| ≤ √(∫ x, f x ^ 2 ∂mu) * √(∫ x, g x ^ 2 ∂mu) := by
    intro f g hf hg hfg
    have hq : ∀ l : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂mu) * (l * l) + (-2 * ∫ x, f x * g x ∂mu) * l
        + ∫ x, g x ^ 2 ∂mu := by
      intro l
      have e : (fun x => (l * f x - g x) ^ 2)
          = fun x => (l * l) * f x ^ 2 + (-2 * l) * (f x * g x) + g x ^ 2 := by
        funext x
        ring
      have := integral_nonneg (μ := mu) (f := fun x => (l * f x - g x) ^ 2)
        (fun x => sq_nonneg _)
      rw [e] at this
      have q1 : ∫ x, (l * l * f x ^ 2 + -2 * l * (f x * g x) + g x ^ 2) ∂mu
          = ∫ x, (l * l * f x ^ 2 + -2 * l * (f x * g x)) ∂mu + ∫ x, g x ^ 2 ∂mu :=
        integral_add ((hf.const_mul _).add (hfg.const_mul _)) hg
      have q2 : ∫ x, (l * l * f x ^ 2 + -2 * l * (f x * g x)) ∂mu
          = ∫ x, l * l * f x ^ 2 ∂mu + ∫ x, -2 * l * (f x * g x) ∂mu :=
        integral_add (hf.const_mul _) (hfg.const_mul _)
      have q3 : ∫ x, l * l * f x ^ 2 ∂mu = l * l * ∫ x, f x ^ 2 ∂mu := integral_const_mul _ _
      have q4 : ∫ x, -2 * l * (f x * g x) ∂mu = -2 * l * ∫ x, f x * g x ∂mu :=
        integral_const_mul _ _
      rw [q1, q2, q3, q4] at this
      linarith
    have hd := discrim_le_zero hq
    rw [discrim] at hd
    rw [← Real.sqrt_mul (integral_nonneg (μ := mu) (f := fun x => f x ^ 2)
      (fun x => sq_nonneg _))]
    apply Real.abs_le_sqrt
    nlinarith
  -- square integrability under mu
  have hx1 : Integrable (fun x : ℝ × ℝ => x.1 ^ 2) mu := pullI1 _ (continuous_pow 2) (gI v1)
  have hx2 : Integrable (fun x : ℝ × ℝ => x.2 ^ 2) mu := pullI2 _ (continuous_pow 2) (gI v2)
  have hf1 : Integrable (fun x : ℝ × ℝ => (x.1 - clip x.1 t) ^ 2) mu := pullI1 _ hcf (gIf v1)
  have hf2 : Integrable (fun x : ℝ × ℝ => (x.2 - clip x.2 t) ^ 2) mu := pullI2 _ hcf (gIf v2)
  have hc1 : Integrable (fun x : ℝ × ℝ => clip x.1 t ^ 2) mu := pullI1 _ (hclip.pow 2) (gIc v1)
  have hc2 : Integrable (fun x : ℝ × ℝ => clip x.2 t ^ 2) mu := pullI2 _ (hclip.pow 2) (gIc v2)
  have cc1 : Continuous (fun x : ℝ × ℝ => clip x.1 t) := hclip.comp continuous_fst
  have cc2 : Continuous (fun x : ℝ × ℝ => clip x.2 t) := hclip.comp continuous_snd
  have cf1 : Continuous (fun x : ℝ × ℝ => x.1 - clip x.1 t) := continuous_fst.sub cc1
  have cf2 : Continuous (fun x : ℝ × ℝ => x.2 - clip x.2 t) := continuous_snd.sub cc2
  have Ia := prodI _ _ cf1 continuous_snd hf1 hx2
  have Ib := prodI _ _ cc1 cf2 hc1 hf2
  have Ixy := prodI _ _ continuous_fst continuous_snd hx1 hx2
  have Icc := prodI _ _ cc1 cc2 hc1 hc2
  refine ⟨?_, ?_⟩
  · have := norm_integral_le_of_norm_le_const (μ := mu) (C := t ^ 2)
      (f := fun x : ℝ × ℝ => clip x.1 t * clip x.2 t) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (P3 _) (P3 _) (abs_nonneg _) ht)
    simpa using this
  · have hdec : ∫ x, clip x.1 t * clip x.2 t ∂mu - alpha
        = -(∫ x, (x.1 - clip x.1 t) * x.2 ∂mu + ∫ x, clip x.1 t * (x.2 - clip x.2 t) ∂mu) := by
      rw [← integral_add Ia Ib]
      have e : (fun x : ℝ × ℝ => (x.1 - clip x.1 t) * x.2 + clip x.1 t * (x.2 - clip x.2 t))
          = fun x => x.1 * x.2 - clip x.1 t * clip x.2 t := by
        funext x
        ring
      rw [e, integral_sub Ixy Icc, hα]
      ring
    have cs1 := CS (fun x => x.1 - clip x.1 t) (fun x => x.2) hf1 hx2 Ia
    have cs2 := CS (fun x => clip x.1 t) (fun x => x.2 - clip x.2 t) hc1 hf2 Ib
    beta_reduce at cs1 cs2
    have A1 : ∫ x, (x.1 - clip x.1 t) ^ 2 ∂mu = ∫ y, (y - clip y t) ^ 2 ∂gaussianReal 0 v1 :=
      pull1 (fun y => (y - clip y t) ^ 2) hcf
    have A2 : ∫ x, (x.2 - clip x.2 t) ^ 2 ∂mu = ∫ y, (y - clip y t) ^ 2 ∂gaussianReal 0 v2 :=
      pull2 (fun y => (y - clip y t) ^ 2) hcf
    have B2 : ∫ x, x.2 ^ 2 ∂mu = v2 := by
      rw [pull2 (fun y => y ^ 2) (continuous_pow 2), hV]
    have C1 : √(∫ x, clip x.1 t ^ 2 ∂mu) ≤ √(v1 : ℝ) := by
      apply Real.sqrt_le_sqrt
      rw [pull1 (fun y => clip y t ^ 2) (hclip.pow 2), ← hV v1]
      exact integral_mono (gIc v1) (gI v1) P2
    have hmul := mul_le_mul_of_nonneg_right C1
      (Real.sqrt_nonneg (∫ x, (x.2 - clip x.2 t) ^ 2 ∂mu))
    rw [A1, hR, B2] at cs1
    rw [A2, hR] at cs2 hmul
    rw [hdec, abs_neg]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add cs1 cs2
      _ ≤ _ := by linarith
