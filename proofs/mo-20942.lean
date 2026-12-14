import OMAStatements.S_mo_20942

/- References:
David Shor, Brownian Bridge under observational error, MathOverflow (2010), https://mathoverflow.net/questions/20942
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_20942

namespace BrownianBridge

theorem pdf_mul (m z y : ℝ) (p q : ℝ≥0) (hp : p ≠ 0) (hq : q ≠ 0) :
    gaussianPDFReal m p z * gaussianPDFReal z q y =
      gaussianPDFReal m (p + q) y *
        gaussianPDFReal (condMean p q m y) (OMA.S_mo_20942.condVar p q) z := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast pos_of_ne_zero hp
  have hq' : 0 < (q : ℝ) := by exact_mod_cast pos_of_ne_zero hq
  have hs : (p : ℝ) + q ≠ 0 := by positivity
  have hn : 2 * Real.pi * (p : ℝ) * (2 * Real.pi * q) =
      (2 * Real.pi * ((p : ℝ) + q)) *
        (2 * Real.pi * ((p : ℝ) * q / ((p : ℝ) + q))) := by
    field_simp
  have he : -(z - m)^2 / (2 * (p : ℝ)) + -(y - z)^2 / (2 * (q : ℝ)) =
      -(y - m)^2 / (2 * ((p : ℝ) + q)) +
        -(z - condMean p q m y)^2 / (2 * ((p : ℝ) * q / ((p : ℝ) + q))) := by
    unfold condMean
    field_simp
    ring
  simp only [gaussianPDFReal, OMA.S_mo_20942.condVar, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add]
  rw [mul_mul_mul_comm, mul_mul_mul_comm
    ((√(2 * Real.pi * ((p : ℝ) + q)))⁻¹), ← Real.exp_add, ← Real.exp_add, he,
    ← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * (p : ℝ)),
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * ((p : ℝ) + q)), hn]

theorem pdf_mul_enn (m z y : ℝ) (p q : ℝ≥0) (hp : p ≠ 0) (hq : q ≠ 0) :
    gaussianPDF m p z * gaussianPDF z q y =
      gaussianPDF m (p + q) y *
        gaussianPDF (condMean p q m y) (OMA.S_mo_20942.condVar p q) z := by
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rw [pdf_mul m z y p q hp hq]

theorem diffuse (p q : ℝ≥0) (hp : p ≠ 0) (hq : q ≠ 0) :
    (∀ ya yb z : ℝ, gaussianPDFReal 0 p (z - ya) * gaussianPDFReal 0 q (yb - z) /
      gaussianPDFReal 0 (p + q) (yb - ya) =
        gaussianPDFReal (condMean p q ya yb) (OMA.S_mo_20942.condVar p q) z) ∧
    (∀ (ya yb : ℝ) (f : ℝ → ℝ),
      ∫ z : ℝ, f z * gaussianPDFReal 0 p (z - ya) * gaussianPDFReal 0 q (yb - z) =
        gaussianPDFReal 0 (p + q) (yb - ya) *
          ∫ z : ℝ, f z ∂(gaussianReal (condMean p q ya yb) (OMA.S_mo_20942.condVar p q))) := by
  have hs : p + q ≠ 0 := ne_of_gt (by positivity)
  have hv : OMA.S_mo_20942.condVar p q ≠ 0 := ne_of_gt (by unfold OMA.S_mo_20942.condVar; positivity)
  simp only [gaussianPDFReal_sub, zero_add]
  constructor
  · intro ya yb z
    rw [pdf_mul ya z yb p q hp hq, mul_comm, mul_div_cancel_right₀ _
      (gaussianPDFReal_pos _ _ _ hs).ne']
  · intro ya yb f
    rw [integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [mul_assoc, pdf_mul ya z yb p q hp hq]
    simp only [smul_eq_mul]
    ring

theorem lintegral_shift (m x : ℝ) (v : ℝ≥0) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ e, f (x + e) ∂(gaussianReal m v) =
      ∫⁻ y, f y ∂(gaussianReal (x + m) v) := by
  rw [add_comm x m, ← gaussianReal_map_const_add x, lintegral_map hf (by fun_prop)]

theorem lintegral_gaussian_density (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂(gaussianReal m v) = ∫⁻ y, gaussianPDF m v y * f y := by
  rw [gaussianReal_of_var_ne_zero m hv]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf

theorem pair_condition (m : ℝ) (p q : ℝ≥0) (hp : p ≠ 0)
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    ∫⁻ z, ∫⁻ e, f z (z + e) ∂(gaussianReal 0 q) ∂(gaussianReal m p) =
      ∫⁻ y, gaussianPDF m (p + q) y *
        (∫⁻ z, f z y ∂(gaussianReal (condMean p q m y) (OMA.S_mo_20942.condVar p q))) := by
  have hz (y : ℝ) : Measurable (fun z => f z y) :=
    hf.comp (show Measurable (fun z : ℝ => (z, y)) by fun_prop)
  have hy (z : ℝ) : Measurable (f z) := hf.comp (show Measurable (fun y : ℝ => (z, y)) by fun_prop)
  by_cases hq : q = 0
  · subst q
    have hm (y : ℝ) : condMean p 0 m y = y := by
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
      simp [condMean, hp']
    simp only [gaussianReal_zero_var, lintegral_dirac, add_zero, hm, OMA.S_mo_20942.condVar,
      mul_zero, zero_div]
    exact lintegral_gaussian_density m p hp (fun y => f y y)
      (hf.comp (show Measurable (fun y : ℝ => (y, y)) by fun_prop))
  have hv : OMA.S_mo_20942.condVar p q ≠ 0 := ne_of_gt (by unfold OMA.S_mo_20942.condVar; positivity)
  have hleft : ∀ z, (∫⁻ e, f z (z + e) ∂gaussianReal 0 q) =
      ∫⁻ y, gaussianPDF z q y * f z y := by
    intro z
    rw [lintegral_shift 0 z q (f z) (hy z), add_zero,
      lintegral_gaussian_density z q hq _ (hy z)]
  simp_rw [hleft]
  have hmarg : Measurable (fun zy : ℝ × ℝ => gaussianPDF zy.1 q zy.2) :=
    measurable_uncurry_gaussianPDF.comp
      (show Measurable (fun zy : ℝ × ℝ => (zy.1, q, zy.2)) by fun_prop)
  have hmeas : Measurable (fun zy : ℝ × ℝ => gaussianPDF zy.1 q zy.2 * f zy.1 zy.2) :=
    hmarg.mul hf
  have hprod : Measurable (fun zy : ℝ × ℝ =>
      (gaussianPDF m p zy.1 * gaussianPDF zy.1 q zy.2) * f zy.1 zy.2) :=
    (((measurable_gaussianPDF m p).comp measurable_fst).mul hmarg).mul hf
  rw [lintegral_gaussian_density m p hp _ hmeas.lintegral_prod_right']
  calc
    _ = ∫⁻ z, ∫⁻ y, (gaussianPDF m p z * gaussianPDF z q y) * f z y := by
      refine lintegral_congr fun z => ?_
      rw [← lintegral_const_mul' _ _ gaussianPDF_ne_top]
      simp only [mul_assoc]
    _ = ∫⁻ y, ∫⁻ z, (gaussianPDF m p z * gaussianPDF z q y) * f z y :=
      lintegral_lintegral_swap hprod.aemeasurable
    _ = _ := by
      refine lintegral_congr fun y => ?_
      rw [lintegral_gaussian_density _ _ hv _ (hz y),
        ← lintegral_const_mul' _ _ gaussianPDF_ne_top]
      exact lintegral_congr fun z => by rw [pdf_mul_enn m z y p q hp hq, mul_assoc]

theorem lintegral_sum (m : ℝ) (p q : ℝ≥0) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f (x + y) ∂(gaussianReal 0 q) ∂(gaussianReal m p) =
      ∫⁻ z, f z ∂(gaussianReal m (p + q)) := by
  rw [← lintegral_prod (fun xy : ℝ × ℝ => f (xy.1 + xy.2))
    (hf.comp (by fun_prop)).aemeasurable]
  rw [← add_zero m, ← gaussianReal_conv_gaussianReal]
  rw [Measure.conv, lintegral_map hf (by fun_prop), add_zero]

theorem proper (m : ℝ) (v l r oa ob : ℝ≥0)
    (hv : v ≠ 0) (hl : l ≠ 0)
    (h : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hm : Measurable (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2)) :
    (∫⁻ w, h (w.1 + w.2.2.2.1) (w.1 + w.2.1) (w.1 + w.2.1 + w.2.2.1 + w.2.2.2.2)
      ∂((gaussianReal m v).prod ((gaussianReal 0 l).prod
        ((gaussianReal 0 r).prod ((gaussianReal 0 oa).prod (gaussianReal 0 ob)))))) =
    ∫⁻ ya, ∫⁻ yb, gaussianPDF m (v + oa) ya *
      gaussianPDF (postMeanA m ya v oa) (l + OMA.S_mo_20942.condVar v oa + (r + ob)) yb *
      (∫⁻ z, h ya z yb
        ∂(gaussianReal (condMean (l + OMA.S_mo_20942.condVar v oa) (r + ob)
            (postMeanA m ya v oa) yb)
          (OMA.S_mo_20942.condVar (l + OMA.S_mo_20942.condVar v oa) (r + ob)))) := by
  let G := gaussianReal
  have hMeas {α : Type} [MeasurableSpace α] {f g k : α → ℝ}
      (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
      Measurable (fun x => h (f x) (g x) (k x)) :=
    hm.comp (hf.prodMk (hg.prodMk hk))
  let F : ℝ → ℝ → ℝ → ℝ≥0∞ := fun ya z e => h ya z (z + e)
  have hF : Measurable (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) := by
    apply hMeas <;> fun_prop
  let K : ℝ → ℝ → ℝ≥0∞ := fun ya z => ∫⁻ e, F ya z e ∂G 0 (r + ob)
  have hK : Measurable (Function.uncurry K) := by
    exact Measurable.lintegral_prod_right' (hF.comp
      (show Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) by fun_prop))
  have rightNoise (ya z : ℝ) :
      (∫⁻ d, ∫⁻ e, h ya z (z + d + e) ∂G 0 ob ∂G 0 r) = K ya z := by
    simpa only [K, F, add_assoc, G] using lintegral_sum 0 r ob
      (fun e => h ya z (z + e)) (by apply hMeas <;> fun_prop)
  have hp :
      (∫⁻ w, h (w.1 + w.2.2.2.1) (w.1 + w.2.1) (w.1 + w.2.1 + w.2.2.1 + w.2.2.2.2)
        ∂((G m v).prod ((G 0 l).prod ((G 0 r).prod ((G 0 oa).prod (G 0 ob)))))) =
      ∫⁻ x, ∫⁻ e, ∫⁻ d, K (x + e) (x + d) ∂G 0 l ∂G 0 oa ∂G m v := by
    have hA : Measurable (fun w : ℝ × ℝ × ℝ × ℝ × ℝ =>
        h (w.1 + w.2.2.2.1) (w.1 + w.2.1)
          (w.1 + w.2.1 + w.2.2.1 + w.2.2.2.2)) := by
      apply hMeas <;> fun_prop
    rw [lintegral_prod _ hA.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hB : Measurable (fun w : ℝ × ℝ × ℝ × ℝ =>
        h (x + w.2.2.1) (x + w.1) (x + w.1 + w.2.1 + w.2.2.2)) := by
      apply hMeas <;> fun_prop
    rw [lintegral_prod _ hB.aemeasurable]
    calc
      _ = ∫⁻ d, ∫⁻ e, ∫⁻ k, ∫⁻ j, h (x + e) (x + d) (x + d + k + j)
          ∂G 0 ob ∂G 0 r ∂G 0 oa ∂G 0 l := by
        refine lintegral_congr fun d => ?_
        have hC : Measurable (fun w : ℝ × ℝ × ℝ =>
            h (x + w.2.1) (x + d) (x + d + w.1 + w.2.2)) := by
          apply hMeas <;> fun_prop
        rw [lintegral_prod _ hC.aemeasurable]
        calc
          _ = ∫⁻ k, ∫⁻ e, ∫⁻ j, h (x + e) (x + d) (x + d + k + j)
              ∂G 0 ob ∂G 0 oa ∂G 0 r := by
            refine lintegral_congr fun k => ?_
            refine lintegral_prod _ (Measurable.aemeasurable ?_)
            apply hMeas <;> fun_prop
          _ = _ := by
            have hD : Measurable (fun w : (ℝ × ℝ) × ℝ =>
                h (x + w.1.2) (x + d) (x + d + w.1.1 + w.2)) := by
              apply hMeas <;> fun_prop
            exact lintegral_lintegral_swap hD.lintegral_prod_right'.aemeasurable
      _ = ∫⁻ d, ∫⁻ e, K (x + e) (x + d) ∂G 0 oa ∂G 0 l := by
        exact lintegral_congr fun d => lintegral_congr fun e => rightNoise (x + e) (x + d)
      _ = _ := lintegral_lintegral_swap (hK.comp
        (show Measurable (fun w : ℝ × ℝ => (x + w.2, x + w.1)) by fun_prop)).aemeasurable
  rw [hp]
  let J : ℝ → ℝ → ℝ≥0∞ := fun x ya => ∫⁻ d, K ya (x + d) ∂G 0 l
  have hJ : Measurable (Function.uncurry J) := by
    exact Measurable.lintegral_prod_right' (hK.comp
      (show Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.1.1 + p.2)) by fun_prop))
  change (∫⁻ x, ∫⁻ e, J x (x + e) ∂G 0 oa ∂G m v) = _
  rw [pair_condition m v oa hv J hJ]
  refine lintegral_congr fun ya => ?_
  have hmean : condMean v oa m ya = postMeanA m ya v oa := rfl
  rw [hmean]
  have hky : Measurable (K ya) := hK.comp (show Measurable (fun z : ℝ => (ya, z)) by fun_prop)
  change gaussianPDF m (v + oa) ya * (∫⁻ x, ∫⁻ d, K ya (x + d) ∂G 0 l
    ∂G (postMeanA m ya v oa) (OMA.S_mo_20942.condVar v oa)) = _
  rw [lintegral_sum _ _ _ _ hky, add_comm (OMA.S_mo_20942.condVar v oa) l]
  have hl' : l + OMA.S_mo_20942.condVar v oa ≠ 0 := ne_of_gt (by positivity)
  change gaussianPDF m (v + oa) ya * (∫⁻ z, ∫⁻ e, h ya z (z + e) ∂G 0 (r + ob)
    ∂G (postMeanA m ya v oa) (l + OMA.S_mo_20942.condVar v oa)) = _
  rw [pair_condition _ _ _ hl' (h ya) (hm.comp
    (show Measurable (fun p : ℝ × ℝ => (ya, p.1, p.2)) by fun_prop))]
  rw [← lintegral_const_mul' _ _ gaussianPDF_ne_top]
  exact lintegral_congr fun yb => (mul_assoc _ _ _).symm

theorem flat_limit (a t b σ m ya yb : ℝ) (oa ob : ℝ≥0)
    (hq : var2 t b σ ob ≠ 0) :
    Tendsto (fun v : ℝ≥0 => postMean a t b σ m ya yb v oa ob) atTop
      (𝓝 (condMean (var1 a t σ oa) (var2 t b σ ob) ya yb)) ∧
    Tendsto (fun v : ℝ≥0 => (postVar a t b σ v oa ob : ℝ)) atTop
      (𝓝 (OMA.S_mo_20942.condVar (var1 a t σ oa) (var2 t b σ ob) : ℝ)) := by
  let l : ℝ≥0 := Real.toNNReal ((t - a) * σ^2)
  have htop : Tendsto (fun v : ℝ≥0 => (v : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hi : Tendsto (fun v : ℝ≥0 => ((v : ℝ) + (oa : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ htop)
  have hden : ∀ᶠ v : ℝ≥0 in atTop, (v : ℝ) + (oa : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with v hv
    have hv' : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    linarith [oa.coe_nonneg]
  have hmean : Tendsto (fun v : ℝ≥0 => postMeanA m ya v oa) atTop (𝓝 ya) := by
    have h : Tendsto (fun v : ℝ≥0 => ya + ((oa : ℝ) * (m - ya)) *
        ((v : ℝ) + (oa : ℝ))⁻¹) atTop (𝓝 ya) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := ya)).add (hi.const_mul ((oa : ℝ) * (m - ya)))
    refine h.congr' ?_
    filter_upwards [hden] with v hv
    unfold postMeanA
    field_simp
    ring
  have hvar : Tendsto (fun v : ℝ≥0 => (postVar1 a t σ v oa : ℝ)) atTop
      (𝓝 (var1 a t σ oa : ℝ)) := by
    have h : Tendsto (fun v : ℝ≥0 => ((l : ℝ) + (oa : ℝ)) -
        ((oa : ℝ)^2) * ((v : ℝ) + (oa : ℝ))⁻¹) atTop (𝓝 ((l : ℝ) + (oa : ℝ))) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (l : ℝ) + (oa : ℝ))).sub
          (hi.const_mul ((oa : ℝ)^2))
    change Tendsto _ _ (𝓝 ((l : ℝ) + (oa : ℝ)))
    refine h.congr' ?_
    filter_upwards [hden] with v hv
    simp only [postVar1, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
    change (l : ℝ) + (oa : ℝ) - (oa : ℝ)^2 * ((v : ℝ) + (oa : ℝ))⁻¹ =
      (l : ℝ) + (v : ℝ) * (oa : ℝ) / ((v : ℝ) + (oa : ℝ))
    field_simp
    ring
  have hsum : (var1 a t σ oa : ℝ) + (var2 t b σ ob : ℝ) ≠ 0 := by positivity
  constructor
  · exact ((hmean.const_mul _).add (hvar.mul_const _)).div (hvar.add_const _) hsum
  · simpa only [postVar, OMA.S_mo_20942.condVar, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, Pi.div_def] using
      (hvar.mul_const (var2 t b σ ob : ℝ)).div (hvar.add_const _) hsum

end BrownianBridge

theorem OMA.solution : type_of% @OMA.S_mo_20942.main := by
  intro a t b σ Oa Ob ha hb hσ
  have hl : Real.toNNReal ((t - a) * σ ^ 2) ≠ 0 :=
    (Real.toNNReal_pos.mpr (mul_pos (sub_pos.mpr ha) (by positivity))).ne'
  have hr : Real.toNNReal ((b - t) * σ ^ 2) ≠ 0 :=
    (Real.toNNReal_pos.mpr (mul_pos (sub_pos.mpr hb) (by positivity))).ne'
  have hp : var1 a t σ Oa ≠ 0 := by unfold var1; positivity
  have hq : var2 t b σ Ob ≠ 0 := by unfold var2; positivity
  obtain ⟨hd, hi⟩ := BrownianBridge.diffuse _ _ hp hq
  refine ⟨hd, hi, ?_, fun m ya yb => BrownianBridge.flat_limit a t b σ m ya yb Oa Ob hq⟩
  intro μ₀ V₀ hV₀ h hh
  exact BrownianBridge.proper μ₀ V₀ _ _ Oa Ob hV₀.ne' hl h hh

