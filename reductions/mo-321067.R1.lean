import OMAStatements.S_mo_321067

-- Credit: @bigdegenenergy.

namespace OMA.R_mo_321067_R1

open Complex MeasureTheory OMA.S_mo_321067
open scoped InnerProductSpace ENNReal
noncomputable section

/-- The first Fourier moment in the magnetic Gaussian convolution. -/
def H1 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ x y : ℂ,
    derivativeCommutator a x y = (I / 2) * (‖x - y‖ ^ 2 : ℝ) * kernel a x y

/-- A common displacement majorant and the second radial moment. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a →
    let G := fun z : ℂ => (a / Real.pi) * (1 + ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2)
    Integrable G ∧ MemLp G 2 ∧ (∃ C : ℝ, ∀ z, G z ≤ C) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) = Real.pi / a ^ 2

/-- Fubini for the antisymmetrization of a triple product with an L¹ envelope. -/
def H3 : Prop :=
  ∀ (k l m : ℂ → ℂ → ℂ) (G : ℂ → ℝ), Measurable (Function.uncurry k) →
    Measurable (Function.uncurry l) → Measurable (Function.uncurry m) → Integrable G →
    (∃ C : ℝ, ∀ z, G z ≤ C) →
    (∀ x y, ‖k x y‖ ≤ G (y-x) ∧ ‖l x y‖ ≤ G (y-x) ∧ ‖m x y‖ ≤ G (y-x)) →
    let d := fun x y => kernelProduct l m x y - kernelProduct m l x y
    let P := fun o w (p : ℂ × ℂ) => k o p.1 * (l p.1 p.2 * m p.2 w - m p.1 p.2 * l p.2 w)
    (∀ o w, Integrable (P o w) ∧ kernelProduct k d o w = ∫ p, P o w p) ∧
    (∀ f : ℂ → ℂ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) → ∀ o,
      applyKernel (kernelProduct k d) f o = applyKernel k (fun x =>
        applyKernel l (applyKernel m f) x - applyKernel m (applyKernel l f) x) o)

/-- Localized Parseval for two kernels controlled by an L² displacement envelope. -/
def H4 : Prop :=
  ∀ (k l : ℂ → ℂ → ℂ) (G : ℂ → ℝ), Measurable (Function.uncurry k) →
    Measurable (Function.uncurry l) → MemLp G 2 →
    (∀ x y, ‖k x y‖ ≤ G (y-x) ∧ ‖l y x‖ ≤ G (y-x)) →
    ∀ (ι : Type) (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℂ))) (s : Set ℂ),
      MeasurableSet s → volume s ≠ ∞ →
      let u := fun i => applyKernel k (b i)
      let v := fun i => applyKernel (fun x y => l y x) (fun y => star (b i y))
      (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖u i x‖ ^ 2)) ≠ ∞ ∧
      (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖v i x‖ ^ 2)) ≠ ∞ ∧
      (∑' i, ∫ x in s, u i x * v i x) = ∫ x in s, kernelProduct k l x x

lemma contCoord (j : Fin 2) : Continuous (coord j) := by
  unfold coord
  split <;> fun_prop

private lemma contKernel (a : ℝ) : Continuous (Function.uncurry (kernel a)) := by
  change Continuous (fun p : ℂ × ℂ => kernel a p.1 p.2)
  unfold kernel wedge
  fun_prop

private lemma contDerivative (a : ℝ) (j : Fin 2) :
    Continuous (Function.uncurry (derivative a j)) := by
  have h := contCoord j
  have hk := contKernel a
  change Continuous (fun p : ℂ × ℂ => -I * ((coord j p.1 - coord j p.2 : ℝ) : ℂ) *
    Function.uncurry (kernel a) p)
  fun_prop

private lemma contCommutator (a : ℝ) (h : ∀ x y : ℂ,
    derivativeCommutator a x y = (I / 2) * (‖x - y‖ ^ 2 : ℝ) * kernel a x y) :
    Continuous (Function.uncurry (derivativeCommutator a)) := by
  have hk := contKernel a
  change Continuous (fun p : ℂ × ℂ => derivativeCommutator a p.1 p.2)
  simp only [h]
  change Continuous (fun p : ℂ × ℂ => (I / 2) * (‖p.1 - p.2‖ ^ 2 : ℝ) *
    Function.uncurry (kernel a) p)
  fun_prop

private lemma kernelNorm (a : ℝ) (ha : 0 < a) (x y : ℂ) :
    ‖kernel a x y‖ = (a / Real.pi) * Real.exp (-(a / 2) * ‖x - y‖ ^ 2) := by
  simp [kernel, Complex.norm_exp, abs_of_pos ha, abs_of_pos Real.pi_pos, ← Complex.ofReal_pow]

private lemma coordBound (j : Fin 2) (x y : ℂ) : |coord j x - coord j y| ≤ ‖x - y‖ := by
  by_cases h : j = 0
  · simpa [coord, h] using Complex.abs_re_le_norm (x - y)
  · simpa [coord, h] using Complex.abs_im_le_norm (x - y)

private lemma derivPhase (a : ℝ) (j : Fin 2) (x y : ℂ) : HasDerivAt
    (fun t : ℝ => exp (-I * (t : ℂ) * (coord j x : ℂ)) * kernel a x y *
      exp (I * (t : ℂ) * (coord j y : ℂ))) (derivative a j x y) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hx := (((ht.const_mul (-I)).mul_const (coord j x : ℂ)).cexp).mul_const (kernel a x y)
  have hy := ((ht.const_mul I).mul_const (coord j y : ℂ)).cexp
  convert hx.mul hy using 1 <;> first | rfl | (simp [derivative, Complex.ofReal_sub] <;> ring) | ring

private lemma integralDeriv (a : ℝ) (j : Fin 2) (f : ℂ → ℂ) (x : ℂ)
    (h : Integrable (fun y => kernel a x y * f y))
    (h' : Integrable (fun y => kernel a x y * ((coord j y : ℂ) * f y))) :
    applyKernel (derivative a j) f x =
      -I * ((coord j x : ℂ) * applyKernel (kernel a) f x -
        applyKernel (kernel a) (fun y => (coord j y : ℂ) * f y) x) := by
  unfold applyKernel
  calc
    _ = ∫ y, -I * ((coord j x : ℂ) * (kernel a x y * f y) -
        kernel a x y * ((coord j y : ℂ) * f y)) := by
      congr 1
      funext y
      simp only [derivative, Complex.ofReal_sub]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub (h.const_mul _) h', integral_const_mul]

private lemma kernelDiag (a : ℝ) (x : ℂ) : kernel a x x = (a / Real.pi : ℝ) := by
  simp [kernel, wedge, mul_comm]

private lemma kernelMag (a : ℝ) (x y : ℂ) :
    kernel a x y = exp (-I * (a : ℂ) * (wedge x y : ℂ)) * kernel a 0 (y - x) := by
  simp only [kernel, wedge, zero_re, zero_im, zero_mul, sub_self, ofReal_zero, mul_zero,
    sub_zero, zero_sub, norm_neg, ← norm_sub_rev y x]
  rw [sub_eq_add_neg, Complex.exp_add]
  ring_nf

private lemma kernelHerm (a : ℝ) (x y : ℂ) : kernel a y x = star (kernel a x y) := by
  change kernel a y x = (starRingEnd ℂ) (kernel a x y)
  unfold kernel
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_neg,
    norm_sub_rev y x]
  congr 2
  simp only [wedge, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private lemma diagForm (a : ℝ) (o x y : ℂ) : diagonal a o (o + x) (o + y) =
    -((a / Real.pi : ℝ) : ℂ)^3 * (wedge x y : ℂ) *
      exp (-(a : ℂ) * ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) - x * (starRingEnd ℂ) y)) := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hw : (coord 0 (o+x) - coord 0 (o+y)) * (coord 1 (o+y) - coord 1 o) -
      (coord 1 (o+x) - coord 1 (o+y)) * (coord 0 (o+y) - coord 0 o) = wedge x y := by
    norm_num [coord, wedge, Complex.add_re, Complex.add_im]
    ring
  have he : (-(a / 2 : ℝ) * (‖o - (o+x)‖^2 : ℝ) - I * (a : ℂ) * (wedge o (o+x) : ℝ)) +
      (-(a / 2 : ℝ) * (‖(o+x) - (o+y)‖^2 : ℝ) - I * (a : ℂ) * (wedge (o+x) (o+y) : ℝ)) +
      (-(a / 2 : ℝ) * (‖(o+y) - o‖^2 : ℝ) - I * (a : ℂ) * (wedge (o+y) o : ℝ)) =
      -(a : ℂ) * ((‖x‖^2 + ‖y‖^2 : ℝ) - x * (starRingEnd ℂ) y) := by
    simp only [hn, wedge, ← Complex.ofReal_pow]
    apply Complex.ext <;> simp [← Complex.ofReal_pow] <;> ring
  unfold diagonal kernelPath derivative
  simp only [kernel]
  rw [← he, Complex.exp_add, Complex.exp_add, ← hw]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma coordSub (j : Fin 2) (x y : ℂ) : coord j (y-x) = coord j y - coord j x := by
  by_cases h : j = 0 <;> simp [coord, h]

private lemma wedgeFlip (x y : ℂ) : wedge y x = -wedge x y := by
  unfold wedge
  ring

private lemma boundKernels (a : ℝ) (ha : 0 < a) (j : Fin 2) (x y : ℂ)
    (hc : ∀ x y : ℂ, derivativeCommutator a x y =
      (I / 2) * (‖x - y‖ ^ 2 : ℝ) * kernel a x y) :
    let G := fun z : ℂ => (a / Real.pi) * (1 + ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2)
    ‖kernel a x y‖ ≤ G (y-x) ∧ ‖derivative a j x y‖ ≤ G (y-x) ∧
      ‖derivativeCommutator a x y‖ ≤ G (y-x) := by
  dsimp only
  rw [norm_sub_rev y x, kernelNorm a ha]
  have c : 0 ≤ a / Real.pi := (div_pos ha Real.pi_pos).le
  have e : 0 ≤ Real.exp (-(a / 2) * ‖x-y‖^2) := (Real.exp_pos _).le
  have aux (r : ℝ) (hr : r ≤ 1 + ‖x-y‖^2) :
      r * ((a / Real.pi) * Real.exp (-(a / 2) * ‖x-y‖^2)) ≤
        (a / Real.pi) * (1 + ‖x-y‖^2) * Real.exp (-(a / 2) * ‖x-y‖^2) := by
    calc
      _ ≤ (1 + ‖x-y‖^2) * ((a / Real.pi) * Real.exp (-(a / 2) * ‖x-y‖^2)) :=
        mul_le_mul_of_nonneg_right hr (mul_nonneg c e)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using aux 1 (by linarith [sq_nonneg ‖x-y‖] : 1 ≤ 1 + ‖x-y‖^2)
  · simp only [derivative, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      kernelNorm a ha]
    apply aux
    exact (coordBound j x y).trans (by nlinarith [sq_nonneg (‖x-y‖ - 1)])
  · rw [hc]
    simp only [norm_mul, norm_div, norm_I, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖x-y‖), kernelNorm a ha]
    apply aux
    nlinarith [sq_nonneg ‖x-y‖]

private lemma integrableProfile {G : ℂ → ℝ} {f : ℂ → ℂ} (hG : Integrable G)
    (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ G z) : Integrable f :=
  hG.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

private lemma lpProfile {G : ℂ → ℝ} {f : ℂ → ℂ} (hG : MemLp G 2)
    (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ G z) : MemLp f 2 := by
  apply hG.mono hf.aestronglyMeasurable
  filter_upwards [] with z
  exact (hb z).trans (le_abs_self (G z))

private lemma traceFacts (a : ℝ) (f g : ℂ → ℂ) (hf : MemLp f 2) (hg : MemLp g 2) :
    tracePair f g = ⟪hf.toLp f, hg.toLp g⟫_ℂ ∧
      tracePair f g = profileProduct a (profileAdjoint f) g 0 := by
  constructor
  · rw [L2.inner_def, tracePair]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hz'
    rw [hz, hz']
    exact (mul_comm _ _)
  · simpa [tracePair, profileProduct, profileAdjoint, wedge] using
      (integral_neg_eq_self (fun z => star (f z) * g z) (volume : Measure ℂ)).symm

private lemma projectedZero (a : ℝ) (h : ∀ x y : ℂ, derivativeCommutator a x y =
    exp (-I * (a : ℂ) * (wedge x y : ℂ)) * derivativeCommutator a 0 (y-x)) (w : ℂ) :
    projected a 0 w = profileProduct a (kernel a 0) (derivativeCommutator a 0) w := by
  unfold projected kernelProduct profileProduct
  congr 1
  funext z
  rw [h z w, wedgeFlip w z, ofReal_neg]
  rw [show -I * (a : ℂ) * -(wedge w z : ℂ) = I * (a : ℂ) * (wedge w z : ℂ) by ring]
  ring

private lemma radialPoint (a : ℝ) (ha : 0 < a) (h : ∀ x y : ℂ, derivativeCommutator a x y =
    (I / 2) * (‖x - y‖ ^ 2 : ℝ) * kernel a x y) (x y : ℂ) :
    kernel a x y * derivativeCommutator a y x =
      ((I / 2) * ((a / Real.pi : ℝ) : ℂ)^2) *
        ((‖y-x‖^2 * Real.exp (-a * ‖y-x‖^2) : ℝ) : ℂ) := by
  rw [h, kernelHerm a x y]
  change kernel a x y * ((I / 2) * (‖y-x‖^2 : ℝ) * (starRingEnd ℂ) (kernel a x y)) = _
  calc
    _ = (I / 2) * (‖y-x‖^2 : ℝ) * (kernel a x y * (starRingEnd ℂ) (kernel a x y)) := by ring
    _ = _ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, kernelNorm a ha, norm_sub_rev x y]
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      rw [show -(a / 2) * ‖y-x‖^2 + -(a / 2) * ‖y-x‖^2 = -a * ‖y-x‖^2 by ring]
      push_cast
      ring

private lemma traceDiagonal (a : ℝ) (ha : 0 < a) (h : ∀ x y : ℂ, derivativeCommutator a x y =
    (I / 2) * (‖x - y‖ ^ 2 : ℝ) * kernel a x y) (o : ℂ) :
    projected a o o = tracePair (kernel a 0) (derivativeCommutator a 0) := by
  let F := fun z : ℂ => ((I / 2) * ((a / Real.pi : ℝ) : ℂ)^2) *
    ((‖z‖^2 * Real.exp (-a * ‖z‖^2) : ℝ) : ℂ)
  calc
    _ = ∫ y, F (y-o) := by
      unfold projected kernelProduct
      exact integral_congr_ae (Filter.Eventually.of_forall (radialPoint a ha h o))
    _ = ∫ y, F y := integral_sub_right_eq_self F o
    _ = _ := by
      unfold tracePair
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← kernelHerm]
      simpa [F, norm_sub_rev (0 : ℂ) y] using (radialPoint a ha h y 0).symm

private lemma normalizeWindow {F : ℂ → ℂ} {c : ℂ} (h : ∀ x, F x = c)
    (s : Set ℂ) (hs : 0 < volume.real s) : (∫ x in s, F x) / (volume.real s : ℂ) = c := by
  have h' : F = fun _ => c := funext h
  rw [h', integral_const, measureReal_restrict_apply_univ, Complex.real_smul]
  have hn : (volume.real s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  field_simp

private lemma chernValue (a : ℝ) (ha : 0 < a) (h : ∀ x y : ℂ, derivativeCommutator a x y =
    (I / 2) * (‖x - y‖ ^ 2 : ℝ) * kernel a x y)
    (hm : (∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) = Real.pi / a ^ 2) : chern a = -1 := by
  unfold chern
  rw [← traceDiagonal a ha h 0]
  unfold projected kernelProduct
  simp only [radialPoint a ha h, sub_zero, integral_const_mul, integral_complex_ofReal, hm]
  push_cast
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp [I_sq]

private lemma chernDouble (a : ℝ)
    (q : projected a 0 0 = ∫ p : ℂ × ℂ, kernelPath a 0 0 p.1 p.2)
    (t : projected a 0 0 = tracePair (kernel a 0) (derivativeCommutator a 0)) :
    chern a = (Real.pi : ℂ) * ((a / Real.pi : ℝ) : ℂ)^3 *
      ∫ p : ℂ × ℂ,
        exp (-(a : ℂ) * ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) -
          p.1 * (starRingEnd ℂ) p.2)) *
          (p.1 * (starRingEnd ℂ) p.2 - p.2 * (starRingEnd ℂ) p.1) := by
  have w (x y : ℂ) : x * (starRingEnd ℂ) y - y * (starRingEnd ℂ) x =
      -2 * I * (wedge x y : ℂ) := by
    apply Complex.ext <;> simp [wedge] <;> ring
  unfold chern
  rw [← t, q, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext p
  have h := diagForm a 0 p.1 p.2
  simp only [zero_add, diagonal] at h
  rw [h, w]
  ring

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_321067.main := by
  intro h1 h2 h3 h4 a ha
  have hc := h1 a ha
  let G := fun z : ℂ => (a / Real.pi) * (1 + ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2)
  obtain ⟨hG, hG2, hGb, hmoment⟩ := h2 a ha
  have bk := fun x y => (boundKernels a ha 0 x y hc).1
  have bd := fun j x y => (boundKernels a ha j x y hc).2.1
  have bc := fun x y => (boundKernels a ha 0 x y hc).2.2
  have b0 (z : ℂ) : ‖kernel a 0 z‖ ≤ G z := by simpa only [sub_zero] using bk 0 z
  have b1 (j : Fin 2) (z : ℂ) : ‖derivative a j 0 z‖ ≤ G z := by
    simpa only [sub_zero] using bd j 0 z
  have b2 (z : ℂ) : ‖derivativeCommutator a 0 z‖ ≤ G z := by
    simpa only [sub_zero] using bc 0 z
  have c0 := (contKernel a).comp (show Continuous (fun z : ℂ => ((0 : ℂ), z)) by fun_prop)
  have c1 := fun j => (contDerivative a j).comp
    (show Continuous (fun z : ℂ => ((0 : ℂ), z)) by fun_prop)
  have c2 := (contCommutator a hc).comp
    (show Continuous (fun z : ℂ => ((0 : ℂ), z)) by fun_prop)
  have fub := h3 (kernel a) (derivative a 0) (derivative a 1) G (contKernel a).measurable
    (contDerivative a 0).measurable (contDerivative a 1).measurable hG hGb
    (fun x y => ⟨bk x y, bd 0 x y, bd 1 x y⟩)
  have wtrace := h4 (kernel a) (derivativeCommutator a) G (contKernel a).measurable
    (contCommutator a hc).measurable hG2 (fun x y => ⟨bk x y, by
      simpa only [G, norm_sub_rev x y] using bc y x⟩)
  have dmag (j : Fin 2) (x y : ℂ) :
      derivative a j x y = exp (-I * (a : ℂ) * (wedge x y : ℂ)) * derivative a j 0 (y - x) := by
    unfold derivative
    rw [kernelMag a x y, coordSub]
    have hz : coord j 0 = 0 := by by_cases h : j = 0 <;> simp [coord, h]
    rw [hz]
    push_cast
    ring
  have cmag (x y : ℂ) : derivativeCommutator a x y =
      exp (-I * (a : ℂ) * (wedge x y : ℂ)) * derivativeCommutator a 0 (y-x) := by
    rw [hc x y, hc 0 (y-x), kernelMag a x y, zero_sub, norm_neg, norm_sub_rev y x]
    ring
  have td := traceDiagonal a ha hc
  refine ⟨derivPhase a, integralDeriv a, kernelDiag a, diagForm a, fub.2, fub.1,
    ⟨funext fun x => funext (kernelMag a x), fun j => funext fun x => funext (dmag j x),
      funext fun x => funext (cmag x), integrableProfile hG c0 b0,
      fun j => integrableProfile hG (c1 j) (b1 j), integrableProfile hG c2 b2,
      lpProfile hG2 c0 b0, lpProfile hG2 c2 b2, kernelHerm a⟩,
    traceFacts a, projectedZero a cmag, td, normalizeWindow td, ?_,
    chernDouble a (fub.1 0 0).2 (td 0), chernValue a ha hc hmoment⟩
  intro ι b s hs hfin
  obtain ⟨hu, hv, hw⟩ := wtrace ι b s hs hfin
  change windowTrace a b s = (∫ x in s, projected a x x) at hw
  exact ⟨hu, hv, hw, fun hp => hw ▸ normalizeWindow td s hp⟩

end
end OMA.R_mo_321067_R1
