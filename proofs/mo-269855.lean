import OMAStatements.S_mo_269855

open OMA.S_mo_269855
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators
namespace OMA.VDP

noncomputable def dx (u : Plane → ℝ) (z : Plane) : ℝ := fderiv ℝ u z (1,0)
noncomputable def dy (u : Plane → ℝ) (z : Plane) : ℝ := fderiv ℝ u z (0,1)
noncomputable def div2 (p q : Plane → ℝ) (z : Plane) : ℝ := dx p z + dy q z
noncomputable def dd (p q u : Plane → ℝ) (z : Plane) : ℝ := dx u z * p z + dy u z * q z
noncomputable def p (z : Plane) : ℝ := (vanDerPol z).1
noncomputable def q (z : Plane) : ℝ := (vanDerPol z).2
noncomputable def qIn (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2 + z.1 * z.2
noncomputable def qOut (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2 - z.1 * z.2 * (1/4)
noncomputable def rad : ℝ := 1/64
abbrev box : Set Plane := Icc ((-4,-4) : Plane) (4,4)
lemma smX : ContDiff ℝ ∞ vanDerPol := by unfold vanDerPol; fun_prop
lemma smP : ContDiff ℝ ∞ p := smX.fst
lemma smQ : ContDiff ℝ ∞ q := smX.snd
lemma smI : ContDiff ℝ ∞ qIn := by unfold qIn; fun_prop
lemma smO : ContDiff ℝ ∞ qOut := by unfold qOut; fun_prop
lemma smglue : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff

lemma dI (z : Plane) : vanDerPolDerivative qIn z = qIn z - (2 * z.1 + z.2) * z.1 ^ 3 := by
  have hx : HasFDerivAt (fun p : Plane => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hy : HasFDerivAt (fun p : Plane => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hd := ((hx.pow 2).add (hy.pow 2)).add (hx.mul hy)
  change HasFDerivAt qIn _ z at hd
  rw [vanDerPolDerivative, hd.fderiv]
  simp [vanDerPol, qIn]
  ring

lemma dO (z : Plane) : vanDerPolDerivative qOut z =
    2*z.1^2 - 2*z.1^4 + z.1^2/4 - z.2^2/4 - z.2*(z.1-z.1^3)/4 := by
  have hx : HasFDerivAt (fun p : Plane => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hy : HasFDerivAt (fun p : Plane => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hd := ((hx.pow 2).add (hy.pow 2)).sub ((hx.mul hy).mul_const (1/4))
  change HasFDerivAt qOut _ z at hd
  rw [vanDerPolDerivative, hd.fderiv]
  simp [vanDerPol]
  ring

lemma qIn_lb (z : Plane) : z.1^2 + z.2^2 ≤ 2 * qIn z := by unfold qIn; nlinarith [sq_nonneg (z.1+z.2)]
lemma qOut_lb (z : Plane) : (7/8) * (z.1^2+z.2^2) ≤ qOut z := by unfold qOut; nlinarith [sq_nonneg (z.1-z.2)]
lemma qOut_small (z : Plane) : qOut z ≤ (9/4) * qIn z := by unfold qIn qOut; nlinarith [sq_nonneg (z.1+z.2)]
lemma qIn_pos {z : Plane} (h0 : z ≠ 0) : 0 < qIn z := by
  have hh := qIn_lb z
  by_contra! hn
  have hs (x y : ℝ) (h : x^2+y^2 ≤ 0) : x = 0 := by
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x))
  exact h0 (Prod.ext (hs z.1 z.2 (by linarith)) (hs z.2 z.1 (by linarith)))
lemma qIn_box {z : Plane} (h : qIn z ≤ 1/16) : z ∈ interior box := by
  change z ∈ interior (Icc ((-4,-4) : Plane) (4,4))
  rw [← Icc_prod_Icc, interior_prod_eq]
  simp only [interior_Icc]
  have hl := qIn_lb z
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_nonneg (z.1+4), sq_nonneg (z.1-4), sq_nonneg (z.2+4), sq_nonneg (z.2-4)]

lemma inner_sign (z : Plane) (h : qIn z ≤ 1/16) (h0 : z ≠ 0) :
    0 < vanDerPolDerivative qIn z := by
  rw [dI]
  have hh := qIn_lb z
  have hp := qIn_pos h0
  have hh' : (2*z.1+z.2)*z.1 ≤ (5/2)*(z.1^2+z.2^2) := by nlinarith [sq_nonneg (z.1-z.2)]
  have h' : (2*z.1+z.2)*z.1^3 ≤ ((5/2)*(z.1^2+z.2^2))*z.1^2 := calc
    _ = ((2*z.1+z.2)*z.1)*z.1^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh' (sq_nonneg z.1)
  have hx : z.1^2 ≤ 1/8 := by linarith [sq_nonneg z.2]
  have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ (5/2)*(z.1^2+z.2^2) by positivity)
  linarith

lemma outer_sign (z : Plane) (h : 8 ≤ qOut z) (h' : qOut z ≤ 9) :
    vanDerPolDerivative qOut z < 0 := by
  rcases z with ⟨x,y⟩
  rw [dO]
  simp only [qOut] at h h'
  dsimp
  have hl : 64/9 ≤ x^2+y^2 := by nlinarith [sq_nonneg (x+y)]
  have hu : x^2+y^2 ≤ 72/7 := by nlinarith [sq_nonneg (x-y)]
  have h1 : -y*(x-x^3)/4 ≤ y^2/8 + x^2*(1-x^2)^2/8 := by nlinarith [sq_nonneg (y+(x-x^3))]
  by_cases hh : x^2 ≤ 2
  · have h2 : (1-x^2)^2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hh)]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h2), sq_nonneg (x^2-5/8)]
  · have h2 : (1-x^2)^2 ≤ 10*(x^2-1) := by
      have hp : 0 ≤ (x^2-1)*(11-x^2) := mul_nonneg (by linarith) (by linarith [sq_nonneg y])
      nlinarith
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h2), mul_nonneg (sq_nonneg x) (show 0 ≤ x^2-2 by linarith)]

lemma field_nonzero {z : Plane} (hz : z ≠ 0) : 0 < p z ^ 2 + q z ^ 2 := by
  by_contra! h
  have h1 : p z = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (q z)]) (sq_nonneg _))
  have h2 : q z = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p z)]) (sq_nonneg _))
  have hx : z.1 = 0 := neg_eq_zero.mp h2
  have hy : z.2 = 0 := by simpa [p,vanDerPol,hx] using h1
  exact hz (Prod.ext hx hy)

lemma smdx {u : Plane → ℝ} (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dx u) := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ u) := h.fderiv_right (by simp)
  unfold dx
  fun_prop
lemma smdy {u : Plane → ℝ} (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dy u) := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ u) := h.fderiv_right (by simp)
  unfold dy
  fun_prop
lemma smdiv {p q : Plane → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (div2 p q) :=
  (smdx hp).add (smdy hq)
lemma smdd {p q u : Plane → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dd p q u) :=
  ((smdx hu).mul hp).add ((smdy hu).mul hq)

lemma dcomp (u : Plane → ℝ) (z v : Plane) :
    fderiv ℝ u z v = dx u z * v.1 + dy u z * v.2 := by
  let L := fderiv ℝ u z
  have h : v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) = v := by ext <;> simp
  have hw := congrArg (fun x => L x) h
  change L (_ + _) = L v at hw
  rw [map_add, map_smul, map_smul] at hw
  simpa [dx, dy, L, mul_comm] using hw.symm

lemma ddX (u : Plane → ℝ) (z : Plane) : dd p q u z = vanDerPolDerivative u z := (dcomp u z _).symm

lemma div_product (u v : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : Plane) :
    dx (fun x => u x * v x) z = dx u z * v z + u z * dx v z ∧
    dy (fun x => u x * v x) z = dy u z * v z + u z * dy v z := by
  have h := ((hu.differentiable (by simp) z).hasFDerivAt.mul (hv.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (fun x => u x * v x) z = _ at h
  simp only [dx, dy, h, add_apply, smul_apply, smul_eq_mul]
  constructor <;> ring

lemma div_mul {p q u : Plane → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hu : ContDiff ℝ ∞ u) (z : Plane) :
    div2 (fun x => u x * p x) (fun x => u x * q x) z = dd p q u z + u z * div2 p q z := by
  unfold div2 dd
  rw [(div_product u p hu hp z).1, (div_product u q hu hq z).2]
  ring

lemma mixed_eq {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (z : Plane) : dx (dy u) z = dy (dx u) z := by
  have hf : DifferentiableAt ℝ (fderiv ℝ u) z := ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
  have he (v : Plane) : fderiv ℝ (fun x => fderiv ℝ u x v) z = (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) z) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  unfold dx dy
  rw [he, he]
  exact second_derivative_symmetric (fun x => (hu.differentiable (by simp) x).hasFDerivAt) hf.hasFDerivAt (1,0) (0,1)

lemma div_integral (f g : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : ∀ z, |z.1| = 4 → f z = 0) (hg0 : ∀ z, |z.2| = 4 → g z = 0) :
    ∫ z in box, div2 f g z = 0 := by
  have hi : IntegrableOn (div2 f g) box := (smdiv hf hg).continuous.continuousOn.integrableOn_compact isCompact_Icc
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g)
    ((-4,-4) : Plane) (4,4) (by constructor <;> norm_num) hf.continuous.continuousOn hg.continuous.continuousOn
    (fun z _ => (hf.differentiable (by simp) z).hasFDerivAt)
    (fun z _ => (hg.differentiable (by simp) z).hasFDerivAt) hi
  have h1 (x : ℝ) : g (x,4) = 0 := hg0 _ (by norm_num)
  have h2 (x : ℝ) : g (x,-4) = 0 := hg0 _ (by norm_num)
  have h3 (x : ℝ) : f (4,x) = 0 := hf0 _ (by norm_num)
  have h4 (x : ℝ) : f (-4,x) = 0 := hf0 _ (by norm_num)
  simpa only [box, div2, dx, dy, h1,h2,h3,h4,intervalIntegral.integral_zero,sub_zero,add_zero] using h

lemma flux {p q w a : Plane → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a)
    (hw0 : ∀ z, |z.1| = 4 ∨ |z.2| = 4 → w z = 0)
    (hdd : ∀ z, 0 ≤ dd p q w z)
    (hdiv : ∀ z, w z ≠ 0 → div2 (fun x => a x * p x) (fun x => a x * q x) z = 0)
    {z : Plane} (hz : z ∈ interior box) (hz' : 0 < dd p q w z) : a z = 0 := by
  let φ : Plane → ℝ := fun x => dd p q w x * |a x|
  let B : Plane → ℝ := fun x => |w x * div2 p q x|
  have hcφ : Continuous φ := (smdd hp hq hw).continuous.mul ha.continuous.abs
  have hcB : Continuous B := (hw.continuous.mul (smdiv hp hq).continuous).abs
  have hiφ : IntegrableOn φ box := hcφ.continuousOn.integrableOn_compact isCompact_Icc
  have hiB : IntegrableOn B box := hcB.continuousOn.integrableOn_compact isCompact_Icc
  have hφ : 0 ≤ φ := fun x => mul_nonneg (hdd x) (abs_nonneg _)
  have hle (ε : ℝ) (hε : 0 < ε) : (∫ x in box, φ x) ≤ ε * ∫ x in box, B x := by
    let s : Plane → ℝ := fun x => Real.sqrt (a x ^ 2 + ε ^ 2)
    have hs0 (x : Plane) : 0 < a x ^ 2 + ε ^ 2 := by positivity
    have hsp (x : Plane) : 0 < s x := Real.sqrt_pos.2 (hs0 x)
    have hs_sq (x : Plane) : s x ^ 2 = a x ^ 2 + ε ^ 2 := Real.sq_sqrt (hs0 x).le
    have hs : ContDiff ℝ ∞ s := ((ha.pow 2).add contDiff_const).sqrt (fun x => (hs0 x).ne')
    have hsd (x : Plane) : dd p q s x = a x / s x * dd p q a x := by
      have hd := (((ha.differentiable (by simp) x).hasFDerivAt.pow 2).add_const (ε ^ 2)).sqrt (hs0 x).ne'
      change HasFDerivAt s _ x at hd
      simp only [dd, dx, dy, hd.fderiv, smul_apply, smul_eq_mul]
      field_simp [(hsp x).ne']
      ring
    let f : Plane → ℝ := fun x => (s x * w x) * p x
    let g : Plane → ℝ := fun x => (s x * w x) * q x
    have hf : ContDiff ℝ ∞ f := (hs.mul hw).mul hp
    have hg : ContDiff ℝ ∞ g := (hs.mul hw).mul hq
    have hzero := div_integral f g hf hg
      (fun x hx => by simp [f, hw0 x (Or.inl hx)]) (fun x hx => by simp [g, hw0 x (Or.inr hx)])
    have heq (x : Plane) : div2 f g x = s x * dd p q w x + (ε^2 / s x) * (w x * div2 p q x) := by
      have hh : w x * (dd p q a x + a x * div2 p q x) = 0 := by
        by_cases h : w x = 0
        · rw [h, zero_mul]
        · rw [← div_mul hp hq ha, hdiv x h, mul_zero]
      have hh' : w x * dd p q a x = -(w x * (a x * div2 p q x)) := by linarith only [hh]
      have hwd : dd p q (fun t => s t * w t) x = w x * dd p q s x + s x * dd p q w x := by
        unfold dd
        rw [(div_product s w hs hw x).1, (div_product s w hs hw x).2]
        ring
      dsimp [f,g]
      rw [div_mul hp hq (hs.mul hw), hwd, hsd]
      field_simp [(hsp x).ne']
      linear_combination a x * hh' + (w x * div2 p q x) * hs_sq x
    have hpt (x : Plane) : φ x ≤ div2 f g x + ε * B x := by
      have hsa : |a x| ≤ s x := by nlinarith [abs_nonneg (a x), sq_abs (a x), (hsp x).le, hs_sq x]
      have hse : ε ≤ s x := by nlinarith [sq_nonneg (a x), hs_sq x, (hsp x).le]
      have hcoef : ε ^ 2 / s x ≤ ε := (div_le_iff₀ (hsp x)).2 (by nlinarith [mul_le_mul_of_nonneg_left hse hε.le])
      have hneg : -(ε * B x) ≤ (ε^2 / s x) * (w x * div2 p q x) := by
        have hk := mul_le_mul_of_nonneg_left (neg_abs_le (w x * div2 p q x)) (show 0 ≤ ε^2 / s x by positivity)
        have hk' := mul_le_mul_of_nonneg_right hcoef (abs_nonneg (w x * div2 p q x))
        dsimp [B]
        linarith only [hk, hk']
      have hm := mul_le_mul_of_nonneg_right hsa (hdd x)
      rw [heq]
      dsimp [φ]
      linarith only [hm, hneg]
    have hi : IntegrableOn (div2 f g) box := (smdiv hf hg).continuous.continuousOn.integrableOn_compact isCompact_Icc
    have hint := integral_mono hiφ (hi.add (hiB.const_mul ε)) hpt
    change (∫ x in box, φ x) ≤ ∫ x in box, (div2 f g x + ε * B x) at hint
    rw [integral_add hi (hiB.const_mul ε), integral_const_mul, hzero, zero_add] at hint
    exact hint
  have hzint : (∫ x in box, φ x) ≤ 0 := by
    by_contra! h
    have hb : 0 ≤ ∫ x in box, B x := integral_nonneg (fun x => abs_nonneg _)
    have hd : 0 < (∫ x in box, B x) + 1 := by linarith
    let ε := (∫ x in box, φ x) / ((∫ x in box, B x) + 1)
    have hε : 0 < ε := div_pos h hd
    have hh := hle ε hε
    dsimp [ε] at hh
    rw [div_mul_eq_mul_div, le_div_iff₀ hd] at hh
    nlinarith only [hh, h]
  by_contra hne
  have hpos : 0 < φ z := mul_pos hz' (abs_pos.mpr hne)
  have hop : IsOpen (interior box ∩ {x | 0 < φ x}) := isOpen_interior.inter (isOpen_lt continuous_const hcφ)
  have hne' : (interior box ∩ {x | 0 < φ x}).Nonempty := ⟨z,hz,hpos⟩
  have hvol : 0 < volume (interior box ∩ {x | 0 < φ x}) := hop.measure_pos volume hne'
  have hsubset : interior box ∩ {x | 0 < φ x} ⊆ Function.support φ ∩ box := by
    intro x hx
    exact ⟨(show 0 < φ x from hx.2).ne', interior_subset hx.1⟩
  have hsup : 0 < (volume.restrict box) (Function.support φ) := by
    have hm : MeasurableSet (Function.support φ) := hcφ.measurable (measurableSet_singleton 0).compl
    rw [Measure.restrict_apply hm]
    exact hvol.trans_le (measure_mono hsubset)
  exact hzint.not_gt ((integral_pos_iff_support_of_nonneg hφ hiφ).2 hsup)

noncomputable def tr := Real.smoothTransition
lemma smtr : ContDiff ℝ ∞ tr := Real.smoothTransition.contDiff
lemma dtr0 (x : ℝ) (h : x ≤ 0 ∨ 1 ≤ x) : deriv tr x = 0 := by
  rcases h with h|h
  · have hm : IsMinOn tr univ x := by
      intro y _
      rw [show tr x = 0 from Real.smoothTransition.zero_of_nonpos h]
      exact Real.smoothTransition.nonneg y
    exact (hm.isLocalMin univ_mem).deriv_eq_zero
  · have hm : IsMaxOn tr univ x := by
      intro y _
      rw [show tr x = 1 from Real.smoothTransition.one_of_one_le h]
      exact Real.smoothTransition.le_one y
    exact (hm.isLocalMax univ_mem).deriv_eq_zero
lemma dtrpos (x : ℝ) (hx : 0 < x) (hx' : x < 1) : 0 < deriv tr x := by
  have h1 (y : ℝ) : HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) y
  have h2 := (h1 (1-x)).comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  have hd := (h1 x).div ((h1 x).add h2) (Real.smoothTransition.pos_denom x).ne'
  change HasDerivAt tr _ x at hd
  rw [hd.deriv]
  simp only [zero_sub, mul_neg, mul_one, Pi.add_apply, Function.comp_apply]
  have hp := expNegInvGlue.pos_of_pos hx
  have hq := expNegInvGlue.pos_of_pos (sub_pos.mpr hx')
  apply div_pos _ (sq_pos_of_pos (Real.smoothTransition.pos_denom x))
  rw [show x⁻¹ ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
      expNegInvGlue x * (x⁻¹ ^ 2 * expNegInvGlue x + -((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x))) =
      expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) by ring]
  positivity

lemma dd_comp {u : Plane → ℝ} {v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : Plane) :
    dd p q (v ∘ u) z = deriv v (u z) * dd p q u z := by
  have h := ((hv.differentiable (by simp) (u z)).hasDerivAt.comp_hasFDerivAt z (hu.differentiable (by simp) z).hasFDerivAt).fderiv
  simp only [dd,dx,dy,h,smul_apply,smul_eq_mul]
  ring

lemma outer_gradient {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) {c : ℝ} (hc : 0 < c) (hcc : c ≤ 1/32)
    (h : ∀ x, c < qIn x → vanDerPolDerivative u x = 0)
    {z : Plane} (hz : c < qIn z) (hz' : qIn z < 1/32) : fderiv ℝ u z = 0 := by
  let I := fun x => 32 * (qIn x - c)
  let O := fun x => 9 - qOut x
  let w := fun x => tr (I x) * tr (O x)
  have hI : ContDiff ℝ ∞ I := contDiff_const.mul (smI.sub contDiff_const)
  have hO : ContDiff ℝ ∞ O := contDiff_const.sub smO
  have hw : ContDiff ℝ ∞ w := (smtr.comp hI).mul (smtr.comp hO)
  have hdI (x : Plane) : dd p q I x = 32 * vanDerPolDerivative qIn x := by
    have hd := ((smI.differentiable (by simp) x).hasFDerivAt.sub_const c).const_mul 32
    change HasFDerivAt I _ x at hd
    rw [ddX, vanDerPolDerivative, hd.fderiv]
    rfl
  have hdO (x : Plane) : dd p q O x = -vanDerPolDerivative qOut x := by
    have hd := ((smO.differentiable (by simp) x).hasFDerivAt.const_sub 9)
    change HasFDerivAt O _ x at hd
    rw [ddX, vanDerPolDerivative, hd.fderiv]
    rfl
  have hi (x : Plane) : 0 ≤ dd p q (tr ∘ I) x := by
    rw [dd_comp hI smtr, hdI]
    by_cases hh : I x ≤ 0 ∨ 1 ≤ I x
    · rw [dtr0 _ hh, zero_mul]
    · push Not at hh
      have hn : x ≠ 0 := by intro he; simp [I,qIn,he] at hh; linarith [hh.1]
      exact mul_nonneg (dtrpos _ hh.1 hh.2).le (mul_nonneg (by norm_num) (inner_sign x (by dsimp [I] at hh; linarith [hh.2,hcc]) hn).le)
  have ho (x : Plane) : 0 ≤ dd p q (tr ∘ O) x := by
    rw [dd_comp hO smtr, hdO]
    by_cases hh : O x ≤ 0 ∨ 1 ≤ O x
    · rw [dtr0 _ hh, zero_mul]
    · push Not at hh
      dsimp [O] at hh
      exact mul_nonneg (dtrpos _ hh.1 hh.2).le (neg_nonneg.mpr (outer_sign x (by linarith [hh.2]) (by linarith [hh.1])).le)
  have hdw (x : Plane) : dd p q w x = dd p q (tr ∘ I) x * tr (O x) + tr (I x) * dd p q (tr ∘ O) x := by
    have hm := div_product (tr ∘ I) (tr ∘ O) (smtr.comp hI) (smtr.comp hO) x
    unfold dd
    change (dx w x = _) ∧ (dy w x = _) at hm
    rw [hm.1,hm.2]
    simp only [Function.comp_apply]
    ring
  have hw0 (x : Plane) (hx : |x.1| = 4 ∨ |x.2| = 4) : w x = 0 := by
    have h4 : 9 ≤ qOut x := by
      rcases hx with hx|hx
      · nlinarith [qOut_lb x, sq_nonneg x.2, sq_abs x.1, congrArg (fun t : ℝ => t^2) hx]
      · nlinarith [qOut_lb x, sq_nonneg x.1, sq_abs x.2, congrArg (fun t : ℝ => t^2) hx]
    have he : tr (O x) = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h4)
    simp [w,he]
  let d := fun x => p x ^ 2 + q x ^ 2 + expNegInvGlue (c - qIn x)
  have hd (x : Plane) : 0 < d x := by
    by_cases hx : x = 0
    · subst x
      simpa [d,p,q,vanDerPol,qIn] using expNegInvGlue.pos_of_pos hc
    · exact add_pos_of_pos_of_nonneg (field_nonzero hx) (expNegInvGlue.nonneg _)
  let a := fun x => (dy u x * p x - dx u x * q x) / d x
  have ha : ContDiff ℝ ∞ a := (((smdy hu).mul smP).sub ((smdx hu).mul smQ)).div
    (((smP.pow 2).add (smQ.pow 2)).add (smglue.comp (contDiff_const.sub smI))) (fun x => (hd x).ne')
  have heq (x : Plane) (hx : c < qIn x) : a x * p x = dy u x ∧ a x * q x = -dx u x := by
    have he : dx u x * p x + dy u x * q x = 0 := (ddX u x).trans (h x hx)
    have hd' : d x = p x ^ 2 + q x ^ 2 := by simp [d,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx.le)]
    dsimp [a]
    constructor <;> field_simp [(hd x).ne'] <;> rw [hd']
    · linear_combination -(q x) * he
    · linear_combination p x * he
  have hdiv (x : Plane) (hx : w x ≠ 0) : div2 (fun y => a y * p y) (fun y => a y * q y) x = 0 := by
    have hx' : c < qIn x := by
      by_contra! hn
      have he : tr (I x) = 0 := Real.smoothTransition.zero_of_nonpos (by dsimp [I]; linarith)
      exact hx (by simp [w,he])
    have he := continuousAt_const.eventually_lt smI.continuous.continuousAt hx'
    have e1 : (fun y => a y * p y) =ᶠ[𝓝 x] dy u := he.mono (fun y hy => (heq y hy).1)
    have e2 : (fun y => a y * q y) =ᶠ[𝓝 x] (fun y => -dx u y) := he.mono (fun y hy => (heq y hy).2)
    have hn := (((smdx hu).differentiable (by simp) x).hasFDerivAt.neg).fderiv
    change fderiv ℝ (fun y => -dx u y) x = _ at hn
    unfold div2 dx dy
    rw [e1.fderiv_eq, e2.fderiv_eq, hn, neg_apply]
    exact add_neg_eq_zero.mpr (mixed_eq hu x)
  have hnz : z ≠ 0 := by intro he; simp [he,qIn] at hz; linarith
  have hpz : 0 < dd p q (tr ∘ I) z := by
    rw [dd_comp hI smtr, hdI]
    exact mul_pos (dtrpos _ (by dsimp [I]; linarith) (by dsimp [I]; linarith))
      (mul_pos (by norm_num) (inner_sign z (by linarith) hnz))
  have hOz : tr (O z) = 1 := Real.smoothTransition.one_of_one_le (by dsimp [O]; linarith [qOut_small z])
  have hpos : 0 < dd p q w z := by
    rw [hdw, hOz, mul_one]; exact add_pos_of_pos_of_nonneg hpz (mul_nonneg (Real.smoothTransition.nonneg _) (ho z))
  have hnon (x : Plane) : 0 ≤ dd p q w x := by
    rw [hdw]; exact add_nonneg (mul_nonneg (hi x) (Real.smoothTransition.nonneg _)) (mul_nonneg (Real.smoothTransition.nonneg _) (ho x))
  have haz := flux smP smQ hw ha hw0 hnon hdiv (qIn_box (by linarith : qIn z ≤ 1/16)) hpos
  have hh := heq z hz
  rw [haz, zero_mul, zero_mul] at hh
  apply ContinuousLinearMap.ext
  intro v
  rw [dcomp, neg_eq_zero.mp hh.2.symm, hh.1.symm]
  simp

lemma eventually_above {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have hj := h.sub_const (f 0)
  have hk := eventually_nhdsWithin_sign_eq_of_deriv_pos (show 0 < deriv (fun t => f t - f 0) 0 by rwa [hj.deriv]) (sub_self (f 0))
  have hk' := hk.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hn : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hk',hn] with t ht hp
  have hs : SignType.sign (f t - f 0) = 1 := by simpa [sign_pos hp] using ht
  exact sub_pos.mp (sign_eq_one_iff.mp hs)

lemma inner_constant {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16)
    (hd : ∀ z, qIn z ≤ r → vanDerPolDerivative u z = 0) {z : Plane} (hz : qIn z ≤ r) : u z = u 0 := by
  have main (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, qIn x ≤ r → vanDerPolDerivative g x = 0) : g z ≤ g 0 := by
    by_contra! hbad
    let ε := (g z - g 0) / (r+1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by linarith)
    let K := {x | qIn x ≤ r}
    have hk : IsCompact K := isCompact_Icc.of_isClosed_subset (isClosed_le smI.continuous continuous_const) (fun x hx => interior_subset (qIn_box ((show qIn x ≤ r from hx).trans hr')))
    have h0 : (0 : Plane) ∈ K := by simpa [K,qIn] using hr.le
    let v := fun x => g x - ε * qIn x
    have hv : ContDiff ℝ ∞ v := hg.sub (contDiff_const.mul smI)
    obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn ⟨0,h0⟩ hv.continuous.continuousOn
    have hzx : v z ≤ v x := hmax hz
    have hh : g 0 < v z := by
      have hmult := mul_le_mul_of_nonneg_left hz hε.le
      have he : ε * (r+1) = g z - g 0 := div_mul_cancel₀ _ (by linarith)
      dsimp [v]
      linarith only [he, hε, hmult]
    have hx0 : x ≠ 0 := by
      intro h
      have hv0 : v x = g 0 := by simp [h,v,qIn]
      exact hh.not_ge (hzx.trans_eq hv0)
    have hq : 0 < vanDerPolDerivative qIn x := inner_sign x ((show qIn x ≤ r from hx).trans hr') hx0
    let path := fun t : ℝ => x + t • (-vanDerPol x)
    have hpath : HasDerivAt path (-vanDerPol x) 0 := by
      have H := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (-vanDerPol x))
      change HasDerivAt path (0 + 1 • (-vanDerPol x)) 0 at H
      simpa only [zero_add,one_smul] using H
    have hp0 : path 0 = x := by simp [path]
    have hgpath : HasDerivAt (g ∘ path) 0 0 := by
      have H : HasFDerivAt g (fderiv ℝ g x) (path 0) := by rw [hp0]; exact (hg.differentiable (by simp) x).hasFDerivAt
      have H' := H.comp_hasDerivAt (0 : ℝ) hpath
      rw [map_neg, show fderiv ℝ g x (vanDerPol x) = 0 from hg' x hx, neg_zero] at H'
      exact H'
    have hqpath : HasDerivAt (qIn ∘ path) (-vanDerPolDerivative qIn x) 0 := by
      have H : HasFDerivAt qIn (fderiv ℝ qIn x) (path 0) := by rw [hp0]; exact (smI.differentiable (by simp) x).hasFDerivAt
      simpa only [map_neg,vanDerPolDerivative] using H.comp_hasDerivAt (0 : ℝ) hpath
    have h1 := eventually_above hqpath.neg (by simpa using hq)
    have h2 : HasDerivAt (v ∘ path) (ε * vanDerPolDerivative qIn x) 0 := by
      have H := hgpath.sub (hqpath.const_mul ε)
      change HasDerivAt (v ∘ path) _ 0 at H
      simpa only [zero_sub,mul_neg,neg_neg] using H
    obtain ⟨t,ht1,ht2⟩ := (h1.and (eventually_above h2 (mul_pos hε hq))).exists
    have hp : qIn (path t) < qIn x := by
      change -qIn (path 0) < -qIn (path t) at ht1
      rw [hp0] at ht1
      linarith
    have htk : path t ∈ K := hp.le.trans (show qIn x ≤ r from hx)
    have hh' : v x < v (path t) := by simpa only [Function.comp_apply,hp0] using ht2
    exact hh'.not_ge (hmax htk)
  refine le_antisymm (main u hu hd) ?_
  have hn : ∀ x, qIn x ≤ r → vanDerPolDerivative (fun y => -u y) x = 0 := by
    intro x hx
    have H := ((hu.differentiable (by simp) x).hasFDerivAt.neg).fderiv
    change fderiv ℝ (fun y => -u y) x = _ at H
    rw [vanDerPolDerivative,H,neg_apply]
    exact neg_eq_zero.mpr (hd x hx)
  exact neg_le_neg_iff.mp (main (fun x => -u x) hu.neg hn)

noncomputable def arc (r s : ℝ) : Plane := let y := Real.sqrt (r / (s^2+1+s)); (s*y,y)
lemma base_pos (s : ℝ) : 0 < s^2+1+s := by nlinarith [sq_nonneg (s+1/2)]
lemma arc_props {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 < (arc r s).2 ∧ (arc r s).1 = s*(arc r s).2 ∧ qIn (arc r s) = r := by
  have h := div_pos hr (base_pos s)
  refine ⟨Real.sqrt_pos.2 h, rfl, ?_⟩
  simp only [arc,qIn]
  calc
    _ = (Real.sqrt (r / (s^2+1+s)))^2 * (s^2+1+s) := by ring
    _ = r := by rw [Real.sq_sqrt h.le, div_mul_cancel₀ _ (base_pos s).ne']
lemma arc_rep {r : ℝ} (hr : 0 < r) {z : Plane} (hy : 0 < z.2) (hz : qIn z = r) : arc r (z.1/z.2) = z := by
  have he : z.2^2 = r / ((z.1/z.2)^2+1+z.1/z.2) := by
    apply (eq_div_iff (base_pos _).ne').2
    field_simp [hy.ne']
    dsimp [qIn] at hz
    linear_combination hz
  have h2 : (arc r (z.1/z.2)).2 = z.2 := by
    change Real.sqrt (r / ((z.1/z.2)^2+1+z.1/z.2)) = z.2
    rw [← he, Real.sqrt_sq hy.le]
  apply Prod.ext _ h2
  rw [(arc_props hr _).2.1, h2, div_mul_cancel₀ _ hy.ne']
lemma arc_diff {r : ℝ} (hr : 0 < r) : Differentiable ℝ (arc r) := by
  have hb : Differentiable ℝ (fun s : ℝ => s^2 + 1 + s) := by fun_prop
  have hd := (differentiable_const (c := r)).div hb (fun s => (base_pos s).ne')
  have hs := hd.sqrt (fun s => (div_pos hr (base_pos s)).ne')
  unfold arc
  dsimp
  exact (differentiable_id.mul hs).prodMk hs
lemma const_arc {r : ℝ} (hr : 0 < r) {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (h : ∀ z, qIn z = r → fderiv ℝ u z = 0) {z z' : Plane}
    (hz : qIn z = r) (hz' : qIn z' = r) (hy : 0 < z.2) (hy' : 0 < z'.2) : u z = u z' := by
  have hd (s : ℝ) : HasDerivAt (u ∘ arc r) 0 s := by
    have H := (hu (arc r s)).hasFDerivAt.comp_hasDerivAt s ((arc_diff hr s).hasDerivAt)
    rwa [h _ (arc_props hr s).2.2, zero_apply] at H
  rw [← arc_rep hr hy hz, ← arc_rep hr hy' hz']
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) _ _

structure Segment (k : ℕ) (δ : ℝ) where
  γ : ℝ → Plane
  l : ℝ
  r : ℝ
  hl : l < 0
  hr : 0 < r
  hd : ∀ t ∈ Icc l r, HasDerivAt γ (vanDerPol (γ t)) t
  hy : ∀ t ∈ Icc l r, 0 < (γ t).2
  hs : ∀ t ∈ Icc l r, |(γ t).1 - (k : ℝ) * (γ t).2| < (γ t).2 / 4
  hcenter : qIn (γ 0) = rad
  ha : qIn (γ l) = rad - 2 * δ
  hb : qIn (γ r) = rad + 2 * δ

lemma segments (k : ℕ) : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → Nonempty (Segment k δ) := by
  let z := arc rad (k : ℝ)
  have props := arc_props (show 0 < rad by norm_num [rad]) (k : ℝ)
  obtain ⟨γ,hz,e,he,hde⟩ := (smX.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)).contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (x₀ := z) (0 : ℝ)
  have hd : ∀ t ∈ Ioo (-e) e, HasDerivAt γ (vanDerPol (γ t)) t := by
    intro t ht
    exact hde t (by simpa using ht)
  have hcont : ContinuousAt γ 0 := (hd 0 (by simpa using he)).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-e) e ∧ 0 < (γ t).2 ∧
      |(γ t).1 - (k : ℝ) * (γ t).2| < (γ t).2 / 4 ∧ qIn (γ t) < 1/16 := by
    have h1 : Ioo (-e) e ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) he
    have h2 := (continuousAt_const.eventually_lt hcont.snd (by change 0 < (γ 0).2; rw [hz]; exact props.1))
    have h3 := ((hcont.fst.sub (continuousAt_const.mul hcont.snd)).abs.eventually_lt (hcont.snd.div_const 4)
      (by change |(γ 0).1 - (k : ℝ)*(γ 0).2| < (γ 0).2/4; rw [hz, show z.1 = (k:ℝ)*z.2 from props.2.1, sub_self, abs_zero]; linarith [show 0 < z.2 from props.1]))
    have h4 := ((smI.continuous.continuousAt.comp hcont).eventually_lt continuousAt_const (by change qIn (γ 0) < 1/16; rw [hz, show qIn z = rad from props.2.2]; norm_num [rad]))
    filter_upwards [h1,h2,h3,h4] with t ht1 ht2 ht3 ht4
    exact ⟨ht1,ht2,ht3,ht4⟩
  obtain ⟨d,hdp,hdn⟩ := Metric.mem_nhds_iff.1 hnear
  let b := d/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbb (t : ℝ) (ht : t ∈ Icc (-b) b) : t ∈ Ioo (-e) e ∧ 0 < (γ t).2 ∧
      |(γ t).1 - (k : ℝ) * (γ t).2| < (γ t).2/4 ∧ qIn (γ t) < 1/16 := by
    apply hdn
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have h1 := ht.1
    have h2 := ht.2
    dsimp [b] at h1 h2
    exact ⟨by linarith,by linarith⟩
  let w := qIn ∘ γ
  have hwd (t : ℝ) (ht : t ∈ Icc (-b) b) : HasDerivAt w (vanDerPolDerivative qIn (γ t)) t :=
    (smI.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hd t (hbb t ht).1)
  have hwc : ContinuousOn w (Icc (-b) b) := fun t ht => (hwd t ht).continuousAt.continuousWithinAt
  have hwm : StrictMonoOn w (Icc (-b) b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hwc
    intro t ht
    have ht' := interior_subset ht
    rw [(hwd t ht').deriv]
    exact inner_sign _ (hbb t ht').2.2.2.le (fun h => (hbb t ht').2.1.ne' (by rw [h]; rfl))
  have hz0 : w 0 = rad := by simp only [w,Function.comp_apply,hz]; exact props.2.2
  have hm0 : (0:ℝ) ∈ Icc (-b) b := ⟨by linarith,hb.le⟩
  have hbelow : w (-b) < rad := by rw [← hz0]; exact hwm ⟨le_rfl, by linarith⟩ hm0 (by linarith)
  have habove : rad < w b := by rw [← hz0]; exact hwm hm0 ⟨by linarith,le_rfl⟩ hb
  have hnear' : ∀ᶠ δ : ℝ in 𝓝 0, w (-b) < rad - 2*δ ∧ rad + 2*δ < w b := by
    have h1 : ContinuousAt (fun δ : ℝ => rad - 2*δ) 0 := by fun_prop
    have h2 : ContinuousAt (fun δ : ℝ => rad + 2*δ) 0 := by fun_prop
    exact (continuousAt_const.eventually_lt h1 (by simpa using hbelow)).and (h2.eventually_lt continuousAt_const (by simpa using habove))
  filter_upwards [hnear'] with δ hδ hpos
  obtain ⟨l,hl,hel⟩ := intermediate_value_Icc (show -b ≤ 0 by linarith)
    (hwc.mono (Icc_subset_Icc_right hb.le)) ⟨hδ.1.le, by rw [hz0]; linarith⟩
  obtain ⟨r,hr,her⟩ := intermediate_value_Icc hb.le
    (hwc.mono (Icc_subset_Icc_left (show -b ≤ 0 by linarith))) ⟨by rw [hz0]; linarith, hδ.2.le⟩
  have hll : l < 0 := lt_of_le_of_ne hl.2 (by intro h; rw [h,hz0] at hel; linarith)
  have hrr : 0 < r := lt_of_le_of_ne hr.1 (by intro h; rw [← h,hz0] at her; linarith)
  have hsub : Icc l r ⊆ Icc (-b) b := Icc_subset_Icc hl.1 hr.2
  exact ⟨⟨γ,l,r,hll,hrr,fun t ht => hd t (hbb t (hsub ht)).1,
    fun t ht => (hbb t (hsub ht)).2.1, fun t ht => (hbb t (hsub ht)).2.2.1,hz0,hel,her⟩⟩

abbrev Alt1 := ContinuousAlternatingMap ℝ Plane ℝ (Fin 1)
noncomputable def equiv1 : (Plane →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Alt1 := ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
noncomputable def evalX (a : OneForm) (z : Plane) : ℝ := a z (fun _ => vanDerPol z)
noncomputable def evalAt (z : Plane) : OneForm →ₗ[ℝ] ℝ where
  toFun a := evalX a z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma equiv1_eval (f : Plane →L[ℝ] ℝ) (z : Plane) : equiv1 f (fun _ => z) = f z := rfl
lemma smooth_evalX {a : OneForm} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (evalX a) := by
  have hw : ContDiff ℝ ∞ (equiv1.symm ∘ a) := equiv1.symm.toContinuousLinearEquiv.contDiff.comp h
  have he : evalX a = fun z => (equiv1.symm ∘ a) z (vanDerPol z) := by
    funext z
    rw [evalX, ← equiv1_eval, Function.comp_apply, equiv1.apply_symm_apply]
  rw [he]
  exact hw.clm_apply smX
lemma lie_evalX {a b : OneForm} (h : ContDiff ℝ ∞ a) (hab : isLieDerivative a b) :
    vanDerPolDerivative (evalX a) = evalX b := by
  funext z
  have hd := (h.differentiable (by simp) z).hasFDerivAt
  have hx := (smX.differentiable (by simp) z).hasFDerivAt
  have hw := hd.continuousAlternatingMap_apply (fun i : Fin 1 => hx)
  change HasFDerivAt (evalX a) _ z at hw
  rw [vanDerPolDerivative, hw.fderiv, evalX, hab]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply, Fin.sum_univ_one,
    ContinuousAlternatingMap.toContinuousLinearMap_apply, add_right_inj]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  simp [hi]

noncomputable def bump (k : ℕ) (δ : ℝ) (z : Plane) : ℝ :=
  expNegInvGlue (δ^2 - (qIn z-rad)^2) * expNegInvGlue ((z.2/4)^2 - (z.1-(k:ℝ)*z.2)^2)
noncomputable def test (k : ℕ) (δ : ℝ) : OneForm :=
  fun z => equiv1 (bump k δ z • (p z • ContinuousLinearMap.fst ℝ ℝ ℝ + q z • ContinuousLinearMap.snd ℝ ℝ ℝ))
lemma test_sm (k : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (test k δ) := by
  have hs : ContDiff ℝ ∞ expNegInvGlue := smglue
  have hI : ContDiff ℝ ∞ qIn := smI
  have hb : ContDiff ℝ ∞ (bump k δ) := by unfold bump; fun_prop
  unfold test
  exact equiv1.toContinuousLinearEquiv.contDiff.comp (hb.smul ((smP.smul contDiff_const).add (smQ.smul contDiff_const)))
lemma test_eval (k : ℕ) (δ : ℝ) (z : Plane) : evalX (test k δ) z = bump k δ z * (p z ^ 2 + q z ^ 2) := by
  rw [evalX, test, equiv1_eval]
  simp only [smul_apply,add_apply,smul_eq_mul]
  change bump k δ z * (p z * p z + q z * q z) = _
  ring

lemma bump_off_r (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : Plane} (h : qIn z ≤ rad-δ ∨ rad+δ ≤ qIn z) : bump k δ z = 0 := by
  have hh : δ ≤ |qIn z-rad| := by rw [le_abs]; rcases h with h|h <;> [right; left] <;> linarith
  have hn : δ^2 ≤ (qIn z-rad)^2 := by nlinarith [sq_abs (qIn z-rad), abs_nonneg (qIn z-rad)]
  simp [bump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hn)]
lemma strip_off {i j : ℕ} (hij : i ≠ j) {δ : ℝ} {z : Plane} (hy : 0 < z.2)
    (hi : |z.1-(i:ℝ)*z.2| < z.2/4) : bump j δ z = 0 := by
  have hdiff : 1 ≤ |(i:ℝ)-(j:ℝ)| := by
    rw [le_abs]
    rcases lt_or_gt_of_ne hij with h|h
    · right
      have hh : (i+1 : ℕ) ≤ j := h
      have hh' : (i:ℝ)+1 ≤ j := by exact_mod_cast hh
      linarith
    · left
      have hh : (j+1 : ℕ) ≤ i := h
      have hh' : (j:ℝ)+1 ≤ i := by exact_mod_cast hh
      linarith
  have hlow : z.2 ≤ |((i:ℝ)-(j:ℝ))*z.2| := by rw [abs_mul, abs_of_pos hy]; nlinarith [mul_le_mul_of_nonneg_right hdiff hy.le]
  have hhigh := abs_add_le (z.1-(j:ℝ)*z.2) (-(z.1-(i:ℝ)*z.2))
  rw [show z.1-(j:ℝ)*z.2 + -(z.1-(i:ℝ)*z.2) = ((i:ℝ)-(j:ℝ))*z.2 by ring, abs_neg] at hhigh
  have hz : z.2/4 ≤ |z.1-(j:ℝ)*z.2| := by linarith
  have hn : (z.2/4)^2 ≤ (z.1-(j:ℝ)*z.2)^2 := by nlinarith [sq_abs (z.1-(j:ℝ)*z.2), abs_nonneg (z.1-(j:ℝ)*z.2)]
  simp [bump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hn)]

lemma test_integral {k δ} (hδ : 0 < δ) (s : Segment k δ) : 0 < ∫ t in s.l..s.r, evalX (test k δ) (s.γ t) := by
  have ht : (0 : ℝ) ∈ Icc s.l s.r := ⟨s.hl.le,s.hr.le⟩
  have hγ : ContinuousOn s.γ (Icc s.l s.r) := fun t ht => (s.hd t ht).continuousAt.continuousWithinAt
  apply intervalIntegral.integral_pos (s.hl.trans s.hr) ((smooth_evalX (test_sm k δ)).continuous.comp_continuousOn hγ)
  · intro t _
    change 0 ≤ evalX (test k δ) (s.γ t)
    rw [test_eval]; exact mul_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) (by positivity)
  · refine ⟨0, ht, ?_⟩
    change 0 < evalX (test k δ) (s.γ 0)
    rw [test_eval]
    apply mul_pos _ (field_nonzero (fun hz => (s.hy 0 ht).ne' (by rw [hz]; rfl)))
    unfold bump
    apply mul_pos
    · apply expNegInvGlue.pos_of_pos
      rw [s.hcenter]
      simpa using sq_pos_of_pos hδ
    · apply expNegInvGlue.pos_of_pos
      have hs := s.hs 0 ht
      nlinarith [sq_abs ((s.γ 0).1 - (k:ℝ)*(s.γ 0).2), s.hy 0 ht, abs_nonneg ((s.γ 0).1 - (k:ℝ)*(s.γ 0).2)]

lemma finite_obstruction {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] V)
    (hf : hasFiniteCodimension (LinearMap.range L))
    (h : ∀ n : ℕ, ∃ A : Fin n → V, ∀ (c : Fin n → ℝ), (∑ i, c i • A i) ∈ LinearMap.range L → ∀ i, c i = 0) : False := by
  let R := LinearMap.range L
  have : FiniteDimensional ℝ (V ⧸ R) := hf
  let N := Module.finrank ℝ (V ⧸ R) + 1
  obtain ⟨A,hA⟩ := h N
  have hli : LinearIndependent ℝ (fun i => R.mkQ (A i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : R.mkQ (∑ i, c i • A i) = 0 := by simpa only [map_sum,map_smul] using hc
    exact hA c ((Submodule.Quotient.mk_eq_zero R).1 hc')
  have hn := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hn
  dsimp [N] at hn
  omega

set_option maxHeartbeats 1800000 in
lemma no_finite {V : Type*} [AddCommGroup V] [Module ℝ V] (e : V ≃ₗ[ℝ] OneForm) :
    ¬ finiteRangesOnSpaceAndQuotient
      (fun v => smoothOneForms (e v)) (fun v => closedOneForm (e v))
      (fun a b => isLieDerivative (e a) (e b)) := by
  classical
  rintro ⟨S,Z,L,hS,_,hL,_,hf,_⟩
  apply finite_obstruction L hf
  intro N
  have hs' : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i : Fin (N+1), 0 < δ → Nonempty (Segment i.val δ) := eventually_all.2 (fun i => segments i.val)
  have hh := (hs'.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    ((eventually_lt_nhds (show (0:ℝ) < 1/256 by norm_num)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have hn : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hseg,hlt⟩ := (hn.and hh).exists
  let s (i : Fin (N+1)) : Segment i.val δ := (hseg i hδ).some
  let j (i : Fin N) : Fin (N+1) := i.castSucc
  let k : Fin (N+1) := Fin.last N
  let A (i : Fin N) : S := ⟨e.symm (test i.val δ), by
    change e.symm (test i.val δ) ∈ (S : Set V)
    rw [hS]; change smoothOneForms (e (e.symm (test i.val δ)))
    rw [e.apply_symm_apply]
    exact test_sm _ _⟩
  refine ⟨A, ?_⟩
  intro c hm i
  obtain ⟨a,ha⟩ := hm
  let u := evalX (e a.val)
  have hua : ContDiff ℝ ∞ (e a.val) := by
    have h : a.val ∈ (S : Set V) := a.property
    rw [hS] at h
    exact h
  have hu := smooth_evalX hua
  have hD (z : Plane) : vanDerPolDerivative u z = ∑ i : Fin N, c i * evalX (test i.val δ) z := by
    have hact := congrFun (lie_evalX hua (hL a)) z
    rw [ha] at hact
    rw [hact]
    let F := (evalAt z).comp (e.toLinearMap.comp S.subtype)
    change F (∑ i, c i • A i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change c i * evalX (e (e.symm (test i.val δ))) z = _
    rw [e.apply_symm_apply]
  have hDzero (z : Plane) (hz : qIn z ≤ rad-δ ∨ rad+δ ≤ qIn z) : vanDerPolDerivative u z = 0 := by
    rw [hD]; simp [test_eval, bump_off_r _ hδ hz]
  have hr0 : 0 < rad := by norm_num [rad]
  have hleft (b : Fin (N+1)) : u ((s b).γ (s b).l) = u 0 :=
    inner_constant hu (show 0 < rad-δ by norm_num [rad] at * <;> linarith)
      (show rad-δ ≤ 1/16 by norm_num [rad] at * <;> linarith)
      (fun z hz => hDzero z (Or.inl hz)) (by rw [(s b).ha]; linarith)
  have hright (b : Fin (N+1)) : u ((s b).γ (s b).r) = u ((s k).γ (s k).r) := by
    refine const_arc (show 0 < rad+2*δ by positivity) (hu.differentiable (by simp)) ?_ (s b).hb (s k).hb ?_ ?_
    · intro z hz
      refine outer_gradient hu (show 0 < rad+δ by positivity) (show rad+δ ≤ 1/32 by norm_num [rad] at * <;> linarith)
        (fun z hz => hDzero z (Or.inr hz.le)) ?_ ?_ <;> rw [hz] <;> norm_num [rad] at * <;> linarith
    · exact (s b).hy _ ⟨(s b).hl.le.trans (s b).hr.le,le_rfl⟩
    · exact (s k).hy _ ⟨(s k).hl.le.trans (s k).hr.le,le_rfl⟩
  have hcurve (b : Fin (N+1)) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (s b).l (s b).r))
      (he : ∀ t ∈ Icc (s b).l (s b).r, vanDerPolDerivative u ((s b).γ t) = f t) :
      ∫ t in (s b).l..(s b).r, f t = u ((s b).γ (s b).r) - u ((s b).γ (s b).l) := by
    have hle := (s b).hl.le.trans (s b).hr.le
    have hd (t : ℝ) (ht : t ∈ Icc (s b).l (s b).r) : HasDerivAt (u ∘ (s b).γ) (f t) t := by
      rw [← he t ht]
      exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ((s b).hd t ht)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (by simpa [uIcc_of_le hle] using ht))
      (hf.intervalIntegrable_of_Icc hle)
  have hsOff (b : Fin (N+1)) (a : Fin N) (hne : b.val ≠ a.val) (t : ℝ) (ht : t ∈ Icc (s b).l (s b).r) :
      evalX (test a.val δ) ((s b).γ t) = 0 := by
    rw [test_eval, strip_off hne ((s b).hy t ht) ((s b).hs t ht),zero_mul]
  have hbase := hcurve k (fun _ => 0) continuousOn_const (by
    intro t ht
    rw [hD]
    apply Finset.sum_eq_zero
    intro a _
    rw [hsOff k a (by have h := a.isLt; dsimp [k]; omega) t ht,mul_zero])
  rw [intervalIntegral.integral_zero,hleft] at hbase
  have hci (t : ℝ) (ht : t ∈ Icc (s (j i)).l (s (j i)).r) :
      vanDerPolDerivative u ((s (j i)).γ t) = c i * evalX (test i.val δ) ((s (j i)).γ t) := by
    rw [hD, Finset.sum_eq_single i]
    · intro a _ ha
      rw [hsOff (j i) a (fun h => ha (Fin.ext h.symm)) t ht,mul_zero]
    · simp
  have hi := hcurve (j i) (fun t => c i * evalX (test i.val δ) ((s (j i)).γ t))
    (continuousOn_const.mul ((smooth_evalX (test_sm _ _)).continuous.comp_continuousOn
      (fun t ht => ((s (j i)).hd t ht).continuousAt.continuousWithinAt))) hci
  rw [intervalIntegral.integral_const_mul,hright,hleft,← hbase] at hi
  exact (mul_eq_zero.mp hi).resolve_right (test_integral hδ (s (j i))).ne'

end OMA.VDP

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269855.main) := by
  intro h
  exact OMA.VDP.no_finite (LinearEquiv.refl ℝ OneForm) h.2.2.2
