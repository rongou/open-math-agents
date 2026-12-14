import OMAReductions.R_mo_360993_R1

-- First proof: merged as PR 66639 by @jackpohladai. Shortened by removing the pasted proofs of the sibling steps R1.H2 and R1.H3 (the Bernstein-Widder / stable-mixture library and the digamma-series cubic inequality); this step is the compact-kernel representation for exponents up to 5/4 and only needs the section kept below.

section
namespace Mo360993Small

def P (w v : ℝ) := (4430+v*(4750+v*(3000+v*(-1250)))) + w*(18540+v*(13500+v*(-4500))) + w^2*(23040) + w^3*(7680)
def Q (w v : ℝ) := (-1155+v*(-1395+v*(-975+v*(-1750+v*(625))))) + w*(-6740+v*(-7860+v*(-6200+v*(4500)))) + w^2*(-12640+v*(-8160+v*(10400))) + w^3*(-7680+v*(7680))

def seriesNum (v : ℝ) :=
  210*(v-1)*(v+1)^6 + 70*(v-1)^3*(v+1)^4 +
  42*(v-1)^5*(v+1)^2 + 30*(v-1)^7

def lowNum (w v : ℝ) := 105*(v+1)^7 * P w v + seriesNum v * Q w v
def highNum (w v : ℝ) := 2*v*lowNum w v + 105*(v-1)^9 * Q w v

set_option maxHeartbeats 2400000 in
theorem lowNum_nonneg (w v : ℝ) (hw : 0 ≤ w) (hv : 1 ≤ v) : 0 ≤ lowNum w v := by
  by_cases h₃ : v < 3
  · let t := (v-1)/(3-v)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have he : v = (1+3*t)/(1+t) := by
      apply (eq_div_iff (by positivity : (1+t : ℝ) ≠ 0)).2
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h₃)]
      <;> ring
    rw [he]
    unfold lowNum P Q seriesNum
    field_simp
    ring_nf
    positivity
  by_cases h₄ : v < 4
  · let t := (v-3)/(4-v)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have he : v = (3+4*t)/(1+t) := by
      apply (eq_div_iff (by positivity : (1+t : ℝ) ≠ 0)).2
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h₄)]
      <;> ring
    rw [he]
    unfold lowNum P Q seriesNum
    field_simp
    ring_nf
    positivity
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le (le_of_not_gt h₄)
  unfold lowNum P Q seriesNum
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem highNum_nonneg (w v : ℝ) (hw : 0 ≤ w) (hv : 1 ≤ v) : 0 ≤ highNum w v := by
  by_cases h₃ : v < 3
  · let t := (v-1)/(3-v)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have he : v = (1+3*t)/(1+t) := by
      apply (eq_div_iff (by positivity : (1+t : ℝ) ≠ 0)).2
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h₃)]
      <;> ring
    rw [he]
    unfold highNum lowNum P Q seriesNum
    field_simp
    ring_nf
    positivity
  by_cases h₄ : v < 4
  · let t := (v-3)/(4-v)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have he : v = (3+4*t)/(1+t) := by
      apply (eq_div_iff (by positivity : (1+t : ℝ) ≠ 0)).2
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h₄)]
      <;> ring
    rw [he]
    unfold highNum lowNum P Q seriesNum
    field_simp
    ring_nf
    positivity
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le (le_of_not_gt h₄)
  unfold highNum lowNum P Q seriesNum
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem log_polynomial_nonneg (w v : ℝ) (hw : 0 ≤ w) (hv : 0 < v) : 0 ≤ P w v + Q w v * Real.log v := by
  by_cases hv₁ : v < 1
  · have hl := Real.log_nonpos hv.le hv₁.le
    let t := (1-v)/v
    have ht : 0 ≤ t := div_nonneg (by linarith) hv.le
    have he : v = 1/(1+t) := by dsimp [t]; field_simp; ring
    have hp : 0 ≤ P w v := by
      rw [he]; unfold P; field_simp; ring_nf; positivity
    have hq : Q w v ≤ 0 := by
      rw [← neg_nonneg, he]; unfold Q; field_simp; ring_nf; positivity
    exact add_nonneg hp (mul_nonneg_of_nonpos_of_nonpos hq hl)
  have hv₁ : 1 ≤ v := le_of_not_gt hv₁
  let z := (v-1)/(v+1)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz' : z < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have he : (1+z)/(1-z) = v := by
    dsimp [z]
    field_simp
    ring
  have lo := Real.sum_range_le_log_div hz hz' 4
  have hi := Real.log_div_le_sum_range_add hz hz' 4
  rw [he] at lo hi
  norm_num [Finset.sum_range_succ] at lo hi
  have denom : 0 < 105*(v+1)^7 := by positivity
  have hd : 0 < 1-z^2 := by nlinarith
  have heq : seriesNum v / (105*(v+1)^7) = 2*(z + z^3/3 + z^5/5 + z^7/7) := by
    unfold seriesNum z
    field_simp
    ring
  have er : 2 * z^9 / (1-z^2) = (v-1)^9/(2*v*(v+1)^7) := by
    apply (div_eq_div_iff (ne_of_gt hd) (by positivity)).2
    dsimp [z]
    field_simp [hv.ne']
    <;> ring
  by_cases hq : 0 ≤ Q w v
  · have hl : seriesNum v / (105*(v+1)^7) ≤ Real.log v := by rw [heq]; linarith
    have h := lowNum_nonneg w v hw hv₁
    unfold lowNum at h
    have hp : 0 ≤ P w v + Q w v * (seriesNum v / (105*(v+1)^7)) := by
      field_simp
      linarith
    nlinarith only [hp, mul_nonneg hq (sub_nonneg.mpr hl)]
  · have hu : Real.log v ≤ seriesNum v / (105*(v+1)^7) + (v-1)^9/(2*v*(v+1)^7) := by
      rw [heq, ← er, mul_div_assoc]
      linarith
    have h := highNum_nonneg w v hw hv₁
    unfold highNum lowNum at h
    have hp : 0 ≤ P w v + Q w v * (seriesNum v / (105*(v+1)^7) + (v-1)^9/(2*v*(v+1)^7)) := by
      field_simp
      nlinarith only [h]
    nlinarith only [hp, mul_nonneg (neg_nonneg.mpr (le_of_not_ge hq)) (sub_nonneg.mpr hu)]

end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory
open scoped Topology

def poly0 (a v L : ℝ) := (2 : ℝ) + (1 : ℝ)*v^1*L

noncomputable def jet0 (a x : ℝ) := Real.exp (-x^a) / x^0 * poly0 a (x^a) (Real.log (x^a))

def poly1 (a v L : ℝ) := (1 : ℝ)*a^1*v^1 + (-1 : ℝ)*a^1*v^1*L + (1 : ℝ)*a^1*v^2*L

noncomputable def jet1 (a x : ℝ) := Real.exp (-x^a) / x^2 * poly1 a (x^a) (Real.log (x^a))

def poly2 (a v L : ℝ) := (2 : ℝ)*a^1*v^1 + (-2 : ℝ)*a^1*v^1*L + (2 : ℝ)*a^1*v^2*L + (1 : ℝ)*a^2*v^1*L + (-3 : ℝ)*a^2*v^2*L + (1 : ℝ)*a^2*v^3*L

noncomputable def jet2 (a x : ℝ) := Real.exp (-x^a) / x^3 * poly2 a (x^a) (Real.log (x^a))

def poly3 (a v L : ℝ) := (6 : ℝ)*a^1*v^1 + (-6 : ℝ)*a^1*v^1*L + (6 : ℝ)*a^1*v^2*L + (5 : ℝ)*a^2*v^1*L + (-15 : ℝ)*a^2*v^2*L + (5 : ℝ)*a^2*v^3*L + (-1 : ℝ)*a^3*v^1 + (-1 : ℝ)*a^3*v^1*L + (3 : ℝ)*a^3*v^2 + (7 : ℝ)*a^3*v^2*L + (-1 : ℝ)*a^3*v^3 + (-6 : ℝ)*a^3*v^3*L + (1 : ℝ)*a^3*v^4*L

noncomputable def jet3 (a x : ℝ) := Real.exp (-x^a) / x^4 * poly3 a (x^a) (Real.log (x^a))

def poly4 (a v L : ℝ) := (24 : ℝ)*a^1*v^1 + (-24 : ℝ)*a^1*v^1*L + (24 : ℝ)*a^1*v^2*L + (26 : ℝ)*a^2*v^1*L + (-78 : ℝ)*a^2*v^2*L + (26 : ℝ)*a^2*v^3*L + (-9 : ℝ)*a^3*v^1 + (-9 : ℝ)*a^3*v^1*L + (27 : ℝ)*a^3*v^2 + (63 : ℝ)*a^3*v^2*L + (-9 : ℝ)*a^3*v^3 + (-54 : ℝ)*a^3*v^3*L + (9 : ℝ)*a^3*v^4*L + (2 : ℝ)*a^4*v^1 + (1 : ℝ)*a^4*v^1*L + (-14 : ℝ)*a^4*v^2 + (-15 : ℝ)*a^4*v^2*L + (12 : ℝ)*a^4*v^3 + (25 : ℝ)*a^4*v^3*L + (-2 : ℝ)*a^4*v^4 + (-10 : ℝ)*a^4*v^4*L + (1 : ℝ)*a^4*v^5*L

noncomputable def jet4 (a x : ℝ) := Real.exp (-x^a) / x^5 * poly4 a (x^a) (Real.log (x^a))

set_option maxHeartbeats 2400000 in
theorem jet_vderiv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^a) (a*x^a/x) x := by
  convert Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne') using 1
  rw [Real.rpow_sub hx, Real.rpow_one]
  ring

set_option maxHeartbeats 2400000 in
theorem jet_logderiv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log (t^a)) (a/x) x := by
  have hv := jet_vderiv a hx
  have hv' := Real.rpow_pos_of_pos hx a
  convert (hv.log hv'.ne') using 1
  field_simp

set_option maxHeartbeats 2400000 in
theorem jet0_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet0 a) (-x*jet1 a x) x := by
  have hv := jet_vderiv a hx
  have hl := jet_logderiv a hx
  have he := (hv.neg.exp).div ((hasDerivAt_id x).pow 0) (pow_ne_zero 0 hx.ne')
  have hd := he.mul ((hasDerivAt_const x (2 : ℝ)).add (((hasDerivAt_const x (1 : ℝ)).mul (hv.pow 1)).mul hl))
  unfold jet0 jet1 poly0 poly1
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp
  ring

set_option maxHeartbeats 2400000 in
theorem jet1_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet1 a) (-jet2 a x) x := by
  have hv := jet_vderiv a hx
  have hl := jet_logderiv a hx
  have he := (hv.neg.exp).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx.ne')
  have hd := he.mul (((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).add ((((hasDerivAt_const x (-1 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 2)).mul hl))
  unfold jet1 jet2 poly1 poly2
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp
  ring

set_option maxHeartbeats 2400000 in
theorem jet2_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet2 a) (-jet3 a x) x := by
  have hv := jet_vderiv a hx
  have hl := jet_logderiv a hx
  have he := (hv.neg.exp).div ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 hx.ne')
  have hd := he.mul ((((((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).add ((((hasDerivAt_const x (-2 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 2)).mul hl)).add ((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (-3 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 2)).mul hl)).add ((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 3)).mul hl))
  unfold jet2 jet3 poly2 poly3
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp
  ring

set_option maxHeartbeats 2400000 in
theorem jet3_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet3 a) (-jet4 a x) x := by
  have hv := jet_vderiv a hx
  have hl := jet_logderiv a hx
  have he := (hv.neg.exp).div ((hasDerivAt_id x).pow 4) (pow_ne_zero 4 hx.ne')
  have hd := he.mul (((((((((((((((hasDerivAt_const x (6 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).add ((((hasDerivAt_const x (-6 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (6 : ℝ)).mul (hasDerivAt_const x (a^1))).mul (hv.pow 2)).mul hl)).add ((((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 1)).mul hl)).add ((((hasDerivAt_const x (-15 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 2)).mul hl)).add ((((hasDerivAt_const x (5 : ℝ)).mul (hasDerivAt_const x (a^2))).mul (hv.pow 3)).mul hl)).add (((hasDerivAt_const x (-1 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 1))).add ((((hasDerivAt_const x (-1 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 1)).mul hl)).add (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 2))).add ((((hasDerivAt_const x (7 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 2)).mul hl)).add (((hasDerivAt_const x (-1 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 3))).add ((((hasDerivAt_const x (-6 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 3)).mul hl)).add ((((hasDerivAt_const x (1 : ℝ)).mul (hasDerivAt_const x (a^3))).mul (hv.pow 4)).mul hl))
  unfold jet3 jet4 poly3 poly4
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp
  ring

end Mo360993Small

open Real Set Filter MeasureTheory
open scoped Topology
namespace Mo360993Small

set_option maxHeartbeats 2400000 in
theorem jet4_nonneg {a t : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) (ht : 0 < t) :
    0 ≤ jet4 a t := by
  let w := 5/(4*a)-1
  let v := t^a
  have hv : 0 < v := Real.rpow_pos_of_pos ht a
  have hw : 0 ≤ w := by
    dsimp [w]; rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have h := log_polynomial_nonneg w v hw hv
  have hpoly : poly4 a v (Real.log v) = (a^4/625)*v*(P w v + Q w v * Real.log v) := by
    unfold poly4 P Q w
    field_simp
    ring
  change 0 ≤ Real.exp (-v)/t^5 * poly4 a v (Real.log v)
  rw [hpoly]
  positivity

set_option maxHeartbeats 2400000 in
theorem exp_poly_limit (n : ℕ) :
    Tendsto (fun v : ℝ => v^n*Real.exp (-v)*Real.log v) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le) (Real.log_nonneg hv)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have h := Real.log_le_self (by linarith : 0 ≤ v)
    rw [pow_succ]
    nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg (by linarith : 0 ≤ v) n)
      (Real.exp_pos (-v)).le) (sub_nonneg.mpr h)]

set_option maxHeartbeats 2400000 in
theorem damped0_limit (a : ℝ) :
    Tendsto (fun v : ℝ => Real.exp (-v)*poly0 a v (Real.log v)) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul ((2 : ℝ)*a^0)
  have h1 := (exp_poly_limit 1).const_mul ((1 : ℝ)*a^0)
  convert! (h0.add h1) using 1
  · funext v; unfold poly0; ring
  · ring

set_option maxHeartbeats 2400000 in
theorem damped1_limit (a : ℝ) :
    Tendsto (fun v : ℝ => Real.exp (-v)*poly1 a v (Real.log v)) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ((1 : ℝ)*a^1)
  have h1 := (exp_poly_limit 1).const_mul ((-1 : ℝ)*a^1)
  have h2 := (exp_poly_limit 2).const_mul ((1 : ℝ)*a^1)
  convert! ((h0.add h1).add h2) using 1
  · funext v; unfold poly1; ring
  · ring

set_option maxHeartbeats 2400000 in
theorem damped2_limit (a : ℝ) :
    Tendsto (fun v : ℝ => Real.exp (-v)*poly2 a v (Real.log v)) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ((2 : ℝ)*a^1)
  have h1 := (exp_poly_limit 1).const_mul ((-2 : ℝ)*a^1)
  have h2 := (exp_poly_limit 2).const_mul ((2 : ℝ)*a^1)
  have h3 := (exp_poly_limit 1).const_mul ((1 : ℝ)*a^2)
  have h4 := (exp_poly_limit 2).const_mul ((-3 : ℝ)*a^2)
  have h5 := (exp_poly_limit 3).const_mul ((1 : ℝ)*a^2)
  convert! (((((h0.add h1).add h2).add h3).add h4).add h5) using 1
  · funext v; unfold poly2; ring
  · ring

set_option maxHeartbeats 2400000 in
theorem damped3_limit (a : ℝ) :
    Tendsto (fun v : ℝ => Real.exp (-v)*poly3 a v (Real.log v)) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ((6 : ℝ)*a^1)
  have h1 := (exp_poly_limit 1).const_mul ((-6 : ℝ)*a^1)
  have h2 := (exp_poly_limit 2).const_mul ((6 : ℝ)*a^1)
  have h3 := (exp_poly_limit 1).const_mul ((5 : ℝ)*a^2)
  have h4 := (exp_poly_limit 2).const_mul ((-15 : ℝ)*a^2)
  have h5 := (exp_poly_limit 3).const_mul ((5 : ℝ)*a^2)
  have h6 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ((-1 : ℝ)*a^3)
  have h7 := (exp_poly_limit 1).const_mul ((-1 : ℝ)*a^3)
  have h8 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul ((3 : ℝ)*a^3)
  have h9 := (exp_poly_limit 2).const_mul ((7 : ℝ)*a^3)
  have h10 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul ((-1 : ℝ)*a^3)
  have h11 := (exp_poly_limit 3).const_mul ((-6 : ℝ)*a^3)
  have h12 := (exp_poly_limit 4).const_mul ((1 : ℝ)*a^3)
  convert! ((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12) using 1
  · funext v; unfold poly3; ring
  · ring


noncomputable def compactP (t x : ℝ) := (t^4-6*t^2*x^2+8*t*x^3-3*x^4)/12
noncomputable def compactD (t x : ℝ) := (4*t^3-12*t*x^2+8*x^3)/12
noncomputable def compactDD (t x : ℝ) := (12*t^2-12*x^2)/12

set_option maxHeartbeats 2400000 in
theorem compactP_pos {x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t) : 0 ≤ compactP t x := by
  have he : compactP t x = (t-x)^3*(t+3*x)/12 := by unfold compactP; ring
  rw [he]
  exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht) _) (by linarith)) (by norm_num)

set_option maxHeartbeats 2400000 in
theorem compact_der (t x : ℝ) :
    HasDerivAt (fun t => compactP t x) (compactD t x) t ∧
    HasDerivAt (fun t => compactD t x) (compactDD t x) t ∧
    HasDerivAt (fun t => compactDD t x) (2*t) t := by
  have h := hasDerivAt_id t
  unfold compactP compactD compactDD
  refine ⟨?_, ?_, ?_⟩
  · convert! (((((h.pow 4).sub (((h.pow 2).const_mul 6).mul_const (x^2))).add
      ((h.const_mul 8).mul_const (x^3))).sub_const (3*x^4)).div_const 12) using 1 <;> dsimp <;> ring
  · convert! (((((h.pow 3).const_mul 4).sub ((h.const_mul 12).mul_const (x^2))).add_const (8*x^3)).div_const 12) using 1 <;> dsimp <;> ring
  · convert! ((((h.pow 2).const_mul 12).sub_const (12*x^2)).div_const 12) using 1 <;> dsimp <;> ring

noncomputable def primitive (a x t : ℝ) :=
  compactP t x * jet3 a t + compactD t x * jet2 a t + compactDD t x * jet1 a t + 2*jet0 a t

set_option maxHeartbeats 2400000 in
theorem primitive_der {t : ℝ} (a x : ℝ) (ht : 0 < t) :
    HasDerivAt (primitive a x) (-(compactP t x * jet4 a t)) t := by
  obtain ⟨h₀,h₁,h₂⟩ := compact_der t x
  have d := (((h₀.mul (jet3_deriv a ht)).add (h₁.mul (jet2_deriv a ht))).add
    (h₂.mul (jet1_deriv a ht))).add ((jet0_deriv a ht).const_mul 2)
  unfold primitive
  convert! d using 1
  try simp only [Pi.add_apply, Pi.mul_apply]
  ring

set_option maxHeartbeats 2400000 in
theorem primitive_limit {a : ℝ} (ha : 0 < a) (x : ℝ) : Tendsto (primitive a x) atTop (𝓝 0) := by
  have h := tendsto_rpow_atTop ha
  have hz : Tendsto (fun t : ℝ => x/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hP := (((((tendsto_const_nhds (x := (1 : ℝ))).sub ((hz.pow 2).const_mul 6)).add
    ((hz.pow 3).const_mul 8)).sub ((hz.pow 4).const_mul 3)).div_const 12)
  have hD := ((((tendsto_const_nhds (x := (4 : ℝ))).sub ((hz.pow 2).const_mul 12)).add
    ((hz.pow 3).const_mul 8)).div_const 12)
  have hDD := ((tendsto_const_nhds (x := (12 : ℝ))).sub ((hz.pow 2).const_mul 12)).div_const 12
  have H := (((hP.mul ((damped3_limit a).comp h)).add (hD.mul ((damped2_limit a).comp h))).add
    (hDD.mul ((damped1_limit a).comp h))).add (((damped0_limit a).comp h).const_mul 2)
  apply Tendsto.congr' _ (by simpa using H)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  try simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
  unfold primitive compactP compactD compactDD jet0 jet1 jet2 jet3
  field_simp <;> ring

set_option maxHeartbeats 2400000 in
theorem kernel_mixture {a x : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) (hx : 0 < x) :
    IntegrableOn (fun t => compactP t x * jet4 a t) (Ioi x) ∧
    (∫ t in Ioi x, compactP t x * jet4 a t) = 2*jet0 a x := by
  have hd : ∀ t ∈ Ici x, HasDerivAt (fun t => -primitive a x t) (compactP t x * jet4 a t) t := by
    intro t ht
    convert! ((primitive_der a x (hx.trans_le ht)).neg) using 1
    ring
  have hs : ∀ t ∈ Ioi x, 0 ≤ compactP t x * jet4 a t :=
    fun t ht => mul_nonneg (compactP_pos hx.le (le_of_lt ht)) (jet4_nonneg ha hab (hx.trans ht))
  have hl : Tendsto (fun t => -primitive a x t) atTop (𝓝 0) := by simpa using (primitive_limit ha x).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hs hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hs hl]
  unfold primitive compactP compactD compactDD
  ring
end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory

noncomputable def compactPoly (t x : ℝ) := (t^4-6*t^2*x^2+8*t*x^3-3*x^4)/12
noncomputable def cosineProfile (z : ℝ) :=
  if z = 0 then (1/30 : ℝ) else 2*(z*(2+Real.cos z)-3*Real.sin z)/z^5

noncomputable def sinePoly (t w x : ℝ) := (t^4/(12*w)+t^2/w^3-6/w^5)*x^0 + (-4*t/w^3)*x^1 + (-t^2/(2*w)+3/w^3)*x^2 + (2*t/(3*w))*x^3 + (-1/(4*w))*x^4

noncomputable def cosPoly (t w x : ℝ) := (-4*t/w^4)*x^0 + (-t^2/w^2+6/w^4)*x^1 + (2*t/w^2)*x^2 + (-1/w^2)*x^3

noncomputable def zeroPoly (t x : ℝ) := (t^4/12)*x^1 + (-t^2/6)*x^3 + (t/6)*x^4 + (-1/20)*x^5

set_option maxHeartbeats 2400000 in
theorem cosineProfile_even (z : ℝ) : cosineProfile |z| = cosineProfile z := by
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
  rw [abs_of_nonpos hz]
  unfold cosineProfile
  by_cases h : z = 0
  · simp [h]
  simp only [neg_eq_zero, h, ↓reduceIte, Real.cos_neg, Real.sin_neg]
  ring

set_option maxHeartbeats 2400000 in
theorem compact_cosine_integral (t w : ℝ) (ht : 0 < t) :
    (∫ x in (0 : ℝ)..t, Real.cos (w*x)*compactPoly t x) = t^5*cosineProfile |w*t| := by
  rw [cosineProfile_even]
  have hi : IntervalIntegrable (fun x : ℝ => Real.cos (w*x)*compactPoly t x) volume 0 t :=
    Continuous.intervalIntegrable (by unfold compactPoly; fun_prop) _ _
  by_cases hw : w = 0
  · subst w
    simp only [zero_mul, Real.cos_zero, one_mul, cosineProfile, if_true]
    have hd (x : ℝ) : HasDerivAt (zeroPoly t) (compactPoly t x) x := by
      unfold zeroPoly compactPoly
      convert! ((((((hasDerivAt_id x).pow 1).const_mul (t^4/12 : ℝ)).add (((hasDerivAt_id x).pow 3).const_mul (-t^2/6 : ℝ))).add (((hasDerivAt_id x).pow 4).const_mul (t/6 : ℝ))).add (((hasDerivAt_id x).pow 5).const_mul (-1/20 : ℝ))) using 1
      simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, id_eq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by unfold compactPoly; fun_prop) _ _)]
    unfold zeroPoly; ring
  have hd (x : ℝ) : HasDerivAt (fun y => Real.sin (w*y)*sinePoly t w y + Real.cos (w*y)*cosPoly t w y)
      (Real.cos (w*x)*compactPoly t x) x := by
    have hs := (((((((hasDerivAt_id x).pow 0).const_mul (t^4/(12*w)+t^2/w^3-6/w^5 : ℝ)).add (((hasDerivAt_id x).pow 1).const_mul (-4*t/w^3 : ℝ))).add (((hasDerivAt_id x).pow 2).const_mul (-t^2/(2*w)+3/w^3 : ℝ))).add (((hasDerivAt_id x).pow 3).const_mul (2*t/(3*w) : ℝ))).add (((hasDerivAt_id x).pow 4).const_mul (-1/(4*w) : ℝ)))
    have hc := ((((((hasDerivAt_id x).pow 0).const_mul (-4*t/w^4 : ℝ)).add (((hasDerivAt_id x).pow 1).const_mul (-t^2/w^2+6/w^4 : ℝ))).add (((hasDerivAt_id x).pow 2).const_mul (2*t/w^2 : ℝ))).add (((hasDerivAt_id x).pow 3).const_mul (-1/w^2 : ℝ)))
    have h := (hasDerivAt_id x).const_mul w
    unfold compactPoly sinePoly cosPoly
    convert! ((h.sin.mul hs).add (h.cos.mul hc)) using 1
    simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  unfold cosineProfile cosPoly sinePoly
  simp only [mul_zero, Real.sin_zero, zero_mul, Real.cos_zero, one_mul, if_neg (mul_ne_zero hw ht.ne')]
  field_simp
  ring
end Mo360993Small

namespace Mo360993Small
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable def triangle (a x t : ℝ) := if x < t then compactP t x * jet4 a t else 0

set_option maxHeartbeats 2400000 in
theorem triangle_meas (a : ℝ) : Measurable (fun p : ℝ × ℝ => triangle a p.1 p.2) := by
  unfold triangle jet4 compactP poly4
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const

set_option maxHeartbeats 2400000 in
theorem triangle_integral {a x : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) (hx : 0 < x) :
    IntegrableOn (triangle a x) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), triangle a x t) = 2*jet0 a x := by
  have h := kernel_mixture ha hab hx
  have he : triangle a x = (Ioi x).indicator (fun t => compactP t x * jet4 a t) := by
    funext t; rfl
  rw [he]
  simpa only [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_left.mpr hx.le] using h

set_option maxHeartbeats 2400000 in
theorem log_factor_bound (u : ℝ) (hu : 0 < u) :
    |2 + u * Real.log u| ≤ 11 * Real.exp (u/2) := by
  have h₁ := Real.log_le_sub_one_of_pos hu
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h₂
  have hmul := mul_le_mul_of_nonneg_left h₂ hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at hmul
  have he := Real.pow_div_factorial_le_exp (u/2) (by positivity) 2
  norm_num at he
  have hge : 1 ≤ Real.exp (u/2) := Real.one_le_exp (by positivity)
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ hu.le]

set_option maxHeartbeats 2400000 in
theorem jet0_integrable {a : ℝ} (ha : 0 < a) : IntegrableOn (jet0 a) (Ioi 0) := by
  have he := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) ha (b := 1/2) (by norm_num)
  simp only [Real.rpow_zero, one_mul] at he
  apply (he.const_mul 11).mono' (by unfold jet0 poly0; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  let v := x^a
  have hv : 0 < v := Real.rpow_pos_of_pos hx a
  simp only [jet0, pow_zero, div_one, poly0, pow_one, one_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-v)*(11*Real.exp (v/2)) :=
      mul_le_mul_of_nonneg_left (log_factor_bound v hv) (Real.exp_pos _).le
    _ = 11*Real.exp (-(1/2)*v) := by
      rw [show -(1/2)*v = -v+v/2 by ring, Real.exp_add]; ring

set_option maxHeartbeats 2400000 in
theorem triangle_swap {a : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) :
    Integrable (fun p : ℝ × ℝ => triangle a p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff (triangle_meas a).aestronglyMeasurable]
  have hp := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  refine ⟨hp.mono (fun x hx => (triangle_integral ha hab hx).1), ?_⟩
  apply ((jet0_integrable ha).const_mul 2).congr
  filter_upwards [hp] with x hx
  rw [← (triangle_integral ha hab hx).2]
  apply integral_congr_ae
  filter_upwards [hp] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg]
  unfold triangle
  split_ifs with h
  · exact mul_nonneg (compactP_pos (le_of_lt hx) h.le) (jet4_nonneg ha hab ht)
  · rfl

set_option maxHeartbeats 2400000 in
theorem triangle_cosine (a w t : ℝ) (ht : 0 < t) :
    (∫ x in Ioi (0 : ℝ), Real.cos (w*x)*triangle a x t) =
      (t^5*jet4 a t)*cosineProfile |w*t| := by
  have he : (fun x => Real.cos (w*x)*triangle a x t) = (Iio t).indicator
      (fun x => (Real.cos (w*x)*compactPoly t x)*jet4 a t) := by
    funext x; by_cases hx : x < t <;> simp [triangle, Set.indicator, hx, compactP, compactPoly, mul_assoc]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hi : Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t := by ext x; exact and_comm
  rw [hi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_mul_const, compact_cosine_integral t w ht]
  ring

set_option maxHeartbeats 2400000 in
theorem spectral_small {a : ℝ} (ha : 0 < a) (hab : a ≤ 5/4) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ w : ℝ, (∫ x : ℝ, Real.cos (w*x)*jet0 a |x|) = ∫ t, cosineProfile |w*t| ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let ρ (t : ℝ) := t^5*jet4 a t
  have hp : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hρpos : 0 ≤ᵐ[ν] ρ := hp.mono (fun t ht => mul_nonneg (pow_nonneg ht.le _) (jet4_nonneg ha hab ht))
  have hρmeas : Measurable ρ := by unfold ρ jet4 poly4; fun_prop
  have hij := triangle_swap ha hab
  have hρint : Integrable ρ ν := by
    apply (hij.integral_prod_right.const_mul 30).congr
    filter_upwards [hp] with t ht
    have he := triangle_cosine a 0 t ht
    simp only [zero_mul, Real.cos_zero, one_mul, abs_zero, cosineProfile, if_true] at he
    dsimp only [ρ]; rw [he]; ring
  refine ⟨ν.withDensity (fun t => ENNReal.ofReal (ρ t)), ⟨?_⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hρint.2
  intro w
  have he : (∫ x : ℝ, Real.cos (w*x)*jet0 a |x|) =
      2 * ∫ x in Ioi (0 : ℝ), Real.cos (w*x)*jet0 a x := by
    rw [← integral_comp_abs]
    apply integral_congr_ae
    filter_upwards with x
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, mul_neg, Real.cos_neg]
  have hs : Integrable (Function.uncurry (fun x t : ℝ => Real.cos (w*x)*triangle a x t)) (ν.prod ν) := by
    apply hij.bdd_mul (c := 1)
    · exact (by fun_prop : Measurable (fun p : ℝ × ℝ => Real.cos (w*p.1))).aestronglyMeasurable
    · exact .of_forall (fun p => by simpa using Real.abs_cos_le_one (w*p.1))
  rw [he, ← integral_const_mul, integral_withDensity_eq_integral_toReal_smul hρmeas.ennreal_ofReal
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  calc
    _ = ∫ x, ∫ t, Real.cos (w*x)*triangle a x t ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      rw [integral_const_mul, (triangle_integral ha hab hx).2]
      ring
    _ = _ := by
      rw [integral_integral_swap hs]
      apply integral_congr_ae
      filter_upwards [hp, hρpos] with t ht ht'
      rw [triangle_cosine a w t ht, ENNReal.toReal_ofReal ht', smul_eq_mul]

end Mo360993Small

theorem Mo360993Full.small : OMA.R_mo_360993_R1.H1 := by
  intro a ha hab
  obtain ⟨μ, hμ, h⟩ := Mo360993Small.spectral_small ha hab
  refine ⟨μ, hμ, ?_⟩
  intro w
  specialize h (-2*Real.pi*w)
  convert! h using 1
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    have he : -2*Real.pi*x*w = -2*Real.pi*w*x := by ring
    rw [he]
    simp [Mo360993Small.jet0, Mo360993Small.poly0]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    have he : -2*Real.pi*w*t = -(2*Real.pi*w*t) := by ring
    simp [Mo360993Small.cosineProfile, he]
end

theorem OMA.solution : OMA.R_mo_360993_R1.H1 := Mo360993Full.small
