import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

-- Reused by lts-wiki: OMA.R_Erdos99_erdos_99_R2_H2_R1.H4 states the same proposition as OMA.R_Erdos99_erdos_99_R2_H1_R1.H4,
-- solved in proofs/Erdos99.erdos_99.R2.H1.R1.H4.lean (LTS ed4cbce). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed4cbce778326d3b318553dd1201b43fc4d0ed92/proofs/Erdos99.erdos_99.R2.H1.R1.H4.lean (via LTS Wiki)

namespace Voro99

open Set Metric MeasureTheory
open scoped ENNReal

theorem arc_budget {T : ℝ} [Fact (0 < T)] {ι : Type*}
    (s : Finset ι) (x : ι → AddCircle T) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (hsmall : ∀ i ∈ s, 2 * r i ≤ T)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j ≤ dist (x i) (x j)) :
    2 * (∑ i ∈ s, r i) ≤ T := by
  let B : ι → Set (AddCircle T) := fun i => ball (x i) (r i)
  have hd : (↑s : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hzi := Metric.mem_ball.mp hz
    have hzj := Metric.mem_ball.mp hz'
    have htri := dist_triangle (x i) z (x j)
    rw [dist_comm (x i) z] at htri
    exact (not_lt_of_ge (hsep i hi j hj hij)) (lt_of_le_of_lt htri (add_lt_add hzi hzj))
  have hæ : ∀ i ∈ s, volume (B i) = ENNReal.ofReal (2*r i) := by
    intro i hi
    rw [show B i = ball (x i) (r i) from rfl, ← measure_congr AddCircle.closedBall_ae_eq_ball,
      AddCircle.volume_closedBall, min_eq_right (hsmall i hi)]
  have hs : volume (⋃ i ∈ s, B i) = ∑ i ∈ s, volume (B i) :=
    measure_biUnion_finset hd (by intro i hi; exact measurableSet_ball)
  have hb : (∑ i ∈ s, ENNReal.ofReal (2*r i)) ≤ ENNReal.ofReal T := by
    rw [← Finset.sum_congr rfl hæ, ← hs, ← AddCircle.measure_univ]
    exact measure_mono (subset_univ _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (by norm_num) (hr i hi))] at hb
  have he := (ENNReal.ofReal_le_ofReal_iff (le_of_lt (Fact.out : 0 < T))).mp hb
  simpa only [Finset.mul_sum] using he



theorem cosine_threshold {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hr' : r ^ 2 ≤ 4 / 3) (hs' : s ^ 2 ≤ 4 / 3) :
    0 ≤ (r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s) ∧
    (r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s) ≤ 2 / 3 := by
  have hrp : 0 < r := by linarith
  have hsp : 0 < s := by linarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hden : 0 < 2 * r ^ 2 * s := by positivity
  have hprod : 1 ≤ r ^ 2 * s := by
    calc 1 = 1 * 1 := by norm_num
         _ ≤ r ^ 2 * s := mul_le_mul hr2 hs (by norm_num) (by positivity)
  constructor
  · exact div_nonneg (by linarith) hden.le
  · apply (div_le_iff₀ hden).2
    nlinarith

theorem sqrt_response {c : ℝ} (hc : 1 / 2 ≤ c) (hc' : c ≤ 5 / 8) :
    2 / 3 < Real.sqrt (1 - c ^ 2) := by
  have hsq : c ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by nlinarith
  have hp : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (1 - c ^ 2)
  nlinarith

theorem cap_endpoint {p L t : ℝ} (hp : 3.14 ≤ p)
    (hL : 1 ≤ L) (hL' : L ≤ 1.155) (ht : 0.030 ≤ t) :
    (L - 1) / 12 ≤ t * (1 - 6 / p * (L - 1)) := by
  have pp : 0 < p := by linarith
  have hA : 6 / p ≤ 6 / 3.14 :=
    (div_le_div_iff₀ pp (by norm_num)).2 (by linarith)
  have hB : 6 / p * (L - 1) ≤ (6 / 3.14 : ℝ) * 0.155 :=
    mul_le_mul hA (by linarith) (by linarith) (by norm_num)
  have hC : (0.703 : ℝ) ≤ 1 - 6 / p * (L - 1) := by norm_num at hB ⊢; linarith
  have hD : (0.030 : ℝ) * 0.703 ≤ t * (1 - 6 / p * (L - 1)) :=
    mul_le_mul ht hC (by norm_num) (by linarith)
  linarith


open Set Real

noncomputable def adjCos (r s : ℝ) : ℝ := (r ^ 2 + s ^ 2 - 1) / (2 * r * s)

theorem adjCos_comm (r s : ℝ) : adjCos r s = adjCos s r := by
  unfold adjCos
  congr 1 <;> ring

theorem adjCos_mono_left {r t s : ℝ} (hr : 1 ≤ r) (ht : r ≤ t) (hs : 1 ≤ s) (hss : s^2 ≤ 4/3) :
    adjCos r s ≤ adjCos t s := by
  have hrp : 0 < r := by linarith
  have htp : 0 < t := by linarith
  have hsp : 0 < s := by linarith
  have hh : 0 ≤ (t - r) * (r * t - s^2 + 1) := by
    refine mul_nonneg (sub_nonneg.mpr ht) ?_
    have : 1 ≤ r*t := one_le_mul_of_one_le_of_one_le hr (hr.trans ht)
    nlinarith
  unfold adjCos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hid : (t^2+s^2-1)*(2*r*s)-(r^2+s^2-1)*(2*t*s) =
      2*s*((t-r)*(r*t-s^2+1)) := by ring
  exact sub_nonneg.mp (hid.symm ▸ mul_nonneg (by positivity) hh)

theorem adjCos_bounds {L r s : ℝ} (hL : L ^ 2 = 4/3)
    (hr : r ∈ Icc 1 L) (hs : s ∈ Icc 1 L) :
    adjCos r s ∈ Icc (1/2) (5/8) := by
  have rr : r^2 ≤ 4/3 := by nlinarith [hr.1,hr.2]
  have ss : s^2 ≤ 4/3 := by nlinarith [hs.1,hs.2]
  have hL1 := hr.1.trans hr.2
  have m₁ := adjCos_mono_left hr.1 hr.2 hs.1 ss
  have m₂ := adjCos_mono_left hs.1 hs.2 hL1 (by linarith)
  have m₃ := adjCos_mono_left (le_refl 1) hr.1 (le_refl 1) (by norm_num)
  have m₄ := adjCos_mono_left (le_refl 1) hs.1 hr.1 rr
  rw [adjCos_comm 1 r, adjCos_comm s r] at m₄
  rw [adjCos_comm s L] at m₂
  have h0 : adjCos 1 1 = 1/2 := by norm_num [adjCos]
  have h1 : adjCos L L = 5/8 := by
    unfold adjCos
    have hden : 2*L*L = 8/3 := by nlinarith
    rw [hden,hL]
    norm_num
  exact ⟨h0 ▸ m₃.trans m₄, h1 ▸ m₁.trans m₂⟩

theorem adjCos_deriv {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    HasDerivAt (fun t => adjCos t s)
      ((r^2 - s^2 + 1)/(2*r^2*s)) r := by
  have hn := ((hasDerivAt_id r).pow 2).add_const (s^2-1)
  have hd := ((hasDerivAt_id r).const_mul 2).mul_const s
  have h := hn.div hd (by positivity)
  have hfun : (fun t => adjCos t s) =
      (fun x : ℝ => (id ^ 2) x + (s^2-1)) / (fun y : ℝ => 2 * id y * s) := by
    funext t
    simp only [adjCos, Pi.div_apply, Pi.pow_apply, id_eq]
    congr 1
    ring
  rw [hfun]
  convert h using 1
  all_goals first | rfl | (norm_num; field_simp [hr.ne',hs.ne']; ring)

theorem arccos_adjCos_lip {L s : ℝ} (hL : L ^ 2 = 4/3) (hs : s ∈ Icc 1 L)
    {r t : ℝ} (hr : r ∈ Icc 1 L) (ht : t ∈ Icc 1 L) :
    |arccos (adjCos t s) - arccos (adjCos r s)| ≤ |t-r| := by
  let f := fun u => arccos (adjCos u s)
  have hdiff : ∀ u ∈ Icc (1:ℝ) L, HasDerivAt f
      (-(1 / Real.sqrt (1 - (adjCos u s)^2)) * ((u^2-s^2+1)/(2*u^2*s))) u := by
    intro u hu
    have hb := adjCos_bounds hL hu hs
    exact (hasDerivAt_arccos (by linarith [hb.1]) (by linarith [hb.2])).comp u
      (adjCos_deriv (by linarith [hu.1]) (by linarith [hs.1]))
  have hbound : ∀ u ∈ Icc (1:ℝ) L, ‖deriv f u‖ ≤ 1 := by
    intro u hu
    rw [(hdiff u hu).deriv, Real.norm_eq_abs, abs_mul, abs_neg]
    have hb := adjCos_bounds hL hu hs
    have hsqrt := sqrt_response hb.1 hb.2
    have hd := cosine_threshold hu.1 hs.1 (by nlinarith [hu.1,hu.2])
      (by nlinarith [hs.1,hs.2])
    rw [abs_of_nonneg (by positivity),abs_of_nonneg hd.1]
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one (by linarith)).2 (hd.2.trans hsqrt.le)
  simpa only [Real.norm_eq_abs,one_mul,f] using
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hdiff u hu).differentiableAt) hbound (convex_Icc 1 L) hr ht

theorem angle_gap {L r s : ℝ} (hL : L ^ 2 = 4/3) (hr : r ∈ Icc 1 L)
    (hs : s ∈ Icc 1 L) :
    Real.pi/3 - (r-1) - (s-1) ≤ arccos (adjCos r s) := by
  have hh : (1:ℝ) ∈ Icc 1 L := ⟨le_rfl,hr.1.trans hr.2⟩
  have x := arccos_adjCos_lip hL hs hh hr
  have y := arccos_adjCos_lip hL hh hh hs
  rw [adjCos_comm s 1] at y
  have h0 : arccos (adjCos 1 1) = Real.pi/3 := by
    rw [show adjCos 1 1 = 1/2 by norm_num [adjCos], ← cos_pi_div_three]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  rw [h0] at y
  have hx := (abs_le.mp x).1
  have hy := (abs_le.mp y).1
  rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at hx
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hy
  linarith


open Set

theorem cap_charge {p L : ℝ} (f : ℝ → ℝ)
    (hp : 3.14 ≤ p) (hL : 1 < L) (hL' : L ≤ 1.155)
    (hf : ConvexOn ℝ (Icc 1 L) f) (hf1 : 0.030 ≤ f 1) (hfL : f L = 0)
    {r : ℝ} (hr : r ∈ Icc 1 L) :
    f r + (r-1)/12 ≤ f 1 * (1-(6/p)*(r-1)) := by
  let a := (L-r)/(L-1)
  let b := (r-1)/(L-1)
  have hL0 : 0 < L-1 := by linarith
  have ha : 0 ≤ a := by
    exact div_nonneg (sub_nonneg.mpr hr.2) hL0.le
  have hb : 0 ≤ b := by
    exact div_nonneg (sub_nonneg.mpr hr.1) hL0.le
  have hsum : a+b=1 := by
    dsimp [a,b]
    field_simp [hL0.ne']
    ring
  have hrw : a * 1 + b * L = r := by
    dsimp [a,b]
    field_simp [hL0.ne']
    ring
  have hx := hf.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) ha hb hsum
  simp only [smul_eq_mul, hrw, hfL, mul_zero, add_zero] at hx
  have hy : (r-1)/12 = b*((L-1)/12) := by
    dsimp [b]
    field_simp [hL0.ne']
  have hz : (r-1) = b*(L-1) := by
    dsimp [b]
    field_simp [hL0.ne']
  calc
    _ ≤ a * f 1 + b*((L-1)/12) := by rw [← hy]; linarith
    _ ≤ a * f 1 + b*(f 1 * (1 - 6 / p * (L - 1))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (cap_endpoint hp hL.le hL' hf1) hb) _
    _ = _ := by
      rw [hz]
      rw [show a=1-b by linarith]
      ring



open scoped InnerProductSpace

theorem bad_bisector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x p q : E) :
    dist x q ≤ dist x p ↔ ‖q-p‖^2 ≤ 2 * ⟪x-p,q-p⟫_ℝ := by
  have he : x - q = (x-p) - (q-p) := by abel
  have hn := norm_sub_sq_real (x-p) (q-p)
  rw [dist_eq_norm,dist_eq_norm,he]
  have h1 := norm_nonneg ((x-p)-(q-p))
  have h2 := norm_nonneg (x-p)
  constructor
  · intro h
    have hh := pow_le_pow_left₀ h1 h 2
    linarith
  · intro h
    have hh : ‖(x-p)-(q-p)‖^2 ≤ ‖x-p‖^2 := by linarith
    by_contra! hbad
    have hh' := pow_lt_pow_left₀ hbad h2 (by decide : 2 ≠ 0)
    linarith

theorem distant_no_cap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x p q : E} {R : ℝ} (hx : dist x p < R) (hq : 2*R ≤ dist p q) :
    dist x p < dist x q := by
  by_contra! h
  have hq0 : 0 < ‖q-p‖ := by
    rw [← dist_eq_norm,dist_comm q p]
    linarith [dist_nonneg (x := x) (y := p)]
  have H := (bad_bisector x p q).mp h
  have hb := real_inner_le_norm (x-p) (q-p)
  have hc : ‖x-p‖ < R := by simpa only [dist_eq_norm] using hx
  have hd : 2*R ≤ ‖q-p‖ := by simpa only [← dist_eq_norm,dist_comm q p] using hq
  have hmul := mul_lt_mul_of_pos_right (show 2*‖x-p‖ < ‖q-p‖ by linarith) hq0
  nlinarith


open Set Real MeasureTheory intervalIntegral

noncomputable def capNorm (t : ℝ) : ℝ := ∫ x in t..1, Real.sqrt (1-x^2)

theorem capNorm_deriv (t : ℝ) : HasDerivAt capNorm (-Real.sqrt (1-t^2)) t := by
  have hc : Continuous (fun x : ℝ => Real.sqrt (1-x^2)) := by fun_prop
  exact integral_hasDerivAt_left (hc.intervalIntegrable t 1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem capNorm_convex : ConvexOn ℝ (Icc 0 1) capNorm := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
  · exact (fun t _ => (capNorm_deriv t).continuousAt.continuousWithinAt)
  · exact (fun t _ => (capNorm_deriv t).differentiableAt.differentiableWithinAt)
  · intro a ha b hb hab
    rw [(capNorm_deriv a).deriv,(capNorm_deriv b).deriv]
    rw [interior_Icc] at ha hb
    have H := pow_le_pow_left₀ ha.1.le hab 2
    exact neg_le_neg (Real.sqrt_le_sqrt (by linarith))

theorem capNorm_sinPi3 : capNorm (Real.sqrt 3 / 2) = π/12 - Real.sqrt 3/8 := by
  unfold capNorm
  rw [← sin_pi_div_three]
  calc
    _ = ∫ x in sin (π/3)..sin (π/2), Real.sqrt (1 - x^2) := by rw [sin_pi_div_two]
    _ = ∫ x in π/3..π/2, Real.sqrt (1 - sin x ^ 2) * cos x :=
      (integral_comp_mul_deriv (g := fun y : ℝ => Real.sqrt (1-y^2)) (fun x _ => hasDerivAt_sin x) continuousOn_cos
        (by fun_prop)).symm
    _ = ∫ x in π/3..π/2, cos x ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le (by linarith [pi_pos]), mem_Ioc] at hx
      rw [← cos_eq_sqrt_one_sub_sin_sq (by linarith [hx.1,pi_pos]) hx.2, pow_two]
    _ = _ := by
      rw [integral_cos_sq,cos_pi_div_two,cos_pi_div_three,sin_pi_div_three,sin_pi_div_two]
      ring



open Set MeasureTheory Real
open scoped ENNReal

def flatCap (R a : ℝ) : Set (ℝ × ℝ) :=
  {z | a ≤ z.1 ∧ z.1^2 + z.2^2 ≤ R^2}

theorem flatCap_measurable (R a : ℝ) : MeasurableSet (flatCap R a) := by
  apply IsClosed.measurableSet
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)

theorem flatCap_slice {R a x : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) :
    volume (Prod.mk x ⁻¹' flatCap R a) =
      if x ∈ Icc a R then ENNReal.ofReal (2*Real.sqrt (R^2-x^2)) else 0 := by
  split_ifs with h
  · have hx : 0 ≤ x := ha.trans h.1
    have hrad : 0 ≤ R^2-x^2 := by nlinarith [pow_le_pow_left₀ hx h.2 2]
    have hS := sq_sqrt hrad
    have hs0 := sqrt_nonneg (R^2-x^2)
    have he : Prod.mk x ⁻¹' flatCap R a =
        Icc (-Real.sqrt (R^2-x^2)) (Real.sqrt (R^2-x^2)) := by
      ext y
      change (a ≤ x ∧ x^2+y^2 ≤ R^2) ↔ _
      rw [mem_Icc]
      constructor
      · rintro ⟨_, hy⟩
        constructor
        · by_contra! hh
          have HH := pow_lt_pow_left₀ (show Real.sqrt (R^2-x^2) < -y by linarith) hs0
              (by decide : 2 ≠ 0)
          nlinarith
        · by_contra! hh
          have HH := pow_lt_pow_left₀ hh hs0 (by decide : 2 ≠ 0)
          nlinarith
      · rintro ⟨hy₁,hy₂⟩
        refine ⟨h.1, ?_⟩
        have hprod : 0 ≤ (Real.sqrt (R^2-x^2)-y)*(Real.sqrt (R^2-x^2)+y) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
    rw [he, Real.volume_Icc]
    ring_nf
  · have he : Prod.mk x ⁻¹' flatCap R a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro y hy
      change a ≤ x ∧ x^2+y^2 ≤ R^2 at hy
      have hx : 0 ≤ x := ha.trans hy.1
      have hbad : R < x := by
        by_contra! hh
        exact h ⟨hy.1,hh⟩
      have HH := pow_lt_pow_left₀ hbad hR (by decide : 2 ≠ 0)
      nlinarith [sq_nonneg y]
    rw [he,measure_empty]

theorem flatCap_lintegral {R a : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) :
    volume (flatCap R a) =
      ∫⁻ x in Icc a R, ENNReal.ofReal (2*Real.sqrt (R^2-x^2)) := by
  change (volume.prod volume) (flatCap R a) = _
  rw [Measure.prod_apply (flatCap_measurable R a), ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  rw [flatCap_slice ha hR, indicator_apply]


open intervalIntegral

theorem flatCap_real {R a : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) (hR : 0 < R) :
    (volume (flatCap R a)).toReal =
      2 * R^2 * (∫ x in (a/R)..1, Real.sqrt (1-x^2)) := by
  let g := fun x : ℝ => 2 * Real.sqrt (R^2-x^2)
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hi : IntegrableOn g (Icc a R) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hnn : ∀ᵐ x ∂volume.restrict (Icc a R), 0 ≤ g x :=
    ae_of_all _ (by intro x; dsimp [g]; positivity)
  have hInt : 0 ≤ ∫ x in Icc a R, g x :=
    integral_nonneg_of_ae hnn
  rw [flatCap_lintegral ha hR.le]
  change (∫⁻ x in Icc a R, ENNReal.ofReal (g x)).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ENNReal.toReal_ofReal hInt,
    integral_Icc_eq_integral_Ioc, ← integral_of_le haR]
  have hDer : ∀ x ∈ uIcc (a/R) 1, HasDerivAt (fun y : ℝ => R*y) R x := by
    intro x hx
    simpa using (hasDerivAt_id x).const_mul R
  have hA : R * (a / R) = a := by field_simp [hR.ne']
  have hSub := integral_comp_mul_deriv (g := g) hDer continuousOn_const hc
  rw [hA,mul_one] at hSub
  rw [← hSub, ← intervalIntegral.integral_const_mul]
  have h01 : a/R ≤ 1 := (div_le_iff₀ hR).2 (by simpa using haR)
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le h01] at hx
  have hx0 : 0 ≤ x := (div_nonneg ha hR.le).trans hx.1.le
  have hx1 : x ≤ 1 := hx.2
  have hE : R^2-(R*x)^2 = R^2*(1-x^2) := by ring
  change 2*Real.sqrt (R^2-(R*x)^2)*R = 2*R^2*Real.sqrt (1-x^2)
  rw [hE, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]
  ring



open scoped InnerProductSpace

noncomputable def planeComplex : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv := Complex.basisOneI.equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm]
    have h : (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
        (Complex.basisOneI.equivFun z) = WithLp.toLp 2 ![z.re,z.im] := by
      change WithLp.toLp 2 (Complex.basisOneI.equivFun z) = _
      rw [show (Complex.basisOneI.equivFun z : Fin 2 → ℝ) = _ from Complex.coe_basisOneI_repr z]
    rw [LinearEquiv.trans_apply,h]
    simp [Complex.normSq_apply]
    ring

noncomputable def aimAt (q : ℂ) (hq : q ≠ 0) : Circle :=
  ⟨(‖q‖ : ℂ)/q, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hq)]⟩

theorem aimAt_apply_self (q : ℂ) (hq : q ≠ 0) :
    rotation (aimAt q hq) q = (‖q‖ : ℂ) := by
  rw [rotation_apply]
  change ((‖q‖ : ℂ)/q)*q = _
  exact div_mul_cancel₀ _ hq

theorem normSq_cartesian (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem normSq_shift (z : ℂ) (r : ℝ) : ‖z-(r:ℂ)‖^2 = (z.re-r)^2+z.im^2 := by
  rw [normSq_cartesian]
  simp



open Complex Real
open scoped Real InnerProductSpace

theorem cos_arg_div_dist {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Real.cos (arg (z/w)) = (‖z‖^2+‖w‖^2-dist z w^2)/(2*‖z‖*‖w‖) := by
  have hp := norm_pos_iff.mpr hz
  have hq := norm_pos_iff.mpr hw
  have h1 := norm_sub_sq_real w z
  rw [Complex.inner] at h1
  rw [dist_comm,dist_eq_norm,cos_arg (div_ne_zero hz hw), Complex.div_re,
    Complex.normSq_eq_norm_sq,norm_div,h1,Complex.mul_re]
  simp only [Complex.conj_re,Complex.conj_im]
  field_simp [hp.ne',hq.ne']
  ring

theorem angleArg_dist {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    dist (arg z : Real.Angle) (arg w : Real.Angle) = |arg (z/w)| := by
  rw [dist_eq_norm, ← arg_div_coe_angle hz hw]
  change ‖((arg (z/w) : ℝ) : AddCircle (2*π))‖ = |arg (z/w)|
  apply (AddCircle.norm_coe_eq_abs_iff (2*π) (by positivity)).2
  rw [abs_of_pos (by positivity : 0 < 2*π)]
  simpa using abs_arg_le_pi (z/w)

theorem angleArg_lower {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : 1 ≤ dist z w) :
    Real.arccos ((‖z‖^2+‖w‖^2-1)/(2*‖z‖*‖w‖)) ≤
      dist (arg z : Real.Angle) (arg w : Real.Angle) := by
  have hc : Real.cos (arg (z/w)) ≤ (‖z‖^2+‖w‖^2-1)/(2*‖z‖*‖w‖) := by
    rw [cos_arg_div_dist hz hw]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2]
  rw [angleArg_dist hz hw, ← Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi _), Real.cos_abs]
  exact Real.arccos_le_arccos hc


open Metric
open scoped ENNReal

noncomputable def capArea (R r : ℝ) : ℝ := 2*R^2*capNorm (r/(2*R))

def badCap (R : ℝ) (p q : ℂ) : Set ℂ :=
  ball p R ∩ {z | dist z q ≤ dist z p}

theorem flatCap_ne_top {R a : ℝ} (hR : 0 ≤ R) :
    volume (flatCap R a) ≠ ⊤ := by
  have hs : flatCap R a ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    intro z hz
    change a ≤ z.1 ∧ z.1^2+z.2^2 ≤ R^2 at hz
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]
  apply ne_of_lt (lt_of_le_of_lt (measure_mono hs) _)
  change (volume.prod volume) (Icc (-R) R ×ˢ Icc (-R) R) < ⊤
  rw [Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem complex_badCap {R : ℝ} (hR : 0 < R) (p q : ℂ) (hpq : p ≠ q)
    (hr : dist p q ≤ 2*R) :
    volume (badCap R p q) ≤ ENNReal.ofReal (capArea R (dist p q)) := by
  let d := dist p q
  have hd : 0 ≤ d := dist_nonneg
  have hq : q-p ≠ 0 := sub_ne_zero.mpr hpq.symm
  let rot := rotation (aimAt (q-p) hq)
  let f := fun z : ℂ => Complex.measurableEquivRealProd (rot (z-p))
  have hMP : MeasurePreserving f := by
    exact Complex.volume_preserving_equiv_real_prod.comp
      ((LinearIsometryEquiv.measurePreserving rot).comp (by
        simpa [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℂ) (-p))))
  have hSub : badCap R p q ⊆ f ⁻¹' flatCap R (d/2) := by
    intro z hz
    have hz₁ : ‖z-p‖ < R := by simpa [dist_eq_norm,badCap] using hz.1
    have hz₂ : ‖z-q‖ ≤ ‖z-p‖ := by simpa [dist_eq_norm] using hz.2
    have hqn : ‖q-p‖ = d := by rw [← dist_eq_norm,dist_comm] 
    have hqrot : rot (q-p) = (d : ℂ) := by
      change rotation (aimAt (q-p) hq) (q-p) = _
      rw [aimAt_apply_self, hqn]
    let w := rot (z-p)
    have hnr : ‖w‖ < R := by simpa only [w,rot.norm_map] using hz₁
    have hnr₂ : ‖w-(d:ℂ)‖ ≤ ‖w‖ := by
      rw [show w - (d:ℂ) = rot (z-q) by
        rw [← hqrot, ← map_sub]
        congr 1
        abel]
      simpa only [w,rot.norm_map] using hz₂
    change d/2 ≤ w.re ∧ w.re^2+w.im^2 ≤ R^2
    have hSQ := pow_le_pow_left₀ (norm_nonneg _) hnr₂ 2
    rw [normSq_shift, normSq_cartesian] at hSQ
    have hdpos : 0 < d := dist_pos.mpr hpq
    have hh := pow_le_pow_left₀ (norm_nonneg _) hnr.le 2
    rw [normSq_cartesian] at hh
    refine ⟨?_,hh⟩
    by_contra! hbad
    have H := mul_pos hdpos (show 0 < d-2*w.re by linarith)
    nlinarith
  calc
    _ ≤ volume (f ⁻¹' flatCap R (d/2)) := measure_mono hSub
    _ = volume (flatCap R (d/2)) := hMP.measure_preimage ((flatCap_measurable _ _).nullMeasurableSet)
    _ = _ := by
      rw [← ENNReal.ofReal_toReal (flatCap_ne_top hR.le), flatCap_real (by linarith)
        (by linarith) hR]
      change ENNReal.ofReal (2*R^2*(∫ x in d/2/R..1, Real.sqrt (1-x^2))) =
        ENNReal.ofReal (capArea R d)
      unfold capArea capNorm
      rw [show d/2/R = d/(2*R) by field_simp [hR.ne']]

noncomputable def rad : ℝ := 1 / Real.sqrt 3

theorem rad_specs : 0 < rad ∧ rad^2 = 1/3 ∧ 1 < 2*rad ∧ 2*rad ≤ 1.155 := by
  have hs : Real.sqrt (3:ℝ)^2=3 := sq_sqrt (by norm_num)
  have hlo : (1.732 : ℝ) < Real.sqrt 3 := by nlinarith [sqrt_nonneg (3:ℝ)]
  have hhi : Real.sqrt (3:ℝ) < 1.733 := by nlinarith [sqrt_nonneg (3:ℝ)]
  have hp : 0 < Real.sqrt (3:ℝ) := by linarith
  unfold rad
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_pow,hs]
    norm_num
  · rw [← div_eq_mul_one_div, lt_div_iff₀ hp]
    linarith
  · rw [← div_eq_mul_one_div, div_le_iff₀ hp]
    nlinarith

theorem cap_at_one : capArea rad 1 = π/18-Real.sqrt 3/12 := by
  have hs := rad_specs.2.1
  unfold capArea
  rw [hs, show 1 / (2*rad) = Real.sqrt 3 / 2 by
    unfold rad
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)]]
  rw [capNorm_sinPi3]
  ring

theorem cap_good {r : ℝ} (hr : r ∈ Icc 1 (2*rad)) :
    capArea rad r + (r-1)/12 ≤ capArea rad 1 * (1-(6/π)*(r-1)) := by
  obtain ⟨hp, hs, hL, hL'⟩ := rad_specs
  have hf : ConvexOn ℝ (Icc 1 (2*rad)) (capArea rad) := by
    let l : ℝ →ₗ[ℝ] ℝ := (2*rad)⁻¹ • LinearMap.id
    have H := (capNorm_convex.comp_linearMap l).smul (by positivity : 0 ≤ 2*rad^2)
    have hsub : Icc 1 (2*rad) ⊆ l ⁻¹' Icc 0 1 := by
      intro x hx
      change ((2*rad)⁻¹ * x) ∈ Icc 0 1
      rw [mul_comm, ← div_eq_mul_inv]
      exact ⟨by positivity [hx.1], (div_le_iff₀ (by positivity)).2 (by simpa using hx.2)⟩
    have hfun : capArea rad = fun x => (2*rad^2) • (capNorm ∘ l) x := by
      funext x
      change 2*rad^2*capNorm (x/(2*rad)) = 2*rad^2*capNorm ((2*rad)⁻¹*x)
      rw [div_eq_mul_inv,mul_comm x]
    rw [hfun]
    exact H.subset hsub (convex_Icc 1 (2*rad))
  have h0 : capArea rad (2*rad)=0 := by
    unfold capArea capNorm
    rw [div_self (by positivity : 2*rad ≠ 0),intervalIntegral.integral_same,mul_zero]
  have h1 : (0.030:ℝ) ≤ capArea rad 1 := by
    rw [cap_at_one]
    have hhi : Real.sqrt (3:ℝ) < 1.733 := by
      nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg (3:ℝ)]
    linarith [Real.pi_gt_d2]
  exact cap_charge (capArea rad) Real.pi_gt_d2.le hL hL' hf h1 h0 hr

theorem cap_nonneg {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ 2*rad) :
    0 ≤ capArea rad r := by
  rw [show capArea rad r = (volume (flatCap rad (r/2))).toReal by
    rw [flatCap_real (by linarith) (by linarith) rad_specs.1]
    unfold capArea capNorm
    congr 2
    field_simp [rad_specs.1.ne']]
  exact ENNReal.toReal_nonneg

theorem voronoiComplex (A : Finset ℂ)
    (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℂ) (hp : p ∈ A) :
    Real.sqrt 3 / 2 + (1/12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2*rad),
      (dist p q-1) ≤ (volume (ball p rad ∩
        ⋂ q ∈ A.erase p, {x : ℂ | dist x p < dist x q})).toReal := by
  classical
  let S := (A.erase p).filter (fun q => dist p q < 2*rad)
  let rho := fun q : ℂ => π/6 - (dist p q-1)
  let ang := fun q : ℂ => (arg (q-p) : Real.Angle)
  have hS : ∀ q ∈ S, q ≠ p ∧ q ∈ A ∧ dist p q ∈ Icc 1 (2*rad) := by
    intro q hq
    have he := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    exact ⟨he.1,he.2,sep p hp q he.2 he.1.symm,(Finset.mem_filter.mp hq).2.le⟩
  obtain ⟨hpos, hrad, hL, hL'⟩ := rad_specs
  have hBudget : ∑ q ∈ S, rho q ≤ π := by
    have hpπ : Fact (0 < 2*π) := ⟨by positivity⟩
    have hB := arc_budget (T:=2*π) S ang rho
      (by intro q hq; dsimp [rho]; linarith [((hS q hq).2.2).2,Real.pi_gt_d2])
      (by intro q hq; dsimp [rho]; linarith [((hS q hq).2.2).1,Real.pi_pos])
      (by
        intro q hq s hs hne
        have hq0 := sub_ne_zero.mpr (hS q hq).1
        have hs0 := sub_ne_zero.mpr (hS s hs).1
        have hrq : ‖q-p‖ = dist p q := by rw [← dist_eq_norm,dist_comm]
        have hrs : ‖s-p‖ = dist p s := by rw [← dist_eq_norm,dist_comm]
        have ht := angleArg_lower hq0 hs0 (by
          rw [dist_eq_norm,show q-p-(s-p) = q-s by abel,← dist_eq_norm]
          exact sep q (hS q hq).2.1 s (hS s hs).2.1 hne)
        rw [hrq,hrs] at ht
        exact (show rho q + rho s ≤ arccos (adjCos (dist p q) (dist p s)) by
          have hg := angle_gap (L:=2*rad) (by nlinarith)
            (hS q hq).2.2 (hS s hs).2.2
          dsimp [rho]
          linarith).trans ht)
    linarith
  have hCaps : (∑ q ∈ S, capArea rad (dist p q)) +
      (1/12 : ℝ)*∑ q ∈ S, (dist p q-1) ≤ 6*capArea rad 1 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ q ∈ S, (6/π*capArea rad 1)*rho q := by
        apply Finset.sum_le_sum
        intro q hq
        have h := cap_good (hS q hq).2.2
        have hleft : capArea rad (dist p q) + 1/12*(dist p q-1) =
            capArea rad (dist p q) + (dist p q-1)/12 := by ring
        rw [hleft]
        refine h.trans_eq ?_
        unfold rho
        field_simp [Real.pi_pos.ne']
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have h0 := cap_nonneg (r:=1) (by norm_num) hL.le
        calc
          _ ≤ (6/π*capArea rad 1)*π :=
            mul_le_mul_of_nonneg_left hBudget (by positivity)
          _ = _ := by field_simp [Real.pi_pos.ne']
  let C := ball p rad ∩ ⋂ q ∈ A.erase p, {x : ℂ | dist x p < dist x q}
  let U := ⋃ q ∈ S, badCap rad p q
  have hcover : ball p rad ⊆ C ∪ U := by
    intro z hz
    by_cases h : ∀ q ∈ A.erase p, dist z p < dist z q
    · exact Or.inl ⟨hz,mem_iInter.2 fun q => mem_iInter.2 fun hq => h q hq⟩
    · push Not at h
      obtain ⟨q,hq,hbad⟩ := h
      have hnear : dist p q < 2*rad := by
        by_contra! hfar
        exact (not_lt_of_ge hbad) (distant_no_cap (Metric.mem_ball.mp hz) hfar)
      exact Or.inr <| mem_iUnion.2 ⟨q,mem_iUnion.2 ⟨Finset.mem_filter.mpr ⟨hq,hnear⟩,hz,hbad⟩⟩
  have hdiskMeasure : volume (ball p rad) = ENNReal.ofReal (π/3) := by
    rw [Complex.volume_ball,← ENNReal.ofReal_pow hpos.le]
    -- volume_ball expresses pi as an NNReal
    simp [ENNReal.ofReal_mul,hrad, div_eq_mul_inv,mul_comm, ← NNReal.coe_real_pi]
  have hfin : volume (ball p rad) ≠ ⊤ := by rw [hdiskMeasure]; exact ENNReal.ofReal_ne_top
  have hfinC : volume C ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) (lt_top_iff_ne_top.mpr hfin))
  have hs_cap : volume U ≤
      ENNReal.ofReal (∑ q ∈ S, capArea rad (dist p q)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun q hq => cap_nonneg dist_nonneg (hS q hq).2.2.2)]
    exact (measure_biUnion_finset_le S (badCap rad p)).trans
      (Finset.sum_le_sum fun q hq => complex_badCap hpos p q (hS q hq).1.symm (hS q hq).2.2.2)
  have hle : volume (ball p rad) ≤ volume C +
      ENNReal.ofReal (∑ q ∈ S, capArea rad (dist p q)) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add_right hs_cap _))
  have hs0 : 0 ≤ ∑ q ∈ S, capArea rad (dist p q) :=
    Finset.sum_nonneg fun q hq => cap_nonneg dist_nonneg (hS q hq).2.2.2
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinC,ENNReal.ofReal_ne_top⟩) hle
  rw [hdiskMeasure,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_add hfinC ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs0] at hreal
  change _ ≤ (volume C).toReal
  rw [cap_at_one] at hCaps
  linarith

theorem voronoiPlane (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) :
    Real.sqrt 3 / 2 + (1/12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
      (dist p q-1) ≤ (volume (ball p (1/Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : EuclideanSpace ℝ (Fin 2) | dist x p < dist x q})).toReal := by
  classical
  let e := planeComplex.symm
  let emb : EuclideanSpace ℝ (Fin 2) ↪ ℂ := ⟨e,e.injective⟩
  let B := A.map emb
  have he : ∀ x y, dist (emb x) (emb y) = dist x y := by
    intro x y
    exact e.isometry.dist_eq x y
  have hBp : emb p ∈ B := Finset.mem_map.mpr ⟨p,hp,rfl⟩
  have hB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
    rw [he]
    exact sep x' hx' y' hy' (fun h => hxy (congrArg emb h))
  have hs := voronoiComplex B hB (emb p) hBp
  have herase : B.erase (emb p) = (A.erase p).map emb := (Finset.map_erase emb A p).symm
  rw [herase,Finset.filter_map,Finset.sum_map] at hs
  simp only [Function.comp_apply,he] at hs
  let C : Set ℂ := ball (emb p) rad ∩
    ⋂ q ∈ (A.erase p).map emb, {x : ℂ | dist x (emb p) < dist x q}
  have hm : MeasurableSet C := by
    apply measurableSet_ball.inter
    exact Finset.measurableSet_biInter _ (fun q hq =>
      measurableSet_lt ((continuous_id.dist continuous_const).measurable)
        ((continuous_id.dist continuous_const).measurable))
  have hset : emb ⁻¹' C = ball p rad ∩
    ⋂ q ∈ A.erase p, {x : EuclideanSpace ℝ (Fin 2) | dist x p < dist x q} := by
    ext z
    simp only [C,mem_preimage,mem_inter_iff,Metric.mem_ball, mem_iInter, mem_ofPred_eq,
      Finset.mem_map, he, forall_exists_index, and_imp]
    constructor
    · rintro ⟨hz,hq⟩
      exact ⟨hz,fun q hmem => by simpa only [he] using hq (emb q) q hmem rfl⟩
    · rintro ⟨hz,hq⟩
      exact ⟨hz,fun q a ha hqa => by subst q; simpa only [he] using hq a ha⟩
  have hvol : volume (emb ⁻¹' C) = volume C :=
    (LinearIsometryEquiv.measurePreserving e).measure_preimage hm.nullMeasurableSet
  rw [hset] at hvol
  rw [← hvol] at hs
  simpa only [rad,div_eq_mul_inv,one_mul] using hs
end Voro99

namespace VoroIso

open Set MeasureTheory
open scoped ENNReal

theorem measure_width {S : Set ℝ} (hB : BddBelow S) (hA : BddAbove S) :
    (volume S).toReal ≤ sSup S - sInf S := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have hs : S ⊆ Icc (sInf S) (sSup S) :=
    fun x hx => ⟨csInf_le hB hx,le_csSup hA hx⟩
  have H := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono hs)
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le_csSup h hB hA))] at H
  exact H

theorem width_cross {A B : Set ℝ} {M : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAb : BddBelow A) (hAa : BddAbove A) (hBb : BddBelow B) (hBa : BddAbove B)
    (h : ∀ a ∈ A, ∀ b ∈ B, |a-b| ≤ M) :
    (volume A).toReal + (volume B).toReal ≤ 2*M := by
  have h₁ : sSup A ≤ sInf B + M := by
    refine csSup_le hA fun a ha => ?_
    have : a-M ≤ sInf B := by
      apply le_csInf hB
      intro b hb
      exact sub_le_comm.mp (le_trans (le_abs_self _) (h a ha b hb))
    linarith
  have h₂ : sSup B ≤ sInf A + M := by
    refine csSup_le hB fun b hb => ?_
    have : b-M ≤ sInf A := by
      apply le_csInf hA
      intro a ha
      have hh := h a ha b hb
      rw [abs_sub_comm a b] at hh
      exact sub_le_comm.mp (le_trans (le_abs_self _) hh)
    linarith
  linarith [measure_width hAb hAa, measure_width hBb hBa]



open Set MeasureTheory Real
open scoped ENNReal

def fiber (S : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' S
noncomputable def width (S : Set (ℝ × ℝ)) (x : ℝ) : ℝ := (volume (fiber S x)).toReal
def steinerY (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | |z.2| < width S z.1 / 2}

theorem measurable_width {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measurable (width S) :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (ν:=volume) hS)

theorem measurable_steinerY {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (steinerY S) :=
  measurableSet_lt (continuous_snd.abs.measurable) ((measurable_width hS).comp measurable_fst |>.div_const _)

theorem fiber_bounded {S : Set (ℝ × ℝ)} {B : ℝ}
    (hS : S ⊆ Icc (-B) B ×ˢ Icc (-B) B) (x : ℝ) : fiber S x ⊆ Icc (-B) B := by
  intro y hy
  exact (hS hy).2

theorem fiber_ne_top {S : Set (ℝ × ℝ)} {B : ℝ}
    (hS : S ⊆ Icc (-B) B ×ˢ Icc (-B) B) (x : ℝ) : volume (fiber S x) ≠ ⊤ := by
  apply ne_of_lt (lt_of_le_of_lt (measure_mono (fiber_bounded hS x)) _)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem volume_steinerY {S : Set (ℝ × ℝ)} {B : ℝ}
    (hS : MeasurableSet S) (hB : S ⊆ Icc (-B) B ×ˢ Icc (-B) B) :
    volume (steinerY S) = volume S := by
  change (volume.prod volume) (steinerY S) = (volume.prod volume) S
  rw [Measure.prod_apply (measurable_steinerY hS),Measure.prod_apply hS]
  apply lintegral_congr
  intro x
  have he : Prod.mk x ⁻¹' steinerY S = Ioo (-(width S x/2)) (width S x/2) := by
    ext y
    change |y| < width S x / 2 ↔ y ∈ Ioo (-(width S x/2)) (width S x/2)
    rw [abs_lt]
    rfl
  rw [he, Real.volume_Ioo, show width S x / 2 - -(width S x/2) = width S x by ring]
  exact ENNReal.ofReal_toReal (fiber_ne_top hB x)

theorem steinerY_box {S : Set (ℝ × ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hS : S ⊆ Icc (-B) B ×ˢ Icc (-B) B) :
    steinerY S ⊆ Icc (-B) B ×ˢ Icc (-B) B := by
  intro z hz
  change |z.2| < width S z.1 / 2 at hz
  have hn : (fiber S z.1).Nonempty := by
    by_contra! h
    have hh : width S z.1 = 0 := by simp [width,h]
    linarith [abs_nonneg z.2]
  obtain ⟨y,hy⟩ := hn
  have hh := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono (fiber_bounded hS z.1))
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hh
  have hb : |z.2| ≤ B := by
    change width S z.1 ≤ B-(-B) at hh
    linarith
  exact ⟨(hS hy).1,abs_le.mp hb⟩


def sqDiamLE (S : Set (ℝ × ℝ)) (D : ℝ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, (z.1-w.1)^2+(z.2-w.2)^2 ≤ D^2

theorem fiber_nonempty_of_width_pos {S : Set (ℝ × ℝ)} {x : ℝ}
    (h : 0 < width S x) : (fiber S x).Nonempty := by
  by_contra! h'
  simp [width,h'] at h

theorem box_below_above {T : Set ℝ} {B : ℝ} (h : T ⊆ Icc (-B) B) :
    BddBelow T ∧ BddAbove T :=
  ⟨⟨-B, fun _ hx => (h hx).1⟩,⟨B,fun _ hx => (h hx).2⟩⟩

theorem steinerY_diam {S : Set (ℝ × ℝ)} {B D : ℝ}
    (hB : S ⊆ Icc (-B) B ×ˢ Icc (-B) B) (hD : sqDiamLE S D) :
    sqDiamLE (steinerY S) D := by
  intro z hz w hw
  change |z.2| < width S z.1 / 2 at hz
  change |w.2| < width S w.1 / 2 at hw
  have hnz := fiber_nonempty_of_width_pos (by linarith [abs_nonneg z.2] : 0 < width S z.1)
  have hnw := fiber_nonempty_of_width_pos (by linarith [abs_nonneg w.2] : 0 < width S w.1)
  have hzB := box_below_above (fiber_bounded hB z.1)
  have hwB := box_below_above (fiber_bounded hB w.1)
  have hrad : 0 ≤ D^2 - (z.1-w.1)^2 := by
    obtain ⟨a,ha⟩ := hnz
    obtain ⟨b,hb⟩ := hnw
    have H := hD (z.1,a) ha (w.1,b) hb
    nlinarith [sq_nonneg (a-b)]
  let M := Real.sqrt (D^2-(z.1-w.1)^2)
  have hM : 0 ≤ M := sqrt_nonneg _
  have hMsq : M^2 = D^2-(z.1-w.1)^2 := sq_sqrt hrad
  have hC : ∀ a ∈ fiber S z.1, ∀ b ∈ fiber S w.1, |a-b| ≤ M := by
    intro a ha b hb
    have h := hD (z.1,a) ha (w.1,b) hb
    have hh : (a-b)^2 ≤ M^2 := by dsimp at h; linarith
    have hsq : |a-b|^2 ≤ M^2 := by simpa [sq_abs] using hh
    exact (sq_le_sq₀ (abs_nonneg _) hM).mp hsq
  have hwidth := width_cross hnz hnw hzB.1 hzB.2 hwB.1 hwB.2 hC
  change width S z.1 + width S w.1 ≤ 2*M at hwidth
  have hy : |z.2-w.2| ≤ M := by
    have ht := abs_sub (z.2) (w.2)
    linarith
  have H := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at H
  linarith


theorem swap_volume {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume (Prod.swap ⁻¹' S) = volume S :=
  Measure.measurePreserving_swap.measure_preimage hS.nullMeasurableSet

theorem swap_box {S : Set (ℝ × ℝ)} {B : ℝ} (hB : S ⊆ Icc (-B) B ×ˢ Icc (-B) B) :
    (Prod.swap ⁻¹' S) ⊆ Icc (-B) B ×ˢ Icc (-B) B := by
  intro z hz
  exact ⟨(hB hz).2, (hB hz).1⟩

theorem swap_diam {S : Set (ℝ × ℝ)} {D : ℝ} (hD : sqDiamLE S D) :
    sqDiamLE (Prod.swap ⁻¹' S) D := by
  intro z hz w hw
  simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using hD z.swap hz w.swap hw

theorem width_swap_symm (S : Set (ℝ × ℝ)) (x : ℝ) :
    width (Prod.swap ⁻¹' steinerY S) (-x) = width (Prod.swap ⁻¹' steinerY S) x := by
  have h : fiber (Prod.swap ⁻¹' steinerY S) (-x) = fiber (Prod.swap ⁻¹' steinerY S) x := by
    ext y
    change |-x| < width S y / 2 ↔ |x| < width S y / 2
    rw [abs_neg]
  simp only [width, h]

theorem symm_steiner_twice (S : Set (ℝ × ℝ)) {z : ℝ × ℝ}
    (hz : z ∈ steinerY (Prod.swap ⁻¹' steinerY S)) :
    (-z.1,-z.2) ∈ steinerY (Prod.swap ⁻¹' steinerY S) := by
  change |-z.2| < width (Prod.swap ⁻¹' steinerY S) (-z.1) / 2
  rw [abs_neg,width_swap_symm]
  exact hz

theorem planar_isodiametric {S : Set (ℝ × ℝ)} {B D : ℝ}
    (hS : MeasurableSet S) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hBox : S ⊆ Icc (-B) B ×ˢ Icc (-B) B) (hh : sqDiamLE S D) :
    volume S ≤ ENNReal.ofReal (π*(D/2)^2) := by
  let T := steinerY (Prod.swap ⁻¹' steinerY S)
  have hc : volume T = volume S := by
    unfold T
    rw [volume_steinerY ((measurable_steinerY hS).preimage measurable_swap)
      (swap_box (steinerY_box hB hBox)), swap_volume (measurable_steinerY hS),
      volume_steinerY hS hBox]
  have hdiam : sqDiamLE T D :=
    steinerY_diam (swap_box (steinerY_box hB hBox)) (swap_diam (steinerY_diam hBox hh))
  let C := (Complex.measurableEquivRealProd.symm) ⁻¹' Metric.closedBall (0 : ℂ) (D/2)
  have hC : T ⊆ C := by
    intro z hz
    have H := hdiam z hz (-z.1,-z.2) (symm_steiner_twice S hz)
    change dist (Complex.measurableEquivRealProd.symm z) 0 ≤ D/2
    rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      Complex.sq_norm, Complex.measurableEquivRealProd_symm_apply, Complex.normSq_apply]
    dsimp at H ⊢
    nlinarith
  calc
    _ = volume T := hc.symm
    _ ≤ volume C := measure_mono hC
    _ = volume (Metric.closedBall (0:ℂ) (D/2)) :=
      (Complex.volume_preserving_equiv_real_prod.symm _).measure_preimage
        measurableSet_closedBall.nullMeasurableSet
    _ = _ := by
      rw [Complex.volume_closedBall,← ENNReal.ofReal_pow (by positivity)]
      simp [ENNReal.ofReal_mul,mul_comm,← NNReal.coe_real_pi]

end VoroIso
open Set Metric MeasureTheory Real Complex
open scoped ENNReal

def voroCell (A : Finset ℂ) (p : ℂ) : Set ℂ :=
  ball p Voro99.rad ∩ ⋂ q ∈ A.erase p, {x : ℂ | dist x p < dist x q}

theorem cell_measurable (A : Finset ℂ) (p : ℂ) : MeasurableSet (voroCell A p) := by
  apply measurableSet_ball.inter
  exact Finset.measurableSet_biInter _ (fun q hq =>
      measurableSet_lt ((continuous_id.dist continuous_const).measurable)
        ((continuous_id.dist continuous_const).measurable))

theorem cell_disjoint (A : Finset ℂ) : (A : Set ℂ).PairwiseDisjoint (voroCell A) := by
  intro p hp q hq hne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have H := mem_iInter.mp hz.2 q
  have K := mem_iInter.mp hz'.2 p
  have h₁ := mem_iInter.mp H (Finset.mem_erase.mpr ⟨hne.symm,hq⟩)
  have h₂ := mem_iInter.mp K (Finset.mem_erase.mpr ⟨hne,hp⟩)
  change dist z p < dist z q at h₁
  change dist z q < dist z p at h₂
  exact (not_lt_of_ge h₁.le) h₂

theorem packing_diam_complex (A : Finset ℂ)
    (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    Real.sqrt (2*Real.sqrt 3/π * (A.card : ℝ))-2 ≤ diam (A : Set ℂ) := by
  classical
  let R := Voro99.rad
  let D := diam (A : Set ℂ)
  let U := ⋃ p ∈ A, voroCell A p
  let F := Complex.measurableEquivRealProd.symm
  let S := F ⁻¹' U
  have hR : 0 < R := Voro99.rad_specs.1
  have hD : 0 ≤ D := diam_nonneg
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ (fun p hp => cell_measurable A p)
  have hS : MeasurableSet S := hU.preimage F.measurable
  have hvol : volume S = volume U :=
    (Complex.volume_preserving_equiv_real_prod.symm _).measure_preimage hU.nullMeasurableSet
  let B := R + ∑ p ∈ A, ‖p‖
  have hB : 0 ≤ B := add_nonneg hR.le (Finset.sum_nonneg fun p hp => norm_nonneg _)
  have hbox : S ⊆ Icc (-B) B ×ˢ Icc (-B) B := by
    intro z hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    obtain ⟨hp',hpz⟩ := mem_iUnion.mp hp
    have hh : ‖F z - p‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm] using hpz.1
    have hpp : ‖p‖ ≤ ∑ q ∈ A, ‖q‖ :=
      Finset.single_le_sum (f:=fun q => ‖q‖) (fun q hq => norm_nonneg _) hp'
    have hzz := norm_add_le (F z-p) p
    rw [sub_add_cancel] at hzz
    have hN : ‖F z‖ ≤ B := by dsimp [B]; linarith
    have r := Complex.abs_re_le_norm (F z)
    have i := Complex.abs_im_le_norm (F z)
    exact ⟨abs_le.mp (r.trans hN),abs_le.mp (i.trans hN)⟩
  have hDiam : VoroIso.sqDiamLE S (D+2*R) := by
    intro z hz w hw
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    obtain ⟨hp',hzp⟩ := mem_iUnion.mp hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp hw
    obtain ⟨hq',hwq⟩ := mem_iUnion.mp hq
    have hmid : dist p q ≤ D := dist_le_diam_of_mem (A.finite_toSet.isBounded) hp' hq'
    have htri := dist_triangle4 (F z) p q (F w)
    have h1 := Metric.mem_ball.mp hzp.1
    have h2 := Metric.mem_ball.mp hwq.1
    rw [dist_comm (F w) q] at h2
    have hDzw : dist (F z) (F w) ≤ D+2*R := by linarith
    have H := pow_le_pow_left₀ dist_nonneg hDzw 2
    rw [dist_eq_norm,Voro99.normSq_cartesian,Complex.sub_re,Complex.sub_im] at H
    exact H
  have hupper := VoroIso.planar_isodiametric hS hB (by linarith) hbox hDiam
  rw [hvol,measure_biUnion_finset (cell_disjoint A)
    (by intro p hp; exact cell_measurable A p)] at hupper
  have hlower : ENNReal.ofReal (Real.sqrt 3/2 * (A.card : ℝ)) ≤
      ∑ p ∈ A, volume (voroCell A p) := by
    have he : Real.sqrt 3/2 * (A.card : ℝ) = ∑ _p ∈ A, Real.sqrt 3/2 := by simp [mul_comm]
    rw [he, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply Finset.sum_le_sum
    intro p hp
    have hpL := Voro99.voronoiComplex A sep p hp
    have hnn : 0 ≤ (1/12 : ℝ) * ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2*R), (dist p q-1) := by
      apply mul_nonneg (by norm_num)
      exact Finset.sum_nonneg fun q hq => sub_nonneg.mpr (sep p hp q (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2 (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1.symm)
    have hpA : Real.sqrt 3/2 ≤ (volume (voroCell A p)).toReal := by
      change _ ≤ (volume (voroCell A p)).toReal at hpL
      linarith
    exact (ENNReal.ofReal_le_ofReal hpA).trans ENNReal.ofReal_toReal_le
  have hscalar := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlower.trans hupper)
  have hradlt : 2*R ≤ 2 := by linarith [Voro99.rad_specs.2.2.2]
  have hπ : 0 < π := Real.pi_pos
  have hsq : 2*Real.sqrt 3/π * (A.card : ℝ) ≤ (D+2*R)^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hπ).mpr
    nlinarith
  have H := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by linarith)] at H
  linarith

theorem packing_diam_plane (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    Real.sqrt (2*Real.sqrt 3/π * (A.card : ℝ))-2 ≤ diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let e := Voro99.planeComplex.symm
  let f : EuclideanSpace ℝ (Fin 2) ↪ ℂ := ⟨e,e.injective⟩
  let B := A.map f
  have hB : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hne
    obtain ⟨p',hp',rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q',hq',rfl⟩ := Finset.mem_map.mp hq
    change 1 ≤ dist (e p') (e q')
    rw [e.isometry.dist_eq]
    exact sep p' hp' q' hq' (fun h => hne (congrArg f h))
  have hmain := packing_diam_complex B hB
  have hc : B.card = A.card := Finset.card_map _
  have hE : (B : Set ℂ) = e '' (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z
    simp [B,f]
  rw [hc,hE,e.isometry.diam_image] at hmain
  exact hmain

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R2_H2_R1.H4 := by
  intro A h
  exact packing_diam_plane A h.1
