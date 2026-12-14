import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R2 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2
-- Credit: @Eloitor

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2

/-!
## Boundary uniqueness along a single direction

The two inputs concern strictly interior values only. No estimate uniform up to
the edge is needed. The direction (-1, 1) passes through all the time pairs
in the trace test. Translations of the product tests supply the scalar
boundary limit at every real parameter. Baire's theorem bounds the scalar
function on a window. Integrating twice there gives an extension by zero
which is differentiable even on the real axis.

Product bumps and Lebesgue differentiation give almost everywhere vanishing.
Time translations and smoothness of the Euclidean root recover the trace
without any assumption of spatial continuity away from imaginary times.
-/

open Filter Topology Set Complex Metric MeasureTheory
open scoped Interval
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

/-- Almost everywhere strong measurability on each interior slice. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let h : Fin 2 → ℝ := ![-1, 1]
    let K := fun (z : ℂ) (x : Points 2) =>
      T.continuation (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩)
        (fun i => (time (x i) : ℂ) + z * h i) (Hierarchy.spatialPoints x)
    ∀ z : ℂ, 0 < z.im → AEStronglyMeasurable (K z) volume

/-- Local integrable domination in the complex parameter, for spacetime
arguments in the unit ball. The majorant and radius may depend on the center. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let h : Fin 2 → ℝ := ![-1, 1]
    let K := fun (z : ℂ) (x : Points 2) =>
      T.continuation (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩)
        (fun i => (time (x i) : ℂ) + z * h i) (Hierarchy.spatialPoints x)
    ∀ z : ℂ, 0 < z.im → ∃ R : ℝ, 0 < R ∧ ∃ B : Points 2 → ℝ, Integrable B ∧
      ∀ᵐ x, ‖x‖ < 1 → ∀ w ∈ ball z R, ‖K w x‖ ≤ B x

-- A pointwise zero vertical limit yields a uniform bound above some interval.
lemma bounded_window (F : ℂ → ℂ) (ha : DifferentiableOn ℂ F {z | 0 < z.im})
    (hb : ∀ t : ℝ, Tendsto (fun r : ℝ => F (t + r * I)) (𝓝[>] 0) (𝓝 0)) :
    ∃ a b c : ℝ, a < b ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo 0 c, ‖F (x + y * I)‖ ≤ 1 := by
  let S (n : ℕ) := ⋂ y ∈ Ioo (0 : ℝ) (1 / (n + 1 : ℝ)), {x : ℝ | ‖F (x + y * I)‖ ≤ 1}
  have closed (n : ℕ) : IsClosed (S n) := by
    refine isClosed_biInter fun y hy => isClosed_le (Continuous.norm ?_) continuous_const
    exact ha.continuousOn.comp_continuous (by fun_prop) (fun x => by
      simpa using hy.1)
  have covers : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h := (hb x).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.mpr ⟨n, mem_iInter₂.mpr fun y hy => show ‖F (x + y * I)‖ ≤ 1 from le_of_lt ?_⟩
    exact hball ⟨by simpa [Real.dist_eq, abs_of_pos hy.1] using hy.2.trans hn, hy.1⟩
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed closed covers
  obtain ⟨a, b, hx', hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨a, b, 1 / (n + 1 : ℝ), hx'.1.trans hx'.2, by positivity, ?_, ?_⟩
  · exact div_le_self (by norm_num) (by simp)
  · exact fun t ht y hy => mem_iInter₂.mp (hab ht) y hy

section
variable {a b c : ℝ} {F : ℂ → ℂ}

lemma vertical_int
  (ha : DifferentiableOn ℂ F (Ioo a b ×ℂ Ioo 0 c))
  (hM : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo 0 c, ‖F (x + y * I)‖ ≤ 1)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo 0 c) :
    IntervalIntegrable (fun t : ℝ => F (x + t * I)) volume 0 y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le]
  have sub : Ioc 0 y ⊆ Ioo 0 c := fun t ht => ⟨ht.1, ht.2.trans_lt hy.2⟩
  have hc : ContinuousOn (fun t : ℝ => F (x + t * I)) (Ioc 0 y) :=
    ha.continuousOn.comp (by fun_prop) (fun t ht => by
      simpa [mem_reProdIm] using And.intro hx (sub ht))
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hc.aestronglyMeasurable measurableSet_Ioc) 1 ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hM x hx t (sub ht)

lemma horizontal_lim
  (ha : DifferentiableOn ℂ F (Ioo a b ×ℂ Ioo 0 c))
  (hb : ∀ t ∈ Ioo a b, Tendsto (fun r : ℝ => F (t + r * I)) (𝓝[>] 0) (𝓝 0))
  (hM : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo 0 c, ‖F (x + y * I)‖ ≤ 1)
    {x w : ℝ} (hx : x ∈ Ioo a b) (hw : w ∈ Ioo a b) (hc : 0 < c) :
    Tendsto (fun t : ℝ => ∫ s : ℝ in x..w, F (s + t * I)) (𝓝[>] 0) (𝓝 0) := by
  have hs := ordConnected_Ioo.uIcc_subset hx hw
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 c := Ioo_mem_nhdsGT hc
  suffices Tendsto (fun t : ℝ => ∫ s : ℝ in x..w, F (s + t * I))
      (𝓝[>] 0) (𝓝 (∫ _s : ℝ in x..w, (0 : ℂ))) by simpa using this
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · filter_upwards [he] with t ht
    have hc' : ContinuousOn (fun s : ℝ => F (s + t * I)) [[x,w]] :=
      ha.continuousOn.comp (by fun_prop) (fun s h => by
        simpa [mem_reProdIm] using And.intro (hs h) ht)
    exact (hc'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact he.mono fun t ht => Eventually.of_forall fun s h => hM s (hs (uIoc_subset_uIcc h)) t ht
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s h => hb s (hs (uIoc_subset_uIcc h))

-- Let the lower edge of a rectangle approach the real axis.
lemma horizontal_eq
  (ha : DifferentiableOn ℂ F (Ioo a b ×ℂ Ioo 0 c))
  (hb : ∀ t ∈ Ioo a b, Tendsto (fun r : ℝ => F (t + r * I)) (𝓝[>] 0) (𝓝 0))
  (hM : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo 0 c, ‖F (x + y * I)‖ ≤ 1)
    {x w y : ℝ} (hx : x ∈ Ioo a b) (hw : w ∈ Ioo a b) (hy : y ∈ Ioo 0 c) :
    (∫ s : ℝ in x..w, F (s + y * I)) =
      I • (∫ s : ℝ in 0..y, F (w + s * I)) - I • (∫ s : ℝ in 0..y, F (x + s * I)) := by
  have vlim (p : ℝ) (hp : p ∈ Ioo a b) :
      Tendsto (fun t : ℝ => ∫ s : ℝ in t..y, F (p + s * I)) (𝓝[>] 0)
        (𝓝 (∫ s : ℝ in 0..y, F (p + s * I))) := by
    have vi := vertical_int ha hM hp hy
    have h := intervalIntegral.continuousOn_primitive_interval' vi (right_mem_uIcc : y ∈ [[0,y]])
      0 left_mem_uIcc
    have ht := h.mono_of_mem_nhdsWithin (show [[0,y]] ∈ 𝓝[>] (0:ℝ) from
      mem_of_superset (Ioo_mem_nhdsGT hy.1) (Ioo_subset_Icc_self.trans Icc_subset_uIcc))
    simpa only [intervalIntegral.integral_symm y, neg_neg] using ht.tendsto.neg
  have he := ((horizontal_lim ha hb hM hx hw (hy.1.trans hy.2)).sub
    (tendsto_const_nhds (x := ∫ s : ℝ in x..w, F (s + y * I)))).add
      ((vlim w hw).const_smul I)
  have hz := he.sub ((vlim x hx).const_smul I)
  have hc : 0 < c := hy.1.trans hy.2
  have heq : (0 : ℂ) - (∫ s : ℝ in x..w, F (s + y * I)) +
      I • (∫ s : ℝ in 0..y, F (w + s * I)) - I • (∫ s : ℝ in 0..y, F (x + s * I)) = 0 := by
    apply tendsto_nhds_unique hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with t ht
    have hsub : Rectangle (x + t * I) (w + y * I) ⊆ Ioo a b ×ℂ Ioo 0 c := by
      simp only [Rectangle, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      exact fun _ h => ⟨ordConnected_Ioo.uIcc_subset hx hw h.1, ordConnected_Ioo.uIcc_subset ht hy h.2⟩
    simpa only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
      zero_mul, mul_one, sub_zero, add_zero, zero_add] using
      (integral_boundary_rect_eq_zero_of_differentiableOn F _ _ (ha.mono hsub)).symm
  linear_combination -heq

-- The vertical integral has the same increments as the local wedge primitive.
lemma vertical_primitive
  (ha : DifferentiableOn ℂ F (Ioo a b ×ℂ Ioo 0 c))
  (hb : ∀ t ∈ Ioo a b, Tendsto (fun r : ℝ => F (t + r * I)) (𝓝[>] 0) (𝓝 0))
  (hM : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo 0 c, ‖F (x + y * I)‖ ≤ 1) :
    ∃ G : ℂ → ℂ, (∀ z ∈ Ioo a b ×ℂ Ioo 0 c, HasDerivAt G (F z) z) ∧
      (∀ z : ℂ, z.im ≤ 0 → G z = 0) ∧
      ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, ∀ M : ℝ,
        (∀ y ∈ Ioc 0 z.im, ‖F (z.re + y * I)‖ ≤ M) → ‖G z‖ ≤ M * z.im := by
  let G (z : ℂ) := if 0 < z.im then I • (∫ t : ℝ in 0..z.im, F (z.re + t * I)) else 0
  refine ⟨G, ?_, fun z hz => if_neg (not_lt.mpr hz), ?_⟩
  · intro z hz
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.reProdIm isOpen_Ioo) z hz
    have d := ha.mono hsub
    have der := d.isConservativeOn.hasDerivAt_wedgeIntegral d.continuousOn (mem_ball_self hr)
    apply (der.const_add (G z)).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds z hr] with w hw
    have hw' := hsub hw
    change G w = G z + wedgeIntegral z w F
    simp only [G, if_pos hz.2.1, if_pos hw'.2.1, wedgeIntegral,
      horizontal_eq ha hb hM hz.1 hw'.1 hz.2]
    rw [← intervalIntegral.integral_interval_sub_left
      (vertical_int ha hM hw'.1 hw'.2) (vertical_int ha hM hw'.1 hz.2), smul_sub]
    abel
  · intro z hz M h
    simp only [G, if_pos hz.2.1, norm_smul, norm_I, one_mul]
    simpa [abs_of_pos hz.2.1] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := z.im) (f := fun t : ℝ => F (z.re + t * I)) (C := M)
      (by rw [uIoc_of_le hz.2.1.le]; exact h)
end

-- The second primitive is bounded by the square of the height in the window.
lemma vertical_unique (F : ℂ → ℂ) (ha : DifferentiableOn ℂ F {z | 0 < z.im})
    (hb : ∀ t : ℝ, Tendsto (fun r : ℝ => F (t + r * I)) (𝓝[>] 0) (𝓝 0)) :
    ∀ z : ℂ, 0 < z.im → F z = 0 := by
  obtain ⟨a,b,c,hab,hc,hc1,hM⟩ := bounded_window F ha hb
  let U := Ioo a b ×ℂ Ioo 0 c
  have ho : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hsub : U ⊆ {z : ℂ | 0 < z.im} := fun _ h => h.2.1
  obtain ⟨G,dG,_,bG⟩ := vertical_primitive (ha.mono hsub) (fun t _ => hb t) hM
  have hG (z : ℂ) (hz : z ∈ U) : ‖G z‖ ≤ z.im := by
    simpa only [one_mul] using bG z hz 1 (fun t ht =>
      hM z.re hz.1 t ⟨ht.1, ht.2.trans_lt hz.2.2⟩)
  have gbound (x : ℝ) (hx : x ∈ Ioo a b) (y : ℝ) (hy : y ∈ Ioo 0 c) :
      ‖G (x + y * I)‖ ≤ y := by
    simpa using hG (x + y * I) (by simpa [U, mem_reProdIm] using And.intro hx hy)
  have gdiff : DifferentiableOn ℂ G U := fun z hz => (dG z hz).differentiableAt.differentiableWithinAt
  have glimit (x : ℝ) (hx : x ∈ Ioo a b) :
      Tendsto (fun y : ℝ => G (x + y * I)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hc)).mono (gbound x hx))
      nhdsWithin_le_nhds
  obtain ⟨K,dK,zK,bK⟩ := vertical_primitive gdiff glimit (fun x hx y hy =>
    (gbound x hx y hy).trans (hy.2.le.trans hc1))
  let V := Ioo a b ×ℂ Iio c
  have vo : IsOpen V := isOpen_Ioo.reProdIm isOpen_Iio
  have vs : U ⊆ V := fun _ h => ⟨h.1,h.2.2⟩
  have kd : DifferentiableOn ℂ K V := by
    intro z hz
    rcases lt_or_ge 0 z.im with hp | hn
    · exact (dK z ⟨hz.1,hp,hz.2⟩).differentiableAt.differentiableWithinAt
    suffices HasDerivAt K 0 z from this.differentiableAt.differentiableWithinAt
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [vo.mem_nhds hz, ball_mem_nhds z hε] with w hw hd
    simp only [zK z hn, sub_zero, smul_zero]
    rcases lt_or_ge 0 w.im with hp | hn'
    · have hle : w.im ≤ ‖w - z‖ := by
        have h := im_le_norm (w - z)
        rw [sub_im] at h
        linarith
      rw [mem_ball, dist_eq_norm] at hd
      exact (bK w ⟨hw.1,hp,hw.2⟩ w.im (fun y hy =>
        (gbound w.re hw.1 y ⟨hy.1, hy.2.trans_lt hw.2⟩).trans hy.2)).trans
        (mul_le_mul (hle.trans hd.le) hle hp.le hε.le)
    · rw [zK w hn', norm_zero]
      positivity
  obtain ⟨x,hx,hx'⟩ := exists_between hab
  have cv : Convex ℝ V :=
    ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).inter (convex_halfSpace_im_lt c)
  have kzero : EqOn K 0 V := by
    have hpt : (x : ℂ) - I ∈ V := by
      simp only [V, mem_reProdIm, mem_Ioo, mem_Iio, sub_im, sub_re, ofReal_im, ofReal_re,
        I_re, I_im, sub_zero]
      exact ⟨⟨hx,hx'⟩,by linarith⟩
    apply (kd.analyticOnNhd vo).eqOn_zero_of_preconnected_of_eventuallyEq_zero cv.isPreconnected hpt
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds
      (show (x - I : ℂ).im < 0 by simp)] with z hz
    exact zK z (le_of_lt hz)
  have gzero : EqOn G 0 U := by
    intro z hz
    have h : K =ᶠ[𝓝 z] fun _ => 0 :=
      Eventually.mono (eventually_mem_set.mpr (vo.mem_nhds (vs hz))) fun _ hw => kzero hw
    exact (dK z hz).unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq h)
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  have hz : (x + y * I : ℂ) ∈ U := by
    simpa [U, mem_reProdIm] using And.intro (show x ∈ Ioo a b from ⟨hx,hx'⟩)
      (show y ∈ Ioo 0 c from ⟨hy,hy'⟩)
  have hu : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hvan : F =ᶠ[𝓝 (x + y * I : ℂ)] 0 := by
    filter_upwards [ho.mem_nhds hz] with w hw
    have h : G =ᶠ[𝓝 w] fun _ => 0 :=
      Eventually.mono (eventually_mem_set.mpr (ho.mem_nhds hw)) fun _ hv => gzero hv
    exact (dG w hw).unique ((hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq h)
  exact fun z h => (ha.analyticOnNhd hu).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (hsub hz) hvan h


-- The Schwarz estimate dominates difference quotients on the same disk.
lemma holomorphic_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    (P : ℂ → X → ℂ) (ha : ∀ x, DifferentiableOn ℂ (fun z => P z x) {z | 0 < z.im})
    (hm : ∀ z : ℂ, 0 < z.im → AEStronglyMeasurable (P z) μ)
    (hb : ∀ z : ℂ, 0 < z.im → ∃ R : ℝ, 0 < R ∧ ∃ B : X → ℝ, Integrable B μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ ball z R, ‖P w x‖ ≤ B x) :
    DifferentiableOn ℂ (fun z => ∫ x, P z x ∂μ) {z | 0 < z.im} := by
  intro z hz
  obtain ⟨R,hR,B,hB,hb'⟩ := hb z hz
  have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) (ball_mem_nhds z hR))
  have hi (w : ℂ) (hw : w ∈ ball z r) : Integrable (P w) μ :=
    hB.mono' (hm w (hs hw).1) (hb'.mono fun _ h => h w (hs hw).2)
  have hz' := mem_ball_self (x := z) hr
  let D (x : X) := deriv (fun w => P w x) z
  let Q (w : ℂ) (x : X) := slope (fun u => P u x) z w
  have he : ∀ᶠ w in 𝓝[≠] z, w ∈ ball z r := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)
  have lim : Tendsto (fun w => ∫ x, Q w x ∂μ) (𝓝[≠] z) (𝓝 (∫ x, D x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (B x + B x) / r)
    · filter_upwards [he] with w hw
      simp only [Q, slope_def_module]
      exact ((hm w (hs hw).1).sub (hm z hz)).const_smul (w-z)⁻¹
    · filter_upwards [he, self_mem_nhdsWithin] with w hw hne
      filter_upwards [hb'] with x hx
      have hmap : MapsTo (fun u => P u x) (ball z r) (closedBall (P z x) (B x + B x)) := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm_sub]
        exact (norm_sub_le _ _).trans (add_le_add (hx u (hs hu).2) (hx z (hs hz').2))
      have h := dist_le_div_mul_dist_of_mapsTo_ball
        ((ha x).mono (fun u hu => (hs hu).1)) hmap hw
      simp only [Q, slope_def_module, norm_smul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_sub_pos_iff.mpr (show w ≠ z from hne)), mul_comm]
      simpa only [dist_eq_norm_sub] using h
    · exact (hB.add hB).div_const r
    · exact Eventually.of_forall fun x => hasDerivAt_iff_tendsto_slope.mp
        ((ha x).differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have d : HasDerivAt (fun w => ∫ x, P w x ∂μ) (∫ x, D x ∂μ) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    apply lim.congr'
    filter_upwards [he] with w hw
    simp only [Q, slope_def_module, integral_smul, integral_sub (hi w hw) (hi z hz')]
  exact d.differentiableAt.differentiableWithinAt


-- A product of bumps lies between the indicators of two concentric balls.
lemma product_bump (p : Points 2) {r : ℝ} (hr : 0 < r) :
    ∃ (tests : Fin 2 → YangMills.TestFunction) (W : Points 2 → ℝ),
      (∀ x, Hierarchy.tensorTest tests x = (W x : ℂ)) ∧ Continuous W ∧
      (∀ x, 0 ≤ W x) ∧ (∀ x, W x ≤ 1) ∧
      (∀ x ∈ closedBall p (r/4), W x = 1) ∧ (∀ x ∉ closedBall p r, W x = 0) := by
  let B (i : Fin 2) : ContDiffBump (p i) := ⟨r/4, r/2, by positivity, by linarith⟩
  let φ (i : Fin 2) : YangMills.TestFunction :=
    ((B i).hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (B i).contDiff)
  let W (x : Points 2) := B 0 (x 0) * B 1 (x 1)
  refine ⟨φ,W,?_,?_,fun _ => mul_nonneg (B 0).nonneg (B 1).nonneg,
    fun _ => mul_le_one₀ (B 0).le_one (B 1).nonneg (B 1).le_one,?_,?_⟩
  · intro x
    rw [Hierarchy.tensorTest, Fin.prod_univ_two]
    exact (Complex.ofReal_mul _ _).symm
  · exact ((B 0).continuous.comp (PiLp.continuous_apply _ _ 0)).mul
      ((B 1).continuous.comp (PiLp.continuous_apply _ _ 1))
  · intro x hx
    rw [mem_closedBall, dist_eq_norm_sub] at hx
    have e (i : Fin 2) : B i (x i) = 1 := by
      apply (B i).one_of_mem_closedBall
      rw [mem_closedBall, dist_eq_norm_sub]
      exact (PiLp.norm_apply_le (x-p) i).trans hx
    simp [W,e]
  · intro x hx
    by_contra hn
    have hl (i : Fin 2) : ‖(x-p) i‖ < r/2 := by
      have h : x i ∈ Function.support (B i) := by
        change B i (x i) ≠ 0
        fin_cases i
        · exact left_ne_zero_of_mul hn
        · exact right_ne_zero_of_mul hn
      rw [(B i).support_eq, mem_ball, dist_eq_norm_sub] at h
      exact h
    apply hx
    rw [mem_closedBall, dist_eq_norm_sub, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sqrt_le_iff]
    exact ⟨hr.le, by nlinarith [hl 0, hl 1, norm_nonneg ((x-p) 0), norm_nonneg ((x-p) 1)]⟩

-- A zero weighted integral forces a lower bound on mean oscillation.
lemma bump_estimate (F : Points 2 → ℂ) (hf : Integrable F) (p : Points 2)
    {r : ℝ} (hr : 0 < r) (W : Points 2 → ℝ) (hw : Continuous W)
    (wn : ∀ x, 0 ≤ W x) (wb : ∀ x, W x ≤ 1)
    (wi : ∀ x ∈ closedBall p (r/4), W x = 1) (wo : ∀ x ∉ closedBall p r, W x = 0)
    (van : (∫ x, F x * (W x : ℂ)) = 0) :
    (1/4 : ℝ) ^ Module.finrank ℝ (Points 2) * ‖F p‖ ≤
      ⨍ x in closedBall p r, ‖F x - F p‖ := by
  let S := closedBall p r
  let s := closedBall p (r/4)
  have ws : IntegrableOn W S := hw.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hlow : volume.real s ≤ ∫ x in S, W x := by
    have sub : s ⊆ S := closedBall_subset_closedBall (by linarith : r/4 ≤ r)
    have h := setIntegral_mono_set ws (Eventually.of_forall wn) (Eventually.of_forall sub)
    have he : (∫ x in s, W x) = volume.real s := by
      rw [setIntegral_congr_fun measurableSet_closedBall wi, setIntegral_const, smul_eq_mul, mul_one]
    exact he ▸ h
  have v : (∫ x in S, F x * (W x : ℂ)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [wo x hx])]
    exact van
  have ic : IntegrableOn (fun x => F p * (W x : ℂ)) S := ws.ofReal.const_mul _
  have im : IntegrableOn (fun x => F x * (W x : ℂ)) S :=
    hf.integrableOn.mul_bdd (continuous_ofReal.comp hw).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [abs_of_nonneg (wn x)] using wb x)
  have hf' : IntegrableOn (fun x => ‖F x - F p‖) S :=
    (hf.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hbound : ‖F p * ((∫ x in S, W x : ℝ) : ℂ)‖ ≤ ∫ x in S, ‖F x - F p‖ := by
    rw [← integral_complex_ofReal, ← integral_const_mul, ← sub_zero (∫ x in S, F p * (W x : ℂ)),
      ← v, ← integral_sub ic im]
    apply norm_integral_le_of_norm_le hf'
    refine Eventually.of_forall fun x => ?_
    rw [← sub_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (wn x), norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) (wb x)
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans measureReal_nonneg hlow)] at hbound
  have hpos : 0 < volume.real S :=
    ENNReal.toReal_pos (measure_closedBall_pos volume p hr).ne' measure_closedBall_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hlow (norm_nonneg _)).trans hbound)
  unfold s S
  rw [Measure.addHaar_real_closedBall _ _ hr.le,
    Measure.addHaar_real_closedBall _ _ (by positivity : 0 ≤ r/4), div_eq_mul_inv r, mul_pow]
  exact le_of_eq (by ring)

-- At a Lebesgue point the mean oscillation goes to zero.
lemma ae_vanish (K : Points 2 → ℂ) (hi : IntegrableOn K (ball 0 1))
    (hvan : ∀ u : Fin 2 → YangMills.TestFunction,
      (∀ x, ‖Hierarchy.tensorTest u x‖ ≤ 1) →
      (∀ x, Hierarchy.tensorTest u x ≠ 0 → ‖x‖ < 1) →
      (∫ x, K x * Hierarchy.tensorTest u x) = 0) :
    ∀ᵐ p, ‖p‖ < 1 → K p = 0 := by
  let F := (ball (0 : Points 2) 1).indicator K
  have hf : Integrable F := hi.integrable_indicator measurableSet_ball
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf.locallyIntegrable 1]
    with p hp
  intro h
  have hp' : p ∈ ball (0 : Points 2) 1 := by simpa [mem_ball] using h
  have lim : Tendsto (fun r : ℝ => ⨍ y in closedBall p r, ‖F y - F p‖)
      (𝓝[>] 0) (𝓝 0) :=
    hp (fun _ => p) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_closedBall_self (by simpa using (show 0 < r from hr).le))
  have hz : (1/4 : ℝ) ^ Module.finrank ℝ (Points 2) * ‖F p‖ ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with r hr
    obtain ⟨tests,W,wt,wc,wn,wb,wi,wo⟩ := product_bump p hr.1
    have supp (x : Points 2) (hx : W x ≠ 0) : ‖x‖ < 1 := by
      have hh : x ∈ closedBall p r := by_contra fun he => hx (wo x he)
      have hd := norm_sub_norm_le x p
      rw [mem_closedBall, dist_eq_norm_sub] at hh
      linarith [hr.2]
    have v := hvan tests (fun x => by
      rw [wt, norm_real, Real.norm_eq_abs, abs_of_nonneg (wn x)]
      exact wb x) (fun x hx => supp x (by simpa [wt] using hx))
    apply bump_estimate F hf p hr.1 W wc wn wb wi wo
    refine Eq.trans (integral_congr_ae ?_) v
    refine Eventually.of_forall fun x => ?_
    by_cases hw : W x = 0
    · simp [wt, hw]
    · have hmem : x ∈ ball (0 : Points 2) 1 := by simpa [mem_ball] using supp x hw
      simp only [F, indicator_of_mem hmem, wt]
  rw [show F p = K p from indicator_of_mem hp' _] at hz
  by_contra hne
  exact (not_lt.mpr hz) (mul_pos (by positivity) (norm_pos_iff.mpr hne))


-- Use countably many translates to get one full measure set, then continuity in time.
lemma translate_ae (F : Points 2 → ℂ) (D : (Fin 2 → ℝ) → Points 2) (hd : Continuous D)
    (hc : ∀ x : Points 2, Continuous (fun t => F (x + D t)))
    (ha : ∀ᵐ x, ‖x‖ < 1 → F x = 0) :
    ∀ᵐ x, ∀ t, ‖x + D t‖ < 1 → F (x + D t) = 0 := by
  let cast : (Fin 2 → ℚ) → (Fin 2 → ℝ) := fun q i => (q i : ℝ)
  have dense : DenseRange cast :=
    DenseRange.piMap (f := fun _ : Fin 2 => fun q : ℚ => (q : ℝ)) fun _ => Rat.denseRange_cast
  have he : ∀ᵐ x, ∀ q : Fin 2 → ℚ, ‖x + D (cast q)‖ < 1 → F (x + D (cast q)) = 0 :=
    ae_all_iff.mpr fun q =>
      (measurePreserving_add_right volume (D (cast q))).quasiMeasurePreserving.ae ha
  filter_upwards [he] with x hx
  intro t
  apply dense.induction_on (p := fun s => ‖x + D s‖ < 1 → F (x + D s) = 0) t _ hx
  have hopen : IsOpen {s | ‖x + D s‖ < 1} :=
    isOpen_lt (continuous_const.add hd).norm continuous_const
  have hclosed := isClosed_eq (hc x) (continuous_const (y := (0 : ℂ)))
  convert hopen.isClosed_compl.union hclosed using 1
  ext s
  simp [imp_iff_not_or]

-- Cancel the real times. The resulting imaginary configuration is a Euclidean
-- root, so smoothness on separated points suffices to evaluate its trace.
lemma ae_to_trace {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (hrec : T.Reconstructed) {r : ℝ} (hr : 0 < r)
    (v : Fin 2 → T.Tag)
    (ha : ∀ᵐ x : Points 2, ‖x‖ < 1 →
      T.continuation v
        (fun i => (time (x i) : ℂ) + (↑(r / 2) * I) * (↑(![(-1 : ℝ), 1] i) : ℂ))
        (Hierarchy.spatialPoints x) = 0) :
    T.correlation (some T.selected) v (Hierarchy.timePair r) = 0 := by
  let L (x : Points 2) := fun i =>
    (time (x i) : ℂ) + (↑(r / 2) * I) * (↑(![(-1 : ℝ), 1] i) : ℂ)
  let F (x : Points 2) := T.continuation v (L x) (Hierarchy.spatialPoints x)
  let D (t : Fin 2 → ℝ) : Points 2 := WithLp.toLp 2 fun i =>
    WithLp.toLp 2 fun j => if j = timeAxis then t i else 0
  have hd : Continuous D := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro j
    by_cases h : j = timeAxis <;> simp [h] <;> fun_prop
  have sp (x : Points 2) (t : Fin 2 → ℝ) :
      Hierarchy.spatialPoints (x + D t) = Hierarchy.spatialPoints x := by
    funext i
    ext j
    fin_cases j <;> simp [Hierarchy.spatialPoints, spatial, D, timeAxis]
  have ltube (x : Points 2) : L x ∈ Hierarchy.orderedTube 2 := by
    show StrictMono (fun i => (L x i).im)
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simp [L]
    linarith
  have fc (x : Points 2) : Continuous (fun t => F (x + D t)) := by
    simp only [F,sp]
    have lc : Continuous L := by unfold L time; fun_prop
    exact (hrec.analytic v (Hierarchy.spatialPoints x)).continuousOn.comp_continuous
      (lc.comp (continuous_const.add hd)) (fun _ => ltube _)
  have he := translate_ae F D hd fc ha
  let P (x : Points 2) := x + D (fun i => -time (x i))
  have pc : Continuous P := by unfold P time; fun_prop
  have p0 : P 0 = 0 := by ext i j; simp [P, D, time]
  let X (x : Points 2) := P x + Hierarchy.timePair r
  have xc : Continuous X := pc.add continuous_const
  have x0 : X 0 = Hierarchy.timePair r := by simp [X,p0]
  have xmono (x : Points 2) : StrictMono fun i => time (X x i) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simp [X,time, Hierarchy.timePair, Fin.append, Fin.addCases, P, D]
    linarith
  have eq (x : Points 2) : T.correlation (some T.selected) v (X x) = F (P x) := by
    have hs : Hierarchy.spatialPoints (X x) = Hierarchy.spatialPoints (P x) := by
      funext i
      ext j
      simp [Hierarchy.spatialPoints, X, Hierarchy.timePair, spatial]
    have hl : Hierarchy.imaginaryTimes (X x) = L (P x) := by
      funext i
      fin_cases i <;>
        simp [L, X, P, D, Hierarchy.imaginaryTimes, time, Hierarchy.timePair, Fin.append, Fin.addCases]
    rw [← hrec.root v (X x) (xmono x), hl, hs]
  have hsep : X 0 ∈ WilsonFamily.separated 2 := fun _ _ heq =>
    (xmono 0).injective (congrArg time heq)
  have cc : ContinuousAt (fun x => T.correlation (some T.selected) v (X x)) 0 :=
    ((hrec.smooth _ v).continuousOn.continuousAt
      ((WilsonFamily.separated 2).isOpen.mem_nhds hsep)).comp xc.continuousAt
  by_contra hn
  have hn' : T.correlation (some T.selected) v (X 0) ≠ 0 := by rwa [x0]
  have hsmall : ∀ᶠ x in 𝓝 (0 : Points 2), ‖P x‖ < 1 :=
    pc.continuousAt.norm.eventually (gt_mem_nhds (by simp [p0]))
  have hne := cc.eventually_ne hn'
  have hpos := Measure.measure_pos_of_mem_nhds volume (hsmall.and hne)
  apply hpos.ne'
  refine measure_mono_null ?_ (ae_iff.mp he)
  intro x hx hh
  exact hx.2 ((eq x).trans (hh _ hx.1))


-- Translate both Schwartz tests, using translation invariance of volume.
lemma real_shift {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (hrec : T.Reconstructed) (v : Fin 2 → T.Tag) (h : Fin 2 → ℝ) (hh : StrictMono h)
    (hv : ∀ tests : Fin 2 → YangMills.TestFunction,
       T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests = 0)
    (tests : Fin 2 → YangMills.TestFunction) (t : ℝ) :
    Tendsto (fun r : ℝ => ∫ x : Points 2,
      T.continuation v (fun i => (time (x i) : ℂ) + (t + r * I) * h i) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0) := by
  let d : Points 2 := WithLp.toLp 2 fun i => EuclideanSpace.single timeAxis (t * h i)
  let shifted : Fin 2 → YangMills.TestFunction := fun i =>
    SchwartzMap.compSubConstCLM ℂ (d i) (tests i)
  have lim := hrec.boundary v h hh shifted
  rw [hv] at lim
  apply lim.congr'
  refine Eventually.of_forall fun r => ?_
  dsimp only
  rw [← integral_add_right_eq_self (fun x : Points 2 =>
    T.continuation v (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) *
      Hierarchy.tensorTest shifted x) d]
  have tm (x : Points 2) : Hierarchy.complexShift r h (x + d) =
      fun i => (time (x i) : ℂ) + (t + r * I) * h i := by
    funext i
    simp [Hierarchy.complexShift, time, d]
    ring
  have sp (x : Points 2) : Hierarchy.spatialPoints (x + d) = Hierarchy.spatialPoints x := by
    funext i
    ext j
    fin_cases j <;> simp [Hierarchy.spatialPoints, spatial, d, timeAxis]
  have tt (x : Points 2) : Hierarchy.tensorTest shifted (x + d) = Hierarchy.tensorTest tests x := by
    simp [Hierarchy.tensorTest, shifted]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [tm, sp, tt])

lemma line_analytic {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (hrec : T.Reconstructed) (v : Fin 2 → T.Tag) (h : Fin 2 → ℝ) (hh : StrictMono h)
    (x : Points 2) :
    DifferentiableOn ℂ (fun z : ℂ =>
      T.continuation v (fun i => (time (x i) : ℂ) + z * h i) (Hierarchy.spatialPoints x))
      {z | 0 < z.im} := by
  let L (z : ℂ) : Fin 2 → ℂ := fun i => (time (x i) : ℂ) + z * h i
  have ld : Differentiable ℂ L := by unfold L; fun_prop
  apply (hrec.analytic v (Hierarchy.spatialPoints x)).comp ld.differentiableOn
  intro z hz
  show StrictMono (fun i => (L z i).im)
  intro i j hij
  simpa [L] using mul_lt_mul_of_pos_left (hh hij) (show 0 < z.im from hz)

-- The empty Wick profile vanishes identically.
lemma trace_witness {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (ht : T.TraceTest) : ∃ r : ℝ, 0 < r ∧ T.traceTwo r ≠ 0 := by
  by_contra! h
  apply ht.excludes []
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa [Hierarchy.wickProfile] using h r hr


set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 g C order T _ hn hs hw ho hp hf ht hv
  let h : Fin 2 → ℝ := ![-1, 1]
  have hh : StrictMono h := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    norm_num [h]
  let v : Fin 2 → T.Tag := fun _ => ⟨4,T.centeredTrace⟩
  let K (z : ℂ) (x : Points 2) := T.continuation v
    (fun i => (time (x i) : ℂ) + z * h i) (Hierarchy.spatialPoints x)
  have hm := h1 g C order T hn hs hw ho hp hf ht
  have hb := h2 g C order T hn hs hw ho hp hf ht
  obtain ⟨r, hr, hne⟩ := trace_witness hp.nonfree
  let z₀ : ℂ := ↑(r / 2) * I
  have hz : 0 < z₀.im := by simpa [z₀] using half_pos hr
  have hint : IntegrableOn (K z₀) (ball 0 1) := by
    obtain ⟨R,hR,B,hB,hmajor⟩ := hb z₀ hz
    refine hB.integrableOn.mono' (hm z₀ hz).restrict ?_
    filter_upwards [ae_restrict_of_ae hmajor, ae_restrict_mem measurableSet_ball] with x hx hball
    exact hx (by simpa [mem_ball] using hball) z₀ (mem_ball_self hR)
  apply hne
  apply ae_to_trace hp.reconstruction hr v
  apply ae_vanish (K z₀) hint
  intro tests hwt hsupp
  let P (z : ℂ) (x : Points 2) := K z x * Hierarchy.tensorTest tests x
  have meas (z : ℂ) (hz : 0 < z.im) : AEStronglyMeasurable (P z) volume := by
    have ct : Continuous (Hierarchy.tensorTest tests) :=
      continuous_finsetProd _ fun i _ =>
        (tests i).continuous.comp (PiLp.continuous_apply _ _ i)
    exact (hm z hz).mul ct.aestronglyMeasurable
  have dom (z : ℂ) (hz : 0 < z.im) : ∃ R : ℝ, 0 < R ∧
      ∃ B : Points 2 → ℝ, Integrable B ∧ ∀ᵐ x, ∀ w ∈ ball z R, ‖P w x‖ ≤ B x := by
    obtain ⟨R,hR,B,hB,hmajor⟩ := hb z hz
    refine ⟨R,hR,fun x => ‖B x‖,hB.norm,?_⟩
    filter_upwards [hmajor] with x hx
    intro w hw'
    by_cases hzero : Hierarchy.tensorTest tests x = 0
    · simp [P,hzero]
    simp only [P, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hwt x)).trans
      ((hx (hsupp x hzero) w hw').trans (le_abs_self _))
  have hd : DifferentiableOn ℂ (fun z => ∫ x, P z x) {z | 0 < z.im} :=
    holomorphic_integral P (fun x =>
      (line_analytic hp.reconstruction v h hh x).mul_const _) meas dom
  have hv' (u : Fin 2 → YangMills.TestFunction) :
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) u = 0 := by
    have he : u = ![u 0,u 1] := by funext i; fin_cases i <;> rfl
    have hl : (fun i => T.toLabel (v i).1 (v i).2) =
        ![T.toLabel 4 T.centeredTrace,T.toLabel 4 T.centeredTrace] := by
      funext i; fin_cases i <;> rfl
    rw [hl, he]
    exact hv _ _
  exact vertical_unique _ hd (real_shift hp.reconstruction v h hh hv' tests) z₀ hz

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2
