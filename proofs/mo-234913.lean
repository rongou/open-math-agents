import OMAStatements.S_mo_234913
import Mathlib

section VPart
open Real Set Filter Topology MeasureTheory

namespace OMA.Aux234913

theorem sinc_hasStrictDerivAt {v : ℝ} (hv : v ≠ 0) :
    HasStrictDerivAt Real.sinc ((Real.cos v * v - Real.sin v * 1) / v ^ 2) v := by
  have h : HasStrictDerivAt (fun v => Real.sin v / v) ((Real.cos v * v - Real.sin v * 1) / v ^ 2) v :=
    (Real.hasStrictDerivAt_sin v).div (hasStrictDerivAt_id v) hv
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hv] with y hy
  rw [Real.sinc_of_ne_zero hy]

theorem sinc_deriv_neg {v : ℝ} (h0 : 0 < v) (hπ : v < π) :
    (Real.cos v * v - Real.sin v * 1) / v ^ 2 < 0 := by
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rcases lt_or_ge v (π / 2) with h | h
  · have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have ht := Real.lt_tan h0 h
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    linarith
  · have hc : Real.cos v ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    nlinarith

theorem sinc_strictAntiOn : StrictAntiOn Real.sinc (Icc 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 π) Real.continuous_sinc.continuousOn
  intro v hv
  rw [interior_Icc] at hv
  rw [(sinc_hasStrictDerivAt (ne_of_gt hv.1)).hasDerivAt.deriv]
  exact sinc_deriv_neg hv.1 hv.2

theorem sinc_pi : Real.sinc π = 0 := by
  rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]

theorem sinc_lt_one {v : ℝ} (h0 : 0 < v) (hπ : v ≤ π) : Real.sinc v < 1 := by
  have := sinc_strictAntiOn ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0.le, hπ⟩ h0
  rwa [Real.sinc_zero] at this

theorem sinc_pos {v : ℝ} (h0 : 0 ≤ v) (hπ : v < π) : 0 < Real.sinc v := by
  have := sinc_strictAntiOn ⟨h0, hπ.le⟩ ⟨Real.pi_pos.le, le_refl π⟩ hπ
  rwa [sinc_pi] at this


noncomputable def Gf (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh x / x

theorem Gf_of_ne {x : ℝ} (hx : x ≠ 0) : Gf x = Real.sinh x / x := by simp [Gf, hx]

theorem Gf_eq_dslope : Gf = dslope Real.sinh 0 := by
  ext x
  by_cases hx : x = 0
  · subst hx
    rw [dslope_same, Real.deriv_sinh, Real.cosh_zero]; simp [Gf]
  · rw [dslope_of_ne _ hx, Gf_of_ne hx, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]

theorem Gf_cont : Continuous Gf := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [Gf_eq_dslope]
  by_cases hx : x = 0
  · subst hx
    exact continuousAt_dslope_same.2 (Real.differentiable_sinh 0)
  · rw [continuousAt_dslope_of_ne hx]; fun_prop

theorem Gf_neg (x : ℝ) : Gf (-x) = Gf x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Gf_of_ne hx, Gf_of_ne (neg_ne_zero.2 hx), Real.sinh_neg, neg_div_neg_eq]

theorem Gf_ge_one (x : ℝ) : 1 ≤ Gf x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Gf_of_ne h.ne, le_div_iff_of_neg h, one_mul]
    exact (Real.sinh_lt_self_iff.2 h).le
  · simp [h, Gf]
  · rw [Gf_of_ne h.ne', le_div_iff₀ h, one_mul]
    exact (Real.self_lt_sinh_iff.2 h).le

theorem Gf_pos (x : ℝ) : 0 < Gf x := lt_of_lt_of_le one_pos (Gf_ge_one x)

theorem Gf_lower {x : ℝ} (hx : 0 ≤ x) : 1 / 2 + x / 4 ≤ Gf x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp [Gf]; norm_num
  rw [Gf_of_ne h.ne', le_div_iff₀ h, Real.sinh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  nlinarith

/-- x cosh x - sinh x > 0 for x > 0 -/
theorem aux_xcosh {x : ℝ} (hx : 0 < x) : Real.sinh x < x * Real.cosh x := by
  have hm : StrictMonoOn (fun y => y * Real.cosh y - Real.sinh y) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro y hy
    rw [interior_Ici] at hy
    have hd : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y)
        (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
      ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    rw [hd.deriv]
    have : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
    have : 0 < y * Real.sinh y := mul_pos hy this
    linarith
  have := hm (Set.self_mem_Ici) (le_of_lt hx : (0:ℝ) ≤ x) hx
  simp at this
  linarith

theorem Gf_strictMonoOn : StrictMonoOn Gf (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) Gf_cont.continuousOn
  intro y hy
  rw [interior_Ici] at hy
  have hd : HasDerivAt (fun y => Real.sinh y / y) ((Real.cosh y * y - Real.sinh y * 1) / y ^ 2) y :=
    (Real.hasDerivAt_sinh y).div (hasDerivAt_id y) hy.ne'
  have hd' : HasDerivAt Gf ((Real.cosh y * y - Real.sinh y * 1) / y ^ 2) y := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hy.ne'] with z hz
    rw [Gf_of_ne hz]
  rw [hd'.deriv]
  apply div_pos _ (pow_pos hy 2)
  have := aux_xcosh hy
  linarith

theorem Gf_differentiableAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Gf ((Real.cosh x * x - Real.sinh x * 1) / x ^ 2) x := by
  have hd : HasDerivAt (fun y => Real.sinh y / y) ((Real.cosh x * x - Real.sinh x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with z hz
  rw [Gf_of_ne hz]

theorem Gf_abs (x : ℝ) : Gf x = Gf |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Gf_neg]


theorem sinc_root_unique {v w : ℝ} (hv : 0 < v) (hv' : v < π) (hw : 0 < w) (hw' : w < π)
    (h : Real.sinc v = Real.sinc w) : v = w :=
  sinc_strictAntiOn.injOn ⟨hv.le, hv'.le⟩ ⟨hw.le, hw'.le⟩ h

theorem sinc_root_exists {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    ∃ v, 0 < v ∧ v < π ∧ Real.sinc v = y := by
  have := intermediate_value_Icc' Real.pi_pos.le Real.continuous_sinc.continuousOn
  rw [sinc_pi, Real.sinc_zero] at this
  obtain ⟨v, ⟨hv0, hvπ⟩, hv⟩ := this ⟨h0.le, h1.le⟩
  refine ⟨v, ?_, ?_, hv⟩
  · rcases hv0.eq_or_lt with h | h
    · subst h; rw [Real.sinc_zero] at hv; linarith
    · exact h
  · rcases hvπ.eq_or_lt with h | h
    · subst h; rw [sinc_pi] at hv; linarith
    · exact h

/-- the target value -/
noncomputable def rf (k t x : ℝ) : ℝ := 1 / (k * t * Gf x)

open Classical in
noncomputable def Vf (k t : ℝ) : ℝ → ℝ := fun x =>
  if h : ∃ v, 0 < v ∧ v < π ∧ Real.sinc v = rf k t x then Classical.choose h else 0

variable {k t : ℝ}

theorem rf_pos (hk : 0 < k) (ht : 0 < t) (x : ℝ) : 0 < rf k t x := by
  unfold rf; have := Gf_pos x; positivity

theorem rf_neg (x : ℝ) : rf k t (-x) = rf k t x := by simp [rf, Gf_neg]

theorem rf_cont (hk : 0 < k) (ht : 0 < t) : Continuous (rf k t) := by
  unfold rf
  apply Continuous.div continuous_const (continuous_const.mul Gf_cont)
  intro x; exact (mul_pos (mul_pos hk ht) (Gf_pos x)).ne'

theorem Vf_spec (hk : 0 < k) (ht : 0 < t) {x : ℝ} (hx : rf k t x < 1) :
    0 < Vf k t x ∧ Vf k t x < π ∧ Real.sinc (Vf k t x) = rf k t x := by
  have h : ∃ v, 0 < v ∧ v < π ∧ Real.sinc v = rf k t x := sinc_root_exists (rf_pos hk ht x) hx
  simp only [Vf, dif_pos h]
  exact Classical.choose_spec h

theorem Vf_zero_of (hk : 0 < k) (ht : 0 < t) {x : ℝ} (hx : 1 ≤ rf k t x) : Vf k t x = 0 := by
  have h : ¬ ∃ v, 0 < v ∧ v < π ∧ Real.sinc v = rf k t x := by
    rintro ⟨v, hv, hv', he⟩
    have := sinc_lt_one hv hv'.le
    linarith
  simp only [Vf, dif_neg h]

theorem Vf_eq_of_root (hk : 0 < k) (ht : 0 < t) {x v : ℝ} (hv : 0 < v) (hv' : v < π)
    (he : Real.sinc v = rf k t x) : Vf k t x = v := by
  have hx : rf k t x < 1 := he ▸ sinc_lt_one hv hv'.le
  obtain ⟨a, b, c⟩ := Vf_spec hk ht hx
  exact sinc_root_unique a b hv hv' (c.trans he.symm)

theorem Vf_nonneg (hk : 0 < k) (ht : 0 < t) (x : ℝ) : 0 ≤ Vf k t x := by
  rcases lt_or_ge (rf k t x) 1 with h | h
  · exact (Vf_spec hk ht h).1.le
  · rw [Vf_zero_of hk ht h]

theorem Vf_lt_pi (hk : 0 < k) (ht : 0 < t) (x : ℝ) : Vf k t x < π := by
  rcases lt_or_ge (rf k t x) 1 with h | h
  · exact (Vf_spec hk ht h).2.1
  · rw [Vf_zero_of hk ht h]; exact Real.pi_pos

theorem Vf_congr {x y : ℝ} (h : rf k t x = rf k t y) : Vf k t x = Vf k t y := by
  unfold Vf; rw [h]

theorem Vf_neg (x : ℝ) : Vf k t (-x) = Vf k t x := Vf_congr (rf_neg x)

theorem Vf_eq (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    x * Vf k t x = k * t * Real.sinh x * Real.sin (Vf k t x) := by
  rcases lt_or_ge (rf k t x) 1 with h | h
  · obtain ⟨a, b, c⟩ := Vf_spec hk ht h
    by_cases hx : x = 0
    · subst hx; simp
    rw [Real.sinc_of_ne_zero a.ne', rf, Gf_of_ne hx] at c
    have hs : Real.sinh x ≠ 0 := by
      rcases lt_or_gt_of_ne hx with h | h
      · exact (Real.sinh_neg_iff.2 h).ne
      · exact (Real.sinh_pos_iff.2 h).ne'
    field_simp at c
    linarith
  · rw [Vf_zero_of hk ht h]; simp

theorem Vf_monoOn (hk : 0 < k) (ht : 0 < t) : MonotoneOn (Vf k t) (Ici 0) := by
  intro a ha b hb hab
  have hG : Gf a ≤ Gf b := Gf_strictMonoOn.monotoneOn ha hb hab
  have hr : rf k t b ≤ rf k t a := by
    unfold rf
    apply one_div_le_one_div_of_le
    · have := Gf_pos a; positivity
    · exact mul_le_mul_of_nonneg_left hG (by positivity)
  rcases lt_or_ge (rf k t a) 1 with h | h
  · obtain ⟨a1, a2, a3⟩ := Vf_spec hk ht h
    obtain ⟨b1, b2, b3⟩ := Vf_spec hk ht (lt_of_le_of_lt hr h)
    have : Real.sinc (Vf k t b) ≤ Real.sinc (Vf k t a) := by rw [a3, b3]; exact hr
    by_contra hc
    push Not at hc
    have := sinc_strictAntiOn ⟨b1.le, b2.le⟩ ⟨a1.le, a2.le⟩ hc
    linarith
  · rw [Vf_zero_of hk ht h]; exact Vf_nonneg hk ht b

theorem sinc_pi_div_two : Real.sinc (π / 2) = 2 / π := by
  rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]; field_simp

theorem Vf_large (hk : 0 < k) (ht : 0 < t) : ∃ X : ℝ, ∀ x, X ≤ |x| → π / 2 ≤ Vf k t x := by
  refine ⟨2 * π / (k * t) + 2, fun x hx => ?_⟩
  have hG : π / (2 * (k * t)) ≤ Gf x := by
    rw [Gf_abs]
    have := Gf_lower (abs_nonneg x)
    have h2 : π / (2 * (k * t)) ≤ 1 / 2 + (2 * π / (k * t) + 2) / 4 := by
      have : 0 < π / (2 * (k * t)) := by positivity
      have e : 2 * π / (k * t) = 4 * (π / (2 * (k * t))) := by field_simp; ring
      rw [e]; linarith
    linarith
  have hr : rf k t x ≤ 2 / π := by
    unfold rf
    rw [div_le_div_iff₀ (by have := Gf_pos x; positivity) Real.pi_pos]
    have : π ≤ 2 * (k * t) * Gf x := by
      rw [div_le_iff₀ (by positivity)] at hG; linarith
    linarith
  have hr1 : rf k t x < 1 := by
    have : 2 / π < 1 := by rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
    linarith
  obtain ⟨a1, a2, a3⟩ := Vf_spec hk ht hr1
  by_contra hcon
  push Not at hcon
  have := sinc_strictAntiOn ⟨a1.le, a2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hcon
  rw [a3, sinc_pi_div_two] at this
  linarith


theorem rf_hasDerivAt (hk : 0 < k) (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    ∃ d, HasDerivAt (rf k t) d x := by
  have hG := Gf_differentiableAt hx
  have h2 : HasDerivAt (fun y => k * t * Gf y) (k * t * ((Real.cosh x * x - Real.sinh x * 1) / x ^ 2)) x :=
    hG.const_mul (k * t)
  have h3 := (hasDerivAt_const x (1:ℝ)).div h2 (mul_pos (mul_pos hk ht) (Gf_pos x)).ne'
  exact ⟨_, h3⟩

/-- local description of Vf near a point where it is positive -/
theorem Vf_local (hk : 0 < k) (ht : 0 < t) {x0 : ℝ} (hx0 : rf k t x0 < 1) :
    ∃ L : ℝ → ℝ, ∃ d : ℝ, HasDerivAt L d (rf k t x0) ∧
      (Vf k t) =ᶠ[𝓝 x0] (fun x => L (rf k t x)) := by
  obtain ⟨a1, a2, a3⟩ := Vf_spec hk ht hx0
  set v0 := Vf k t x0 with hv0
  have hs := sinc_hasStrictDerivAt (v := v0) a1.ne'
  have hd := (sinc_deriv_neg a1 a2).ne
  set L := hs.localInverse Real.sinc _ v0 hd with hLdef
  have hL : HasStrictDerivAt L _ (Real.sinc v0) := hs.to_localInverse hd
  have hleft := hs.eventually_left_inverse hd
  have hright := hs.eventually_right_inverse hd
  have hLv0 : L (Real.sinc v0) = v0 := hleft.self_of_nhds
  have hLt : Tendsto L (𝓝 (Real.sinc v0)) (𝓝 v0) := by
    have := hL.hasDerivAt.continuousAt.tendsto
    rwa [hLv0] at this
  have hIoo : ∀ᶠ y in 𝓝 (Real.sinc v0), L y ∈ Ioo 0 π :=
    hLt.eventually (isOpen_Ioo.mem_nhds ⟨a1, a2⟩)
  have hrt : Tendsto (rf k t) (𝓝 x0) (𝓝 (Real.sinc v0)) := by
    rw [a3]; exact (rf_cont hk ht).continuousAt.tendsto
  refine ⟨L, _, a3 ▸ hL.hasDerivAt, ?_⟩
  filter_upwards [hrt.eventually hIoo, hrt.eventually hright] with x h1 h2
  exact Vf_eq_of_root hk ht h1.1 h1.2 h2

theorem Vf_cont (hk : 0 < k) (ht : 0 < t) : Continuous (Vf k t) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  rcases lt_or_ge (rf k t x0) 1 with h | h
  · obtain ⟨L, d, hL, he⟩ := Vf_local hk ht h
    have : ContinuousAt (fun x => L (rf k t x)) x0 :=
      hL.continuousAt.comp (rf_cont hk ht).continuousAt
    exact this.congr he.symm
  · have hz : Vf k t x0 = 0 := Vf_zero_of hk ht h
    unfold ContinuousAt
    rw [hz, Metric.tendsto_nhds]
    intro ε hε
    set e := min ε (π / 2) with he
    have he0 : 0 < e := lt_min hε (by positivity)
    have heπ : e ≤ π / 2 := min_le_right _ _
    have hs1 : Real.sinc e < 1 := sinc_lt_one he0 (by linarith [Real.pi_pos])
    have hev : ∀ᶠ x in 𝓝 x0, Real.sinc e < rf k t x :=
      (rf_cont hk ht).continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le hs1 h))
    filter_upwards [hev] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Vf_nonneg hk ht x)]
    rcases lt_or_ge (rf k t x) 1 with h' | h'
    · obtain ⟨b1, b2, b3⟩ := Vf_spec hk ht h'
      by_contra hc
      push Not at hc
      have hc' : e ≤ Vf k t x := le_trans (min_le_left _ _) hc
      have := sinc_strictAntiOn.antitoneOn ⟨he0.le, by linarith [Real.pi_pos]⟩ ⟨b1.le, b2.le⟩ hc'
      linarith
    · rw [Vf_zero_of hk ht h']; exact hε

theorem rf_level_countable (hk : 0 < k) (ht : 0 < t) :
    {x : ℝ | rf k t x = 1}.Countable := by
  set A := {x : ℝ | rf k t x = 1}
  have hsub : (A ∩ Ici 0).Subsingleton := by
    intro x hx y hy
    have : Gf x = Gf y := by
      have h1 := hx.1; have h2 := hy.1
      simp only [A, mem_setOf_eq, rf] at h1 h2
      have := h1.trans h2.symm
      have hx' := Gf_pos x; have hy' := Gf_pos y
      field_simp at this
      nlinarith [mul_pos hk ht]
    exact Gf_strictMonoOn.injOn hx.2 hy.2 this
  have hc : (A ∩ Ici 0).Countable := hsub.countable
  apply (hc.union (hc.image (fun x => -x))).mono
  intro x hx
  rcases le_or_gt 0 x with h | h
  · exact Or.inl ⟨hx, h⟩
  · refine Or.inr ⟨-x, ⟨?_, ?_⟩, by simp⟩
    · simp only [A, mem_setOf_eq, rf_neg]; exact hx
    · simp only [mem_Ici]; linarith

theorem Vf_diff (hk : 0 < k) (ht : 0 < t) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ x ∉ S, DifferentiableAt ℝ (Vf k t) x := by
  refine ⟨{0} ∪ {x : ℝ | rf k t x = 1}, (countable_singleton 0).union (rf_level_countable hk ht), ?_⟩
  intro x hx
  simp only [mem_union, mem_singleton_iff, mem_setOf_eq, not_or] at hx
  rcases lt_or_gt_of_ne hx.2 with h | h
  · obtain ⟨L, d, hL, he⟩ := Vf_local hk ht h
    obtain ⟨d2, hr⟩ := rf_hasDerivAt hk ht hx.1
    exact ((hL.comp x hr).congr_of_eventuallyEq he).differentiableAt
  · have he : (Vf k t) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [(rf_cont hk ht).continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact Vf_zero_of hk ht hy.le
    exact ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he).differentiableAt


theorem Vf_deriv_zero (hk : 0 < k) (ht : 0 < t) : deriv (Vf k t) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (Vf k t) 0
  · have h1 := hd.hasDerivAt
    have h2 : HasDerivAt (fun x => Vf k t (-x)) (deriv (Vf k t) 0 * (-1)) 0 := by
      have h1' : HasDerivAt (Vf k t) (deriv (Vf k t) 0) (-0) := by rw [neg_zero]; exact h1
      exact h1'.comp 0 (hasDerivAt_neg 0)
    have e : (fun x => Vf k t (-x)) = Vf k t := funext Vf_neg
    rw [e] at h2
    have := h1.unique h2
    linarith
  · exact deriv_zero_of_not_differentiableAt hd

theorem Wf_mono (hk : 0 < k) (ht : 0 < t) : Monotone (fun x => Vf k t (max x 0)) := by
  intro a b hab
  exact Vf_monoOn hk ht (le_max_right a 0 : (0:ℝ) ≤ max a 0) (le_max_right b 0) (max_le_max hab le_rfl)

theorem Vf_deriv_nonneg_of_pos (hk : 0 < k) (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv (Vf k t) x := by
  by_cases hd : DifferentiableAt ℝ (Vf k t) x
  · have h1 : HasDerivAt (fun x => Vf k t (max x 0)) (deriv (Vf k t) x) x := by
      apply hd.hasDerivAt.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [max_eq_left hy.le]
    exact h1.nonneg_of_monotone (Wf_mono hk ht)
  · rw [deriv_zero_of_not_differentiableAt hd]

theorem Vf_deriv_nonpos_of_neg (hk : 0 < k) (ht : 0 < t) {x : ℝ} (hx : x < 0) :
    deriv (Vf k t) x ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ (Vf k t) x
  · have hanti : Antitone (fun x => Vf k t (max (-x) 0)) := by
      intro a b hab
      exact Wf_mono hk ht (neg_le_neg hab)
    have h1 : HasDerivAt (fun x => Vf k t (max (-x) 0)) (deriv (Vf k t) x) x := by
      apply hd.hasDerivAt.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hx] with y hy
      rw [max_eq_left (by linarith), Vf_neg]
    exact h1.nonpos_of_antitone hanti
  · rw [deriv_zero_of_not_differentiableAt hd]

theorem Vf_xderiv_nonneg (hk : 0 < k) (ht : 0 < t) (x : ℝ) : 0 ≤ x * deriv (Vf k t) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (Vf_deriv_nonpos_of_neg hk ht h)
  · rw [h, zero_mul]
  · exact mul_nonneg h.le (Vf_deriv_nonneg_of_pos hk ht h)

theorem Vf_deriv_nonneg (hk : 0 < k) (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ deriv (Vf k t) x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Vf_deriv_zero hk ht]
  · exact Vf_deriv_nonneg_of_pos hk ht h

theorem Vf_deriv_nonpos (hk : 0 < k) (ht : 0 < t) {x : ℝ} (hx : x ≤ 0) : deriv (Vf k t) x ≤ 0 := by
  rcases hx.eq_or_lt with h | h
  · rw [h, Vf_deriv_zero hk ht]
  · exact Vf_deriv_nonpos_of_neg hk ht h

theorem Vf_deriv_integrable (hk : 0 < k) (ht : 0 < t) : Integrable (deriv (Vf k t)) := by
  have hpos : IntegrableOn (deriv (Vf k t)) (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded π 0 (b := id) (l := atTop) _ tendsto_id
    · filter_upwards [eventually_ge_atTop 0] with i hi
      have hm : MonotoneOn (Vf k t) (uIcc 0 i) := by
        rw [uIcc_of_le hi]; exact (Vf_monoOn hk ht).mono Icc_subset_Ici_self
      have e : ∫ x in (0:ℝ)..id i, ‖deriv (Vf k t) x‖ = ∫ x in (0:ℝ)..i, deriv (Vf k t) x := by
        apply intervalIntegral.integral_congr
        intro x hx
        simp only [id] at hx
        rw [uIcc_of_le hi] at hx
        simp only [Real.norm_eq_abs]
        exact abs_of_nonneg (Vf_deriv_nonneg hk ht hx.1)
      rw [e]
      have hmem := hm.intervalIntegral_deriv_mem_uIcc
      have h1 := Vf_lt_pi hk ht i
      have h2 := Vf_nonneg hk ht 0
      rcases (mem_uIcc.1 hmem) with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith [Real.pi_pos]
    · intro i
      rcases le_or_gt i 0 with hi | hi
      · simp [Ioc_eq_empty (not_lt.2 hi)]
      · have hm : MonotoneOn (Vf k t) (uIcc 0 i) := by
          rw [uIcc_of_le hi.le]; exact (Vf_monoOn hk ht).mono Icc_subset_Ici_self
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hi.le).1 hm.intervalIntegrable_deriv
  have hneg : IntegrableOn (deriv (Vf k t)) (Iic 0) := by
    have hmn : ∀ i ≤ (0:ℝ), MonotoneOn (-(Vf k t)) (uIcc i 0) := by
      intro i hi a ha b hb hab
      rw [uIcc_of_le hi] at ha hb
      simp only [Pi.neg_apply, neg_le_neg_iff]
      rw [← Vf_neg a, ← Vf_neg b]
      exact Vf_monoOn hk ht (by simp only [mem_Ici]; linarith [hb.2]) (by simp only [mem_Ici]; linarith [ha.2]) (by linarith)
    have hdn : deriv (-(Vf k t)) = fun x => -deriv (Vf k t) x := deriv.neg'
    apply integrableOn_Iic_of_intervalIntegral_norm_bounded π 0 (a := id) (l := atBot) _ tendsto_id
    · filter_upwards [eventually_le_atBot 0] with i hi
      have e : ∫ x in id i..(0:ℝ), ‖deriv (Vf k t) x‖ = ∫ x in i..(0:ℝ), deriv (-(Vf k t)) x := by
        apply intervalIntegral.integral_congr
        intro x hx
        simp only [id] at hx
        rw [uIcc_of_le hi] at hx
        simp only [Real.norm_eq_abs, hdn]
        exact abs_of_nonpos (Vf_deriv_nonpos hk ht hx.2)
      rw [e]
      have hmem := (hmn i hi).intervalIntegral_deriv_mem_uIcc
      have h1 := Vf_lt_pi hk ht 0
      have h2 := Vf_nonneg hk ht i
      have h3 := Vf_nonneg hk ht 0
      have h4 := Vf_lt_pi hk ht i
      simp only [Pi.neg_apply] at hmem
      rcases (mem_uIcc.1 hmem) with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith [Real.pi_pos]
    · intro i
      rcases le_or_gt 0 i with hi | hi
      · simp [Ioc_eq_empty (not_lt.2 hi)]
      · have := (hmn i hi.le).intervalIntegrable_deriv
        rw [hdn] at this
        have e2 : (-fun x => -deriv (Vf k t) x) = deriv (Vf k t) := by
          funext x; simp
        have h5 := this.neg
        rw [e2] at h5
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hi.le).1 h5
  have := hneg.union hpos
  rw [Iic_union_Ioi, integrableOn_univ] at this
  exact this

end OMA.Aux234913

end VPart

section CPart
open Complex MeasureTheory Filter Topology Set

namespace OMA.Aux234913

theorem integrable_gauss_lin {t : ℝ} (ht : 0 < t) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * t) + c * x)) := by
  have hb : (0:ℝ) < ((1 / (2 * t) : ℝ) : ℂ).re := by simp; positivity
  have h := (integrable_cexp_quadratic hb (c : ℂ) 0).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp
  rw [← Complex.ofReal_pow, Complex.ofReal_re]; ring

theorem integrable_gauss_cosh {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x) := by
  have h := ((integrable_gauss_lin ht 1).add (integrable_gauss_lin ht (-1))).div_const 2
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.cosh_eq, Pi.add_apply]
  rw [Real.exp_add, Real.exp_add]; ring_nf

/-- J(-k) integrand -/
noncomputable def fm (k t : ℝ) (z : ℂ) : ℂ :=
  cexp (-(z ^ 2) / (2 * t) + Real.pi * I * z / (2 * t)) * Complex.cosh z * cexp (-(k:ℂ) * I * Complex.sinh z)
/-- J(k) integrand -/
noncomputable def fp (k t : ℝ) (z : ℂ) : ℂ :=
  cexp (-(z ^ 2) / (2 * t) + Real.pi * I * z / (2 * t)) * Complex.cosh z * cexp ((k:ℂ) * I * Complex.sinh z)

theorem fm_diff (k t : ℝ) : Differentiable ℂ (fm k t) := by unfold fm; fun_prop
theorem fp_diff (k t : ℝ) : Differentiable ℂ (fp k t) := by unfold fp; fun_prop

theorem shift_E (t : ℝ) (ht : t ≠ 0) (w : ℂ) :
    cexp (-((w + Real.pi / 2 * I) ^ 2) / (2 * t) + Real.pi * I * (w + Real.pi / 2 * I) / (2 * t)) =
      cexp (-(w ^ 2) / (2 * t) - Real.pi ^ 2 / (8 * t)) := by
  congr 1
  have : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring_nf
  rw [I_sq]; ring

theorem cosh_shift (w : ℂ) : Complex.cosh (w + Real.pi / 2 * I) = I * Complex.sinh w := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp; ring

theorem sinh_shift (w : ℂ) : Complex.sinh (w + Real.pi / 2 * I) = I * Complex.cosh w := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp; ring

theorem fm_shift (k t : ℝ) (ht : t ≠ 0) (w : ℂ) :
    fm k t (w + Real.pi / 2 * I) = cexp (-(Real.pi ^ 2 / (8 * t)) : ℝ) * I * Complex.sinh w *
      cexp (-(w ^ 2) / (2 * t) + k * Complex.cosh w) := by
  unfold fm
  rw [shift_E t ht, cosh_shift, sinh_shift]
  have e1 : -(k:ℂ) * I * (I * Complex.cosh w) = k * Complex.cosh w := by
    ring_nf; rw [I_sq]; ring
  rw [e1, sub_eq_add_neg, Complex.exp_add]
  push_cast
  rw [show -(w ^ 2) / (2 * t) + k * Complex.cosh w = -(w ^ 2) / (2 * t) + k * Complex.cosh w from rfl,
    Complex.exp_add]
  ring

theorem fp_shift (k t : ℝ) (ht : t ≠ 0) (w : ℂ) :
    fp k t (w + Real.pi / 2 * I) = cexp (-(Real.pi ^ 2 / (8 * t)) : ℝ) * I * Complex.sinh w *
      cexp (-(w ^ 2) / (2 * t) - k * Complex.cosh w) := by
  unfold fp
  rw [shift_E t ht, cosh_shift, sinh_shift]
  have e1 : (k:ℂ) * I * (I * Complex.cosh w) = -(k * Complex.cosh w) := by
    ring_nf; rw [I_sq]; ring
  rw [e1, sub_eq_add_neg, Complex.exp_add, sub_eq_add_neg, Complex.exp_add]
  push_cast
  ring

theorem fp_shift_re (k t : ℝ) (ht : t ≠ 0) (x : ℝ) : (fp k t (x + Real.pi / 2 * I)).re = 0 := by
  rw [fp_shift k t ht]
  have h1 : cexp (-((x:ℂ) ^ 2) / (2 * t) - k * Complex.cosh x) =
      ((Real.exp (-(x ^ 2) / (2 * t) - k * Real.cosh x) : ℝ) : ℂ) := by
    push_cast; rfl
  have h0 : cexp (((-(Real.pi ^ 2 / (8 * t))) : ℝ) : ℂ) = ((Real.exp (-(Real.pi ^ 2 / (8 * t))) : ℝ) : ℂ) :=
    (Complex.ofReal_exp _).symm
  rw [h1, h0, ← Complex.ofReal_sinh]
  have e : ((Real.exp (-(Real.pi ^ 2 / (8 * t))) : ℝ) : ℂ) * I * ((Real.sinh x : ℝ) : ℂ) *
      ((Real.exp (-(x ^ 2) / (2 * t) - k * Real.cosh x) : ℝ) : ℂ) =
      ((Real.exp (-(Real.pi ^ 2 / (8 * t))) * Real.sinh x * Real.exp (-(x ^ 2) / (2 * t) - k * Real.cosh x) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul]; simp

theorem sinh_xy (x y : ℝ) : Complex.sinh (x + y * I) =
    ((Real.sinh x * Real.cos y : ℝ) : ℂ) + ((Real.cosh x * Real.sin y : ℝ) : ℂ) * I := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

theorem norm_cosh_le (x y : ℝ) : ‖Complex.cosh (x + y * I)‖ ≤ Real.cosh x := by
  rw [Complex.cosh, Real.cosh_eq, norm_div]
  simp only [RCLike.norm_ofNat]
  gcongr
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_exp, Complex.norm_exp]
  simp

theorem norm_E (t x y : ℝ) :
    ‖cexp (-((x + y * I) ^ 2) / (2 * t) + Real.pi * I * (x + y * I) / (2 * t))‖ =
      Real.exp ((-(x ^ 2) + y ^ 2) / (2 * t) - Real.pi * y / (2 * t)) := by
  rw [Complex.norm_exp]
  congr 1
  have e : -(((x:ℂ) + y * I) ^ 2) / (2 * t) + Real.pi * I * (x + y * I) / (2 * t) =
      (((-(x ^ 2) + y ^ 2) / (2 * t) - Real.pi * y / (2 * t) : ℝ) : ℂ) +
      ((-(2 * x * y) / (2 * t) + Real.pi * x / (2 * t) : ℝ) : ℂ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [e]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

theorem E_le (t x y : ℝ) (ht : 0 < t) (hy : |y| ≤ Real.pi / 2) :
    Real.exp ((-(x ^ 2) + y ^ 2) / (2 * t) - Real.pi * y / (2 * t)) ≤
      Real.exp (3 * Real.pi ^ 2 / (8 * t)) * Real.exp (-(x ^ 2) / (2 * t)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : y ^ 2 ≤ (Real.pi / 2) ^ 2 := by
    have := sq_abs y ▸ pow_le_pow_left₀ (abs_nonneg y) hy 2; simpa using this
  have h2 : -(Real.pi * y) ≤ Real.pi * (Real.pi / 2) := by
    have := neg_abs_le y; have hp := Real.pi_pos; nlinarith [abs_le.1 hy]
  rw [div_add_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left h1 ht.le, mul_le_mul_of_nonneg_left h2 ht.le]

theorem fm_bound (k t x y : ℝ) (ht : 0 < t) (hy : |y| ≤ Real.pi / 2) :
    ‖fm k t (x + y * I)‖ ≤ Real.exp (3 * Real.pi ^ 2 / (8 * t)) * Real.exp (-(x ^ 2) / (2 * t)) *
      Real.cosh x * Real.exp (k * (Real.cosh x * Real.sin y)) := by
  unfold fm
  rw [norm_mul, norm_mul, norm_E]
  gcongr
  · exact E_le t x y ht hy
  · exact norm_cosh_le x y
  · rw [Complex.norm_exp, sinh_xy]
    apply le_of_eq; congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    ring

theorem fp_bound (k t x y : ℝ) (ht : 0 < t) (hy : |y| ≤ Real.pi / 2) :
    ‖fp k t (x + y * I)‖ ≤ Real.exp (3 * Real.pi ^ 2 / (8 * t)) * Real.exp (-(x ^ 2) / (2 * t)) *
      Real.cosh x * Real.exp (-(k * (Real.cosh x * Real.sin y))) := by
  unfold fp
  rw [norm_mul, norm_mul, norm_E]
  gcongr
  · exact E_le t x y ht hy
  · exact norm_cosh_le x y
  · rw [Complex.norm_exp, sinh_xy]
    apply le_of_eq; congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    ring

theorem gc_le (t x : ℝ) (ht : 0 < t) :
    Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x ≤ Real.exp (t / 2) := by
  rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add, div_le_iff₀ (by norm_num)]
  have a1 : -(x ^ 2) / (2 * t) + x ≤ t / 2 := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x - t)]
  have a2 : -(x ^ 2) / (2 * t) + -x ≤ t / 2 := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x + t)]
  have := Real.exp_le_exp.2 a1; have := Real.exp_le_exp.2 a2
  linarith

theorem gc_key (t x : ℝ) (ht : 0 < t) : Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x ≤
      Real.exp (t * 2) * Real.exp (-(x ^ 2) / (4 * t)) := by
  rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    div_le_iff₀ (by norm_num)]
  have a1 : -(x ^ 2) / (2 * t) + x ≤ t * 2 + -(x ^ 2) / (4 * t) := by
    rw [div_add' _ _ _ (by positivity), add_div' _ _ _ (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg ht.le (sq_nonneg (x - 2 * t)), pow_pos ht 3]
  have a2 : -(x ^ 2) / (2 * t) + -x ≤ t * 2 + -(x ^ 2) / (4 * t) := by
    rw [div_add' _ _ _ (by positivity), add_div' _ _ _ (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg ht.le (sq_nonneg (x + 2 * t)), pow_pos ht 3]
  have := Real.exp_le_exp.2 a1; have := Real.exp_le_exp.2 a2
  linarith

theorem gc_tendsto (t : ℝ) (ht : 0 < t) (l : Filter ℝ) (hl : Tendsto (fun x : ℝ => x ^ 2) l atTop) :
    Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * t))) l (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have : Tendsto (fun x : ℝ => x ^ 2 * (-(1 / (4 * t)))) l atBot :=
    hl.atTop_mul_const_of_neg (by have : 0 < 1 / (4 * t) := by positivity
                                  linarith)
  refine this.congr fun x => ?_
  ring

theorem sq_atTop : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
theorem sq_atBot : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
  have := (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp tendsto_neg_atBot_atTop
  refine this.congr fun x => ?_
  simp

theorem prim_vert (f F : ℂ → ℂ) (hF : ∀ z, HasDerivAt F (f z) z) (hf : Continuous f) (x y : ℝ) :
    F (x + y * I) - F x = ∫ s in (0:ℝ)..y, f (x + s * I) * I := by
  have h : ∀ s : ℝ, HasDerivAt (fun s : ℝ => F (x + s * I)) (f (x + s * I) * I) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * I) I s := by
      have := ((hasDerivAt_id (s:ℝ)).ofReal_comp).mul_const I
      simpa using this.const_add (x:ℂ)
    exact (hF (x + s * I)).comp s h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)]
  · simp
  · exact (by fun_prop : Continuous fun s : ℝ => f (x + s * I) * I).intervalIntegrable _ _

theorem deform (f : ℂ → ℂ) (hfd : Differentiable ℂ f) (Y Y' : ℝ → ℝ) (S : Set ℝ)
    (hS : S.Countable) (hYc : Continuous Y) (hYd : ∀ x ∉ S, HasDerivAt Y (Y' x) x)
    (B : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |Y x| ≤ M)
    (hB : ∀ x y, y ∈ uIcc 0 (Y x) → ‖f (x + y * I)‖ ≤ B x)
    (hBt : Tendsto B atTop (𝓝 0)) (hBb : Tendsto B atBot (𝓝 0))
    (hi1 : Integrable (fun x : ℝ => f x))
    (hi2 : Integrable (fun x : ℝ => f (x + Y x * I) * (1 + Y' x * I))) :
    ∫ x : ℝ, f (x + Y x * I) * (1 + Y' x * I) = ∫ x : ℝ, f x := by
  obtain ⟨F, hF⟩ := hfd.isExactOn_univ
  have hF' : ∀ z, HasDerivAt F (f z) z := fun z => hF z (mem_univ z)
  have hfc := hfd.continuous
  set g : ℝ → ℂ := fun x => F (x + Y x * I) - F x with hg
  set g' : ℝ → ℂ := fun x => f (x + Y x * I) * (1 + Y' x * I) - f x with hg'
  have hgi : Integrable g' := hi2.sub hi1
  -- derivative of g off S
  have hgd : ∀ x ∉ S, HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (Y x : ℂ) * I) (1 + Y' x * I) x := by
      have a := (hasDerivAt_id x).ofReal_comp
      have b := ((hYd x hx).ofReal_comp).mul_const I
      simpa using a.fun_add b
    have h2 : HasDerivAt (fun x : ℝ => F (x + Y x * I)) (f (x + Y x * I) * (1 + Y' x * I)) x :=
      (hF' _).comp x h1
    have h3 : HasDerivAt (fun x : ℝ => F x) (f x) x := by
      simpa using (hF' (x:ℂ)).comp_ofReal
    exact h2.sub h3
  have hgc : Continuous g := by
    have : Continuous F := continuous_iff_continuousAt.2 fun z => (hF' z).continuousAt
    simp only [hg]; fun_prop
  -- g tends to 0
  have hgb : ∀ x, ‖g x‖ ≤ M * B x := by
    intro x
    rw [hg]; dsimp only
    rw [prim_vert f F hF' hfc x (Y x)]
    calc ‖∫ s in (0:ℝ)..Y x, f (x + s * I) * I‖ ≤ B x * |Y x - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro s hs
          rw [norm_mul, norm_I, mul_one]
          exact hB x s (uIoc_subset_uIcc hs)
      _ ≤ M * B x := by
          have hB0 : 0 ≤ B x := le_trans (norm_nonneg _) (hB x 0 (by simp))
          rw [sub_zero, mul_comm]; exact mul_le_mul_of_nonneg_right (hM x) hB0
  have hlim : ∀ l : Filter ℝ, Tendsto B l (𝓝 0) → Tendsto g l (𝓝 0) := by
    intro l hl
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun x => M * B x) l (𝓝 0) := by simpa using hl.const_mul M
    exact squeeze_zero (fun _ => norm_nonneg _) hgb this
  have key : ∀ r : ℝ, 0 ≤ r → ∫ x in (-r)..r, g' x = g r - g (-r) := by
    intro r hr
    apply integral_eq_of_hasDerivAt_off_countable g g' hS hgc.continuousOn
    · intro x hx; exact hgd x hx.2
    · exact hgi.intervalIntegrable
  have T1 : Tendsto (fun r : ℝ => ∫ x in (-r)..r, g' x) atTop (𝓝 (∫ x, g' x)) :=
    intervalIntegral_tendsto_integral hgi tendsto_neg_atTop_atBot tendsto_id
  have T2 : Tendsto (fun r : ℝ => ∫ x in (-r)..r, g' x) atTop (𝓝 (0 - 0)) := by
    have := (hlim _ hBt).sub ((hlim _ hBb).comp tendsto_neg_atTop_atBot)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [key r hr]; rfl
  have := tendsto_nhds_unique T1 T2
  rw [sub_zero] at this
  have e : ∫ x, g' x = (∫ x : ℝ, f (x + Y x * I) * (1 + Y' x * I)) - ∫ x : ℝ, f x :=
    integral_sub hi2 hi1
  rw [e] at this
  exact sub_eq_zero.1 this


theorem Bint (t C : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ => C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x)) :=
  (integrable_gauss_cosh ht).const_mul C

theorem Btend (t C : ℝ) (ht : 0 < t) (l : Filter ℝ) (hl : Tendsto (fun x : ℝ => x ^ 2) l atTop) :
    Tendsto (fun x : ℝ => C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x)) l (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x) l (𝓝 0) := by
    have hg := (gc_tendsto t ht l hl).const_mul (Real.exp (t * 2))
    rw [mul_zero] at hg
    exact squeeze_zero (fun x => by positivity) (fun x => gc_key t x ht) hg
  simpa using h0.const_mul C

theorem fp_re_int_zero (k t : ℝ) (hk : 0 < k) (ht : 0 < t) : (∫ x : ℝ, fp k t x).re = 0 := by
  set C := Real.exp (3 * Real.pi ^ 2 / (8 * t))
  have hb : ∀ x y : ℝ, y ∈ uIcc 0 (Real.pi / 2) → ‖fp k t (x + y * I)‖ ≤
      C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x) := by
    intro x y hy
    rw [uIcc_of_le (by positivity)] at hy
    have hy' : |y| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
    refine (fp_bound k t x y ht hy').trans ?_
    have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2, Real.pi_pos])
    have : Real.exp (-(k * (Real.cosh x * Real.sin y))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Real.cosh_pos x; nlinarith [mul_nonneg hk.le (mul_nonneg this.le hs)]
    calc C * Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x * Real.exp (-(k * (Real.cosh x * Real.sin y)))
        ≤ C * Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x * 1 := by gcongr
      _ = _ := by ring
  have hcont : Continuous (fp k t) := (fp_diff k t).continuous
  have hi1 : Integrable (fun x : ℝ => fp k t x) := by
    refine (Bint t C ht).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    have := hb x 0 (by simp)
    simpa using this
  have hi2 : Integrable (fun x : ℝ => fp k t (x + (fun _ => Real.pi / 2) x * I) * (1 + (fun _ => (0:ℝ)) x * I)) := by
    refine (Bint t C ht).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    have := hb x (Real.pi / 2) (by simp)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one]
    push_cast at this ⊢
    exact this
  have hd := deform (fp k t) (fp_diff k t) (fun _ => Real.pi / 2) (fun _ => 0) ∅ countable_empty
    continuous_const (fun x _ => hasDerivAt_const x _) (fun x => C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x))
    (Real.pi / 2) (fun x => by rw [abs_of_pos (by positivity)])
    (fun x y hy => hb x y hy) (Btend t C ht _ sq_atTop) (Btend t C ht _ sq_atBot) hi1 hi2
  rw [← hd]
  have e : (∫ x : ℝ, fp k t (↑x + ↑(Real.pi / 2) * I) * (1 + ↑(0:ℝ) * I)).re =
      ∫ x : ℝ, (fp k t (↑x + ↑(Real.pi / 2) * I) * (1 + ↑(0:ℝ) * I)).re := (integral_re hi2).symm
  rw [e]
  have : ∀ x : ℝ, (fp k t (↑x + ↑(Real.pi / 2) * I) * (1 + ↑(0:ℝ) * I)).re = 0 := by
    intro x
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one]
    have := fp_shift_re k t ht.ne' x
    push_cast at this ⊢
    exact this
  simp only [this, integral_zero]


theorem cosh_xmV (x v : ℝ) : Complex.cosh ((x:ℂ) - v * I) =
    ((Real.cosh x * Real.cos v : ℝ) : ℂ) - ((Real.sinh x * Real.sin v : ℝ) : ℂ) * I := by
  rw [Complex.cosh_sub, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

theorem sinh_xmV (x v : ℝ) : Complex.sinh ((x:ℂ) - v * I) =
    ((Real.sinh x * Real.cos v : ℝ) : ℂ) - ((Real.cosh x * Real.sin v : ℝ) : ℂ) * I := by
  rw [Complex.sinh_sub, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- real part of the curve integrand -/
theorem curve_re (k t x v d : ℝ) (ht : 0 < t) (hv : x * v = k * t * Real.sinh x * Real.sin v) :
    (fm k t (x + ((Real.pi / 2 - v : ℝ) : ℂ) * I) * (1 + ((-d : ℝ) : ℂ) * I)).re =
      Real.exp (-(Real.pi ^ 2 / (8 * t))) *
        Real.exp ((-(x ^ 2) + v ^ 2) / (2 * t) + k * (Real.cosh x * Real.cos v)) *
        (Real.cosh x * Real.sin v + Real.sinh x * Real.cos v * d) := by
  have e1 : (x : ℂ) + ((Real.pi / 2 - v : ℝ) : ℂ) * I = ((x:ℂ) - v * I) + Real.pi / 2 * I := by
    push_cast; ring
  rw [e1, fm_shift k t ht.ne', sinh_xmV]
  have e2 : -(((x:ℂ) - v * I) ^ 2) / (2 * t) + k * Complex.cosh ((x:ℂ) - v * I) =
      (((-(x ^ 2) + v ^ 2) / (2 * t) + k * (Real.cosh x * Real.cos v) : ℝ) : ℂ) := by
    rw [cosh_xmV]
    have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hv' : ((x:ℂ) * v) = k * t * Real.sinh x * Real.sin v := by exact_mod_cast hv
    push_cast at hv' ⊢
    field_simp
    ring_nf
    rw [I_sq]
    linear_combination (2 * I) * hv'
  rw [e2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  ring

theorem fm_re_int_pos (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (V : ℝ → ℝ)
    (hVeq : ∀ x, x * V x = k * t * Real.sinh x * Real.sin (V x)) (hV0 : ∀ x, 0 ≤ V x)
    (hVpi : ∀ x, V x < Real.pi) (hVc : Continuous V) (S : Set ℝ) (hS : S.Countable)
    (hVd : ∀ x ∉ S, DifferentiableAt ℝ V x) (X : ℝ) (hVl : ∀ x, X ≤ |x| → Real.pi / 2 ≤ V x)
    (hxd : ∀ x, 0 ≤ x * deriv V x) (hdi : Integrable (deriv V)) :
    0 < (∫ x : ℝ, fm k t x).re := by
  set C := Real.exp (3 * Real.pi ^ 2 / (8 * t)) * Real.exp (k * Real.cosh X)
  have hC : 0 ≤ C := by positivity
  set Y : ℝ → ℝ := fun x => Real.pi / 2 - V x
  set Y' : ℝ → ℝ := fun x => -deriv V x
  have hb : ∀ x y : ℝ, y ∈ uIcc 0 (Y x) → ‖fm k t (x + y * I)‖ ≤
      C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x) := by
    intro x y hy
    have hYa : |Y x| ≤ Real.pi / 2 := by
      have := hV0 x; have := hVpi x; rw [abs_le]; constructor <;> simp only [Y] <;> linarith
    have hy' : |y| ≤ Real.pi / 2 := by
      have h := abs_le.1 hYa
      rcases le_total 0 (Y x) with h0 | h0
      · rw [uIcc_of_le h0] at hy; rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      · rw [uIcc_of_ge h0] at hy; rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    refine (fm_bound k t x y ht hy').trans ?_
    have : Real.exp (k * (Real.cosh x * Real.sin y)) ≤ Real.exp (k * Real.cosh X) := by
      apply Real.exp_le_exp.2
      rcases le_or_gt (Y x) 0 with h0 | h0
      · rw [uIcc_of_ge h0] at hy
        have hs : Real.sin y ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hy.2
          (by linarith [hy.1, abs_le.1 hYa, Real.pi_pos])
        have := Real.cosh_pos X; have := Real.cosh_pos x
        nlinarith [mul_nonneg hk.le (mul_nonneg this.le (neg_nonneg.2 hs))]
      · have hx : |x| < X := by
          by_contra hc; rw [not_lt] at hc; have := hVl x hc; simp only [Y] at h0
          linarith [Real.pi_pos]
        have hcx : Real.cosh x ≤ Real.cosh X := by
          rw [Real.cosh_le_cosh]; exact hx.le.trans (le_abs_self X)
        have hs := Real.sin_le_one y
        have := Real.cosh_pos x
        have : Real.cosh x * Real.sin y ≤ Real.cosh X := by nlinarith
        nlinarith
    calc Real.exp (3 * Real.pi ^ 2 / (8 * t)) * Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x *
          Real.exp (k * (Real.cosh x * Real.sin y))
        ≤ Real.exp (3 * Real.pi ^ 2 / (8 * t)) * Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x *
          Real.exp (k * Real.cosh X) := by gcongr
      _ = _ := by simp only [C]; ring
  have hcont : Continuous (fm k t) := (fm_diff k t).continuous
  have hi1 : Integrable (fun x : ℝ => fm k t x) := by
    refine (Bint t C ht).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    have := hb x 0 (by simp)
    simpa using this
  have hmeasd : Measurable (deriv V) := measurable_deriv V
  have hi2 : Integrable (fun x : ℝ => fm k t (x + Y x * I) * (1 + Y' x * I)) := by
    have hint : Integrable (fun x : ℝ => C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x) +
        (C * Real.exp (t / 2)) * ‖deriv V x‖) := (Bint t C ht).add (hdi.norm.const_mul _)
    refine hint.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have h1 : Continuous (fun x : ℝ => fm k t (x + Y x * I)) := by
        simp only [Y]; fun_prop
      have h2 : Measurable (fun x : ℝ => (1 : ℂ) + (Y' x : ℂ) * I) := by
        simp only [Y']
        exact measurable_const.add ((Complex.measurable_ofReal.comp hmeasd.neg).mul measurable_const)
      exact h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
    · rw [norm_mul]
      have hB := hb x (Y x) (by simp)
      have h1 : ‖(1 : ℂ) + (Y' x : ℂ) * I‖ ≤ 1 + ‖deriv V x‖ := by
        refine (norm_add_le _ _).trans ?_
        simp [Y']
      have hBm : C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x) ≤ C * Real.exp (t / 2) :=
        mul_le_mul_of_nonneg_left (gc_le t x ht) hC
      calc ‖fm k t (x + Y x * I)‖ * ‖(1 : ℂ) + (Y' x : ℂ) * I‖
          ≤ (C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x)) * (1 + ‖deriv V x‖) :=
            mul_le_mul hB h1 (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith [norm_nonneg (deriv V x)]
  have hYd : ∀ x ∉ S, HasDerivAt Y (Y' x) x := by
    intro x hx
    exact ((hVd x hx).hasDerivAt.const_sub (Real.pi / 2))
  have hd := deform (fm k t) (fm_diff k t) Y Y' S hS (by simp only [Y]; fun_prop) hYd
    (fun x => C * (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x)) (Real.pi / 2)
    (fun x => by have := hV0 x; have := hVpi x; rw [abs_le]; constructor <;> simp only [Y] <;> linarith)
    hb (Btend t C ht _ sq_atTop) (Btend t C ht _ sq_atBot) hi1 hi2
  rw [← hd]
  have e : (∫ x : ℝ, fm k t (x + Y x * I) * (1 + Y' x * I)).re =
      ∫ x : ℝ, (fm k t (x + Y x * I) * (1 + Y' x * I)).re := (integral_re hi2).symm
  rw [e]
  -- pointwise formula off S
  have hD : ∀ x ∉ S, Real.cosh x * Real.sin (V x) + Real.sinh x * Real.cos (V x) * deriv V x =
      (V x + x * deriv V x) / (k * t) := by
    intro x hx
    have hV := (hVd x hx).hasDerivAt
    have a : HasDerivAt (fun y => y * V y) (1 * V x + x * deriv V x) x :=
      (hasDerivAt_id' x).fun_mul hV
    have b : HasDerivAt (fun y => k * t * Real.sinh y * Real.sin (V y))
        (k * t * Real.cosh x * Real.sin (V x) + k * t * Real.sinh x * (Real.cos (V x) * deriv V x)) x :=
      ((Real.hasDerivAt_sinh x).const_mul (k * t)).fun_mul hV.sin
    have h1 := a.fun_sub b
    have h0 : (fun x => x * V x - k * t * Real.sinh x * Real.sin (V x)) = fun _ => (0:ℝ) := by
      funext y; rw [hVeq y]; ring
    rw [h0] at h1
    have := h1.unique (hasDerivAt_const x (0:ℝ))
    have hkt : k * t ≠ 0 := by positivity
    field_simp
    linarith
  have hre : ∀ x ∉ S, (fm k t (x + Y x * I) * (1 + Y' x * I)).re =
      Real.exp (-(Real.pi ^ 2 / (8 * t))) *
        Real.exp ((-(x ^ 2) + V x ^ 2) / (2 * t) + k * (Real.cosh x * Real.cos (V x))) *
        ((V x + x * deriv V x) / (k * t)) := by
    intro x hx
    rw [← hD x hx]
    exact curve_re k t x (V x) (deriv V x) ht (hVeq x)
  have hnn : ∀ x ∉ S, 0 ≤ (fm k t (x + Y x * I) * (1 + Y' x * I)).re := by
    intro x hx; rw [hre x hx]
    have := hV0 x; have := hxd x
    positivity
  have hpos : ∀ x ∉ S, X ≤ |x| → 0 < (fm k t (x + Y x * I) * (1 + Y' x * I)).re := by
    intro x hx hX; rw [hre x hx]
    have := hVl x hX; have := hxd x; have := Real.pi_pos
    have : 0 < V x + x * deriv V x := by linarith
    positivity
  rw [integral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi |X| \ S ⊆ Function.support (fun x : ℝ => (fm k t (x + Y x * I) * (1 + Y' x * I)).re) := by
      intro x hx
      have hx1 : |X| < x := hx.1
      exact (hpos x hx.2 (by have := le_abs_self X; have := le_abs_self x; linarith)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_diff_null (hS.measure_zero volume), Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [hS.ae_notMem volume] with x hx
    exact hnn x hx
  · exact hi2.re


theorem fm_int (k t : ℝ) (ht : 0 < t) : Integrable (fun x : ℝ => fm k t x) := by
  refine (Bint t (Real.exp (3 * Real.pi ^ 2 / (8 * t))) ht).mono' (by have := (fm_diff k t).continuous; fun_prop)
    (Eventually.of_forall fun x => ?_)
  have := fm_bound k t x 0 ht (by simp; positivity)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.sin_zero, mul_zero, Real.exp_zero, mul_one] at this
  linarith

theorem fp_int (k t : ℝ) (ht : 0 < t) : Integrable (fun x : ℝ => fp k t x) := by
  refine (Bint t (Real.exp (3 * Real.pi ^ 2 / (8 * t))) ht).mono' (by have := (fp_diff k t).continuous; fun_prop)
    (Eventually.of_forall fun x => ?_)
  have := fp_bound k t x 0 ht (by simp; positivity)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.sin_zero, mul_zero, neg_zero, Real.exp_zero,
    mul_one] at this
  linarith

/-- the Fourier-side function Q -/
noncomputable def Qf (t k : ℝ) : ℝ :=
  ∫ a : ℝ, Real.exp (-(a ^ 2) / (2 * t)) * Real.cos (Real.pi * a / (2 * t)) * Real.cosh a *
    Real.cos (k * Real.sinh a)

theorem fm_fp_re (k t a : ℝ) : (fm k t a).re + (fp k t a).re =
    2 * (Real.exp (-(a ^ 2) / (2 * t)) * Real.cos (Real.pi * a / (2 * t)) * Real.cosh a *
      Real.cos (k * Real.sinh a)) := by
  rw [← Complex.add_re]
  have e : fm k t a + fp k t a = ((2 * Real.cos (k * Real.sinh a) * Real.cosh a : ℝ) : ℂ) *
      cexp (-((a:ℂ) ^ 2) / (2 * t) + Real.pi * I * a / (2 * t)) := by
    unfold fm fp
    have h2 : cexp (-(k:ℂ) * I * Complex.sinh a) + cexp ((k:ℂ) * I * Complex.sinh a) =
        2 * Complex.cos (k * Complex.sinh a) := by
      rw [Complex.cos]; ring_nf
    push_cast
    rw [← h2]; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_re]
  have h3 : (-((a:ℂ) ^ 2) / (2 * t) + Real.pi * I * a / (2 * t)) =
      ((-(a ^ 2) / (2 * t) : ℝ) : ℂ) + ((Real.pi * a / (2 * t) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h3]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
    Complex.add_im, Complex.mul_I_im, zero_add]
  ring

theorem Qf_pos (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (hfm : 0 < (∫ x : ℝ, fm k t x).re) :
    0 < Qf t k := by
  have h0 := fp_re_int_zero k t hk ht
  have hi1 : Integrable (fun x : ℝ => (fm k t x).re) := (fm_int k t ht).re
  have hi2 : Integrable (fun x : ℝ => (fp k t x).re) := (fp_int k t ht).re
  have e : Qf t k = ((∫ x : ℝ, (fm k t x).re) + ∫ x : ℝ, (fp k t x).re) / 2 := by
    have hf : (fun a : ℝ => Real.exp (-(a ^ 2) / (2 * t)) * Real.cos (Real.pi * a / (2 * t)) *
        Real.cosh a * Real.cos (k * Real.sinh a)) = fun a : ℝ => ((fm k t a).re + (fp k t a).re) / 2 := by
      funext a; rw [fm_fp_re]; ring
    unfold Qf
    rw [hf, integral_div, integral_add hi1 hi2]
  have e1 : (∫ x : ℝ, (fm k t x).re) = (∫ x : ℝ, fm k t x).re := integral_re (fm_int k t ht)
  have e2 : (∫ x : ℝ, (fp k t x).re) = (∫ x : ℝ, fp k t x).re := integral_re (fp_int k t ht)
  rw [e, e1, e2, h0]
  linarith


theorem gauss_cos (x s : ℝ) (hx : 0 < x) :
    ∫ k : ℝ, Real.exp (-(x / 2) * k ^ 2) * Real.cos (k * s) =
      Real.sqrt (2 * Real.pi / x) * Real.exp (-(s ^ 2) / (2 * x)) := by
  have hb : (((-(x / 2)) : ℝ) : ℂ).re < 0 := by simp; linarith
  have h := integral_cexp_quadratic hb ((s : ℂ) * I) 0
  have hint := integrable_cexp_quadratic' hb ((s : ℂ) * I) 0
  have e1 : ∀ k : ℝ, (cexp (((-(x / 2)) : ℝ) * (k : ℂ) ^ 2 + (s : ℂ) * I * k + 0)).re =
      Real.exp (-(x / 2) * k ^ 2) * Real.cos (k * s) := by
    intro k
    have : ((((-(x / 2)) : ℝ) : ℂ) * (k : ℂ) ^ 2 + (s : ℂ) * I * k + 0) =
        ((-(x / 2) * k ^ 2 : ℝ) : ℂ) + ((k * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
      Complex.add_im, Complex.mul_I_im, zero_add]
  have e2 : (∫ k : ℝ, cexp (((-(x / 2)) : ℝ) * (k : ℂ) ^ 2 + (s : ℂ) * I * k + 0)).re =
      ∫ k : ℝ, Real.exp (-(x / 2) * k ^ 2) * Real.cos (k * s) := by
    refine ((integral_re hint).symm).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun k => e1 k)
  rw [← e2, h]
  have e3 : (Real.pi : ℂ) / -(((-(x / 2)) : ℝ) : ℂ) = ((2 * Real.pi / x : ℝ) : ℂ) := by
    push_cast; field_simp
  have e4 : (0 : ℂ) - ((s : ℂ) * I) ^ 2 / (4 * (((-(x / 2)) : ℝ) : ℂ)) = ((-(s ^ 2) / (2 * x) : ℝ) : ℂ) := by
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  have e5 : ((2 * Real.pi / x : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi / x) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  rw [e3, e4, e5, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem integrable_F (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    Integrable (Function.uncurry fun (u k : ℝ) => Real.exp (-(x / 2) * k ^ 2) * Real.cos (k * Real.sinh u) *
      (Real.exp (-(u ^ 2) / (2 * t)) * Real.cos (Real.pi * u / (2 * t)) * Real.cosh u))
      (volume.prod volume) := by
  have hg : Integrable (fun k : ℝ => Real.exp (-(x / 2) * k ^ 2)) := integrable_exp_neg_mul_sq (by linarith)
  have hP := (integrable_gauss_cosh ht).mul_prod hg
  refine hP.mono' (by apply Continuous.aestronglyMeasurable; unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun z => ?_)
  obtain ⟨u, k⟩ := z
  simp only [Function.uncurry_apply_pair]
  have c1 := Real.abs_cos_le_one (k * Real.sinh u)
  have c2 := Real.abs_cos_le_one (Real.pi * u / (2 * t))
  have p1 : 0 < Real.exp (-(x / 2) * k ^ 2) := Real.exp_pos _
  have p2 : 0 < Real.exp (-(u ^ 2) / (2 * t)) := Real.exp_pos _
  have p3 : 0 < Real.cosh u := Real.cosh_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p1, abs_of_pos p2, abs_of_pos p3]
  calc Real.exp (-(x / 2) * k ^ 2) * |Real.cos (k * Real.sinh u)| *
        (Real.exp (-(u ^ 2) / (2 * t)) * |Real.cos (Real.pi * u / (2 * t))| * Real.cosh u)
      ≤ Real.exp (-(x / 2) * k ^ 2) * 1 * (Real.exp (-(u ^ 2) / (2 * t)) * 1 * Real.cosh u) := by
        gcongr
    _ = _ := by ring

theorem I_pos_of_Q (t x : ℝ) (ht : 0 < t) (hx : 0 < x) (hQ : ∀ k : ℝ, 0 < k → 0 < Qf t k) :
    0 < OMA.S_mo_234913.I t x := by
  set c := Real.exp (-1 / (2 * x)) * (Real.sqrt (2 * Real.pi / x))⁻¹
  have hc : 0 < c := by
    have : 0 < Real.sqrt (2 * Real.pi / x) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hF := integrable_F t x ht hx
  have hpt : ∀ u : ℝ, Real.exp (-(Real.cosh u ^ 2) / (2 * x)) * Real.exp (-(u ^ 2) / (2 * t)) *
      Real.cos (Real.pi * u / (2 * t)) * Real.cosh u =
      c * ∫ k : ℝ, Real.exp (-(x / 2) * k ^ 2) * Real.cos (k * Real.sinh u) *
        (Real.exp (-(u ^ 2) / (2 * t)) * Real.cos (Real.pi * u / (2 * t)) * Real.cosh u) := by
    intro u
    rw [integral_mul_const, gauss_cos x (Real.sinh u) hx]
    have hs : 0 < Real.sqrt (2 * Real.pi / x) := Real.sqrt_pos.2 (by positivity)
    have e : Real.exp (-(Real.cosh u ^ 2) / (2 * x)) =
        Real.exp (-1 / (2 * x)) * Real.exp (-(Real.sinh u ^ 2) / (2 * x)) := by
      rw [← Real.exp_add, Real.cosh_sq]; congr 1; ring
    rw [e]; simp only [c]; field_simp
  have hI : OMA.S_mo_234913.I t x = c * ∫ k : ℝ, Real.exp (-(x / 2) * k ^ 2) * Qf t k := by
    unfold OMA.S_mo_234913.I
    simp_rw [hpt]
    rw [integral_const_mul, integral_integral_swap hF]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    unfold Qf
    rw [← integral_const_mul]
    congr 1; funext u; ring
  rw [hI]
  apply mul_pos hc
  have hint : Integrable (fun k : ℝ => Real.exp (-(x / 2) * k ^ 2) * Qf t k) := by
    have := hF.integral_prod_right
    refine this.congr (Eventually.of_forall fun k => ?_)
    simp only [Function.uncurry_apply_pair]
    unfold Qf
    rw [← integral_const_mul]
    congr 1; funext u; ring
  have hQe : ∀ k : ℝ, Qf t (-k) = Qf t k := by
    intro k; unfold Qf; simp [neg_mul, Real.cos_neg]
  have hQ' : ∀ k : ℝ, k ≠ 0 → 0 < Qf t k := by
    intro k hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [← hQe]; exact hQ _ (by linarith)
    · exact hQ k h
  rw [integral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioi (0:ℝ) ⊆ Function.support (fun k : ℝ => Real.exp (-(x / 2) * k ^ 2) * Qf t k) := by
      intro k hk
      exact (mul_pos (Real.exp_pos _) (hQ k hk)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · have : ({0}ᶜ : Set ℝ) ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
    filter_upwards [this] with k hk
    exact (mul_pos (Real.exp_pos _) (hQ' k hk)).le

end OMA.Aux234913

end CPart

theorem OMA.solution : type_of% @OMA.S_mo_234913.main := by
  intro x t hx ht
  refine OMA.Aux234913.I_pos_of_Q t x ht hx (fun k hk => ?_)
  obtain ⟨S, hS, hSd⟩ := OMA.Aux234913.Vf_diff hk ht
  obtain ⟨X, hX⟩ := OMA.Aux234913.Vf_large hk ht
  exact OMA.Aux234913.Qf_pos k t hk ht
    (OMA.Aux234913.fm_re_int_pos k t hk ht (OMA.Aux234913.Vf k t) (OMA.Aux234913.Vf_eq hk ht)
      (OMA.Aux234913.Vf_nonneg hk ht) (OMA.Aux234913.Vf_lt_pi hk ht) (OMA.Aux234913.Vf_cont hk ht)
      S hS hSd X hX (OMA.Aux234913.Vf_xderiv_nonneg hk ht) (OMA.Aux234913.Vf_deriv_integrable hk ht))
