import OMAStatements.S_mo_357739
import Mathlib

namespace OMA.P_mo_357739

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6d002492554e5c834d62927952dffaa9b6a3b51/proofs/arxiv-2509.07792.R1.H2.R1.H1.lean#L8-L389 (via LTS Wiki)
noncomputable def bdry (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
    I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

def bset (a b c d : ℝ) : Set ℂ :=
  {s | s.re ∈ Icc a b ∧ (s.im = c ∨ s.im = d)} ∪ {s | s.im ∈ Icc c d ∧ (s.re = a ∨ s.re = b)}

def rect (a b c d : ℝ) : Set ℂ := {s | s.re ∈ Icc a b ∧ s.im ∈ Icc c d}

structure BI (F : ℂ → ℂ) (a b c d : ℝ) : Prop where
  h1 : IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b
  h2 : IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume a b
  h3 : IntervalIntegrable (fun y : ℝ => F (b + y * I)) volume c d
  h4 : IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume c d

theorem ii_hor {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {a b c : ℝ} (hab : a ≤ b)
    (hS : ∀ x ∈ Icc a b, ((x : ℂ) + c * I) ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hF.comp (by fun_prop : Continuous fun x : ℝ => ((x : ℂ) + c * I)).continuousOn
    (fun x hx => hS x hx)

theorem ii_ver {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c d e : ℝ} (hcd : c ≤ d)
    (hS : ∀ y ∈ Icc c d, ((e : ℂ) + y * I) ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (e + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hcd]
  exact hF.comp (by fun_prop : Continuous fun y : ℝ => ((e : ℂ) + y * I)).continuousOn
    (fun y hy => hS y hy)

theorem BI_of_continuousOn {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (bset a b c d)) : BI F a b c d := by
  refine ⟨ii_hor hF hab ?_, ii_hor hF hab ?_, ii_ver hF hcd ?_, ii_ver hF hcd ?_⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inl (by simp)⟩

theorem bdry_add {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    bdry (fun s => F s + G s) a b c d = bdry F a b c d + bdry G a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_add hF.h1 hG.h1, intervalIntegral.integral_add hF.h2 hG.h2,
    intervalIntegral.integral_add hF.h3 hG.h3, intervalIntegral.integral_add hF.h4 hG.h4]
  ring

theorem bdry_const_mul (r : ℂ) (F : ℂ → ℂ) (a b c d : ℝ) :
    bdry (fun s => r * F s) a b c d = r * bdry F a b c d := by
  unfold bdry
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem bdry_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) {a b c d : ℝ}
    (hF : ∀ i ∈ s, BI (F i) a b c d) :
    bdry (fun z => ∑ i ∈ s, F i z) a b c d = ∑ i ∈ s, bdry (F i) a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h1),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h2),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h3),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h4)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

theorem bdry_congr {F G : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ s ∈ bset a b c d, F s = G s) : bdry F a b c d = bdry G a b c d := by
  unfold bdry
  have e1 : ∫ x : ℝ in a..b, F (x + c * I) = ∫ x : ℝ in a..b, G (x + c * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  have e2 : ∫ x : ℝ in a..b, F (x + d * I) = ∫ x : ℝ in a..b, G (x + d * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  have e3 : ∫ y : ℝ in c..d, F (b + y * I) = ∫ y : ℝ in c..d, G (b + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  have e4 : ∫ y : ℝ in c..d, F (a + y * I) = ∫ y : ℝ in c..d, G (a + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inl (by simp)⟩
  rw [e1, e2, e3, e4]

theorem bdry_cauchy {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (rect a b c d)) : bdry F a b c d = 0 := by
  have hsub : (uIcc ((a : ℂ) + c * I).re ((b : ℂ) + d * I).re ×ℂ
      uIcc ((a : ℂ) + c * I).im ((b : ℂ) + d * I).im) ⊆ rect a b c d := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := hz.1
      simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] at this
      rwa [uIcc_of_le hab] at this
    · have := hz.2
      simp only [mem_preimage, add_im, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, zero_add, add_zero] at this
      rwa [uIcc_of_le hcd] at this
  have h := integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I)
    (hF.mono hsub)
  simpa [bdry] using h

theorem log_sub_log_neg_of_im_pos {q : ℂ} (h : 0 < q.im) : log q - log (-q) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem log_sub_log_neg_of_im_neg {q : ℂ} (h : q.im < 0) : log q - log (-q) = -(π * I) := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

theorem hor_int {ρ : ℂ} {e : ℝ} (he : e ≠ ρ.im) (a b : ℝ) :
    ∫ x : ℝ in a..b, ((x : ℂ) + e * I - ρ)⁻¹ = log (b + e * I - ρ) - log (a + e * I - ρ) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + e * I - ρ) ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    right
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, ne_eq]
    intro h
    exact he (by linarith)
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log ((t : ℂ) + e * I - ρ))
      (((x : ℂ) + e * I - ρ)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I - ρ) 1 x := by
      have := (((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne x)
    simpa [one_div] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x => slitPlane_ne_zero (hne x))

theorem ver_int_pos {ρ : ℂ} {e : ℝ} (he : ρ.re < e) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (e + d * I - ρ) - log (e + c * I - ρ) := by
  have hne : ∀ y : ℝ, ((e : ℂ) + y * I - ρ) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log ((e : ℂ) + t * I - ρ))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I - ρ) I y := by
      have := ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne y)
    simpa [div_eq_mul_inv] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => slitPlane_ne_zero (hne y)))

theorem ver_int_neg {ρ : ℂ} {e : ℝ} (he : e < ρ.re) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (ρ - e - d * I) - log (ρ - e - c * I) := by
  have hne : ∀ y : ℝ, (ρ - e - y * I) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, sub_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log (ρ - e - t * I))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => ρ - e - t * I) (-I) y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_sub (ρ - e)
      simpa using this
    have := h1.clog_real (hne y)
    have hz : ((e : ℂ) + y * I - ρ) ≠ 0 := by
      intro h0
      apply slitPlane_ne_zero (hne y)
      linear_combination -h0
    convert this using 1
    rw [show ρ - (e : ℂ) - y * I = -((e : ℂ) + y * I - ρ) by ring, div_neg, neg_div, neg_neg,
      div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  refine continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h0 => ?_))
  apply slitPlane_ne_zero (hne y)
  linear_combination -h0

theorem bdry_inv {ρ : ℂ} {a b c d : ℝ} (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im)
    (hd : ρ.im < d) : bdry (fun s => (s - ρ)⁻¹) a b c d = 2 * π * I := by
  unfold bdry
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    hor_int (ne_of_lt hc) a b, hor_int (ne_of_gt hd) a b, ver_int_pos hb c d, ver_int_neg ha c d]
  have h1 := log_sub_log_neg_of_im_pos (q := a + d * I - ρ) (by simp; linarith)
  have h0 := log_sub_log_neg_of_im_neg (q := a + c * I - ρ) (by simp; linarith)
  rw [show -((a : ℂ) + d * I - ρ) = ρ - a - d * I by ring] at h1
  rw [show -((a : ℂ) + c * I - ρ) = ρ - a - c * I by ring] at h0
  linear_combination h1 - h0


theorem bset_subset_rect (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    bset a b c d ⊆ rect a b c d := by
  rintro s (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
  · exact ⟨h1, by rw [h2]; exact ⟨le_rfl, hcd⟩⟩
  · exact ⟨h1, by rw [h2]; exact ⟨hcd, le_rfl⟩⟩
  · exact ⟨by rw [h2]; exact ⟨le_rfl, hab⟩, h1⟩
  · exact ⟨by rw [h2]; exact ⟨hab, le_rfl⟩, h1⟩

theorem mem_bset_of_not_interior {u : ℂ} {a b c d : ℝ} (hu : u ∈ rect a b c d)
    (h : ¬ (a < u.re ∧ u.re < b ∧ c < u.im ∧ u.im < d)) : u ∈ bset a b c d := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hu
  by_cases ha : u.re = a
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inl ha⟩
  by_cases hb : u.re = b
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inr hb⟩
  by_cases hc : u.im = c
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inl hc⟩
  by_cases hd : u.im = d
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inr hd⟩
  exfalso
  exact h ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb, lt_of_le_of_ne h3 (Ne.symm hc),
    lt_of_le_of_ne h4 hd⟩

theorem logDeriv_sub_const (i s : ℂ) : logDeriv (fun x : ℂ => x - i) s = 1 / (s - i) := by
  rw [logDeriv_apply, deriv_sub_const, deriv_id'']

theorem convex_thick (a b c d : ℝ) :
    Convex ℝ (Ioo a b ×ℂ Ioo c d) := by
  have h : (Ioo a b ×ℂ Ioo c d) =
      ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b}) ∩ ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < d}) := by
    ext z
    simp [Complex.mem_reProdIm, Set.mem_Ioo]
  rw [h]
  exact Convex.inter (Convex.inter (convex_halfSpace_re_gt a) (convex_halfSpace_re_lt b))
    (Convex.inter (convex_halfSpace_im_gt c) (convex_halfSpace_im_lt d))


theorem BI_add' {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    BI (fun s => F s + G s) a b c d :=
  ⟨hF.h1.add hG.h1, hF.h2.add hG.h2, hF.h3.add hG.h3, hF.h4.add hG.h4⟩

theorem ne_of_mem_bset {a b c d : ℝ} {p : ℂ} (hp : a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) :
    ∀ s ∈ bset a b c d, s ≠ p := by
  intro s hs h
  rw [h] at hs
  rcases hs with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

theorem bdry_cauchy_formula {G : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U) (hG : DifferentiableOn ℂ G U)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hRU : rect a b c d ⊆ U) {p : ℂ}
    (hp : a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) :
    bdry (fun s => G s / (s - p)) a b c d = 2 * π * I * G p := by
  have hpR : p ∈ rect a b c d := ⟨⟨hp.1.le, hp.2.1.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩
  have hpU : p ∈ U := hRU hpR
  have hBR : bset a b c d ⊆ rect a b c d := bset_subset_rect a b c d hab.le hcd.le
  have hsp := ne_of_mem_bset hp
  have hdsl : DifferentiableOn ℂ (dslope G p) U :=
    (differentiableOn_dslope (hUo.mem_nhds hpU)).mpr hG
  have heq : ∀ s ∈ bset a b c d, G s / (s - p) = dslope G p s + G p * (s - p)⁻¹ := by
    intro s hs
    have h0 : s - p ≠ 0 := sub_ne_zero.mpr (hsp s hs)
    rw [dslope_of_ne _ (hsp s hs), slope_def_field]
    field_simp
    ring
  have hBI1 : BI (dslope G p) a b c d :=
    BI_of_continuousOn hab.le hcd.le ((hdsl.mono (hBR.trans hRU)).continuousOn)
  have hBI2 : BI (fun s => G p * (s - p)⁻¹) a b c d := by
    refine BI_of_continuousOn hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsp s hs))
  rw [bdry_congr hab.le hcd.le heq, bdry_add hBI1 hBI2, bdry_cauchy hab.le hcd.le (hdsl.mono hRU),
    bdry_const_mul, bdry_inv hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  ring

/-- Weighted argument principle on a rectangle when the weight has one simple pole `p`
inside the rectangle at which `f` does not vanish. -/
theorem resid_one {f k : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hk : DifferentiableOn ℂ k U)
    (hfin : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤)
    (hfinD : (MeromorphicOn.divisor f U).support.Finite)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hRU : rect a b c d ⊆ U)
    (hb : ∀ z ∈ bset a b c d, f z ≠ 0) {p : ℂ}
    (hp : a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d) (hfp : f p ≠ 0) :
    bdry (fun s => logDeriv f s * (k s / (s - p))) a b c d =
      2 * π * I * ((∑ᶠ u ∈ {u : ℂ | u ∈ rect a b c d ∧ f u = 0},
        (analyticOrderNatAt f u : ℂ) * (k u / (u - p))) + logDeriv f p * k p) := by
  classical
  have hBR : bset a b c d ⊆ rect a b c d := bset_subset_rect a b c d hab.le hcd.le
  have hpR : p ∈ rect a b c d := ⟨⟨hp.1.le, hp.2.1.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩
  have hpU : p ∈ U := hRU hpR
  have hsp := ne_of_mem_bset hp
  have hord : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(hf u u.2).meromorphicOrderAt_eq]
    rw [← Nat.cast_analyticOrderNatAt (hfin u u.2), ENat.map_natCast]
    exact WithTop.coe_ne_top
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := hf.meromorphicOn.extract_zeros_poles hord hfinD
  set D := MeromorphicOn.divisor f U with hD
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ D u with hP
  have hDnn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf
  have hPan : ∀ x, AnalyticAt ℂ P x := fun x => Function.FactorizedRational.analyticAt (hDnn x)
  have hDval : ∀ u ∈ U, D u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu,
      ← Nat.cast_analyticOrderNatAt (hfin u hu), ENat.map_natCast, WithTop.untop₀_coe]
  have hDne : ∀ u ∈ U, (D u ≠ 0 ↔ f u = 0) := by
    intro u hu
    rw [hDval u hu, Nat.cast_ne_zero]
    have h1 := (hf u hu).analyticOrderAt_eq_zero
    rw [← Nat.cast_analyticOrderNatAt (hfin u hu), Nat.cast_eq_zero] at h1
    rw [ne_eq, h1, not_not]
  have heqU : EqOn f (P • g) U := by
    intro x hx
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hfg) x hx
    have h2 : f =ᶠ[𝓝[≠] x] (P • g) := by
      filter_upwards [h1, nhdsWithin_le_nhds (hUo.mem_nhds hx)] with z hz hzU
      exact hz.resolve_right (not_not_intro hzU)
    have t1 : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
      (hf x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (P • g) (𝓝[≠] x) (𝓝 ((P • g) x)) :=
      ((hPan x).continuousAt.smul (hg_an x hx).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (t1.congr' h2) t2
  set Fs := hfinD.toFinset with hFs
  have hFsU : ∀ i ∈ Fs, i ∈ U := by
    intro i hi
    exact D.supportWithinDomain (hfinD.mem_toFinset.1 hi)
  have hFs0 : ∀ i ∈ Fs, f i = 0 := by
    intro i hi
    exact (hDne i (hFsU i hi)).1 (hfinD.mem_toFinset.1 hi)
  have hPfun : P = fun x => ∏ i ∈ Fs, (x - i) ^ D i := by
    rw [hP, Function.FactorizedRational.finprod_eq_fun hfinD]
    funext x
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro u hu
    rw [hFs, Set.Finite.coe_toFinset]
    intro h0
    apply hu
    simp [h0]
  have hlogU : ∀ s ∈ U, f s ≠ 0 →
      logDeriv f s = ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹ + logDeriv g s := by
    intro s hsU hfs0
    have hsi : ∀ i ∈ Fs, s ≠ i := fun i hi h => hfs0 (h ▸ hFs0 i hi)
    have hev : f =ᶠ[𝓝 s] (fun z => P z * g z) :=
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hsU) fun z hz => heqU hz
    have hfs : f s = P s * g s := heqU hsU
    have hPs : P s ≠ 0 := by
      intro h0
      apply hfs0
      rw [hfs, h0, zero_mul]
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul s hPs (hg_ne ⟨s, hsU⟩)
      (hPan s).differentiableAt (hg_an s hsU).differentiableAt]
    congr 1
    rw [hPfun, logDeriv_prod]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [logDeriv_fun_zpow (f := fun x : ℂ => x - i) (by fun_prop), logDeriv_sub_const, one_div]
    · intro i hi
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hsi i hi))
    · intro i hi
      exact (differentiableAt_id.sub_const i).zpow (Or.inl (sub_ne_zero.mpr (hsi i hi)))
  have hpi : ∀ i ∈ Fs, p ≠ i := fun i hi h => hfp (h ▸ hFs0 i hi)
  have hgd : DifferentiableOn ℂ (logDeriv g) U := by
    intro s hsU
    have h1 : DifferentiableAt ℂ (fun z => deriv g z / g z) s :=
      (hg_an s hsU).deriv.differentiableAt.div (hg_an s hsU).differentiableAt (hg_ne ⟨s, hsU⟩)
    exact h1.differentiableWithinAt
  have hGd : DifferentiableOn ℂ (fun z => logDeriv g z * k z) U := hgd.mul hk
  set Rem : ℂ → ℂ := fun s => ∑ i ∈ Fs, ((D i : ℂ) / (i - p)) * (dslope k i s - dslope k p s) +
      dslope (fun z => logDeriv g z * k z) p s with hRemdef
  have hRem : DifferentiableOn ℂ Rem (rect a b c d) := by
    have h1 : ∀ i ∈ Fs, DifferentiableOn ℂ (dslope k i) U := fun i hi =>
      (differentiableOn_dslope (hUo.mem_nhds (hFsU i hi))).mpr hk
    have h2 : DifferentiableOn ℂ (dslope k p) U :=
      (differentiableOn_dslope (hUo.mem_nhds hpU)).mpr hk
    have h3 : DifferentiableOn ℂ (dslope (fun z => logDeriv g z * k z) p) U :=
      (differentiableOn_dslope (hUo.mem_nhds hpU)).mpr hGd
    refine DifferentiableOn.add ?_ (h3.mono hRU)
    exact DifferentiableOn.fun_sum (u := Fs) fun i hi => (((h1 i hi).sub h2).const_mul _).mono hRU
  have hdec : ∀ s ∈ bset a b c d, logDeriv f s * (k s / (s - p)) =
      (∑ i ∈ Fs, ((D i : ℂ) * (k i / (i - p))) * (s - i)⁻¹ +
        (k p * logDeriv f p) * (s - p)⁻¹) + Rem s := by
    intro s hs
    have hsU := hRU (hBR hs)
    have hfs := hb s hs
    have hsi : ∀ i ∈ Fs, s ≠ i := fun i hi h => hfs (h ▸ hFs0 i hi)
    have hsp' : s ≠ p := hsp s hs
    have e1 : ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹ * (k s / (s - p)) =
        ∑ i ∈ Fs, (((D i : ℂ) * (k i / (i - p))) * (s - i)⁻¹ +
          k p * ((D i : ℂ) * (p - i)⁻¹) * (s - p)⁻¹ +
          ((D i : ℂ) / (i - p)) * (dslope k i s - dslope k p s)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : s - i ≠ 0 := sub_ne_zero.mpr (hsi i hi)
      have h2 : s - p ≠ 0 := sub_ne_zero.mpr hsp'
      have h3 : i - p ≠ 0 := sub_ne_zero.mpr (hpi i hi).symm
      have h4 : p - i ≠ 0 := sub_ne_zero.mpr (hpi i hi)
      rw [dslope_of_ne _ (hsi i hi), dslope_of_ne _ hsp', slope_def_field, slope_def_field]
      field_simp
      ring
    have e2 : logDeriv g s * (k s / (s - p)) = k p * logDeriv g p * (s - p)⁻¹ +
        dslope (fun z => logDeriv g z * k z) p s := by
      have h2 : s - p ≠ 0 := sub_ne_zero.mpr hsp'
      rw [dslope_of_ne _ hsp', slope_def_field]
      field_simp
      ring
    rw [hlogU s hsU hfs, hlogU p hpU hfp, add_mul, Finset.sum_mul, e1, e2]
    simp only [hRemdef, Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    ring
  have hBIi : ∀ i ∈ Fs, BI (fun s => ((D i : ℂ) * (k i / (i - p))) * (s - i)⁻¹) a b c d := by
    intro i hi
    refine BI_of_continuousOn hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (fun h => hb s hs (by rw [show s = i from h]; exact hFs0 i hi)))
  have hBIsum : BI (fun s => ∑ i ∈ Fs, ((D i : ℂ) * (k i / (i - p))) * (s - i)⁻¹) a b c d := by
    refine BI_of_continuousOn hab.le hcd.le ?_
    refine continuousOn_finsetSum _ fun i hi => ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (fun h => hb s hs (by rw [show s = i from h]; exact hFs0 i hi)))
  have hBIp : BI (fun s => (k p * logDeriv f p) * (s - p)⁻¹) a b c d := by
    refine BI_of_continuousOn hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsp s hs))
  have hBIr : BI Rem a b c d := BI_of_continuousOn hab.le hcd.le (hRem.continuousOn.mono hBR)
  have hwind : ∀ i ∈ Fs, bdry (fun s => ((D i : ℂ) * (k i / (i - p))) * (s - i)⁻¹) a b c d =
      if i ∈ rect a b c d then ((D i : ℂ) * (k i / (i - p))) * (2 * π * I) else 0 := by
    intro i hi
    rw [bdry_const_mul]
    split_ifs with hiR
    · have hint : a < i.re ∧ i.re < b ∧ c < i.im ∧ i.im < d := by
        by_contra hcon
        exact hb i (mem_bset_of_not_interior hiR hcon) (hFs0 i hi)
      rw [bdry_inv hint.1 hint.2.1 hint.2.2.1 hint.2.2.2]
    · rw [bdry_cauchy hab.le hcd.le, mul_zero]
      intro s hs
      have hs' : s - i ≠ 0 := by
        intro h0
        apply hiR
        rw [← sub_eq_zero.mp h0]
        exact hs
      exact ((differentiableAt_id.sub_const i).inv hs').differentiableWithinAt
  rw [bdry_congr hab.le hcd.le hdec, bdry_add (BI_add' hBIsum hBIp) hBIr,
    bdry_cauchy hab.le hcd.le hRem, add_zero, bdry_add hBIsum hBIp, bdry_sum Fs _ hBIi,
    Finset.sum_congr rfl hwind, ← Finset.sum_filter, bdry_const_mul,
    bdry_inv hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  have hset : {u : ℂ | u ∈ rect a b c d ∧ f u = 0} = ↑(Fs.filter (· ∈ rect a b c d)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hFs, Set.Finite.mem_toFinset,
      Function.mem_support]
    constructor
    · rintro ⟨huR, hu0⟩
      exact ⟨(hDne u (hRU huR)).2 hu0, huR⟩
    · rintro ⟨hu0, huR⟩
      exact ⟨huR, (hDne u (hRU huR)).1 hu0⟩
  rw [hset, finsum_mem_coe_finset, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun u hu => ?_
    have huU : u ∈ U := hRU (Finset.mem_filter.1 hu).2
    rw [hDval u huU]
    push_cast
    ring
  · ring

open Complex Filter Topology Set
open scoped Real ComplexConjugate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6d002492554e5c834d62927952dffaa9b6a3b51/reductions/arxiv-2509.07792.R1.lean#L68-L100 (via LTS Wiki)
theorem zero_re_pos {ρ : ℂ} (hz : riemannZeta ρ = 0) (him : ρ.im ≠ 0) : 0 < ρ.re := by
  by_contra h
  replace h := not_lt.mp h
  have hsre : 1 ≤ (1 - ρ).re := by simp; linarith
  have hsim : (1 - ρ).im ≠ 0 := by simpa using him
  have hn : ∀ n : ℕ, (1 - ρ) ≠ -n := by
    intro n hc
    apply hsim
    rw [hc]
    simp
  have h1 : (1 - ρ) ≠ 1 := by
    intro hc
    apply hsim
    rw [hc]
    simp
  have key := riemannZeta_one_sub hn h1
  rw [sub_sub_cancel, hz] at key
  have hcos : Complex.cos (Real.pi * (1 - ρ) / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have him' := congrArg Complex.im hk
    simp at him'
    exact him him'
  have hG : Complex.Gamma (1 - ρ) ≠ 0 := Complex.Gamma_ne_zero hn
  have hζ : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hsre
  have hp : (2 * (Real.pi : ℂ)) ^ (-(1 - ρ)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    push Not
    intro h2
    exfalso
    have : (2 * (Real.pi : ℂ)) ≠ 0 := by
      apply mul_ne_zero two_ne_zero
      exact_mod_cast Real.pi_ne_zero
    exact this h2
  have : (2 : ℂ) * (2 * Real.pi) ^ (-(1 - ρ)) * Complex.Gamma (1 - ρ) *
      Complex.cos (Real.pi * (1 - ρ) / 2) * riemannZeta (1 - ρ) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hG) hcos) hζ
  exact this key.symm

/-! ## The entire function `(s - 1) ζ(s)` -/

noncomputable def zt (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

theorem zt_of_ne {s : ℂ} (hs : s ≠ 1) : zt s = (s - 1) * riemannZeta s := by simp [zt, hs]

theorem zt_one : zt 1 = 1 := by simp [zt]

theorem zt_eventuallyEq {s : ℂ} (hs : s ≠ 1) : zt =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
  exact zt_of_ne hz

theorem differentiableAt_zt_of_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zt s :=
  ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    (zt_eventuallyEq hs)

theorem differentiable_zt : Differentiable ℂ zt := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · have ht : Tendsto zt (𝓝[≠] 1) (𝓝 (zt 1)) := by
      rw [zt_one]
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (zt_of_ne hz).symm
    have hc : ContinuousAt zt 1 := continuousWithinAt_compl_self.mp ht
    have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ zt z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact differentiableAt_zt_of_ne hz
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc).differentiableAt
  · exact differentiableAt_zt_of_ne hs

theorem analyticOnNhd_zt (U : Set ℂ) : AnalyticOnNhd ℂ zt U :=
  fun z _ => differentiable_zt.analyticAt z

theorem zt_eq_zero_iff {s : ℂ} : zt s = 0 ↔ s ≠ 1 ∧ riemannZeta s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · simp [zt_one]
  · rw [zt_of_ne hs]
    simp [hs, sub_eq_zero]

theorem analyticOrderAt_zt {u : ℂ} (hu : u ≠ 1) :
    analyticOrderAt zt u = analyticOrderAt riemannZeta u := by
  rw [analyticOrderAt_congr (zt_eventuallyEq hu)]
  have h1 : AnalyticAt ℂ (fun z : ℂ => z - 1) u := by fun_prop
  have h2 : AnalyticAt ℂ riemannZeta u :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) u hu
  have e : (fun z => (z - 1) * riemannZeta z) = (fun z : ℂ => z - 1) * riemannZeta := rfl
  rw [e, analyticOrderAt_mul h1 h2]
  have h0 : analyticOrderAt (fun z : ℂ => z - 1) u = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (sub_ne_zero.mpr hu))
  rw [h0, zero_add]

theorem analyticOrderNatAt_zt {u : ℂ} (hu : u ≠ 1) :
    analyticOrderNatAt zt u = (analyticOrderAt riemannZeta u).toNat := by
  rw [analyticOrderNatAt, analyticOrderAt_zt hu]

theorem logDeriv_zt {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zt s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  rw [(logDeriv_congr_nhds (zt_eventuallyEq hs)).eq_of_nhds]
  have h1 : (s - 1) ≠ 0 := sub_ne_zero.mpr hs
  rw [logDeriv_mul (f := fun z : ℂ => z - 1) (g := riemannZeta) s h1 hz
    (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hs)]
  congr 1
  rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]

theorem logDeriv_zeta_zero : logDeriv riemannZeta 0 = Real.log (2 * Real.pi) := by
  rw [logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero, Complex.ofReal_log (by positivity)]
  push_cast
  ring

theorem logDeriv_zt_zero : logDeriv zt 0 = -1 + Real.log (2 * Real.pi) := by
  rw [logDeriv_zt (by norm_num) (by rw [riemannZeta_zero]; norm_num), logDeriv_zeta_zero]
  norm_num

/-! ## Zeros with nonpositive real part -/

theorem zeta_zero_of_re_nonpos {s : ℂ} (hz : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ k : ℕ, s = -2 * ((k : ℂ) + 1) := by
  have him : s.im = 0 := by
    by_contra h
    have := zero_re_pos hz h
    linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  set w : ℂ := 1 - s with hw
  have hwre : 1 ≤ w.re := by simp [hw]; linarith
  have hn : ∀ n : ℕ, w ≠ -n := by
    intro n hc
    have := congrArg Complex.re hc
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : w ≠ 1 := by
    intro hc
    apply hs0
    linear_combination -hc
  have key := riemannZeta_one_sub hn h1
  rw [hw, sub_sub_cancel, hz] at key
  have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hn
  have hζ : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have hp : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    push Not
    intro h2
    exfalso
    have : (2 * (Real.pi : ℂ)) ≠ 0 := by
      apply mul_ne_zero two_ne_zero
      exact_mod_cast Real.pi_ne_zero
    exact this h2
  have hcos : Complex.cos (Real.pi * (1 - s) / 2) = 0 := by
    by_contra hc
    have : (2 : ℂ) * (2 * Real.pi) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hG) hc) hζ
    exact this key.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : s = -2 * (k : ℂ) := by
    have : (Real.pi : ℂ) * ((1 - s) - (2 * k + 1)) = 0 := by linear_combination 2 * hk
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpi
    · linear_combination -h
  have hkpos : 1 ≤ k := by
    have hre' := congrArg Complex.re hs
    simp at hre'
    by_contra hk1
    push Not at hk1
    have hk0 : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk0 with h | h
    · apply hs0
      rw [hs, h]
      simp
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  exact ⟨m, by rw [hs]; push_cast; ring⟩

theorem zeta_trivial_zero (k : ℕ) : riemannZeta (-2 * ((k : ℂ) + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one k

theorem analyticOrderAt_zeta_trivial (k : ℕ) :
    analyticOrderAt riemannZeta (-2 * ((k : ℂ) + 1)) = 1 := by
  set s₀ : ℂ := -2 * ((k : ℂ) + 1) with hs₀
  have hs₀re : s₀.re = -2 * ((k : ℝ) + 1) := by simp [hs₀]
  have hs₀1 : s₀ ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hs₀re] at this
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hU : {z : ℂ | z.re < 1} ∈ 𝓝 s₀ :=
    (isOpen_lt continuous_re continuous_const).mem_nhds (by
      show s₀.re < 1
      rw [hs₀re]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hζd : DifferentiableOn ℂ riemannZeta {z : ℂ | z.re < 1} := fun z hz =>
    (differentiableAt_riemannZeta (fun h => by rw [h] at hz; simp at hz)).differentiableWithinAt
  have han : AnalyticAt ℂ riemannZeta s₀ :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) s₀ hs₀1
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, han.analyticOrderAt_eq_natCast]
  refine ⟨dslope riemannZeta s₀, ?_, ?_, ?_⟩
  · exact ((differentiableOn_dslope hU).mpr hζd).analyticAt hU
  · rw [dslope_same]
    -- the derivative at a trivial zero, via the functional equation
    set A : ℂ → ℂ := fun z => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
      riemannZeta (1 - z) with hA
    set C : ℂ → ℂ := fun z => Complex.cos (Real.pi * (1 - z) / 2) with hC
    have hV : {z : ℂ | z.re < 0} ∈ 𝓝 s₀ :=
      (isOpen_lt continuous_re continuous_const).mem_nhds (by
        show s₀.re < 0
        rw [hs₀re]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hfe : riemannZeta =ᶠ[𝓝 s₀] fun z => A z * C z := by
      filter_upwards [hV] with z hz
      have hz' : z.re < 0 := hz
      have hn : ∀ n : ℕ, (1 - z) ≠ -n := by
        intro n hc
        have := congrArg Complex.re hc
        simp at this
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h1 : (1 - z) ≠ 1 := by
        intro hc
        have := congrArg Complex.re hc
        simp at this
        linarith
      have key := riemannZeta_one_sub hn h1
      rw [sub_sub_cancel] at key
      rw [key, hA, hC]
      ring
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      apply mul_ne_zero two_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hw : (1 - s₀) = 2 * (k : ℂ) + 3 := by rw [hs₀]; ring
    have hwn : ∀ m : ℕ, (1 - s₀) ≠ -m := by
      intro m hc
      rw [hw] at hc
      have := congrArg Complex.re hc
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hw1 : (1 - s₀) ≠ 1 := by
      rw [hw]
      intro hc
      have := congrArg Complex.re hc
      simp at this
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hAd : DifferentiableAt ℂ A s₀ := by
      have e1 : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-(1 - z))) s₀ :=
        DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)
      have e2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) s₀ :=
        (Complex.differentiableAt_Gamma _ hwn).comp s₀ (by fun_prop)
      have e3 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (1 - z)) s₀ :=
        (differentiableAt_riemannZeta hw1).comp s₀ (by fun_prop)
      exact ((e1.const_mul 2).mul e2).mul e3
    have hAne : A s₀ ≠ 0 := by
      simp only [hA]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero hwn)) ?_
      · rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h hpi
      · apply riemannZeta_ne_zero_of_one_le_re
        rw [hw]; simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hθ : (Real.pi : ℂ) * (1 - s₀) / 2 = (2 * ((k : ℤ) + 1 : ℤ) + 1) * Real.pi / 2 := by
      rw [hw]; push_cast; ring
    have hCzero : C s₀ = 0 := by
      simp only [hC]
      rw [hθ]
      exact Complex.cos_eq_zero_iff.mpr ⟨(k : ℤ) + 1, rfl⟩
    have hCd : HasDerivAt C (Complex.sin (Real.pi * (1 - s₀) / 2) * (Real.pi / 2)) s₀ := by
      have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * (1 - z) / 2) (-(Real.pi / 2)) s₀ := by
        have := (((hasDerivAt_id s₀).const_sub 1).const_mul (Real.pi : ℂ)).div_const 2
        convert this using 1 <;> first | rfl | ring | simp
      have := h1.ccos
      convert this using 1
      ring
    have hsin : Complex.sin (Real.pi * (1 - s₀) / 2) ≠ 0 := by
      intro hs
      have h := Complex.sin_sq_add_cos_sq (Real.pi * (1 - s₀) / 2)
      have hc : Complex.cos (Real.pi * (1 - s₀) / 2) = 0 := hCzero
      rw [hs, hc] at h
      norm_num at h
    rw [hfe.deriv_eq, show (fun z => A z * C z) = A * C from rfl, (hAd.hasDerivAt.mul hCd).deriv, hCzero, mul_zero, zero_add]
    refine mul_ne_zero hAne (mul_ne_zero hsin ?_)
    exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) two_ne_zero
  · filter_upwards with z
    rw [pow_one, sub_smul_dslope, zeta_trivial_zero, sub_zero]

/-! ## Functional equation for the logarithmic derivative -/

theorem logDeriv_zeta_one_sub {w : ℂ} (hw : 1 < w.re) (hc : Complex.cos (Real.pi * w / 2) ≠ 0) :
    logDeriv riemannZeta (1 - w) = Complex.log (2 * Real.pi) - Complex.digamma w +
      (Real.pi / 2) * (Complex.sin (Real.pi * w / 2) / Complex.cos (Real.pi * w / 2)) -
      logDeriv riemannZeta w := by
  let powerFactor (s : ℂ) := (2 * (Real.pi : ℂ)) ^ (-s)
  let cosineFactor (s : ℂ) := cos ((Real.pi : ℂ) * s / 2)
  have hbase : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hregion : ∀ᶠ s : ℂ in 𝓝 w, 1 < s.re :=
    continuous_re.continuousAt (eventually_gt_nhds hw)
  have hfunctional : (fun s : ℂ => riemannZeta (1 - s)) =ᶠ[𝓝 w]
      (fun s => 2 * (powerFactor s * (Gamma s * (cosineFactor s * riemannZeta s)))) := by
    filter_upwards [hregion] with s hs
    have hnat (n : ℕ) : s ≠ -(n : ℂ) := by
      intro h
      rw [h, neg_re, natCast_re] at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hone : s ≠ 1 := by
      intro h
      simp [h] at hs
    simpa only [powerFactor, cosineFactor, mul_assoc] using riemannZeta_one_sub hnat hone
  have hpower : HasDerivAt powerFactor (powerFactor w * log (2 * (Real.pi : ℂ)) * (-1)) w :=
    (hasDerivAt_id w).neg.const_cpow (Or.inl hbase)
  have hpower_ne : powerFactor w ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hbase)
  have hwn : ∀ m : ℕ, w ≠ -m := by
    intro m h
    rw [h, neg_re, natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgamma : DifferentiableAt ℂ Gamma w := Complex.differentiableAt_Gamma w hwn
  have hgamma_ne : Gamma w ≠ 0 := Complex.Gamma_ne_zero hwn
  have hcos : HasDerivAt cosineFactor
      (-Complex.sin ((Real.pi : ℂ) * w / 2) * ((Real.pi : ℂ) / 2)) w := by
    have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) w := by
      have := ((hasDerivAt_id w).const_mul (Real.pi : ℂ)).div_const 2
      simpa using this
    exact h1.ccos
  have hzeta := differentiableAt_riemannZeta (s := w) (fun h => by rw [h] at hw; simp at hw)
  have hzeta_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
  have hreflection := (logDeriv_congr_nhds hfunctional).eq_of_nhds
  rw [logDeriv_const_mul _ _ two_ne_zero,
    logDeriv_mul (f := powerFactor) (g := fun s => Gamma s * (cosineFactor s * riemannZeta s))
      _ hpower_ne (mul_ne_zero hgamma_ne (mul_ne_zero hc hzeta_ne))
      hpower.differentiableAt (hgamma.mul (hcos.differentiableAt.mul hzeta)),
    logDeriv_mul (f := Gamma) (g := fun s => cosineFactor s * riemannZeta s)
      _ hgamma_ne (mul_ne_zero hc hzeta_ne) hgamma
      (hcos.differentiableAt.mul hzeta),
    logDeriv_mul (f := cosineFactor) (g := riemannZeta) _ hc hzeta_ne
      hcos.differentiableAt hzeta] at hreflection
  have hleft : logDeriv (fun s : ℂ => riemannZeta (1 - s)) w = -logDeriv riemannZeta (1 - w) := by
    have hsub : HasDerivAt (fun s : ℂ => 1 - s) (-1) w :=
      (hasDerivAt_id' w).const_sub 1
    have h1w : (1 - w) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    change logDeriv (riemannZeta ∘ fun s : ℂ => 1 - s) w = _
    rw [logDeriv_comp (differentiableAt_riemannZeta h1w) hsub.differentiableAt, hsub.deriv]
    ring
  have hlog_power : logDeriv powerFactor w = -log (2 * (Real.pi : ℂ)) := by
    rw [logDeriv_apply, hpower.deriv, mul_assoc, mul_comm (powerFactor w),
      mul_div_cancel_right₀ _ hpower_ne, mul_neg_one]
  have hlog_cos : logDeriv cosineFactor w =
      -((Real.pi / 2) * (Complex.sin (Real.pi * w / 2) / Complex.cos (Real.pi * w / 2))) := by
    rw [logDeriv_apply, hcos.deriv]
    change -Complex.sin ((Real.pi : ℂ) * w / 2) * ((Real.pi : ℂ) / 2) /
      Complex.cos ((Real.pi : ℂ) * w / 2) = _
    ring
  rw [hleft, hlog_power, hlog_cos, ← Complex.digamma_def] at hreflection
  linear_combination -hreflection

/-! ## Conjugation symmetry -/

theorem deriv_zeta_conj (s : ℂ) : deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  have h : (conj ∘ riemannZeta ∘ conj) = riemannZeta := by
    funext z
    simp
  have := congrFun (deriv_conj_conj (f := riemannZeta)) (conj s)
  rw [h] at this
  simpa using this

theorem logDeriv_zeta_conj (s : ℂ) : logDeriv riemannZeta (conj s) = conj (logDeriv riemannZeta s) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_zeta_conj, riemannZeta_conj, map_div₀]

section DDPpart

open Complex Real Set Filter Topology MeasureTheory LSeries ArithmeticFunction
open scoped Real ComplexConjugate Interval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6d002492554e5c834d62927952dffaa9b6a3b51/proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.lean#L154-L433 and #L585-L1005 (via LTS Wiki)
noncomputable section

/- ========================================================================== -/
/- Section 1: Elementary rectangle boundary integrals                         -/
/- ========================================================================== -/

/-- Counterclockwise boundary integral of `f` around `[a, b] × [-T, T]`, matching
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with `z = a - T * I` and
`w = b + T * I`. -/
def rectIntegral (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (-T : ℝ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℝ) * I)) +
  I * (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b T : ℝ}
    (H : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[-T, T]])) :
    rectIntegral f a b T = 0 := by
  have hz : ((a : ℂ) + (-T : ℝ) * I).re = a := by simp
  have hzi : ((a : ℂ) + (-T : ℝ) * I).im = -T := by simp
  have hw : ((b : ℂ) + (T : ℝ) * I).re = b := by simp
  have hwi : ((b : ℂ) + (T : ℝ) * I).im = T := by simp
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℝ) * I) (by simpa [hz, hzi, hw, hwi] using H)
  simpa [rectIntegral, hz, hzi, hw, hwi, smul_eq_mul] using h0

lemma rectIntegral_sub {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s - g s) a b T =
      rectIntegral f a b T - rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_sub hf1 hg1,
      intervalIntegral.integral_sub hf2 hg2,
      intervalIntegral.integral_sub hf3 hg3,
      intervalIntegral.integral_sub hf4 hg4]
  ring

lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ x in u..v, c / (x ^ 2 + c ^ 2) = Real.arctan (v / c) - Real.arctan (u / c) := by
  have hderiv : ∀ x ∈ uIcc u v,
      HasDerivAt (fun t => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
    have h2 := (Real.hasDerivAt_arctan (x / c)).comp x h1
    refine h2.congr_deriv ?_
    have hpos1 : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hpos2 : 1 + (x / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc.ne', hpos1, hpos2]
    ring
  have hcont : Continuous (fun x : ℝ => c / (x ^ 2 + c ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)

lemma integral_vertical_inv_sub {d T : ℝ} (hd : d ≠ 0) :
    ∫ y : ℝ in (-T)..T, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      ((Real.arctan (T / d) - Real.arctan ((-T) / d) : ℝ) : ℂ) := by
  have hrew : ∀ y : ℝ, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      (((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) := by
    intro y
    have hpos : (y ^ 2 + d ^ 2 : ℝ) ≠ 0 := by positivity
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_re]
      field_simp [hpos]
      ring
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_im]
      field_simp [hpos]
      ring
  simp_rw [hrew]
  have hcont1 : Continuous (fun y : ℝ => ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun y => by positivity))
  have hcont2 : Continuous (fun y : ℝ => ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp
      (continuous_neg.div (by fun_prop) (fun y => by positivity))).mul continuous_const
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hodd : ∫ y : ℝ in (-T)..T, ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    suffices ∫ y : ℝ in (-T)..T, -y / (y ^ 2 + d ^ 2) = 0 by simp [this]
    have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => -y / (y ^ 2 + d ^ 2))
      (a := -T) (b := T)
    simp only [neg_neg] at hneg
    have heq : (fun y : ℝ => y / ((-y) ^ 2 + d ^ 2)) = fun y => -(-y / (y ^ 2 + d ^ 2)) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  rcases lt_or_gt_of_ne hd with hdlt | hdgt
  · have hpos : 0 < -d := by linarith
    have h := integral_div_sq_add_sq hpos (-T) T
    have h1 : ∀ y : ℝ, d / (y ^ 2 + d ^ 2) = -((-d) / (y ^ 2 + (-d) ^ 2)) := by
      intro y; ring
    simp_rw [h1, intervalIntegral.integral_neg, h]
    simp only [div_neg, Real.arctan_neg]
    ring
  · exact integral_div_sq_add_sq hdgt (-T) T

/-- Boundary integral of `(s - p)⁻¹` around `[a, b] × [-T, T]` for `a < p < b` and `0 < T`. -/
lemma rectIntegral_inv_sub {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => (s - (p : ℂ))⁻¹) a b T = 2 * (π : ℂ) * I := by
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) =
      2 * I * ((Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T) : ℝ) : ℂ) := by
    have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hdiff : ∀ x : ℝ,
        ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹ - ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹ =
        2 * I * ((T / ((x - p) ^ 2 + T ^ 2) : ℝ) : ℂ) := by
      intro x
      have h1 : (x : ℂ) + (-T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hprod : ((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) * ((x : ℂ) + (T : ℝ) * I - (p : ℂ)) =
          (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]
      rw [inv_sub_inv h1 h2, hprod]
      push_cast
      have hden : (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (x - p) ^ 2 + T ^ 2 ≠ 0 by positivity)
      have hden' : ((x : ℂ) - (p : ℂ)) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by
        simpa using hden
      rw [div_eq_iff hden']
      field_simp [hden']
      ring
    simp_rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (u ^ 2 + T ^ 2)) p (a := a) (b := b)
    rw [hcomp, integral_div_sq_add_sq hT]
  have hright : ∫ y : ℝ in (-T)..T, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((2 * Real.arctan (T / (b - p)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((b - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hpb.ne')]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, two_mul]
  have hleft : ∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((-2 * Real.arctan (T / (p - a)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((a - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hap.ne)]
    have hneg : T / (a - p) = -(T / (p - a)) := by
      rw [← div_neg]; congr 1; ring
    have hneg2 : (-T) / (a - p) = T / (p - a) := by
      rw [show a - p = -(p - a) by ring, neg_div_neg_eq]
    rw [hneg, hneg2, Real.arctan_neg]
    congr 1; ring
  have h1 : Real.arctan ((b - p) / T) + Real.arctan (T / (b - p)) = π / 2 := by
    have hbp : 0 < (b - p) / T := div_pos (sub_pos.mpr hpb) hT
    have hinv := Real.arctan_inv_of_pos hbp
    rw [inv_div] at hinv
    linarith
  have h2 : Real.arctan ((p - a) / T) + Real.arctan (T / (p - a)) = π / 2 := by
    have hpa : 0 < (p - a) / T := div_pos (sub_pos.mpr hap) hT
    have hinv := Real.arctan_inv_of_pos hpa
    rw [inv_div] at hinv
    linarith
  have ha_neg : Real.arctan ((a - p) / T) = -Real.arctan ((p - a) / T) := by
    rw [show (a - p) / T = -((p - a) / T) by ring, Real.arctan_neg]
  have hreal :
      2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
      2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a))) = 2 * π := by
    linarith [h1, h2, ha_neg]
  unfold rectIntegral
  rw [hhoriz, hright, hleft]
  calc 2 * I * ↑(Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
        I * ↑(2 * Real.arctan (T / (b - p))) - I * ↑(-2 * Real.arctan (T / (p - a)))
      = I * ↑(2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
          2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a)))) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        ring
    _ = I * ↑(2 * π) := by rw [hreal]
    _ = 2 * (π : ℂ) * I := by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

/-- Boundary integral of `((s - p) ^ 2)⁻¹` around `[a, b] × [-T, T]` is zero when `a < p < b`
and `0 < T`. -/
def perronInt (y c T : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ u ∈ [[(0 : ℝ), θ]],
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (I * Complex.exp ((u : ℂ) * I)) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (z * I))
        (Complex.exp ((u : ℂ) * I) * I) (u : ℂ) := by
      have := (Complex.hasDerivAt_exp ((u : ℂ) * I)).comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).mul_const I)
      exact this.congr_deriv (by ring)
    exact (h1.congr_deriv (mul_comm _ _)).comp_ofReal
  have hcont : Continuous (fun u : ℝ => I * Complex.exp ((u : ℂ) * I)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) θ, ‖I * Complex.exp ((u : ℂ) * I)‖ ≤ 1 := by
    intro u _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

lemma perronInt_one {c T : ℝ} (hc : 0 < c) :
    perronInt 1 c T = ((Real.arctan (T / c) / π : ℝ) : ℂ) := by
  unfold perronInt
  simp only [Complex.ofReal_one, Complex.one_cpow, one_div]
  rw [integral_vertical_inv_sub hc.ne']
  have hneg : Real.arctan ((-T) / c) = -Real.arctan (T / c) := by
    rw [neg_div, Real.arctan_neg]
  rw [hneg, sub_neg_eq_add, ← two_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp [hπ]

lemma norm_perronInt_sub_rpow_mul_one {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤
      y ^ c * T * |Real.log y| / π := by
  have hcont1 : Continuous (fun t : ℝ =>
      ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div ?_ (by fun_prop) (fun t h => ?_)
    · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simpa using hy))
    · have := congrArg Complex.re h; simp at this; linarith
  have hcont2 : Continuous (fun t : ℝ =>
      ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun t h => ?_)
    have := congrArg Complex.re h; simp at this; linarith
  have hdiff : perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T =
      (1 / (2 * (π : ℂ))) * ((y ^ c : ℝ) : ℂ) *
        ∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I) := by
    unfold perronInt
    have hstep1 :
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
        ((y ^ c : ℝ) : ℂ) * ((1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (π : ℂ))) *
          ((∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
           ((y ^ c : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) := by
      ring
    simp only [Complex.ofReal_one]
    rw [hstep1, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ),
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
          ((hcont2.intervalIntegrable _ _).const_mul _),
        mul_assoc, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.one_cpow]
    have hpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        ((y ^ c : ℝ) : ℂ) * Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_cpow hy.le,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
      congr 2
      push_cast
      ring
    rw [hpow]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg (Real.rpow_nonneg hy.le c)]
  have hbound : ∀ t ∈ Set.uIoc (-T) T,
      ‖(Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        |Real.log y| := by
    intro t _
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [norm_div]
      have hnum : ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ ≤ |t| * |Real.log y| := by
        simpa [abs_mul] using norm_cexp_I_mul_sub_one_le (t * Real.log y)
      have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
      have htpos : 0 < |t| := abs_pos.mpr ht
      calc ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ / ‖(c : ℂ) + (t : ℂ) * I‖
          ≤ (|t| * |Real.log y|) / |t| := by gcongr
        _ = |Real.log y| := mul_div_cancel_left₀ _ htpos.ne'
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hlen] at hint
  calc 1 / (2 * π) * y ^ c *
        ‖∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖
      ≤ 1 / (2 * π) * y ^ c * (|Real.log y| * (2 * T)) := by gcongr
    _ = y ^ c * T * |Real.log y| / π := by field_simp [Real.pi_pos.ne']

lemma integral_rpow_const {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (u v : ℝ) :
    ∫ σ : ℝ in u..v, y ^ σ = (y ^ v - y ^ u) / Real.log y := by
  have hlog : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hderiv : ∀ σ ∈ [[u, v]],
      HasDerivAt (fun t : ℝ => y ^ t / Real.log y) (y ^ σ) σ := by
    intro σ _
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log y) / Real.log y) (y ^ σ) σ := by
      have ha : HasDerivAt (fun t : ℝ => t * Real.log y) (Real.log y) σ := by
        simpa using (hasDerivAt_id σ).mul_const (Real.log y)
      have hb := (Real.hasDerivAt_exp (σ * Real.log y)).comp σ ha
      have hc := hb.div_const (Real.log y)
      refine hc.congr_deriv ?_
      rw [Real.rpow_def_of_pos hy, mul_comm (Real.log y) σ]
      field_simp [hlog]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hcont : Continuous (fun σ : ℝ => y ^ σ) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hy.ne')
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable u v)

/-- Perron bound for `y > 1`: `‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * log y)`. -/
lemma norm_perronInt_gt_one_sub_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hstep : ∀ R : ℝ, 0 < R →
      ‖perronInt y c T - 1‖ ≤ T / (π * R) + y ^ c / (π * T * Real.log y) := by
    intro R hR
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hfd : Differentiable ℂ (dslope g 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hgd.differentiableOn
    have hrect0 : rectIntegral (dslope g 0) (-R) c T = 0 :=
      rectIntegral_eq_zero_of_differentiableOn hfd.differentiableOn
    have hinv : rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T = 2 * (π : ℂ) * I :=
      rectIntegral_inv_sub (by linarith) hc hT
    have hrel : ∀ s : ℂ, s ≠ 0 → dslope g 0 s = g s / s - (s - (0 : ℂ))⁻¹ := by
      intro s hs
      rw [dslope_of_ne _ hs, slope_def_field]
      simp only [g, sub_zero, Complex.cpow_zero, sub_div, one_div]
    have hrect_eq : rectIntegral (dslope g 0) (-R) c T =
        rectIntegral (fun s => g s / s) (-R) c T - rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T := by
      have hne_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_r : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hne_l : ∀ t : ℝ, (((-R : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hcongr : rectIntegral (dslope g 0) (-R) c T =
          rectIntegral (fun s => g s / s - (s - (0 : ℂ))⁻¹) (-R) c T := by
        unfold rectIntegral
        congr 1; congr 1; congr 1
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_bot σ)
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_top σ)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_r t)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_l t)
      rw [hcongr]
      refine rectIntegral_sub ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_bot).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_bot σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_top).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_top σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_r).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_r t)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_l).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_l t)).intervalIntegrable _ _
    have hrectG : rectIntegral (fun s => g s / s) (-R) c T = 2 * (π : ℂ) * I := by
      linear_combination hrect_eq.symm + hrect0 + hinv
    set Ibot := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 2 * (π : ℂ) * I := hrectG
    have hsplit : perronInt y c T - 1 =
        (1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot + (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Ir - 1 = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination hrectG'
    rw [hsplit]
    have hnorm_l : ‖(1 / (2 * (π : ℂ))) * Il‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)
        have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Il‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * Real.log y) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc (-R) c,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume (-R) c :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -R ≤ c)
        (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy.ne'] at hi
      have hsub : (y ^ c - y ^ (-R)) / Real.log y / T ≤ y ^ c / (T * Real.log y) := by
        have hpos : 0 ≤ y ^ (-R) := Real.rpow_nonneg hy0.le (-R)
        rw [div_div, mul_comm (Real.log y) T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in (-R)..c,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * Real.log y)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * Real.log y) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_add_le ((1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_sub_le ((1 / (2 * (π : ℂ))) * Il) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * Real.log y) + y ^ c / (2 * π * T * Real.log y) =
        y ^ c / (π * T * Real.log y) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * Real.log y)) atTop
      (𝓝 (0 + y ^ c / (π * T * Real.log y))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun R hR => hstep R (by linarith)⟩)

/-- Perron bound for `0 < y < 1`: `‖perronInt y c T‖ ≤ y ^ c / (π * T * |log y|)`. -/
lemma norm_perronInt_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  have hstep : ∀ R : ℝ, c < R →
      ‖perronInt y c T‖ ≤ T / (π * R) + y ^ c / (π * T * |Real.log y|) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hrectG : rectIntegral (fun s => g s / s) c R T = 0 := by
      refine rectIntegral_eq_zero_of_differentiableOn ?_
      refine hgd.differentiableOn.div differentiableOn_id (fun s hs h0 => ?_)
      have hre : s.re ∈ [[c, R]] := hs.1
      rw [uIcc_of_le hR.le] at hre
      rw [h0, zero_re] at hre
      linarith [hre.1]
    set Ibot := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 0 := hrectG
    have hsplit : perronInt y c T =
        (1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot - (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Il = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination -hrectG'
    rw [hsplit]
    have hnorm_r : ‖(1 / (2 * (π : ℂ))) * Ir‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ R ≤ 1 := Real.rpow_le_one hy0.le hy1.le hR0.le
        have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Ir‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR0.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in c..R, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * |Real.log y|) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc c R,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume c R :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le hR.le (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy1.ne] at hi
      have hsub : (y ^ R - y ^ c) / Real.log y / T ≤ y ^ c / (T * |Real.log y|) := by
        have hpos : 0 ≤ y ^ R := Real.rpow_nonneg hy0.le R
        have heq : (y ^ R - y ^ c) / Real.log y = (y ^ c - y ^ R) / |Real.log y| := by
          rw [habs_log, div_neg, ← neg_div, neg_sub]
        rw [heq, div_div, mul_comm |Real.log y| T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in c..R,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * |Real.log y|)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * |Real.log y|) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_sub_le ((1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_add_le ((1 / (2 * (π : ℂ))) * Ir) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * |Real.log y|) + y ^ c / (2 * π * T * |Real.log y|) =
        y ^ c / (π * T * |Real.log y|) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * |Real.log y|)) atTop
      (𝓝 (0 + y ^ c / (π * T * |Real.log y|))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨c + 1, fun R hR => hstep R (by linarith)⟩)

/-- Uniform bound on `perronInt y c T` when `1 / 2 ≤ y ≤ 2`, `0 < c ≤ 2`, `1 ≤ T`. -/
lemma norm_perronInt_near_one {y c T : ℝ}
    (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 2) (hc0 : 0 < c) (hc2 : c ≤ 2) (hT : 1 ≤ T) :
    ‖perronInt y c T‖ ≤ 4 := by
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hyc : y ^ c ≤ 4 := by
    calc y ^ c ≤ 2 ^ c := Real.rpow_le_rpow hy0.le hy2 hc0.le
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
      _ = 4 := by norm_num
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hsmall : T * |Real.log y| ≤ 1
  · have h1 := norm_perronInt_sub_rpow_mul_one hy0 hc0 hT0
    have h2 : ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤ y ^ c / 2 := by
      rw [perronInt_one hc0, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hy0.le c),
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      have harc : |Real.arctan (T / c)| ≤ π / 2 := by
        rw [abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have hdiv : |Real.arctan (T / c)| / π ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith
      calc y ^ c * (|Real.arctan (T / c)| / π) ≤ y ^ c * (1 / 2) := by gcongr
        _ = y ^ c / 2 := by ring
    have h3 : y ^ c * T * |Real.log y| / π ≤ y ^ c / 3 := by
      have : y ^ c * T * |Real.log y| ≤ y ^ c := by
        calc y ^ c * T * |Real.log y| = y ^ c * (T * |Real.log y|) := by ring
          _ ≤ y ^ c * 1 := by gcongr
          _ = y ^ c := mul_one _
      calc y ^ c * T * |Real.log y| / π ≤ y ^ c / π := by gcongr
        _ ≤ y ^ c / 3 := by gcongr
    have htri : ‖perronInt y c T‖ ≤
        ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ +
          ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ := by
      simpa using norm_add_le (perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
        (((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
    linarith
  · push Not at hsmall
    have hne1 : y ≠ 1 := by
      intro h; rw [h, Real.log_one, abs_zero, mul_zero] at hsmall; linarith
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have h1 := norm_perronInt_lt_one hy0 hlt hc0 hT0
      have hden : 3 ≤ π * T * |Real.log y| := by
        nlinarith [Real.pi_gt_three]
      calc ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := h1
        _ ≤ 4 / 3 := by gcongr
        _ ≤ 4 := by norm_num
    · have h1 := norm_perronInt_gt_one_sub_one hgt hc0 hT0
      have hlog : Real.log y = |Real.log y| := (abs_of_pos (Real.log_pos hgt)).symm
      have hden : 3 ≤ π * T * Real.log y := by
        rw [hlog]; nlinarith [Real.pi_gt_three]
      have htri : ‖perronInt y c T‖ ≤ ‖perronInt y c T - 1‖ + 1 := by
        simpa using norm_add_le (perronInt y c T - 1) 1
      have hq : y ^ c / (π * T * Real.log y) ≤ 4 / 3 := by gcongr
      linarith

/-! ### Perron limits for the von Mangoldt series (new) -/

def theta (y : ℝ) : ℂ := if 1 < y then 1 else if y = 1 then 1 / 2 else 0

lemma perronInt_tendsto {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Tendsto (fun T => perronInt y c T) atTop (𝓝 (theta y)) := by
  rcases lt_trichotomy y 1 with h | h | h
  · have hθ : theta y = 0 := by simp [theta, not_lt.mpr h.le, h.ne]
    rw [hθ, tendsto_zero_iff_norm_tendsto_zero]
    have hL : 0 < |Real.log y| := abs_pos.mpr (Real.log_neg hy h).ne
    have hlim : Tendsto (fun T : ℝ => (y ^ c / (π * |Real.log y|)) * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (y ^ c / (π * |Real.log y|))
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    calc ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := norm_perronInt_lt_one hy h hc hT
      _ = (y ^ c / (π * |Real.log y|)) * T⁻¹ := by field_simp
  · subst h
    have hθ : theta 1 = 1 / 2 := by simp [theta]
    rw [hθ]
    have e : (fun T => perronInt 1 c T) = fun T => ((Real.arctan (T / c) / π : ℝ) : ℂ) :=
      funext fun T => perronInt_one hc
    rw [e]
    have h1 : Tendsto (fun T : ℝ => Real.arctan (T / c) / π) atTop (𝓝 ((π / 2) / π)) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hc)).div_const π
    have h2 : (π / 2) / π = (1 / 2 : ℝ) := by field_simp
    rw [h2] at h1
    have := (Complex.continuous_ofReal.tendsto _).comp h1
    have h3 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
    rw [h3] at this
    exact this
  · have hθ : theta y = 1 := by simp [theta, h]
    rw [hθ, tendsto_iff_norm_sub_tendsto_zero]
    have hL : 0 < Real.log y := Real.log_pos h
    have hlim : Tendsto (fun T : ℝ => (y ^ c / (π * Real.log y)) * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (y ^ c / (π * Real.log y))
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    calc ‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * Real.log y) :=
          norm_perronInt_gt_one_sub_one h hc hT
      _ = (y ^ c / (π * Real.log y)) * T⁻¹ := by field_simp

lemma norm_perronInt_le_two {y T : ℝ} (hy : 0 < y) (hT : 1 ≤ T) :
    ‖perronInt y 2 T‖ ≤ 16 * y ^ (2 : ℝ) := by
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hy2 : 0 ≤ y ^ (2 : ℝ) := Real.rpow_nonneg hy.le _
  rcases le_or_gt y (1 / 2) with h1 | h1
  · have hlt : y < 1 := by linarith
    have hb := norm_perronInt_lt_one (T := T) hy hlt (by norm_num : (0 : ℝ) < 2) (by linarith)
    have hL : Real.log 2 ≤ |Real.log y| := by
      rw [abs_of_neg (Real.log_neg hy hlt), ← Real.log_inv]
      refine Real.log_le_log (by norm_num) ?_
      rw [le_inv_comm₀ (by norm_num) hy]
      linarith
    have hden : 1 ≤ π * T * |Real.log y| := by
      have hπ := Real.pi_gt_three
      have h3 : 3 * 1 * 0.69 ≤ π * T * |Real.log y| := by
        apply mul_le_mul (mul_le_mul hπ.le hT (by norm_num) (by positivity)) (by linarith)
          (by norm_num) (by positivity)
      linarith
    calc ‖perronInt y 2 T‖ ≤ y ^ (2 : ℝ) / (π * T * |Real.log y|) := hb
      _ ≤ y ^ (2 : ℝ) := div_le_self hy2 hden
      _ ≤ 16 * y ^ (2 : ℝ) := by linarith
  rcases le_or_gt y 2 with h2 | h2
  · have hb := norm_perronInt_near_one (y := y) (c := 2) (T := T) h1.le h2 (by norm_num) le_rfl hT
    have : (1 / 4 : ℝ) ≤ y ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    linarith
  · have hgt : 1 < y := by linarith
    have hb := norm_perronInt_gt_one_sub_one (T := T) hgt (by norm_num : (0 : ℝ) < 2) (by linarith)
    have hL : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) h2.le
    have hden : 1 ≤ π * T * Real.log y := by
      have hπ := Real.pi_gt_three
      have h3 : 3 * 1 * 0.69 ≤ π * T * Real.log y := by
        apply mul_le_mul (mul_le_mul hπ.le hT (by norm_num) (by positivity)) (by linarith)
          (by norm_num) (by positivity)
      linarith
    have hy1 : 1 ≤ y ^ (2 : ℝ) := Real.one_le_rpow hgt.le (by norm_num)
    have htri : ‖perronInt y 2 T‖ ≤ ‖perronInt y 2 T - 1‖ + 1 := by
      simpa using norm_add_le (perronInt y 2 T - 1) 1
    have hq : y ^ (2 : ℝ) / (π * T * Real.log y) ≤ y ^ (2 : ℝ) := div_le_self hy2 hden
    linarith

lemma summable_vM_rpow {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => (vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc)
  refine h.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, if_false, ofReal_re]
    rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]

lemma neg_logDeriv_zeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = LSeries (fun n => (vonMangoldt n : ℂ)) s := by
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply]
  ring

lemma perron_swap_vM {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T,
        -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
    ∑' n : ℕ, (vonMangoldt n : ℂ) * perronInt (x / (n : ℝ)) c T := by
  have hc0 : 0 < c := by linarith
  have hsum_d : Summable (fun n : ℕ => (vonMangoldt n : ℝ) / (n : ℝ) ^ c) := summable_vM_rpow hc
  let f : ℕ → ℝ → ℂ := fun n t =>
    (vonMangoldt n : ℂ) *
      ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))
  have hpoint : ∀ t : ℝ,
      -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, f n t := by
    intro t
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc
    rw [neg_logDeriv_zeta_eq_LSeries hre, LSeries, ← tsum_mul_right, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [f]
    | succ k =>
      simp only [f, LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdiv : ((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx hkpos).ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
            ← Complex.ofReal_natCast,
            ← Complex.ofReal_log (div_pos hx hkpos).le,
            ← Complex.ofReal_log hx.le,
            ← Complex.ofReal_log hkpos.le,
            Real.log_div hx.ne' hkpos.ne',
            Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      rw [hdiv]
      ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioc (-T) T)) := by
    intro n
    cases n with
    | zero =>
      have : f 0 = 0 := by ext t; simp [f]
      rw [this]; exact aestronglyMeasurable_const
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      have hcont : Continuous (f (k + 1)) := by
        refine continuous_const.mul (Continuous.div ?_ (by fun_prop) (fun t h => ?_))
        · exact continuous_const.cpow (by fun_prop)
            (fun _ => Or.inl (by rw [Complex.ofReal_re]; exact hdivpos))
        · have := congrArg Complex.re h; simp at this; linarith
      exact hcont.aestronglyMeasurable
  have hnorm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖f n t‖ ≤ (x ^ c / c) * ((vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by
    intro n t
    cases n with
    | zero => simp [f]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      simp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, norm_div,
        Complex.norm_cpow_eq_rpow_re_of_pos hdivpos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero]
      rw [Real.div_rpow hx.le hkpos.le]
      have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
        simpa [abs_of_pos hc0] using this
      have hΛ : 0 ≤ (vonMangoldt (k + 1) : ℝ) := vonMangoldt_nonneg
      calc (vonMangoldt (k + 1) : ℝ) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / ‖(c : ℂ) + (t : ℂ) * I‖)
          ≤ (vonMangoldt (k + 1) : ℝ) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c) := by gcongr
        _ = (x ^ c / c) * ((vonMangoldt (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  have hfin : ∑' n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≠ ⊤ := by
    have hle_enn : ∀ n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
        ENNReal.ofReal ((2 * T * (x ^ c / c)) * ((vonMangoldt n : ℝ) / (n : ℝ) ^ c)) := by
      intro n
      have h1 : ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
          ∫⁻ _ in Ioc (-T) T, ENNReal.ofReal ((x ^ c / c) * ((vonMangoldt n : ℝ) / (n : ℝ) ^ c)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hnorm_le n t)
      refine h1.trans ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have hsum_real : Summable (fun n : ℕ =>
        (2 * T * (x ^ c / c)) * ((vonMangoldt n : ℝ) / (n : ℝ) ^ c)) :=
      hsum_d.mul_left _
    have hnn : ∀ n : ℕ, 0 ≤ (2 * T * (x ^ c / c)) * ((vonMangoldt n : ℝ) / (n : ℝ) ^ c) := by
      intro n
      have := (vonMangoldt_nonneg : 0 ≤ (vonMangoldt n : ℝ))
      positivity
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle_enn)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hfin, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold perronInt
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  simp only [f, integral_const_mul]
  ring

def psi0 (x : ℝ) : ℂ := ∑' n : ℕ, (vonMangoldt n : ℂ) * theta (x / n)

lemma perron_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ => ∑' n : ℕ, (vonMangoldt n : ℂ) * perronInt (x / (n : ℝ)) 2 T) atTop
      (𝓝 (psi0 x)) := by
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n => 16 * x ^ (2 : ℝ) * ((vonMangoldt n : ℝ) / (n : ℝ) ^ (2 : ℝ))) ?_ ?_ ?_
  · exact (summable_vM_rpow (by norm_num)).mul_left _
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact (perronInt_tendsto (div_pos hx (by positivity)) two_pos).const_mul _
  · filter_upwards [eventually_ge_atTop 1] with T hT n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn0 : (0 : ℝ) < n := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      have hb := norm_perronInt_le_two (y := x / n) (div_pos hx hn0) hT
      rw [Real.div_rpow hx.le hn0.le] at hb
      have hΛ : 0 ≤ (vonMangoldt n : ℝ) := vonMangoldt_nonneg
      calc (vonMangoldt n : ℝ) * ‖perronInt (x / (n : ℝ)) 2 T‖
          ≤ (vonMangoldt n : ℝ) * (16 * (x ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hb hΛ
        _ = 16 * x ^ (2 : ℝ) * ((vonMangoldt n : ℝ) / (n : ℝ) ^ (2 : ℝ)) := by ring

lemma psi0_half (m : ℕ) :
    psi0 ((m : ℝ) + 1 / 2) = ∑ n ∈ Finset.range (m + 1), (vonMangoldt n : ℂ) := by
  unfold psi0
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hnpos : (0 : ℝ) < n := by positivity
      have hlt : 1 < ((m : ℝ) + 1 / 2) / n := by
        rw [one_lt_div hnpos]
        have : (n : ℝ) ≤ m := by exact_mod_cast hn1
        linarith
      simp only [theta, if_pos hlt, mul_one]
  · intro n hn
    have hn1 : m + 1 ≤ n := by
      simpa using hn
    have hnpos : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 m) hn1)
      linarith
    have hlt : ((m : ℝ) + 1 / 2) / n < 1 := by
      rw [div_lt_one hnpos]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn1
      linarith
    simp only [theta, if_neg (not_lt.mpr hlt.le), if_neg hlt.ne, mul_zero]

lemma psi0_jump (m : ℕ) (hm : 1 ≤ m) :
    psi0 ((m : ℝ) + 1 / 2) - psi0 ((m : ℝ) - 1 / 2) = (vonMangoldt m : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  rw [e, psi0_half, psi0_half, Finset.sum_range_succ]
  ring

end

end DDPpart

section LandauPart

open Complex Filter Topology MeasureTheory Set Metric

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6d002492554e5c834d62927952dffaa9b6a3b51/proofs/arxiv-2509.07792.R1.H2.R1.H3.lean#L7-L1002 and #L1054-L1121 (via LTS Wiki)
noncomputable def zrem (u : ℝ) : ℂ := (((⌊u⌋₊ : ℕ) : ℝ) - u : ℝ)

noncomputable def zremI : ℝ → ℂ := Set.indicator (Ioi 1) zrem

theorem zrem_bound {u : ℝ} (hu : 0 ≤ u) : ‖zrem u‖ ≤ 1 := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [zrem, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem zrem_measurable : Measurable zrem := by
  have h : Measurable fun u : ℝ => (((⌊u⌋₊ : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  exact Complex.measurable_ofReal.comp (h.sub measurable_id)

theorem zrem_integrableOn {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt hre ha)
    zrem_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact zrem_bound (le_of_lt (lt_trans ha ht))

theorem zeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

theorem split_integrand (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) + zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  rw [e, zrem]
  push_cast
  ring

theorem integral_split {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hre : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => split_integrand s (lt_trans one_pos ht)),
    integral_add (integrableOn_Ioi_cpow_of_lt hre one_pos) (zrem_integrableOn hs0 one_pos),
    integral_Ioi_cpow_of_lt hre one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp
  ring

theorem mellin_zremI (s : ℂ) :
    mellin zremI (-s) = ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • zremI t =
      Set.indicator (Ioi 1) (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [zremI, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [zremI, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem zremI_bound (t : ℝ) : ‖zremI t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [zremI, Set.indicator_of_mem ht]
    exact zrem_bound (le_of_lt (lt_trans one_pos ht))
  · rw [zremI, Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

theorem mellin_zremI_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin zremI (-z)) s := by
  have hmeas : Measurable zremI := zrem_measurable.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn zremI (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun t => zremI_bound t)
  have h1 : zremI =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact zremI_bound t
  have h2 : zremI =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [zremI, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2
    (by simp)
  exact hd.comp s differentiableAt_id.neg

theorem zeta_eq_on {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h
    have := hz.2
    rw [h] at this
    simp at this
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin zremI (-z)) with hF
  have hLd : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_id.mul (DifferentiableAt.add ?_ (mellin_zremI_differentiableAt hz.1))
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hz1
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : riemannZeta =ᶠ[nhds (2 + I)] F := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hF]
    simp only
    rw [zeta_eq_integral hz, integral_split hz, mellin_zremI]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hFd.analyticOnNhd hUo) hUc hz0 hev
  have := heq ⟨hs, hs'⟩
  rw [this, hF]
  simp only
  rw [mellin_zremI]

theorem norm_integral_zrem_le {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  have hval : (-(s + 1)).re + 1 = -s.re := by simp
  calc _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s + 1)).re := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hre one_pos) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
        have h1 := zrem_bound ht0.le
        have hp : 0 ≤ t ^ (-(s + 1)).re := Real.rpow_nonneg ht0.le _
        calc ‖zrem t‖ * t ^ (-(s + 1)).re ≤ 1 * t ^ (-(s + 1)).re := by gcongr
          _ = _ := one_mul _
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt hre one_pos, Real.one_rpow, hval]
        field_simp

theorem norm_zeta_le {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rw [zeta_eq_on hs (by linarith), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_zrem_le hs))
  have him : (s - 1).im = s.im := by simp
  have h1 : 1 ≤ ‖s - 1‖ :=
    calc (1 : ℝ) ≤ s.im := hs'
      _ = |(s - 1).im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  rw [norm_div, norm_one, div_le_one (by linarith)]
  exact h1

theorem norm_zeta_le' {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rcases le_abs'.mp hs' with h | h
  · have h2 := norm_zeta_le (s := (starRingEnd ℂ) s) (by simpa using hs) (by simp; linarith)
    have e : riemannZeta s = (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) s)) := by
      rw [← riemannZeta_conj, Complex.conj_conj]
    rw [e, norm_conj]
    simpa using h2
  · exact norm_zeta_le hs h


noncomputable def Z3 : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ (3 / 2 : ℝ)

theorem Z3_nonneg : 0 ≤ Z3 := tsum_nonneg fun k => by positivity

theorem norm_zeta_le_Z3 {w : ℂ} (hw : 3 / 2 ≤ w.re) : ‖riemannZeta w‖ ≤ Z3 := by
  have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_re] at hw
    norm_num at hw
  have hle : ∀ k : ℕ, ‖1 / (k : ℂ) ^ w‖ ≤ 1 / (k : ℝ) ^ (3 / 2 : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [zero_cpow hw0]
    · rw [norm_div, norm_one, norm_natCast_cpow_of_pos hk]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow_of_exponent_le hk1 hw)
  have hsn : Summable (fun k : ℕ => ‖1 / (k : ℂ) ^ w‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [zeta_eq_tsum_one_div_nat_cpow (by linarith), Z3]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)

theorem norm_Gamma_le {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx0]
  simp

theorem Gamma_le_two {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 2 := by
  have ha : 0 ≤ (2 - x) / (3 / 2) := by apply div_nonneg <;> linarith
  have hb : 0 ≤ (x - 1 / 2) / (3 / 2) := by apply div_nonneg <;> linarith
  have hc := Real.convexOn_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) ha hb (by ring)
  simp only [smul_eq_mul] at hc
  have e : (2 - x) / (3 / 2) * (1 / 2 : ℝ) + (x - 1 / 2) / (3 / 2) * (2 : ℝ) = x := by
    ring
  rw [e] at hc
  have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  rw [Real.Gamma_one_half_eq, hG2] at hc
  calc Real.Gamma x ≤ (2 - x) / (3 / 2) * Real.sqrt Real.pi + (x - 1 / 2) / (3 / 2) * 1 := hc
    _ ≤ (2 - x) / (3 / 2) * 2 + (x - 1 / 2) / (3 / 2) * 2 := by gcongr; norm_num
    _ = 2 := by ring

theorem norm_cos_le_cosh (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  have h : Complex.cos z = (exp (z * I) + exp (-z * I)) / 2 := by rw [Complex.cos]
  have e1 : (z * I).re = -z.im := by simp
  have e2 : (-z * I).re = z.im := by simp
  rw [h, norm_div, Real.cosh_eq, show ‖(2 : ℂ)‖ = 2 by norm_num]
  gcongr
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_exp, Complex.norm_exp, e1, e2, add_comm]

theorem cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
  have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
  linarith

theorem normSq_Gamma_half (t : ℝ) :
    Complex.normSq (Complex.Gamma (1 / 2 + t * I)) = Real.pi / Real.cosh (Real.pi * t) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + t * I)
  have hc : (1 : ℂ) - (1 / 2 + t * I) = (starRingEnd ℂ) (1 / 2 + t * I) := by
    apply Complex.ext <;> norm_num
  rw [hc, Complex.Gamma_conj, Complex.mul_conj] at h
  have hs : Complex.sin (Real.pi * (1 / 2 + t * I)) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + t * I) = ((Real.pi * t : ℝ) : ℂ) * I + Real.pi / 2 by
      push_cast; ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hs] at h
  exact_mod_cast h

theorem cosh_sq_le_cosh_two (u : ℝ) : Real.cosh u ^ 2 ≤ Real.cosh (2 * u) := by
  rw [Real.cosh_two_mul]
  have := Real.cosh_sq u
  have h1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
  nlinarith

theorem norm_two_pi_cpow_le {w : ℂ} (hw : 0 ≤ w.re) : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hpi]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
  simp
  linarith

theorem norm_zeta_left (t : ℝ) :
    ‖riemannZeta (-1 / 2 + t * I)‖ ≤ 4 * Z3 * (1 / 2 + |t|) := by
  set w : ℂ := 3 / 2 - t * I with hw
  have hwre : w.re = 3 / 2 := by simp [hw]
  have hn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    rw [hwre] at this
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : w ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hwre] at this
    norm_num at this
  have hfe := riemannZeta_one_sub hn h1
  have e1 : 1 - w = -1 / 2 + t * I := by rw [hw]; ring
  rw [e1] at hfe
  rw [hfe]
  set u : ℂ := 1 / 2 + (-t : ℝ) * I with hu
  have hu0 : u ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hu] at this
  have hwu : w = u + 1 := by rw [hw, hu]; push_cast; ring
  have hG : Complex.Gamma w = u * Complex.Gamma u := by rw [hwu, Complex.Gamma_add_one u hu0]
  have hGu : ‖Complex.Gamma u‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
    rw [← Complex.normSq_eq_norm_sq, hu, normSq_Gamma_half, mul_neg, Real.cosh_neg]
  have hcos : ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.cosh (Real.pi * t / 2) := by
    refine (norm_cos_le_cosh _).trans (le_of_eq ?_)
    have : (Real.pi * w / 2 : ℂ).im = -(Real.pi * t / 2) := by
      rw [hw]
      simp
      ring
    rw [this, Real.cosh_neg]
  have hch : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hkey : ‖Complex.Gamma u‖ * Real.cosh (Real.pi * t / 2) ≤ 2 := by
    have hsq : (‖Complex.Gamma u‖ * Real.cosh (Real.pi * t / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [mul_pow, hGu]
      have h2 := cosh_sq_le_cosh_two (Real.pi * t / 2)
      rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at h2
      have h3 : Real.pi / Real.cosh (Real.pi * t) * Real.cosh (Real.pi * t / 2) ^ 2 ≤
          Real.pi := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hch]
        exact mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
      linarith [Real.pi_lt_four]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hun : ‖u‖ ≤ 1 / 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg]
    norm_num
  have hzw := norm_zeta_le_Z3 (w := w) (by rw [hwre])
  have hp := norm_two_pi_cpow_le (w := w) (by rw [hwre]; norm_num)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hG, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hZ := Z3_nonneg
  have hGn := norm_nonneg (Complex.Gamma u)
  have hcn := norm_nonneg (Complex.cos (Real.pi * w / 2))
  calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * (‖u‖ * ‖Complex.Gamma u‖) *
        ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
      ≤ 2 * 1 * (‖u‖ * ‖Complex.Gamma u‖) * Real.cosh (Real.pi * t / 2) * Z3 := by gcongr
    _ = 2 * ‖u‖ * (‖Complex.Gamma u‖ * Real.cosh (Real.pi * t / 2)) * Z3 := by ring
    _ ≤ 2 * (1 / 2 + |t|) * 2 * Z3 := by gcongr
    _ = 4 * Z3 * (1 / 2 + |t|) := by ring


theorem norm_zeta_strip {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by
  have hexp : 1 ≤ Real.exp (Real.pi * |s.im| / 2) := Real.one_le_exp (by positivity)
  have hs0 := norm_nonneg s
  rcases le_or_gt (1 / 2) s.re with hre | hre
  · have h := norm_zeta_le' (s := s) (by linarith) ht
    have hinv : 1 / s.re ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := h
      _ ≤ ‖s‖ * 3 := by gcongr; linarith
      _ ≤ 12 * (‖s‖ + 1) * 1 := by nlinarith
      _ ≤ 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by gcongr
  · set w : ℂ := 1 - s with hw
    have hwre : w.re = 1 - s.re := by simp [hw]
    have hwim : w.im = -s.im := by simp [hw]
    have hn : ∀ n : ℕ, w ≠ -n := by
      intro n h
      have := congrArg Complex.re h
      rw [hwre] at this
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hw1 : w ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      rw [hwim] at this
      simp at this
      rw [this, abs_zero] at ht
      linarith
    have hfe := riemannZeta_one_sub hn hw1
    rw [show 1 - w = s by rw [hw]; ring] at hfe
    rw [hfe]
    have hp := norm_two_pi_cpow_le (w := w) (by rw [hwre]; linarith)
    have hG : ‖Complex.Gamma w‖ ≤ 2 :=
      (norm_Gamma_le (by rw [hwre]; linarith)).trans
        (Gamma_le_two (by rw [hwre]; linarith) (by rw [hwre]; linarith))
    have hcos : ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
      refine (norm_cos_le_cosh _).trans ((cosh_le_exp_abs _).trans (le_of_eq ?_))
      congr 1
      have e : ((Real.pi : ℂ) * w / 2).im = Real.pi * w.im / 2 := by simp
      rw [e, hwim, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      norm_num
    have hzw : ‖riemannZeta w‖ ≤ 3 * (‖s‖ + 1) := by
      have h := norm_zeta_le' (s := w) (by rw [hwre]; linarith) (by rw [hwim, abs_neg]; exact ht)
      have hwre0 : 0 < w.re := by rw [hwre]; linarith
      have hinv : 1 / w.re ≤ 2 := by rw [div_le_iff₀ hwre0, hwre]; linarith
      have hwn : ‖w‖ ≤ 1 + ‖s‖ := by
        rw [hw]
        exact (norm_sub_le _ _).trans (by simp)
      calc ‖riemannZeta w‖ ≤ ‖w‖ * (1 + 1 / w.re) := h
        _ ≤ (1 + ‖s‖) * 3 := by gcongr; linarith
        _ = 3 * (‖s‖ + 1) := by ring
    rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ *
          ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
        ≤ 2 * 1 * 2 * Real.exp (Real.pi * |s.im| / 2) * (3 * (‖s‖ + 1)) := by gcongr
      _ = 12 * (‖s‖ + 1) * Real.exp (Real.pi * |s.im| / 2) := by ring

theorem re_sq_aux (z : ℂ) (T μ : ℝ) :
    ((z - T * I) ^ 2 + (μ : ℂ) * z).re = z.re ^ 2 - (z.im - T) ^ 2 + μ * z.re := by
  simp [sq]

theorem zeta_growth_aux {T : ℝ} (hT : 20 ≤ T) {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2)
    (h3 : |s.im - T| ≤ 4) :
    ‖riemannZeta s‖ ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 *
      Real.exp ((3 / 4 - s.re / 2) * Real.log T) := by
  have hT0 : 0 < T := by linarith
  set L := Real.log T with hL
  have hTL : Real.exp L = T := Real.exp_log hT0
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hZ := Z3_nonneg
  set K := 12 * Real.exp (9 / 4) * (Z3 + 1) with hK
  have hnF : ∀ z, ‖riemannZeta z * cexp ((z - T * I) ^ 2 + ((L / 2 : ℝ) : ℂ) * z)‖ =
      ‖riemannZeta z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re) := by
    intro z
    rw [norm_mul, Complex.norm_exp, re_sq_aux]
  have hab : (-1 / 2 : ℝ) < 3 / 2 := by norm_num
  have hTT : T / 2 < 3 * T / 2 := by linarith
  set U : Set ℂ := Ioo (-1 / 2 : ℝ) (3 / 2) ×ℂ Ioo (T / 2) (3 * T / 2) with hU
  have hcl : closure U = Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Icc (T / 2) (3 * T / 2) := by
    rw [hU, closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hTT.ne]
  have hfr : frontier U = Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ {T / 2, 3 * T / 2} ∪
      {-1 / 2, 3 / 2} ×ℂ Icc (T / 2) (3 * T / 2) := by
    rw [hU, frontier_reProdIm, closure_Ioo hab.ne, closure_Ioo hTT.ne, frontier_Ioo hTT,
      frontier_Ioo hab]
  have hbd : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 + 2 * T)).subset ?_
    intro z hz
    rw [hU, mem_reProdIm] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im z
    have hr : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hi : |z.im| ≤ 2 * T := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    linarith
  have hd : DiffContOnCl ℂ
      (fun z => riemannZeta z * cexp ((z - T * I) ^ 2 + ((L / 2 : ℝ) : ℂ) * z)) U := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl]
    intro z hz
    rw [mem_reProdIm] at hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp at hz
      linarith [hz.2.1]
    apply DifferentiableAt.differentiableWithinAt
    exact (differentiableAt_riemannZeta hz1).mul (by fun_prop)
  have hK1 : 12 * Real.exp (9 / 4) ≤ K := by
    rw [hK]
    have := Real.exp_pos (9 / 4)
    nlinarith
  have hK2 : Z3 * Real.exp (9 / 4) ≤ K := by
    rw [hK]
    have := Real.exp_pos (9 / 4)
    nlinarith
  have hK3 : 8 * Z3 * Real.exp (1 / 4) ≤ K := by
    rw [hK]
    have h14 : Real.exp (1 / 4) ≤ Real.exp (9 / 4) := Real.exp_le_exp.mpr (by norm_num)
    have := Real.exp_pos (1 / 4)
    nlinarith
  have hbound : ∀ z ∈ frontier U,
      ‖riemannZeta z * cexp ((z - T * I) ^ 2 + ((L / 2 : ℝ) : ℂ) * z)‖ ≤
        K * Real.exp (3 / 4 * L) := by
    intro z hz
    rw [hfr] at hz
    rw [hnF]
    rcases hz with hz | hz
    · rw [mem_reProdIm] at hz
      obtain ⟨⟨hr1, hr2⟩, him⟩ := hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at him
      have himT : (z.im - T) ^ 2 = T ^ 2 / 4 := by
        rcases him with h | h <;> rw [h] <;> ring
      have him1 : T / 2 ≤ z.im ∧ z.im ≤ 3 * T / 2 := by
        rcases him with h | h <;> rw [h] <;> constructor <;> linarith
      have habs : |z.im| = z.im := abs_of_pos (by linarith)
      have hz1 : 1 ≤ |z.im| := by rw [habs]; linarith
      have hzeta := norm_zeta_strip hr1 hr2 hz1
      have hzn : ‖z‖ + 1 ≤ Real.exp (2 * T) := by
        have := Complex.norm_le_abs_re_add_abs_im z
        have hr : |z.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have := Real.add_one_le_exp (2 * T)
        linarith
      have hexp1 : Real.exp (Real.pi * |z.im| / 2) ≤ Real.exp (3 * T) := by
        apply Real.exp_le_exp.mpr
        rw [habs]
        nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hEz : z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re ≤ 9 / 4 - T ^ 2 / 4 + 3 / 4 * L := by
        rw [himT]
        nlinarith
      have hz2 : ‖riemannZeta z‖ ≤ 12 * Real.exp (2 * T) * Real.exp (3 * T) := by
        calc ‖riemannZeta z‖ ≤ 12 * (‖z‖ + 1) * Real.exp (Real.pi * |z.im| / 2) := hzeta
          _ ≤ 12 * Real.exp (2 * T) * Real.exp (3 * T) := by gcongr
      have hneg : Real.exp (5 * T - T ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ‖riemannZeta z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re)
          ≤ 12 * Real.exp (2 * T) * Real.exp (3 * T) *
              Real.exp (9 / 4 - T ^ 2 / 4 + 3 / 4 * L) := by gcongr
        _ = 12 * Real.exp (9 / 4) * Real.exp (3 / 4 * L) * Real.exp (5 * T - T ^ 2 / 4) := by
          rw [mul_assoc 12, ← Real.exp_add, mul_assoc 12, ← Real.exp_add, mul_assoc 12,
            mul_assoc 12, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        _ ≤ 12 * Real.exp (9 / 4) * Real.exp (3 / 4 * L) * 1 := by gcongr
        _ ≤ K * Real.exp (3 / 4 * L) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le
    · rw [mem_reProdIm] at hz
      obtain ⟨hre, him1, him2⟩ := hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
      have habs : |z.im| = z.im := abs_of_pos (by linarith)
      rcases hre with h | h
      · have hzeq : z = -1 / 2 + z.im * I := by
          apply Complex.ext <;> simp [h]
        have hzeta : ‖riemannZeta z‖ ≤ 8 * Z3 * Real.exp L := by
          rw [hzeq]
          refine (norm_zeta_left z.im).trans ?_
          rw [habs, hTL]
          nlinarith
        have hEz : z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re ≤ 1 / 4 - L / 4 := by
          rw [h]
          nlinarith
        calc ‖riemannZeta z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re)
            ≤ 8 * Z3 * Real.exp L * Real.exp (1 / 4 - L / 4) := by gcongr
          _ = 8 * Z3 * Real.exp (1 / 4) * Real.exp (3 / 4 * L) := by
            rw [mul_assoc (8 * Z3), ← Real.exp_add, mul_assoc (8 * Z3), ← Real.exp_add]
            congr 2
            ring
          _ ≤ K * Real.exp (3 / 4 * L) :=
            mul_le_mul_of_nonneg_right hK3 (Real.exp_pos _).le
      · have hzeta : ‖riemannZeta z‖ ≤ Z3 := norm_zeta_le_Z3 (by rw [h])
        have hEz : z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re ≤ 9 / 4 + 3 / 4 * L := by
          rw [h]
          nlinarith
        calc ‖riemannZeta z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2 + L / 2 * z.re)
            ≤ Z3 * Real.exp (9 / 4 + 3 / 4 * L) := by gcongr
          _ = Z3 * Real.exp (9 / 4) * Real.exp (3 / 4 * L) := by
            rw [Real.exp_add]
            ring
          _ ≤ K * Real.exp (3 / 4 * L) :=
            mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le
  have hsU : s ∈ closure U := by
    rw [hcl, mem_reProdIm]
    have := abs_le.mp h3
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩ <;> linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd hbound hsU
  rw [hnF] at hmax
  have hEs : -(s.re ^ 2 - (s.im - T) ^ 2 + L / 2 * s.re) ≤ 16 - L / 2 * s.re := by
    have := abs_le.mp h3
    nlinarith
  calc ‖riemannZeta s‖ = ‖riemannZeta s‖ * Real.exp (s.re ^ 2 - (s.im - T) ^ 2 + L / 2 * s.re) *
        Real.exp (-(s.re ^ 2 - (s.im - T) ^ 2 + L / 2 * s.re)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ K * Real.exp (3 / 4 * L) * Real.exp (16 - L / 2 * s.re) := by gcongr
    _ = K * Real.exp (3 / 4 * L + (16 - L / 2 * s.re)) := by rw [mul_assoc, Real.exp_add]
    _ = K * Real.exp 16 * Real.exp ((3 / 4 - s.re / 2) * L) := by
        rw [mul_assoc K, ← Real.exp_add]
        congr 2
        ring


theorem factor_one {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U) {a : ℂ}
    (ha : a ∈ U) {m : ℕ} (hm : analyticOrderAt g a = m) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧ (∀ z ∈ U, g z = (z - a) ^ m * h z) ∧ h a ≠ 0 ∧
      (∀ z ∈ U, z ≠ a → analyticOrderAt h z = analyticOrderAt g z) := by
  classical
  obtain ⟨h₀, hh₀, hh₀a, hev⟩ := ((hg a ha).analyticOrderAt_eq_natCast).mp hm
  set h : ℂ → ℂ := fun z => if z = a then h₀ a else g z / (z - a) ^ m with hdef
  have hne : ∀ z, z ≠ a → h z = g z / (z - a) ^ m := fun z hz => by simp [hdef, hz]
  have hha : h =ᶠ[𝓝 a] h₀ := by
    filter_upwards [hev] with z hz
    by_cases hza : z = a
    · subst hza
      simp [hdef]
    · rw [hne z hza, hz, smul_eq_mul,
        mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
  have hgeq : ∀ z ∈ U, g z = (z - a) ^ m * h z := by
    intro z hz
    by_cases hza : z = a
    · subst hza
      rw [hev.self_of_nhds, smul_eq_mul]
      simp [hdef]
    · rw [hne z hza, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
  have hloc : ∀ z, z ≠ a → h =ᶠ[𝓝 z] fun w => g w / (w - a) ^ m := by
    intro z hza
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hza)]
      with w hw
    exact hne w (Set.mem_compl_singleton_iff.mp hw)
  have han : AnalyticOnNhd ℂ h U := by
    intro z hz
    by_cases hza : z = a
    · subst hza
      exact hh₀.congr hha.symm
    · have : AnalyticAt ℂ (fun w => g w / (w - a) ^ m) z :=
        (hg z hz).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hza))
      exact this.congr (hloc z hza).symm
  refine ⟨h, han, hgeq, by simpa [hdef] using hh₀a, ?_⟩
  intro z hz hza
  have hev2 : g =ᶠ[𝓝 z] (fun w => (w - a) ^ m) * h := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hgeq w hw
  rw [analyticOrderAt_congr hev2, analyticOrderAt_mul (by fun_prop) (han z hz)]
  have h0 : analyticOrderAt (fun w => (w - a) ^ m) z = 0 :=
    (AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)).mpr (pow_ne_zero _ (sub_ne_zero.mpr hza))
  rw [h0, zero_add]

theorem factor_finset {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ U) (hfin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
      (∀ z ∈ U, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z) ∧
      (∀ ρ ∈ Z, g ρ ≠ 0) ∧ (∀ z ∈ U, z ∉ Z → analyticOrderAt g z = analyticOrderAt f z) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨f, hf, fun z _ => by simp, fun ρ h => absurd h (Finset.notMem_empty ρ),
      fun z _ _ => rfl⟩
  | insert a Z haZ ih =>
    obtain ⟨g, hg, hfg, hgZ, hgord⟩ := ih (fun ρ hρ => hZ ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => hfin ρ (Finset.mem_insert_of_mem hρ))
    have haU := hZ a (Finset.mem_insert_self a Z)
    have hord : analyticOrderAt g a = (analyticOrderNatAt f a : ℕ∞) := by
      rw [hgord a haU haZ, Nat.cast_analyticOrderNatAt (hfin a (Finset.mem_insert_self a Z))]
    obtain ⟨h, hh, hgh, hha, hhord⟩ := factor_one hU hg haU hord
    refine ⟨h, hh, ?_, ?_, ?_⟩
    · intro z hz
      rw [Finset.prod_insert haZ, hfg z hz, hgh z hz]
      ring
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρ
      · exact hha
      · intro h0
        apply hgZ ρ hρ
        rw [hgh ρ (hZ ρ (Finset.mem_insert_of_mem hρ)), h0, mul_zero]
    · intro z hz hzZ
      have hza : z ≠ a := fun h => hzZ (h ▸ Finset.mem_insert_self a Z)
      have hzZ' : z ∉ Z := fun h => hzZ (Finset.mem_insert_of_mem h)
      rw [hhord z hz hza, hgord z hz hzZ']

theorem logDeriv_prod_pow {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} (hz : ∀ ρ ∈ Z, z ≠ ρ) :
    logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) z = ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) := by
  rw [logDeriv_prod (f := fun ρ w => (w - ρ) ^ m ρ)
    (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hz ρ hρ))) (fun ρ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply, deriv_sub_const, deriv_id'']
  ring


theorem norm_prod_pow_ge {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ρ ∈ Z, δ ≤ ‖z - ρ‖) :
    δ ^ (∑ ρ ∈ Z, m ρ) ≤ ‖∏ ρ ∈ Z, (z - ρ) ^ m ρ‖ := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun ρ _ => pow_nonneg hδ _) fun ρ hρ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ hδ (h ρ hρ) _

theorem norm_prod_pow_le {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} {δ : ℝ}
    (h : ∀ ρ ∈ Z, ‖z - ρ‖ ≤ δ) :
    ‖∏ ρ ∈ Z, (z - ρ) ^ m ρ‖ ≤ δ ^ (∑ ρ ∈ Z, m ρ) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun ρ _ => norm_nonneg _) fun ρ hρ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h ρ hρ) _

theorem landau {f : ℂ → ℂ} {c : ℂ} {M : ℝ} (hf : DifferentiableOn ℂ f (ball c 3))
    (hc : f c ≠ 0) (hM1 : 1 ≤ M) (hM : ∀ z ∈ closedBall c (5 / 2), ‖f z‖ ≤ M) :
    ∃ Z : Finset ℂ, (∀ ρ ∈ Z, ρ ∈ closedBall c (19 / 8) ∧ f ρ = 0) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ Real.log (M / ‖f c‖) / Real.log (20 / 19) ∧
      ∀ z ∈ closedBall c (9 / 4), f z ≠ 0 →
        ‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
          1184 * (Real.log (M / ‖f c‖) +
            Real.log (M / ‖f c‖) / Real.log (20 / 19) * Real.log 19 + 1) := by
  classical
  have hA : AnalyticOnNhd ℂ f (ball c 3) := hf.analyticOnNhd isOpen_ball
  have hcU : c ∈ ball c 3 := mem_ball_self (by norm_num)
  have hordc : analyticOrderAt f c ≠ ⊤ := by
    rw [(hA c hcU).analyticOrderAt_eq_zero.mpr hc]
    exact ENat.zero_ne_top
  have hfinord : ∀ z ∈ ball c 3, analyticOrderAt f z ≠ ⊤ := fun z hz =>
    hA.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c 3).isPreconnected hcU hz hordc
  have hsub1 : closedBall c (19 / 8) ⊆ ball c 3 := closedBall_subset_ball (by norm_num)
  have hsub2 : closedBall c (5 / 2) ⊆ ball c 3 := closedBall_subset_ball (by norm_num)
  have hA1 : AnalyticOnNhd ℂ f (closedBall c (19 / 8)) := hA.mono hsub1
  set D := MeromorphicOn.divisor f (closedBall c (19 / 8)) with hD
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  set Z := hfin.toFinset with hZ
  have hDval : ∀ ρ ∈ closedBall c (19 / 8), D ρ = (analyticOrderNatAt f ρ : ℤ) := by
    intro ρ hρ
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA1 hρ,
      ← Nat.cast_analyticOrderNatAt (hfinord ρ (hsub1 hρ))]
    simp
  have hZmem : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall c (19 / 8) ∧ f ρ = 0 := by
    intro ρ
    rw [hZ, Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · intro h
      have hρ : ρ ∈ closedBall c (19 / 8) := by
        by_contra hn
        exact h (D.apply_eq_zero_of_notMem hn)
      refine ⟨hρ, ?_⟩
      by_contra hne
      apply h
      rw [hDval ρ hρ]
      have h0 : analyticOrderAt f ρ = 0 := (hA ρ (hsub1 hρ)).analyticOrderAt_eq_zero.mpr hne
      have h1 : analyticOrderNatAt f ρ = 0 := by simp [analyticOrderNatAt, h0]
      rw [h1]
      rfl
    · rintro ⟨hρ, h0⟩
      rw [hDval ρ hρ]
      have h2 : analyticOrderAt f ρ ≠ 0 := fun h =>
        ((hA ρ (hsub1 hρ)).analyticOrderAt_eq_zero.mp h) h0
      rw [← Nat.cast_analyticOrderNatAt (hfinord ρ (hsub1 hρ))] at h2
      have h3 : analyticOrderNatAt f ρ ≠ 0 := by
        intro h
        apply h2
        rw [h]
        rfl
      exact_mod_cast h3
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 19 / 8) (R := 5 / 2) (M := M)
    (by norm_num) (by norm_num) hM1
    (by rw [abs_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)]; exact hA.mono hsub2) hc
    (fun z hz => hM z (sphere_subset_closedBall
      (by rwa [abs_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)] at hz)))
  rw [abs_of_pos (show (0 : ℝ) < 19 / 8 by norm_num),
    show (5 / 2 : ℝ) / (19 / 8) = 20 / 19 by norm_num] at hJ
  have hsumZ : (∑ᶠ u, D u) = ∑ u ∈ Z, D u :=
    finsum_eq_sum_of_support_subset _ (by simp [hZ])
  have hN : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤
      Real.log (M / ‖f c‖) / Real.log (20 / 19) := by
    have e : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) = ((∑ᶠ u, D u : ℤ) : ℝ) := by
      rw [hsumZ, Int.cast_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [hDval ρ ((hZmem ρ).mp hρ).1]
      push_cast
      rfl
    rw [e]
    exact hJ
  obtain ⟨g, hg, hfg, hgZ, -⟩ := factor_finset isOpen_ball hA Z
    (fun ρ hρ => hsub1 ((hZmem ρ).mp hρ).1) (fun ρ hρ => hfinord ρ (hsub1 ((hZmem ρ).mp hρ).1))
  set N : ℕ := ∑ ρ ∈ Z, analyticOrderNatAt f ρ with hNdef
  have hgne : ∀ z ∈ closedBall c (19 / 8), g z ≠ 0 := by
    intro z hz h0
    by_cases hzZ : z ∈ Z
    · exact hgZ z hzZ h0
    · exact hzZ ((hZmem z).mpr ⟨hz, by rw [hfg z (hsub1 hz), h0, mul_zero]⟩)
  have hρc : ∀ ρ ∈ Z, ‖ρ - c‖ ≤ 19 / 8 := fun ρ hρ => by
    have := ((hZmem ρ).mp hρ).1
    rwa [mem_closedBall, dist_eq_norm] at this
  have hPc : ‖∏ ρ ∈ Z, (c - ρ) ^ analyticOrderNatAt f ρ‖ ≤ (19 / 8) ^ N :=
    norm_prod_pow_le (analyticOrderNatAt f) fun ρ hρ => by rw [norm_sub_rev]; exact hρc ρ hρ
  have hPs : ∀ z ∈ sphere c (5 / 2),
      (1 / 8 : ℝ) ^ N ≤ ‖∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ‖ := by
    intro z hz
    apply norm_prod_pow_ge (analyticOrderNatAt f) (by norm_num)
    intro ρ hρ
    have h1 : ‖z - c‖ = 5 / 2 := by rwa [mem_sphere, dist_eq_norm] at hz
    have h2 := norm_sub_norm_le (z - c) (ρ - c)
    rw [sub_sub_sub_cancel_right] at h2
    linarith [hρc ρ hρ]
  have hgc : ‖f c‖ ≤ (19 / 8) ^ N * ‖g c‖ := by
    rw [hfg c hcU, norm_mul]
    exact mul_le_mul_of_nonneg_right hPc (norm_nonneg _)
  have hgM : ∀ z ∈ closedBall c (5 / 2), ‖g z‖ ≤ M * 8 ^ N := by
    have hbd : Bornology.IsBounded (ball c (5 / 2)) := isBounded_ball
    have hd : DiffContOnCl ℂ g (ball c (5 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball c (by norm_num)]
      exact (hg.mono hsub2).differentiableOn
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd ?_
      (by rwa [closure_ball c (by norm_num)])
    intro w hw
    rw [frontier_ball c (by norm_num)] at hw
    have hfw := hM w (sphere_subset_closedBall hw)
    have hP := hPs w hw
    rw [hfg w (hsub2 (sphere_subset_closedBall hw)), norm_mul] at hfw
    have h8 : (8 : ℝ) ^ N * (1 / 8 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hle := mul_le_mul_of_nonneg_right hP (norm_nonneg (g w))
    calc ‖g w‖ = (8 : ℝ) ^ N * ((1 / 8 : ℝ) ^ N * ‖g w‖) := by rw [← mul_assoc, h8, one_mul]
      _ ≤ (8 : ℝ) ^ N * M := by gcongr; linarith
      _ = M * 8 ^ N := by ring
  have hsub3 : ball c (19 / 8) ⊆ ball c 3 := ball_subset_ball (by norm_num)
  have hφd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c (19 / 8)) := by
    intro z hz
    have hgz : AnalyticAt ℂ g z := hg z (hsub3 hz)
    exact (hgz.deriv.differentiableAt.div hgz.differentiableAt
      (hgne z (ball_subset_closedBall hz))).differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := hφd.isExactOn_ball
  have hconst : ∀ z ∈ ball c (19 / 8), g z * cexp (-Φ z) = g c * cexp (-Φ c) := by
    have hderiv : ∀ w ∈ ball c (19 / 8), HasDerivAt (fun w => g w * cexp (-Φ w)) 0 w := by
      intro w hw
      have hgw : HasDerivAt g (deriv g w) w := (hg w (hsub3 hw)).differentiableAt.hasDerivAt
      have hn : HasDerivAt (fun w => -Φ w) (-(deriv g w / g w)) w := (hΦ w hw).neg
      have h1 : HasDerivAt (fun w => g w * cexp (-Φ w))
          (deriv g w * cexp (-Φ w) + g w * (cexp (-Φ w) * -(deriv g w / g w))) w :=
        hgw.mul hn.cexp
      have hgw0 := hgne w (ball_subset_closedBall hw)
      have e : deriv g w * cexp (-Φ w) + g w * (cexp (-Φ w) * -(deriv g w / g w)) = 0 := by
        rw [div_eq_mul_inv]
        calc deriv g w * cexp (-Φ w) + g w * (cexp (-Φ w) * -(deriv g w * (g w)⁻¹))
            = deriv g w * cexp (-Φ w) * (1 - g w * (g w)⁻¹) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hgw0, sub_self, mul_zero]
      rw [e] at h1
      exact h1
    intro z hz
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => g w * cexp (-Φ w)) (C := 0)
      (fun w hw => (hderiv w hw).differentiableAt)
      (fun w hw => by rw [(hderiv w hw).deriv, norm_zero]) (convex_ball c (19 / 8))
      (mem_ball_self (by norm_num)) hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  have hgz : ∀ z ∈ ball c (19 / 8), ‖g z‖ = ‖g c‖ * Real.exp ((Φ z - Φ c).re) := by
    intro z hz
    have h := hconst z hz
    have e2 : g z = g c * cexp (Φ z - Φ c) := by
      have e : g z = g z * cexp (-Φ z) * cexp (Φ z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      rw [e, h, mul_assoc, ← Complex.exp_add, neg_add_eq_sub]
    rw [e2, norm_mul, Complex.norm_exp]
  set ℓ := Real.log (M / ‖f c‖) with hℓ
  have hfc0 : 0 < ‖f c‖ := norm_pos_iff.mpr hc
  have hMfc : ‖f c‖ ≤ M := hM c (mem_closedBall_self (by norm_num))
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hfc0]; linarith)
  have hl19 : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
  set A : ℝ := ℓ + N * Real.log 19 + 1 with hAdef
  have hApos : 0 < A := by positivity
  have hRe : ∀ z ∈ ball c (19 / 8), (Φ z - Φ c).re ≤ A := by
    intro z hz
    have h1 := hgz z hz
    have h2 := hgM z (ball_subset_closedBall (ball_subset_ball (by norm_num) hz))
    have h3 : ‖f c‖ * Real.exp ((Φ z - Φ c).re) ≤ M * 19 ^ N := by
      calc ‖f c‖ * Real.exp ((Φ z - Φ c).re)
          ≤ (19 / 8) ^ N * ‖g c‖ * Real.exp ((Φ z - Φ c).re) := by gcongr
        _ = (19 / 8) ^ N * ‖g z‖ := by rw [h1]; ring
        _ ≤ (19 / 8) ^ N * (M * 8 ^ N) := by gcongr
        _ = M * ((19 / 8) * 8) ^ N := by rw [mul_pow]; ring
        _ = M * 19 ^ N := by norm_num
    have h4 : Real.exp ((Φ z - Φ c).re) ≤ M / ‖f c‖ * 19 ^ N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hfc0]
      linarith
    have h5 : (Φ z - Φ c).re ≤ Real.log (M / ‖f c‖ * 19 ^ N) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact h4
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h5
    linarith
  have hBC : ∀ w : ℂ, ‖w‖ ≤ 37 / 16 → ‖Φ (c + w) - Φ c‖ ≤ 74 * A := by
    intro w hw
    have hmem : ∀ u ∈ ball (0 : ℂ) (19 / 8), c + u ∈ ball c (19 / 8) := by
      intro u hu
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [mem_ball_zero_iff] at hu
    have hd : DifferentiableOn ℂ (fun w => Φ (c + w) - Φ c) (ball 0 (19 / 8)) := by
      intro u hu
      have h1 : DifferentiableAt ℂ (fun w => c + w) u := by fun_prop
      exact (((hΦ (c + u) (hmem u hu)).differentiableAt.comp u h1).sub_const _
        ).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => Φ (c + w) - Φ c) (ball 0 (19 / 8)) {z | z.re ≤ A} :=
      fun u hu => hRe (c + u) (hmem u hu)
    have hw' : w ∈ ball (0 : ℂ) (19 / 8) := by rw [mem_ball_zero_iff]; linarith
    have hbc := Complex.borelCaratheodory_zero hApos hd hmaps (by norm_num) hw' (by simp)
    have hden : 1 / 16 ≤ 19 / 8 - ‖w‖ := by linarith
    calc ‖Φ (c + w) - Φ c‖ ≤ 2 * A * ‖w‖ / (19 / 8 - ‖w‖) := hbc
      _ ≤ 2 * A * (37 / 16) / (1 / 16) := by
        apply div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden
      _ = 74 * A := by ring
  have hderivbound : ∀ z ∈ closedBall c (9 / 4), ‖deriv g z / g z‖ ≤ 1184 * A := by
    intro z hz
    have hzc : ‖z - c‖ ≤ 9 / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hball : closedBall z (1 / 16) ⊆ ball c (19 / 8) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm]
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ < 19 / 8 := by linarith
    have hd : DiffContOnCl ℂ (fun w => Φ w - Φ c) (ball z (1 / 16)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z (by norm_num)]
      intro w hw
      exact ((hΦ w (hball hw)).differentiableAt.sub_const _).differentiableWithinAt
    have hC : ∀ w ∈ sphere z (1 / 16), ‖Φ w - Φ c‖ ≤ 74 * A := by
      intro w hw
      have hw' : ‖w - c‖ ≤ 37 / 16 := by
        rw [mem_sphere, dist_eq_norm] at hw
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
          _ ≤ 37 / 16 := by linarith
      have := hBC (w - c) hw'
      rwa [add_sub_cancel] at this
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd hC
    have hder : deriv (fun w => Φ w - Φ c) z = deriv g z / g z := by
      rw [deriv_sub_const]
      exact (hΦ z (hball (mem_closedBall_self (by norm_num)))).deriv
    rw [hder] at h
    calc ‖deriv g z / g z‖ ≤ 74 * A / (1 / 16) := h
      _ = 1184 * A := by ring
  refine ⟨Z, fun ρ hρ => (hZmem ρ).mp hρ, hN, ?_⟩
  intro z hz hfz
  have hzU : z ∈ ball c 3 := hsub1 (closedBall_subset_closedBall (by norm_num) hz)
  have hfeq := hfg z hzU
  have hPz : (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 := fun h =>
    hfz (by rw [hfeq, h, zero_mul])
  have hgz0 : g z ≠ 0 := fun h => hfz (by rw [hfeq, h, mul_zero])
  have hzρ : ∀ ρ ∈ Z, z ≠ ρ := fun ρ hρ hzρ => hfz (hzρ ▸ ((hZmem ρ).mp hρ).2)
  have hev : f =ᶠ[𝓝 z] fun w => (∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) * g w := by
    filter_upwards [isOpen_ball.mem_nhds hzU] with w hw
    exact hfg w hw
  have hlog : logDeriv f z =
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + deriv g z / g z := by
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_mul (f := fun w => ∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ) z hPz hgz0
        (by fun_prop) ((hg z hzU).differentiableAt),
      logDeriv_prod_pow (analyticOrderNatAt f) hzρ, logDeriv_apply]
  rw [hlog, add_sub_cancel_left]
  refine (hderivbound z hz).trans ?_
  have hNl : (N : ℝ) ≤ ℓ / Real.log (20 / 19) := by
    have e : (N : ℝ) = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) := by
      rw [hNdef]
      push_cast
      rfl
    rw [e]
    exact hN
  have h1 : (N : ℝ) * Real.log 19 ≤ ℓ / Real.log (20 / 19) * Real.log 19 :=
    mul_le_mul_of_nonneg_right hNl hl19
  rw [hAdef]
  linarith


theorem zeta_norm_ge (t : ℝ) : 1 / 3 ≤ ‖riemannZeta (2 + t * I)‖ := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + t * I)) := by
    have := (Complex.summable_one_div_nat_cpow (p := 2 + t * I)).mpr hs
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
  have hsq : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    have e1 : (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) =
        fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
      funext n
      push_cast
      ring
    have e2 : (∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) = 1 := by norm_num [Finset.sum_range_succ]
    rw [e2, e1] at h
    exact h
  have hsub : ‖riemannZeta (2 + t * I) - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
    have hb : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ (2 + t * I)‖ ≤
        1 / ((n : ℝ) + 2) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcast : (((n + 1 : ℕ) : ℂ)) + 1 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    exact tsum_of_norm_bounded hsq hb
  have h1 : ‖(1 : ℂ)‖ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := by
    calc ‖(1 : ℂ)‖ = ‖riemannZeta (2 + t * I) - (riemannZeta (2 + t * I) - 1)‖ := by ring_nf
      _ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := norm_sub_le _ _
  rw [norm_one] at h1
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

noncomputable def KA : ℝ := 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 + Z3

theorem KA_ge : 12 ≤ KA := by
  have hZ := Z3_nonneg
  have h1 : 1 ≤ Real.exp (9 / 4) := Real.one_le_exp (by norm_num)
  have h2 : 1 ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
  have h3 : 1 ≤ Real.exp (9 / 4) * (Z3 + 1) := by nlinarith
  have h4 : 1 ≤ Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 := by nlinarith
  unfold KA
  nlinarith

theorem zeta_bound_lin {T : ℝ} (hT : 20 ≤ T) {s : ℂ} (h1 : -1 / 2 ≤ s.re)
    (h3 : |s.im - T| ≤ 4) : ‖riemannZeta s‖ ≤ KA * T := by
  have hZ := Z3_nonneg
  have hT1 : 1 ≤ T := by linarith
  have hpos : 0 ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 := by positivity
  rcases le_or_gt s.re (3 / 2) with h2 | h2
  · have h := zeta_growth_aux hT h1 h2 h3
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
    have he : Real.exp ((3 / 4 - s.re / 2) * Real.log T) ≤ T := by
      calc Real.exp ((3 / 4 - s.re / 2) * Real.log T) ≤ Real.exp (Real.log T) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_nonneg (show 0 ≤ 1 - (3 / 4 - s.re / 2) by linarith) hL0]
        _ = T := Real.exp_log (by linarith)
    calc ‖riemannZeta s‖ ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 *
          Real.exp ((3 / 4 - s.re / 2) * Real.log T) := h
      _ ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 * T := by gcongr
      _ ≤ KA * T := by unfold KA; nlinarith
  · have h := norm_zeta_le_Z3 h2.le
    calc ‖riemannZeta s‖ ≤ Z3 := h
      _ ≤ Z3 * T := by nlinarith
      _ ≤ KA * T := by unfold KA; nlinarith

theorem abs_log_le_four {r : ℝ} (h1 : 1 / 4 ≤ r) (h2 : r ≤ 5) : |Real.log r| ≤ 4 := by
  have hr0 : 0 < r := by linarith
  rw [abs_le]
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hr0
    have hinv : r⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hr0 (by norm_num)]
      linarith
    linarith
  · have := Real.log_le_sub_one_of_pos hr0
    linarith

theorem norm_log_le_aux {w : ℂ} (h1 : 1 / 4 ≤ ‖w‖) (h2 : ‖w‖ ≤ 5) :
    ‖Complex.log w‖ ≤ 4 + Real.pi := by
  calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 4 + Real.pi := by
      rw [Complex.log_re, Complex.log_im]
      exact add_le_add (abs_log_le_four h1 h2) (Complex.abs_arg_le_pi w)

theorem pole_integral_bound {T : ℝ} {ρ : ℂ} (hβ0 : 0 < ρ.re) (hβ1 : ρ.re < 1)
    (hγ : ρ.im ≠ T) (hγT : |ρ.im - T| ≤ 3) :
    ‖∫ x : ℝ in (-1 / 4 : ℝ)..2, 1 / ((x : ℂ) + T * I - ρ)‖ ≤ 2 * (4 + Real.pi) := by
  have him : ∀ x : ℝ, ((x : ℂ) + T * I - ρ).im = T - ρ.im := by intro x; simp
  have hre : ∀ x : ℝ, ((x : ℂ) + T * I - ρ).re = x - ρ.re := by intro x; simp
  have hne : ∀ x : ℝ, (x : ℂ) + T * I - ρ ≠ 0 := by
    intro x h
    have := congrArg Complex.im h
    rw [him, zero_im] at this
    exact hγ (by linarith)
  have hslit : ∀ x : ℝ, (x : ℂ) + T * I - ρ ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    right
    rw [him]
    intro h
    exact hγ (by linarith)
  have hder : ∀ x ∈ uIcc (-1 / 4 : ℝ) 2, HasDerivAt
      (fun x : ℝ => Complex.log ((x : ℂ) + T * I - ρ)) (1 / ((x : ℂ) + T * I - ρ)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℂ => y + T * I - ρ) 1 (x : ℂ) :=
      ((hasDerivAt_id _).add_const _).sub_const _
    exact (h1.clog (hslit x)).comp_ofReal
  have hcont : Continuous fun x : ℝ => 1 / ((x : ℂ) + T * I - ρ) :=
    continuous_const.div (by fun_prop) hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  have hbd : ∀ x : ℝ, (x = 2 ∨ x = -1 / 4) →
      1 / 4 ≤ ‖(x : ℂ) + T * I - ρ‖ ∧ ‖(x : ℂ) + T * I - ρ‖ ≤ 5 := by
    intro x hx
    have hr := abs_re_le_norm ((x : ℂ) + T * I - ρ)
    have hn := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + T * I - ρ)
    rw [hre] at hr hn
    rw [him] at hn
    have hγ' : |T - ρ.im| ≤ 3 := by rw [abs_sub_comm]; exact hγT
    rcases hx with rfl | rfl
    · rw [abs_of_pos (by linarith)] at hr hn
      constructor <;> linarith
    · rw [abs_of_neg (by linarith)] at hr hn
      constructor <;> linarith
  obtain ⟨h21, h22⟩ := hbd 2 (Or.inl rfl)
  obtain ⟨h31, h32⟩ := hbd (-1 / 4) (Or.inr rfl)
  calc ‖Complex.log (((2 : ℝ) : ℂ) + T * I - ρ) - Complex.log (((-1 / 4 : ℝ) : ℂ) + T * I - ρ)‖
      ≤ ‖Complex.log (((2 : ℝ) : ℂ) + T * I - ρ)‖ +
          ‖Complex.log (((-1 / 4 : ℝ) : ℂ) + T * I - ρ)‖ := norm_sub_le _ _
    _ ≤ (4 + Real.pi) + (4 + Real.pi) :=
        add_le_add (norm_log_le_aux h21 h22) (norm_log_le_aux h31 h32)
    _ = 2 * (4 + Real.pi) := by ring

/-! ### Horizontal segment bound for a general weight (adapted from the wiki's `integral_bound`) -/

theorem continuousAt_logDeriv_zeta {s : ℂ} (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have han : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := analyticOn_riemannZeta
  have hs : s ∈ ({1}ᶜ : Set ℂ) := h1
  have hd : ContinuousAt (deriv riemannZeta) s := (han.deriv s hs).continuousAt
  have hz' : ContinuousAt riemannZeta s := (han s hs).continuousAt
  show ContinuousAt (fun s => deriv riemannZeta s / riemannZeta s) s
  exact hd.div hz' hz

theorem integral_bound_gen (G : ℂ → ℂ) {T : ℝ} (hT : 20 ≤ T)
    (hz : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) (Z : Finset ℂ) (m : ℂ → ℕ) (BL Bn Bn1 : ℝ)
    (hGd : ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 2 → |z.im - T| ≤ 3 → DifferentiableAt ℂ G z)
    (hGb : ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 2 → |z.im - T| ≤ 3 → ‖G z‖ ≤ Bn)
    (hG'b : ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 2 → |z.im - T| ≤ 3 → ‖deriv G z‖ ≤ Bn1)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ T ∧ |ρ.im - T| ≤ 3)
    (hE : ∀ x : ℝ, -1 / 4 ≤ x → x ≤ 2 →
      ‖logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)‖ ≤ BL) :
    ‖∫ x : ℝ in (-1 / 4 : ℝ)..2, logDeriv riemannZeta (x + T * I) * G (x + T * I)‖ ≤
      (∑ ρ ∈ Z, (m ρ : ℝ)) * Bn * (2 * (4 + Real.pi)) +
        (BL * Bn + (∑ ρ ∈ Z, (m ρ : ℝ)) * Bn1) * |2 - (-1 / 4 : ℝ)| := by
  have hT0 : 0 < T := by linarith
  have hsne1 : ∀ x : ℝ, (x : ℂ) + T * I ≠ 1 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hsz : ∀ x : ℝ, riemannZeta ((x : ℂ) + T * I) ≠ 0 := fun x h => hz _ h (by simp)
  have hsρ : ∀ x : ℝ, ∀ ρ ∈ Z, (x : ℂ) + T * I - ρ ≠ 0 := by
    intro x ρ hρ h
    have := congrArg Complex.im h
    simp at this
    exact (hZ ρ hρ).2.2.1 (by linarith)
  have hline : ∀ x : ℝ, x ∈ uIcc (-1 / 4 : ℝ) 2 →
      -1 / 4 ≤ ((x : ℂ) + T * I).re ∧ ((x : ℂ) + T * I).re ≤ 2 ∧
        |((x : ℂ) + T * I).im - T| ≤ 3 := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, zero_add]
    refine ⟨hx.1, hx.2, by simp⟩
  have hFc : ContinuousOn (fun x : ℝ =>
      logDeriv riemannZeta (x + T * I) * G (x + T * I)) (uIcc (-1 / 4 : ℝ) 2) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hline x hx
    apply ContinuousAt.continuousWithinAt
    have hc1 : ContinuousAt (fun x : ℝ => logDeriv riemannZeta (x + T * I)) x :=
      (continuousAt_logDeriv_zeta (hsne1 x) (hsz x)).comp
        (f := fun x : ℝ => (x : ℂ) + T * I) (by fun_prop)
    have hc2 : ContinuousAt (fun x : ℝ => G (x + T * I)) x :=
      (hGd _ h1 h2 h3).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + T * I) (by fun_prop)
    exact hc1.mul hc2
  have hmc : ∀ ρ ∈ Z, Continuous fun x : ℝ =>
      ((m ρ : ℂ) * G ρ) * (1 / ((x : ℂ) + T * I - ρ)) :=
    fun ρ hρ => continuous_const.mul (continuous_const.div (by fun_prop) fun x => hsρ x ρ hρ)
  have hmainc : Continuous fun x : ℝ => ∑ ρ ∈ Z,
      ((m ρ : ℂ) * G ρ) * (1 / ((x : ℂ) + T * I - ρ)) :=
    continuous_finsetSum _ hmc
  have hint_main : (∫ x : ℝ in (-1 / 4 : ℝ)..2, ∑ ρ ∈ Z,
      ((m ρ : ℂ) * G ρ) * (1 / ((x : ℂ) + T * I - ρ))) =
      ∑ ρ ∈ Z, ((m ρ : ℂ) * G ρ) *
        ∫ x : ℝ in (-1 / 4 : ℝ)..2, 1 / ((x : ℂ) + T * I - ρ) := by
    rw [intervalIntegral.integral_finsetSum (fun ρ hρ => (hmc ρ hρ).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hsplit : (∫ x : ℝ in (-1 / 4 : ℝ)..2,
      logDeriv riemannZeta (x + T * I) * G (x + T * I)) =
      (∫ x : ℝ in (-1 / 4 : ℝ)..2, ∑ ρ ∈ Z,
        ((m ρ : ℂ) * G ρ) * (1 / ((x : ℂ) + T * I - ρ))) +
      ∫ x : ℝ in (-1 / 4 : ℝ)..2,
        (logDeriv riemannZeta (x + T * I) * G (x + T * I) -
          ∑ ρ ∈ Z, ((m ρ : ℂ) * G ρ) * (1 / ((x : ℂ) + T * I - ρ))) := by
    rw [intervalIntegral.integral_sub (hFc.intervalIntegrable)
      (hmainc.intervalIntegrable _ _)]
    ring
  have hdiff : ∀ ρ ∈ Z, ∀ x : ℝ, -1 / 4 ≤ x → x ≤ 2 →
      ‖G ((x : ℂ) + T * I) - G ρ‖ ≤ Bn1 * ‖(x : ℂ) + T * I - ρ‖ := by
    intro ρ hρ x hx1 hx2
    obtain ⟨h1, h2, _, h4⟩ := hZ ρ hρ
    set s : ℂ := (x : ℂ) + T * I with hs
    have hsre : s.re = x := by simp [hs]
    have hsim : s.im = T := by simp [hs]
    have hseg : ∀ w ∈ segment ℝ ρ s, -1 / 4 ≤ w.re ∧ w.re ≤ 2 ∧ |w.im - T| ≤ 3 := by
      intro w hw
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
      simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
      rw [hsre]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      have e : a * ρ.im + b * s.im - T = a * (ρ.im - T) := by
        rw [hsim]
        linear_combination T * hab
      rw [e, abs_mul, abs_of_nonneg ha]
      nlinarith [abs_nonneg (ρ.im - T)]
    have hd : ∀ w ∈ segment ℝ ρ s, DifferentiableAt ℂ G w := fun w hw =>
      hGd w (hseg w hw).1 (hseg w hw).2.1 (hseg w hw).2.2
    have hb : ∀ w ∈ segment ℝ ρ s, ‖deriv G w‖ ≤ Bn1 := fun w hw =>
      hG'b w (hseg w hw).1 (hseg w hw).2.1 (hseg w hw).2.2
    exact Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_segment ρ s)
      (left_mem_segment ℝ ρ s) (right_mem_segment ℝ ρ s)
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hint_main]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hZ ρ hρ
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hb := hGb ρ (by linarith) (by linarith) h4
    have hp := pole_integral_bound h1 h2 h3 h4
    have hBn0 : 0 ≤ Bn := (norm_nonneg _).trans hb
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hp (norm_nonneg _)
      (mul_nonneg (by positivity) hBn0)
  · refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hx1 : -1 / 4 ≤ x := hx.1.le
    have hx2 : x ≤ 2 := hx.2
    have hid : logDeriv riemannZeta (x + T * I) * G (x + T * I) -
        ∑ ρ ∈ Z, ((m ρ : ℂ) * G ρ) * (1 / ((x : ℂ) + T * I - ρ)) =
        (logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)) *
            G (x + T * I) +
          ∑ ρ ∈ Z, (m ρ : ℂ) * ((G (x + T * I) - G ρ) / ((x : ℂ) + T * I - ρ)) := by
      have h1 : ∑ ρ ∈ Z, (m ρ : ℂ) * ((G (x + T * I) - G ρ) / ((x : ℂ) + T * I - ρ)) =
          (∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)) * G (x + T * I) -
            ∑ ρ ∈ Z, ((m ρ : ℂ) * G ρ) * (1 / ((x : ℂ) + T * I - ρ)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        ring
      rw [h1]
      ring
    rw [hid]
    have hEx := hE x hx1 hx2
    have hBL : 0 ≤ BL := (norm_nonneg _).trans hEx
    have hζx : ‖G ((x : ℂ) + T * I)‖ ≤ Bn :=
      hGb _ (by simpa using hx1) (by simpa using hx2) (by simp)
    have hsum : ‖∑ ρ ∈ Z, (m ρ : ℂ) * ((G (x + T * I) - G ρ) / ((x : ℂ) + T * I - ρ))‖ ≤
        (∑ ρ ∈ Z, (m ρ : ℝ)) * Bn1 := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      rw [norm_mul, Complex.norm_natCast]
      gcongr
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hsρ x ρ hρ))]
      exact hdiff ρ hρ x hx1 hx2
    calc ‖(logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)) *
            G (x + T * I) +
          ∑ ρ ∈ Z, (m ρ : ℂ) * ((G (x + T * I) - G ρ) / ((x : ℂ) + T * I - ρ))‖
        ≤ ‖logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)‖ *
            ‖G (x + T * I)‖ +
          ‖∑ ρ ∈ Z, (m ρ : ℂ) * ((G (x + T * I) - G ρ) / ((x : ℂ) + T * I - ρ))‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ BL * Bn + (∑ ρ ∈ Z, (m ρ : ℝ)) * Bn1 := by gcongr

/-- The weight `x ^ s / s`. -/
noncomputable def wt (X : ℝ) (s : ℂ) : ℂ := Complex.exp ((Real.log X : ℂ) * s) / s

theorem norm_exp_log_mul (X : ℝ) (s : ℂ) :
    ‖Complex.exp ((Real.log X : ℂ) * s)‖ = Real.exp (Real.log X * s.re) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem wt_region_bounds {X : ℝ} (hX : 1 < X) {T : ℝ} (hT : 20 ≤ T) {z : ℂ}
    (h2 : z.re ≤ 2) (h3 : |z.im - T| ≤ 3) :
    DifferentiableAt ℂ (wt X) z ∧ ‖wt X z‖ ≤ 2 * X ^ 2 / T ∧
      ‖deriv (wt X) z‖ ≤ 2 * X ^ 2 * (Real.log X + 1) / T := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hT0 : 0 < T := by linarith
  have him : T / 2 ≤ z.im := by
    have := neg_abs_le (z.im - T)
    linarith
  have hzn : T / 2 ≤ ‖z‖ := him.trans ((le_abs_self _).trans (abs_im_le_norm z))
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hzn
    linarith
  have hexp : ‖Complex.exp ((Real.log X : ℂ) * z)‖ ≤ X ^ 2 := by
    rw [norm_exp_log_mul]
    calc Real.exp (Real.log X * z.re) ≤ Real.exp (Real.log X * 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hL.le)
      _ = X ^ 2 := by
          rw [show Real.log X * 2 = Real.log X + Real.log X by ring, Real.exp_add,
            Real.exp_log (by linarith)]
          ring
  have hd : HasDerivAt (wt X) (Complex.exp ((Real.log X : ℂ) * z) * (Real.log X : ℂ) / z -
      Complex.exp ((Real.log X : ℂ) * z) / z ^ 2) z := by
    have h1 : HasDerivAt (fun s : ℂ => Complex.exp ((Real.log X : ℂ) * s))
        (Complex.exp ((Real.log X : ℂ) * z) * (Real.log X : ℂ)) z := by
      have := ((hasDerivAt_id z).const_mul (Real.log X : ℂ)).cexp
      simpa using this
    have h2 := h1.div (hasDerivAt_id z) hz0
    have e : ((fun s => Complex.exp ((Real.log X : ℂ) * s)) / id) = wt X := by
      funext s; simp [wt]
    rw [e] at h2
    refine h2.congr_deriv ?_
    simp only [id]
    first | (field_simp; ring) | field_simp
  have hX2 : 0 ≤ X ^ 2 := by positivity
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · unfold wt
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz0)]
    calc ‖Complex.exp ((Real.log X : ℂ) * z)‖ ≤ X ^ 2 := hexp
      _ = 2 * X ^ 2 / T * (T / 2) := by field_simp
      _ ≤ 2 * X ^ 2 / T * ‖z‖ := by gcongr
  · rw [hd.deriv]
    have hzn' : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have e1 : ‖Complex.exp ((Real.log X : ℂ) * z) * (Real.log X : ℂ) / z‖ ≤
        X ^ 2 * Real.log X / (T / 2) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
      calc ‖Complex.exp ((Real.log X : ℂ) * z)‖ * Real.log X / ‖z‖
          ≤ X ^ 2 * Real.log X / ‖z‖ := by gcongr
        _ ≤ X ^ 2 * Real.log X / (T / 2) := by gcongr
    have e2 : ‖Complex.exp ((Real.log X : ℂ) * z) / z ^ 2‖ ≤ X ^ 2 / (T / 2) ^ 2 := by
      rw [norm_div, norm_pow]
      calc ‖Complex.exp ((Real.log X : ℂ) * z)‖ / ‖z‖ ^ 2 ≤ X ^ 2 / ‖z‖ ^ 2 := by gcongr
        _ ≤ X ^ 2 / (T / 2) ^ 2 := by gcongr
    have e3 : X ^ 2 / (T / 2) ^ 2 ≤ 2 * X ^ 2 / T := by
      rw [div_le_div_iff₀ (by positivity) hT0]
      nlinarith [mul_nonneg (mul_nonneg hX2 hT0.le) (show (0:ℝ) ≤ T / 2 - 1 by linarith)]
    calc _ ≤ ‖Complex.exp ((Real.log X : ℂ) * z) * (Real.log X : ℂ) / z‖ +
          ‖Complex.exp ((Real.log X : ℂ) * z) / z ^ 2‖ := norm_sub_le _ _
      _ ≤ X ^ 2 * Real.log X / (T / 2) + 2 * X ^ 2 / T := add_le_add e1 (e2.trans e3)
      _ = 2 * X ^ 2 * (Real.log X + 1) / T := by first | (field_simp; ring) | field_simp

/-- The middle horizontal segment: `O(log T / T)` at every height `T ≥ 20` free of zero
ordinates. -/
theorem middle_bound {X : ℝ} (hX : 1 < X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 20 ≤ T →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) →
    ‖∫ x : ℝ in (-1 / 4 : ℝ)..2,
        logDeriv riemannZeta (x + T * I) * wt X (x + T * I)‖ ≤ C * Real.log T / T := by
  have hKA := KA_ge
  have hl2019 : 0 < Real.log (20 / 19) := Real.log_pos (by norm_num)
  set q : ℝ := 1 / Real.log (20 / 19) with hq
  have hq0 : 0 < q := by positivity
  have hl19 : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
  have hL : 0 < Real.log X := Real.log_pos hX
  set Dn : ℝ := 2 * X ^ 2 with hDn
  set Dn1 : ℝ := 2 * X ^ 2 * (Real.log X + 1) with hDn1
  have hDn0 : 0 ≤ Dn := by positivity
  have hDn10 : 0 ≤ Dn1 := by positivity
  set α : ℝ := q * (2 * (4 + Real.pi) * Dn + 9 / 4 * Dn1) +
    9 / 4 * 1184 * Dn * (1 + q * Real.log 19) with hα
  set β : ℝ := 9 / 4 * 1184 * Dn with hβ
  set a : ℝ := Real.log (3 * KA) with ha
  have hα0 : 0 ≤ α := by positivity
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have hβ0 : 0 ≤ β := by positivity
  refine ⟨α + α * a + β, by positivity, fun T hT hz => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  set c : ℂ := 2 + T * I with hc
  have hball : DifferentiableOn ℂ riemannZeta (ball c 3) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [mem_ball, dist_eq_norm, h] at hz
      have h1 := abs_im_le_norm (1 - c)
      have e : (1 - c).im = -T := by rw [hc]; simp
      rw [e, abs_neg, abs_of_pos hT0] at h1
      linarith
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  have hcn : 1 / 3 ≤ ‖riemannZeta c‖ := zeta_norm_ge T
  have hc0 : riemannZeta c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcn
    norm_num at hcn
  have hM : ∀ z ∈ closedBall c (5 / 2), ‖riemannZeta z‖ ≤ KA * T := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := abs_re_le_norm (z - c)
    have h2 := abs_im_le_norm (z - c)
    have e1 : (z - c).re = z.re - 2 := by rw [hc]; simp
    have e2 : (z - c).im = z.im - T := by rw [hc]; simp
    rw [e1] at h1
    rw [e2] at h2
    exact zeta_bound_lin hT (by linarith [neg_abs_le (z.re - 2)]) (by linarith)
  have hM1 : 1 ≤ KA * T := by nlinarith
  obtain ⟨Z, hZ, hN, hLd⟩ := landau hball hc0 hM1 hM
  set ℓ := Real.log (KA * T / ‖riemannZeta c‖) with hℓ
  have hcn0 : 0 < ‖riemannZeta c‖ := by linarith
  have hℓa : ℓ ≤ a + Real.log T := by
    rw [hℓ, ha, ← Real.log_mul (by positivity) hT0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hcn0]
    nlinarith
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    apply Real.log_nonneg
    rw [le_div_iff₀ hcn0, one_mul]
    exact hM c (mem_closedBall_self (by norm_num))
  have hZprop : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ T ∧ |ρ.im - T| ≤ 3 := by
    intro ρ hρ
    obtain ⟨hρb, hρ0⟩ := hZ ρ hρ
    rw [mem_closedBall, dist_eq_norm] at hρb
    have h2 := abs_im_le_norm (ρ - c)
    have e2 : (ρ - c).im = ρ.im - T := by rw [hc]; simp
    rw [e2] at h2
    have himpos : 0 < ρ.im := by linarith [neg_abs_le (ρ.im - T)]
    refine ⟨zero_re_pos hρ0 himpos.ne', ?_, hz ρ hρ0, by linarith⟩
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ0
  set BL : ℝ := 1184 * (ℓ + ℓ / Real.log (20 / 19) * Real.log 19 + 1) with hBL
  have hE : ∀ x : ℝ, -1 / 4 ≤ x → x ≤ 2 →
      ‖logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z,
        (analyticOrderNatAt riemannZeta ρ : ℂ) / ((x : ℂ) + T * I - ρ)‖ ≤ BL := by
    intro x hx1 hx2
    have hmem : (x : ℂ) + T * I ∈ closedBall c (9 / 4) := by
      rw [mem_closedBall, dist_eq_norm]
      have e : (x : ℂ) + T * I - c = ((x - 2 : ℝ) : ℂ) := by rw [hc]; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    exact hLd _ hmem (fun h => hz _ h (by simp))
  have hb := integral_bound_gen (wt X) hT hz Z (analyticOrderNatAt riemannZeta) BL (Dn / T)
    (Dn1 / T)
    (fun z _ h2 h3 => (wt_region_bounds hX hT h2 h3).1)
    (fun z _ h2 h3 => by rw [hDn]; exact (wt_region_bounds hX hT h2 h3).2.1)
    (fun z _ h2 h3 => by rw [hDn1]; exact (wt_region_bounds hX hT h2 h3).2.2) hZprop hE
  set N : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hNq : N ≤ ℓ * q := by
    rw [hq, ← div_eq_mul_one_div]
    exact hN
  rw [show |2 - (-1 / 4 : ℝ)| = 9 / 4 by norm_num] at hb
  have hT1 : 0 < 1 / T := by positivity
  calc _ ≤ N * (Dn / T) * (2 * (4 + Real.pi)) +
        (BL * (Dn / T) + N * (Dn1 / T)) * (9 / 4) := hb
    _ = (1 / T) * (N * (2 * (4 + Real.pi) * Dn + 9 / 4 * Dn1) + 9 / 4 * BL * Dn) := by
        field_simp
        ring
    _ ≤ (1 / T) * (ℓ * q * (2 * (4 + Real.pi) * Dn + 9 / 4 * Dn1) +
          9 / 4 * BL * Dn) := by gcongr
    _ = (1 / T) * (ℓ * α + β) := by
        rw [hBL, hα, hβ, hq]
        ring
    _ ≤ (1 / T) * ((a + Real.log T) * α + β) := by gcongr
    _ ≤ (1 / T) * ((α + α * a + β) * Real.log T) := by
        gcongr
        nlinarith [mul_nonneg hα0 ha0]
    _ = (α + α * a + β) * Real.log T / T := by field_simp

end LandauPart

section DigammaPart

open Complex Filter Topology Asymptotics

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c6d002492554e5c834d62927952dffaa9b6a3b51/proofs/arxiv-2509.07792.R1.H1.R1.H2.lean#L7-L358 (via LTS Wiki)
noncomputable def dgterm (w : ℂ) : ℂ := Complex.log (w + 1) - Complex.log w - 1 / w

noncomputable def Rdg (s : ℂ) : ℂ := ∑' j : ℕ, dgterm (s + j)

noncomputable def Ddg (s : ℂ) : ℂ := Complex.digamma s - Complex.log s - Rdg s

theorem re_add_nat {s : ℂ} (j : ℕ) : (s + j).re = s.re + j := by simp

theorem re_pos_add_nat {s : ℂ} (hs : 0 < s.re) (j : ℕ) : 0 < (s + j).re := by
  rw [re_add_nat]
  positivity

theorem ne_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -m := by
  intro h
  have := congrArg Complex.re h
  simp only [neg_re, natCast_re] at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem log_add_one_sub_log {w : ℂ} (hw : 0 < w.re) :
    Complex.log (w + 1) - Complex.log w = Complex.log (1 + 1 / w) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw1 : 0 < (w + 1).re := by simp; linarith
  have hw10 : w + 1 ≠ 0 := fun h => by simp [h] at hw1
  have h1 : |arg (w + 1)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1)
  have h2 : |arg w| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have key : Complex.exp (Complex.log (w + 1) - Complex.log w) = 1 + 1 / w := by
    rw [Complex.exp_sub, Complex.exp_log hw10, Complex.exp_log hw0]
    field_simp
  rw [← key, Complex.log_exp]
  · rw [sub_im, log_im, log_im]
    have := abs_lt.mp h1
    have := abs_lt.mp h2
    linarith
  · rw [sub_im, log_im, log_im]
    have := abs_lt.mp h1
    have := abs_lt.mp h2
    linarith

theorem norm_term_le {w : ℂ} (hw : 0 < w.re) (h2 : 2 ≤ ‖w‖) : ‖dgterm w‖ ≤ 1 / ‖w‖ ^ 2 := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hz : ‖1 / w‖ = 1 / ‖w‖ := by rw [norm_div, norm_one]
  have hz2 : ‖1 / w‖ ≤ 1 / 2 := by
    rw [hz]
    rw [div_le_div_iff₀ hw0 (by norm_num)]
    linarith
  have hlt : ‖1 / w‖ < 1 := by linarith
  have hb := Complex.norm_log_one_add_sub_self_le hlt
  have hinv : (1 - ‖1 / w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have ht : dgterm w = Complex.log (1 + 1 / w) - 1 / w := by
    unfold dgterm
    rw [log_add_one_sub_log hw]
  rw [ht]
  calc ‖Complex.log (1 + 1 / w) - 1 / w‖ ≤ ‖1 / w‖ ^ 2 * (1 - ‖1 / w‖)⁻¹ / 2 := hb
    _ ≤ ‖1 / w‖ ^ 2 * 2 / 2 := by gcongr
    _ = 1 / ‖w‖ ^ 2 := by rw [hz]; ring

theorem differentiableAt_term {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ dgterm w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw1 : 0 < (w + 1).re := by simp; linarith
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z + 1)) w :=
    (differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hw1))).comp w
      (differentiableAt_id.add_const 1)
  have h2 : DifferentiableAt ℂ Complex.log w :=
    differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hw))
  have h3 : DifferentiableAt ℂ (fun z : ℂ => 1 / z) w :=
    (differentiableAt_const _).div differentiableAt_id hw0
  exact (h1.sub h2).sub h3

theorem norm_add_nat_sq {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    ‖s‖ ^ 2 + (j : ℝ) ^ 2 ≤ ‖s + j‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem nat_le_norm_add {s : ℂ} (hs : 0 < s.re) (j : ℕ) : (j : ℝ) ≤ ‖s + j‖ := by
  have h := re_le_norm (s + j)
  rw [re_add_nat] at h
  linarith

theorem summable_term {s : ℂ} (hs : 0 < s.re) : Summable fun j : ℕ => dgterm (s + j) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ => 1 / (j : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hn := nat_le_norm_add hs j
  have hb := norm_term_le (re_pos_add_nat hs j) (hj2.trans hn)
  refine hb.trans ?_
  gcongr

theorem R_eq {s : ℂ} (hs : 0 < s.re) : Rdg s = dgterm s + Rdg (s + 1) := by
  unfold Rdg
  rw [(summable_term hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  refine tsum_congr fun j => ?_
  ring_nf

theorem summable_inv_sq_add_two : Summable fun j : ℕ => 1 / ((j : ℝ) + 2) ^ 2 := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow (p := 2) |>.mpr (by norm_num))
  refine h.congr fun j => ?_
  push_cast
  ring

theorem differentiableOn_R : DifferentiableOn ℂ Rdg {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have htail : DifferentiableOn ℂ (fun s => ∑' j : ℕ, dgterm (s + ((j + 2 : ℕ) : ℂ)))
      {s : ℂ | 0 < s.re} := by
    refine differentiableOn_tsum_of_summable_norm summable_inv_sq_add_two ?_ hU ?_
    · intro j s hs
      exact (differentiableAt_term (re_pos_add_nat hs (j + 2))).comp s
        (differentiableAt_id.add_const _) |>.differentiableWithinAt
    · intro j s hs
      have hs' : 0 < s.re := hs
      have hn := nat_le_norm_add hs' (j + 2)
      push_cast at hn
      have h2 : (2 : ℝ) ≤ ‖s + ((j + 2 : ℕ) : ℂ)‖ := by
        push_cast
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      have hb := norm_term_le (re_pos_add_nat hs' (j + 2)) h2
      refine hb.trans ?_
      have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      push_cast at hb ⊢
      gcongr
  have heq : Set.EqOn Rdg (fun s => dgterm s + dgterm (s + 1) + ∑' j : ℕ, dgterm (s + ((j + 2 : ℕ) : ℂ)))
      {s : ℂ | 0 < s.re} := by
    intro s hs
    unfold Rdg
    rw [← (summable_term hs).sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  refine DifferentiableOn.congr ?_ heq
  refine DifferentiableOn.add (DifferentiableOn.add ?_ ?_) htail
  · intro s hs
    exact (differentiableAt_term hs).differentiableWithinAt
  · intro s hs
    have hs' : 0 < (s + 1).re := by simp; linarith [show 0 < s.re from hs]
    exact ((differentiableAt_term hs').comp s (differentiableAt_id.add_const _)).differentiableWithinAt

theorem differentiableOn_digamma : DifferentiableOn ℂ Complex.digamma {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s (ne_neg_nat_of_re_pos hs)).differentiableWithinAt
  have hdG := hG.deriv hU
  rw [Complex.digamma_def]
  intro s hs
  have : logDeriv Complex.Gamma = fun s => deriv Complex.Gamma s / Complex.Gamma s := by
    funext s
    rw [logDeriv_apply]
  rw [this]
  exact (hdG s hs).div (hG s hs) (Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos hs))

theorem differentiableOn_D : DifferentiableOn ℂ Ddg {s : ℂ | 0 < s.re} := by
  refine (differentiableOn_digamma.sub ?_).sub differentiableOn_R
  intro s hs
  exact (differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hs))).differentiableWithinAt

theorem D_add_one {s : ℂ} (hs : 0 < s.re) : Ddg (s + 1) = Ddg s := by
  have hR := R_eq hs
  have hψ := Complex.digamma_apply_add_one s (ne_neg_nat_of_re_pos hs)
  unfold Ddg
  rw [hψ, hR]
  unfold dgterm
  rw [one_div]
  ring

theorem D_add_nat {s : ℂ} (hs : 0 < s.re) (n : ℕ) : Ddg (s + n) = Ddg s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (s + n).re := re_pos_add_nat hs n
    rw [Nat.cast_succ, ← add_assoc, D_add_one h, ih]

theorem digamma_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  have hxc : ∀ m : ℕ, (x : ℂ) ≠ -m := ne_neg_nat_of_re_pos (by simpa using hx)
  have hxr : ∀ m : ℕ, x ≠ -m := by
    intro m h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ hxc).hasDerivAt
  have h1 := hd.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (Real.Gamma y : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    (Real.differentiableAt_Gamma hxr).hasDerivAt.ofReal_comp
  have h3 : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => (Real.Gamma y : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [h3] at h1
  have h4 := h1.unique h2
  rw [Complex.digamma_def, logDeriv_apply, h4, Complex.Gamma_ofReal]
  push_cast
  rfl

theorem real_digamma_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ deriv Real.Gamma x / Real.Gamma x ∧
      deriv Real.Gamma x / Real.Gamma x ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hxr : ∀ m : ℕ, x ≠ -m := by
    intro m h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hΓ := (Real.differentiableAt_Gamma hxr).hasDerivAt
  have hΓpos := Real.Gamma_pos_of_pos hx0
  have hΓ1 := Real.Gamma_pos_of_pos hx1
  have hf : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma x / Real.Gamma x) x :=
    hΓ.log hΓpos.ne'
  have hconv := Real.convexOn_log_Gamma
  have hup := hconv.deriv_le_slope (x := x) (y := x + 1) hx0 (show (0 : ℝ) < x + 1 by linarith)
    (by linarith) hf.differentiableAt
  have hlo := hconv.slope_le_deriv (x := x - 1) (y := x) hx1 hx0 (by linarith)
    hf.differentiableAt
  have e1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx0.ne'
  have e2 : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
    have := Real.Gamma_add_one (s := x - 1) hx1.ne'
    rwa [sub_add_cancel] at this
  have hs1 : slope (Real.log ∘ Real.Gamma) x (x + 1) = Real.log x := by
    rw [slope_def_field]
    simp only [Function.comp_apply]
    rw [e1, Real.log_mul hx0.ne' hΓpos.ne']
    ring
  have hs2 : slope (Real.log ∘ Real.Gamma) (x - 1) x = Real.log (x - 1) := by
    rw [slope_def_field]
    simp only [Function.comp_apply]
    rw [e2, Real.log_mul hx1.ne' hΓ1.ne']
    ring
  rw [hs1, hf.deriv] at hup
  rw [hs2, hf.deriv] at hlo
  exact ⟨hlo, hup⟩

theorem norm_digamma_sub_log_real {a : ℝ} (ha : 2 ≤ a) :
    ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ)‖ ≤ 1 / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  obtain ⟨hlo, hup⟩ := real_digamma_bounds (show 1 < a by linarith)
  rw [digamma_ofReal ha0, ← Complex.ofReal_log ha0.le, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  have hl : Real.log a - Real.log (a - 1) ≤ 1 / (a - 1) := by
    rw [← Real.log_div ha0.ne' ha1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha0 ha1)
    have e : a / (a - 1) - 1 = 1 / (a - 1) := by
      field_simp
      ring
    linarith
  have hpos : 0 < 1 / (a - 1) := div_pos one_pos ha1
  constructor <;> linarith

theorem hasSum_telescope {a : ℝ} (ha : 2 ≤ a) :
    HasSum (fun j : ℕ => 2 * (1 / (a + j - 1) - 1 / (a + j))) (2 / (a - 1)) := by
  have hnn : ∀ j : ℕ, 0 ≤ 1 / (a + j - 1) - 1 / (a + j) := by
    intro j
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h : HasSum (fun j : ℕ => 1 / (a + j - 1) - 1 / (a + j)) (1 / (a - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hf : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / (a + i - 1) - 1 / (a + i)) =
        1 / (a - 1) - 1 / (a + n - 1) := by
      intro n
      have := Finset.sum_range_sub' (fun i : ℕ => 1 / (a + i - 1)) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring_nf
    have ht : Tendsto (fun n : ℕ => 1 / (a + n - 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have e : (fun n : ℕ => a + (n : ℝ) - 1) = fun n : ℕ => (n : ℝ) + (a - 1) := by
        funext n
        ring
      rw [e]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := 1 / (a - 1))).sub ht
    rw [sub_zero] at this
    exact this.congr fun n => (hf n).symm
  have e : (2 : ℝ) / (a - 1) = 2 * (1 / (a - 1)) := by ring
  rw [e]
  exact h.mul_left 2

theorem norm_R_le {s : ℂ} (hs : 0 < s.re) (h2 : 2 ≤ ‖s‖) : ‖Rdg s‖ ≤ 2 / (‖s‖ - 1) := by
  unfold Rdg
  refine tsum_of_norm_bounded (hasSum_telescope h2) fun j => ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hsq := norm_add_nat_sq hs j
  have hn0 := norm_nonneg (s + (j : ℂ))
  have hn2 : 2 ≤ ‖s + j‖ := by nlinarith
  have hb := norm_term_le (re_pos_add_nat hs j) hn2
  refine hb.trans ?_
  have hpos2 : 0 < ‖s‖ ^ 2 + (j : ℝ) ^ 2 := by positivity
  have hapos : 0 < ‖s‖ + j - 1 := by linarith
  have hapos' : 0 < ‖s‖ + j := by linarith
  calc 1 / ‖s + j‖ ^ 2 ≤ 1 / (‖s‖ ^ 2 + (j : ℝ) ^ 2) := one_div_le_one_div_of_le hpos2 hsq
    _ ≤ 2 * (1 / (‖s‖ + j - 1) - 1 / (‖s‖ + j)) := by
      have e : 1 / (‖s‖ + j - 1) - 1 / (‖s‖ + j) = 1 / ((‖s‖ + j - 1) * (‖s‖ + j)) := by
        field_simp
        ring
      rw [e, mul_one_div, div_le_div_iff₀ hpos2 (mul_pos hapos hapos')]
      nlinarith [sq_nonneg (‖s‖ - (j : ℝ))]

theorem norm_D_real_le {a : ℝ} (ha : 2 ≤ a) : ‖Ddg (a : ℂ)‖ ≤ 3 / (a - 1) := by
  have hre : 0 < ((a : ℝ) : ℂ).re := by simp; linarith
  have hnorm : ‖((a : ℝ) : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 := norm_digamma_sub_log_real ha
  have h2 := norm_R_le hre (by rw [hnorm]; exact ha)
  rw [hnorm] at h2
  unfold Ddg
  calc ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ) - Rdg (a : ℂ)‖
      ≤ ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ)‖ + ‖Rdg (a : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 / (a - 1) + 2 / (a - 1) := add_le_add h1 h2
    _ = 3 / (a - 1) := by ring

theorem D_eq_zero_real {x : ℝ} (hx : 0 < x) : Ddg (x : ℂ) = 0 := by
  have hb : ∀ n : ℕ, 2 ≤ n → ‖Ddg (x : ℂ)‖ ≤ 3 / (x + n - 1) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : Ddg (x : ℂ) = Ddg ((x + n : ℝ) : ℂ) := by
      push_cast
      exact (D_add_nat (by simpa using hx) n).symm
    rw [hD]
    exact norm_D_real_le (by linarith)
  have ht : Tendsto (fun n : ℕ => 3 / (x + n - 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have e : (fun n : ℕ => x + (n : ℝ) - 1) = fun n : ℕ => (n : ℝ) + (x - 1) := by
      funext n
      ring
    rw [e]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hle : ‖Ddg (x : ℂ)‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨2, hb⟩)
  exact norm_le_zero_iff.mp hle

theorem D_eq_zero {s : ℂ} (hs : 0 < s.re) : Ddg s = 0 := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ Ddg {s : ℂ | 0 < s.re} := differentiableOn_D.analyticOnNhd hU
  have hP : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), Ddg z = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine ht.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    exact D_eq_zero_real ht
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hP h1 hfreq hs
  simpa using this


end DigammaPart

/-! ### Left of the critical strip: bounds from the functional equation (new) -/

section LeftPart

open Complex Filter Topology Set

theorem norm_sin_sq (a b : ℝ) :
    ‖Complex.sin (a + b * I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  linear_combination (Real.sin a) ^ 2 * h1 + (Real.sinh b) ^ 2 * h2

theorem norm_cos_sq (a b : ℝ) :
    ‖Complex.cos (a + b * I)‖ ^ 2 = Real.cos a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  linear_combination (Real.cos a) ^ 2 * h1 + (Real.sinh b) ^ 2 * h2

theorem tan_bound {a b : ℝ} (h : 1 ≤ |b| ∨ Real.sin a = 0) :
    Complex.cos (a + b * I) ≠ 0 ∧
      ‖Complex.sin (a + b * I) / Complex.cos (a + b * I)‖ ≤ 2 := by
  have hs := norm_sin_sq a b
  have hc := norm_cos_sq a b
  have hsa := Real.sin_sq_add_cos_sq a
  have key : ‖Complex.sin (a + b * I)‖ ^ 2 ≤ 4 * ‖Complex.cos (a + b * I)‖ ^ 2 ∧
      0 < ‖Complex.cos (a + b * I)‖ ^ 2 := by
    rcases h with h | h
    · have hsh : 1 ≤ Real.sinh b ^ 2 := by
        have h1 : |b| ≤ |Real.sinh b| := by
          rw [Real.abs_sinh]
          exact Real.self_le_sinh_iff.mpr (abs_nonneg b)
        have h2 : 1 ≤ |Real.sinh b| := h.trans h1
        nlinarith [sq_abs (Real.sinh b), abs_nonneg (Real.sinh b)]
      constructor
      · rw [hs, hc]
        nlinarith [sq_nonneg (Real.sin a), sq_nonneg (Real.cos a)]
      · rw [hc]
        nlinarith [sq_nonneg (Real.cos a)]
    · constructor
      · rw [hs, hc, h]
        nlinarith [sq_nonneg (Real.sinh b)]
      · rw [hc]
        have : Real.cos a ^ 2 = 1 := by rw [h] at hsa; linarith
        nlinarith [sq_nonneg (Real.sinh b)]
  have hc0 : Complex.cos (a + b * I) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at key
    norm_num at key
  refine ⟨hc0, ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hc0)]
  have hsn := norm_nonneg (Complex.sin (a + b * I))
  have hcn := norm_nonneg (Complex.cos (a + b * I))
  nlinarith [key.1]

theorem norm_clog_le {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖Complex.log w‖ ≤ Real.log ‖w‖ + Real.pi := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hw)]
  have := Complex.abs_arg_le_pi w
  linarith

theorem norm_digamma_le {w : ℂ} (hre : 0 < w.re) (h2 : 2 ≤ ‖w‖) :
    ‖Complex.digamma w‖ ≤ Real.log ‖w‖ + Real.pi + 2 := by
  have hD := D_eq_zero hre
  unfold Ddg at hD
  have e : Complex.digamma w = Complex.log w + Rdg w := by linear_combination hD
  rw [e]
  have hR := norm_R_le hre h2
  have hR' : ‖Rdg w‖ ≤ 2 := by
    refine hR.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc ‖Complex.log w + Rdg w‖ ≤ ‖Complex.log w‖ + ‖Rdg w‖ := norm_add_le _ _
    _ ≤ (Real.log ‖w‖ + Real.pi) + 2 := add_le_add (norm_clog_le (by linarith)) hR'
    _ = Real.log ‖w‖ + Real.pi + 2 := by ring

noncomputable def C0 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 : ℂ) n‖

theorem norm_logDeriv_zeta_right {w : ℂ} (hw : 5 / 4 ≤ w.re) : ‖logDeriv riemannZeta w‖ ≤ C0 := by
  have hs : 1 < w.re := by linarith
  have hsum : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hle : ∀ n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w n‖ ≤
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 : ℂ) n‖ :=
    fun n => LSeries.norm_term_le_of_re_le_re _ (by simpa using hw) n
  have hsw : Summable fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w n‖ :=
    hsum.norm.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have e : logDeriv riemannZeta w = -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply]
    ring
  rw [e, norm_neg]
  calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w‖
      ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w n‖ :=
        norm_tsum_le_tsum_norm hsw
    _ ≤ C0 := hsw.tsum_le_tsum hle hsum.norm

theorem C0_nonneg : 0 ≤ C0 := tsum_nonneg fun _ => norm_nonneg _

/-- `ζ'/ζ` grows at most logarithmically to the left of the strip, away from the trivial zeros. -/
theorem logDeriv_left_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, s.re ≤ -1 / 4 →
    (2 ≤ |s.im| ∨ ∃ K : ℕ, s.re = -(2 * K + 1)) →
    ‖logDeriv riemannZeta s‖ ≤ A + Real.log (‖s‖ + 1) := by
  refine ⟨10 + 3 * Real.pi + C0, by have := C0_nonneg; positivity, fun s hre hcase => ?_⟩
  set w : ℂ := 1 - s with hw
  have hwre : w.re = 1 - s.re := by simp [hw]
  have hwim : w.im = -s.im := by simp [hw]
  have hw1 : 1 < w.re := by rw [hwre]; linarith
  have hw54 : 5 / 4 ≤ w.re := by rw [hwre]; linarith
  have hwn2 : 2 ≤ ‖w‖ := by
    rcases hcase with h | ⟨K, hK⟩
    · calc (2 : ℝ) ≤ |s.im| := h
        _ = |w.im| := by rw [hwim, abs_neg]
        _ ≤ ‖w‖ := abs_im_le_norm w
    · calc (2 : ℝ) ≤ w.re := by
            rw [hwre, hK]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
        _ ≤ |w.re| := le_abs_self _
        _ ≤ ‖w‖ := abs_re_le_norm w
  have hz : (Real.pi : ℂ) * w / 2 = ((Real.pi * w.re / 2 : ℝ) : ℂ) + ((Real.pi * w.im / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have htan := tan_bound (a := Real.pi * w.re / 2) (b := Real.pi * w.im / 2) (by
    rcases hcase with h | ⟨K, hK⟩
    · left
      rw [hwim, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_two]
      have := Real.pi_gt_three
      nlinarith
    · right
      rw [hwre, hK]
      have : Real.pi * (1 - -(2 * (K : ℝ) + 1)) / 2 = ((K + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [this, Real.sin_nat_mul_pi])
  rw [← hz] at htan
  have hs : s = 1 - w := by rw [hw]; ring
  rw [hs, logDeriv_zeta_one_sub hw1 htan.1]
  have h2pi : ‖Complex.log (2 * Real.pi)‖ ≤ 8 := by
    have e : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by nlinarith [Real.pi_gt_three]))]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity)
    have := Real.pi_lt_four
    linarith
  have hdg := norm_digamma_le (by linarith) hwn2
  have hlz := norm_logDeriv_zeta_right hw54
  have htan2 : ‖((Real.pi : ℂ) / 2) * (Complex.sin (Real.pi * w / 2) / Complex.cos (Real.pi * w / 2))‖
      ≤ 2 * Real.pi := by
    rw [norm_mul]
    have e : ‖(Real.pi : ℂ) / 2‖ = Real.pi / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    rw [e]
    have := htan.2
    nlinarith [Real.pi_pos]
  have hwlog : Real.log ‖w‖ ≤ Real.log (‖1 - w‖ + 1) := by
    apply Real.log_le_log (by linarith)
    have : ‖w‖ ≤ ‖1 - w‖ + 1 := by
      calc ‖w‖ = ‖1 - (1 - w)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖1 - w‖ := norm_sub_le _ _
        _ = ‖1 - w‖ + 1 := by rw [norm_one]; ring
    exact this
  calc ‖Complex.log (2 * Real.pi) - Complex.digamma w +
        (Real.pi / 2) * (Complex.sin (Real.pi * w / 2) / Complex.cos (Real.pi * w / 2)) -
        logDeriv riemannZeta w‖
      ≤ ‖Complex.log (2 * Real.pi)‖ + ‖Complex.digamma w‖ +
        ‖(Real.pi / 2) * (Complex.sin (Real.pi * w / 2) / Complex.cos (Real.pi * w / 2))‖ +
        ‖logDeriv riemannZeta w‖ := by
        have t1 := norm_sub_le (Complex.log (2 * Real.pi) - Complex.digamma w +
          (Real.pi / 2) * (Complex.sin (Real.pi * w / 2) / Complex.cos (Real.pi * w / 2)))
          (logDeriv riemannZeta w)
        have t2 := norm_add_le (Complex.log (2 * Real.pi) - Complex.digamma w)
          ((Real.pi / 2) * (Complex.sin (Real.pi * w / 2) / Complex.cos (Real.pi * w / 2)))
        have t3 := norm_sub_le (Complex.log (2 * (Real.pi : ℂ))) (Complex.digamma w)
        linarith
    _ ≤ 8 + (Real.log ‖w‖ + Real.pi + 2) + 2 * Real.pi + C0 := by gcongr
    _ ≤ 10 + 3 * Real.pi + C0 + Real.log (‖1 - w‖ + 1) := by linarith

theorem log_add_le {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) : Real.log (a + b) ≤ Real.log a + b := by
  have ha0 : 0 < a := by linarith
  have h1 : a + b = a * (1 + b / a) := by field_simp
  rw [h1, Real.log_mul ha0.ne' (by positivity)]
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + b / a by positivity)
  have h3 : b / a ≤ b := div_le_self hb ha
  linarith

theorem norm_wt_eq (X : ℝ) (s : ℂ) : ‖wt X s‖ = Real.exp (Real.log X * s.re) / ‖s‖ := by
  unfold wt
  rw [norm_div, norm_exp_log_mul]

/-- Left part of a horizontal side: `O(log T / T)`, uniformly in the left end. -/
theorem left_horizontal_bound {X : ℝ} (hX : 1 < X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 20 ≤ T →
    ∀ U : ℝ, 1 / 4 ≤ U →
    ‖∫ x : ℝ in (-U)..(-1 / 4), logDeriv riemannZeta (x + T * I) * wt X (x + T * I)‖ ≤
      C * Real.log T / T := by
  obtain ⟨A, hA0, hA⟩ := logDeriv_left_bound
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  refine ⟨(A + 2 + 1 / 4) / L + 1 / L ^ 2, by positivity, fun T hT U hU => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogT1 : Real.log (T + 1) ≤ 2 * Real.log T := by
    rw [← Real.log_rpow hT0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  set B := A + 2 * Real.log T with hB
  have hB0 : 0 ≤ B := by positivity
  set g : ℝ → ℝ := fun x => (B - x) * Real.exp (L * x) / T with hg
  set G : ℝ → ℝ := fun x => Real.exp (L * x) * ((B - x) / L + 1 / L ^ 2) / T with hG
  have hGd : ∀ x, HasDerivAt G (g x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (L * x)) (Real.exp (L * x) * L) x := by
      have := ((hasDerivAt_id x).const_mul L).exp
      simpa [mul_comm] using this
    have h2 : HasDerivAt (fun x : ℝ => (B - x) / L + 1 / L ^ 2) (-1 / L) x := by
      have := ((hasDerivAt_id x).const_sub B).div_const L
      simpa using this.add_const (1 / L ^ 2)
    have := (h1.mul h2).div_const T
    refine this.congr_deriv ?_
    simp only [hg]
    field_simp
    ring
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  have hpt : ∀ x ∈ Set.Ioc (-U) (-1 / 4),
      ‖logDeriv riemannZeta (x + T * I) * wt X (x + T * I)‖ ≤ g x := by
    intro x hx
    have hx0 : x ≤ -1 / 4 := hx.2
    set s : ℂ := (x : ℂ) + T * I with hs
    have hsre : s.re = x := by simp [hs]
    have hsim : s.im = T := by simp [hs]
    have hsn : T ≤ ‖s‖ := by
      have := abs_im_le_norm s
      rw [hsim, abs_of_pos hT0] at this
      exact this
    have hsn2 : ‖s‖ ≤ -x + T := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = -x + T := by rw [hsre, hsim, abs_of_neg (by linarith), abs_of_pos hT0]
    have h1 := hA s (by rw [hsre]; exact hx0) (Or.inl (by rw [hsim, abs_of_pos hT0]; linarith))
    have h2 : Real.log (‖s‖ + 1) ≤ 2 * Real.log T + -x := by
      calc Real.log (‖s‖ + 1) ≤ Real.log ((T + 1) + -x) :=
            Real.log_le_log (by positivity) (by linarith)
        _ ≤ Real.log (T + 1) + -x := log_add_le (by linarith) (by linarith)
        _ ≤ 2 * Real.log T + -x := by linarith
    rw [norm_mul, norm_wt_eq, hsre]
    have hsn0 : 0 < ‖s‖ := by linarith
    have hexp : 0 < Real.exp (Real.log X * x) := Real.exp_pos _
    calc ‖logDeriv riemannZeta s‖ * (Real.exp (Real.log X * x) / ‖s‖)
        ≤ (B - x) * (Real.exp (Real.log X * x) / T) := by
          apply mul_le_mul _ _ (by positivity) (by linarith)
          · rw [hB]; linarith
          · exact div_le_div_of_nonneg_left hexp.le hT0 hsn
      _ = g x := by simp only [hg]; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (by linarith : -U ≤ -1 / 4)
    (Filter.Eventually.of_forall hpt) (hgc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hGd x)
    (hgc.intervalIntegrable _ _)] at hint
  have hGnn : 0 ≤ G (-U) := by
    simp only [hG]
    have : 0 ≤ (B - -U) / L + 1 / L ^ 2 := by
      have : 0 ≤ B - -U := by linarith
      positivity
    positivity
  have hGtop : G (-1 / 4) ≤ ((B + 1 / 4) / L + 1 / L ^ 2) / T := by
    simp only [hG]
    rw [div_le_div_iff_of_pos_right hT0]
    have he : Real.exp (L * (-1 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hq : 0 ≤ (B - -1 / 4) / L + 1 / L ^ 2 := by
      have : 0 ≤ B - -1 / 4 := by linarith
      positivity
    calc Real.exp (L * (-1 / 4)) * ((B - -1 / 4) / L + 1 / L ^ 2)
        ≤ 1 * ((B - -1 / 4) / L + 1 / L ^ 2) := mul_le_mul_of_nonneg_right he hq
      _ = (B + 1 / 4) / L + 1 / L ^ 2 := by ring
  have hfin : ((B + 1 / 4) / L + 1 / L ^ 2) / T ≤
      ((A + 2 + 1 / 4) / L + 1 / L ^ 2) * Real.log T / T := by
    rw [div_le_div_iff_of_pos_right hT0]
    have h1 : (B + 1 / 4) / L ≤ (A + 2 + 1 / 4) / L * Real.log T := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hL.le
      rw [hB]
      nlinarith
    have h2 : 1 / L ^ 2 ≤ 1 / L ^ 2 * Real.log T := by
      have : 0 ≤ 1 / L ^ 2 := by positivity
      nlinarith
    nlinarith
  linarith

/-- The far left vertical side tends to zero along `U = 2K + 1`. -/
theorem left_vertical_tendsto {X : ℝ} (hX : 1 < X) {T : ℝ} (hT : 20 ≤ T) :
    Tendsto (fun K : ℕ => ∫ y : ℝ in (-T)..T,
      logDeriv riemannZeta (((-(2 * (K : ℝ) + 1) : ℝ) : ℂ) + y * I) *
        wt X (((-(2 * (K : ℝ) + 1) : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
  obtain ⟨A, hA0, hA⟩ := logDeriv_left_bound
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hT0 : 0 < T := by linarith
  -- pointwise bound
  have hb : ∀ K : ℕ, ‖∫ y : ℝ in (-T)..T,
      logDeriv riemannZeta (((-(2 * (K : ℝ) + 1) : ℝ) : ℂ) + y * I) *
        wt X (((-(2 * (K : ℝ) + 1) : ℝ) : ℂ) + y * I)‖ ≤
      2 * T * ((A + T + 1) * Real.exp (-(L * (2 * K + 1))) +
        (2 * K + 1) * Real.exp (-(L * (2 * K + 1)))) := by
    intro K
    set U : ℝ := 2 * K + 1 with hU
    have hU1 : 1 ≤ U := by rw [hU]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have hpt : ∀ y ∈ Set.uIoc (-T) T,
        ‖logDeriv riemannZeta (((-U : ℝ) : ℂ) + y * I) * wt X (((-U : ℝ) : ℂ) + y * I)‖ ≤
          (A + T + 1) * Real.exp (-(L * U)) + U * Real.exp (-(L * U)) := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      set s : ℂ := ((-U : ℝ) : ℂ) + y * I with hs
      have hsre : s.re = -U := by simp [hs]
      have hsim : s.im = y := by simp [hs]
      have hsn : U ≤ ‖s‖ := by
        have := abs_re_le_norm s
        rw [hsre, abs_neg, abs_of_pos (by linarith)] at this
        exact this
      have hsn2 : ‖s‖ ≤ U + T := by
        calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
          _ ≤ U + T := by
            rw [hsre, hsim, abs_neg, abs_of_pos (by linarith)]
            have : |y| ≤ T := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
            linarith
      have h1 := hA s (by rw [hsre]; linarith) (Or.inr ⟨K, by rw [hsre, hU]⟩)
      have h2 : Real.log (‖s‖ + 1) ≤ ‖s‖ := by
        have := Real.log_le_sub_one_of_pos (show 0 < ‖s‖ + 1 by positivity)
        linarith
      rw [norm_mul, norm_wt_eq, hsre]
      have hsn0 : 0 < ‖s‖ := by linarith
      have hexp : 0 < Real.exp (Real.log X * -U) := Real.exp_pos _
      have hw : Real.exp (Real.log X * -U) / ‖s‖ ≤ Real.exp (-(L * U)) := by
        rw [div_le_iff₀ hsn0, hLdef, show Real.log X * -U = -(Real.log X * U) by ring]
        have he := Real.exp_pos (-(Real.log X * U))
        nlinarith
      calc ‖logDeriv riemannZeta s‖ * (Real.exp (Real.log X * -U) / ‖s‖)
          ≤ (A + U + T) * Real.exp (-(L * U)) := by
            apply mul_le_mul _ hw (by positivity) (by positivity)
            linarith
        _ ≤ (A + T + 1) * Real.exp (-(L * U)) + U * Real.exp (-(L * U)) := by
            have := Real.exp_pos (-(L * U))
            nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |T - -T| = 2 * T by rw [abs_of_pos (by linarith)]; ring] at this
    calc _ ≤ ((A + T + 1) * Real.exp (-(L * U)) + U * Real.exp (-(L * U))) * (2 * T) := this
      _ = 2 * T * ((A + T + 1) * Real.exp (-(L * U)) + U * Real.exp (-(L * U))) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun K => norm_nonneg _) hb ?_
  have hU : Tendsto (fun K : ℕ => (2 * (K : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
  have hLU : Tendsto (fun K : ℕ => L * (2 * (K : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hL hU
  have h1 : Tendsto (fun K : ℕ => Real.exp (-(L * (2 * (K : ℝ) + 1)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hLU
  have h2 : Tendsto (fun K : ℕ => (L * (2 * (K : ℝ) + 1)) ^ 1 *
      Real.exp (-(L * (2 * (K : ℝ) + 1)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hLU
  have h3 : Tendsto (fun K : ℕ => (2 * (K : ℝ) + 1) * Real.exp (-(L * (2 * (K : ℝ) + 1)))) atTop
      (𝓝 0) := by
    have := h2.const_mul (1 / L)
    rw [mul_zero] at this
    refine this.congr fun K => ?_
    field_simp
  have := ((h1.const_mul (A + T + 1)).add h3).const_mul (2 * T)
  simpa using this

end LeftPart

/-! ## Assembly: the rectangle identity (new) -/
section Assembly1
open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

theorem bdry_sub {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    bdry (fun s => F s - G s) a b c d = bdry F a b c d - bdry G a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_sub hF.h1 hG.h1, intervalIntegral.integral_sub hF.h2 hG.h2,
    intervalIntegral.integral_sub hF.h3 hG.h3, intervalIntegral.integral_sub hF.h4 hG.h4]
  ring

theorem BI_sub' {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    BI (fun s => F s - G s) a b c d :=
  ⟨hF.h1.sub hG.h1, hF.h2.sub hG.h2, hF.h3.sub hG.h3, hF.h4.sub hG.h4⟩

def StripSet (T : ℝ) : Set ℂ :=
  {ρ | (0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0) ∧ |ρ.im| ≤ T}

theorem stripSet_finite (T : ℝ) : (StripSet T).Finite := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (-T) T) := isCompact_Icc.reProdIm isCompact_Icc
  refine hK.inter_riemannZetaZeros_finite.subset ?_
  rintro ρ ⟨⟨h0, h1, hz⟩, hT⟩
  exact ⟨⟨⟨h0.le, h1.le⟩, abs_le.mp hT⟩, hz⟩

noncomputable def Ssum (X T : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ StripSet T, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) *
    Complex.exp ((Real.log X : ℂ) * ρ) / ρ

theorem not_ordinate_neg {T : ℝ} (hreg : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ -T := by
  intro ρ hρ h
  apply hreg (conj ρ)
  · rw [riemannZeta_conj, hρ, map_zero]
  · rw [conj_im, h, neg_neg]

theorem exp_trivial {X : ℝ} (hX : 0 < X) (j : ℕ) :
    Complex.exp ((Real.log X : ℂ) * (-2 * ((j : ℂ) + 1))) = ((((X ^ 2)⁻¹) ^ (j + 1) : ℝ) : ℂ) := by
  rw [show ((Real.log X : ℂ) * (-2 * ((j : ℂ) + 1))) =
      ((Real.log X * (-2 * ((j : ℝ) + 1)) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  congr 1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow]
  congr 1
  push_cast
  ring

theorem continuousOn_logDeriv_zt {S : Set ℂ} (h : ∀ s ∈ S, zt s ≠ 0) :
    ContinuousOn (logDeriv zt) S := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  have han : AnalyticAt ℂ zt s := differentiable_zt.analyticAt s
  have hd : ContinuousAt (deriv zt) s := han.deriv.continuousAt
  show ContinuousAt (fun s => deriv zt s / zt s) s
  exact hd.div han.continuousAt (h s hs)

theorem rect_identity {X : ℝ} (hX : 1 < X) {T : ℝ} (hT : 20 ≤ T)
    (hreg : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) (K : ℕ) :
    bdry (fun s => logDeriv riemannZeta s * wt X s) (-(2 * (K : ℝ) + 1)) 2 (-T) T =
      2 * π * I * (Ssum X T -
        ∑ j ∈ Finset.range K, ((((X ^ 2)⁻¹) ^ (j + 1) / (2 * ((j : ℝ) + 1)) : ℝ) : ℂ) +
          Real.log (2 * Real.pi) - X) := by
  classical
  set U : ℝ := 2 * (K : ℝ) + 1 with hU
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hU1 : 1 ≤ U := by rw [hU]; linarith
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hL
  set k : ℂ → ℂ := fun s => Complex.exp ((L : ℂ) * s) with hk
  have hkd : Differentiable ℂ k := by
    intro s
    exact ((differentiableAt_id.const_mul (L : ℂ)).cexp)
  have hreg' := not_ordinate_neg hreg
  set V : Set ℂ := Ioo (-U - 1) 3 ×ℂ Ioo (-T - 1) (T + 1) with hV
  set Kc : Set ℂ := Icc (-U - 1) 3 ×ℂ Icc (-T - 1) (T + 1) with hKcdef
  have hVo : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hKc : IsCompact Kc := isCompact_Icc.reProdIm isCompact_Icc
  have hVK : V ⊆ Kc := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hfV : AnalyticOnNhd ℂ zt V := analyticOnNhd_zt V
  have h2V : (2 : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩
    · show (2 : ℂ).re ∈ Ioo (-U - 1) 3
      simp only [re_ofNat]
      constructor <;> linarith
    · show (2 : ℂ).im ∈ Ioo (-T - 1) (T + 1)
      simp only [im_ofNat]
      constructor <;> linarith
  have hzt2 : zt 2 ≠ 0 := by
    rw [Ne, zt_eq_zero_iff]
    rintro ⟨_, h⟩
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h
  have h2ord : analyticOrderAt zt 2 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hzt2)]
    exact ENat.zero_ne_top
  have hfin : ∀ z ∈ V, analyticOrderAt zt z ≠ ⊤ := fun z hz =>
    hfV.analyticOrderAt_ne_top_of_isPreconnected (convex_thick _ _ _ _).isPreconnected h2V hz h2ord
  have hfinD : (MeromorphicOn.divisor zt V).support.Finite :=
    MeromorphicOn.divisor_support_finite_of_subset ((analyticOnNhd_zt Kc).meromorphicOn) hKc hVK
  have hRV : rect (-U) 2 (-T) T ⊆ V := by
    rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hab : -U < 2 := by linarith
  have hcd : -T < T := by linarith
  have hb : ∀ z ∈ bset (-U) 2 (-T) T, zt z ≠ 0 := by
    rintro z (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) hz <;> rw [zt_eq_zero_iff] at hz
    · exact hreg' z hz.2 h2
    · exact hreg z hz.2 h2
    · obtain ⟨j, hj⟩ := zeta_zero_of_re_nonpos hz.2 (by rw [h2]; linarith)
      have := congrArg Complex.re hj
      rw [h2] at this
      simp at this
      have hnat : 2 * (j + 1) = 2 * K + 1 := by
        have h' : ((2 * (j + 1) : ℕ) : ℝ) = ((2 * K + 1 : ℕ) : ℝ) := by
          push_cast; rw [hU] at this; linarith
        exact_mod_cast h'
      omega
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [h2]; norm_num) hz.2
  have hp0 : -U < (0 : ℂ).re ∧ (0 : ℂ).re < 2 ∧ -T < (0 : ℂ).im ∧ (0 : ℂ).im < T := by
    simp only [zero_re, zero_im]
    refine ⟨by linarith, by norm_num, by linarith, hT0⟩
  have hp1 : -U < (1 : ℂ).re ∧ (1 : ℂ).re < 2 ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T := by
    simp only [one_re, one_im]
    refine ⟨by linarith, by norm_num, by linarith, hT0⟩
  have hzt0 : zt 0 ≠ 0 := by
    rw [zt_of_ne (by norm_num), riemannZeta_zero]
    norm_num
  have R1 := resid_one hVo hfV (k := k) hkd.differentiableOn hfin hfinD hab hcd hRV hb hp0 hzt0
  have R2 := bdry_cauchy_formula hVo (G := k) hkd.differentiableOn hab hcd hRV hp1
  have R3 := bdry_cauchy_formula hVo (G := k) hkd.differentiableOn hab hcd hRV hp0
  have hs1 := ne_of_mem_bset hp1
  have hs0 := ne_of_mem_bset hp0
  have hdec : ∀ s ∈ bset (-U) 2 (-T) T, logDeriv riemannZeta s * wt X s =
      (logDeriv zt s * (k s / (s - 0)) - k s / (s - 1)) + k s / (s - 0) := by
    intro s hs
    have h1 := hs1 s hs
    have h0 := hs0 s hs
    have hζ : riemannZeta s ≠ 0 := fun h => hb s hs (zt_eq_zero_iff.mpr ⟨h1, h⟩)
    rw [logDeriv_zt h1 hζ]
    have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    unfold wt
    simp only [hk, sub_zero, hL]
    field_simp
    ring
  have hBR : bset (-U) 2 (-T) T ⊆ rect (-U) 2 (-T) T := bset_subset_rect _ _ _ _ hab.le hcd.le
  have hkc : ContinuousOn k (bset (-U) 2 (-T) T) := hkd.continuous.continuousOn
  have hc0 : ContinuousOn (fun s : ℂ => k s / (s - 0)) (bset (-U) 2 (-T) T) :=
    hkc.div (continuousOn_id.sub continuousOn_const) fun s hs => sub_ne_zero.mpr (hs0 s hs)
  have hc1 : ContinuousOn (fun s : ℂ => k s / (s - 1)) (bset (-U) 2 (-T) T) :=
    hkc.div (continuousOn_id.sub continuousOn_const) fun s hs => sub_ne_zero.mpr (hs1 s hs)
  have hcl : ContinuousOn (fun s => logDeriv zt s * (k s / (s - 0))) (bset (-U) 2 (-T) T) :=
    (continuousOn_logDeriv_zt hb).mul hc0
  have hBIa := BI_of_continuousOn hab.le hcd.le hcl
  have hBIb := BI_of_continuousOn hab.le hcd.le hc1
  have hBIc := BI_of_continuousOn hab.le hcd.le hc0
  rw [bdry_congr hab.le hcd.le hdec, bdry_add (BI_sub' hBIa hBIb) hBIc, bdry_sub hBIa hBIb,
    R1, R2, R3, logDeriv_zt_zero]
  -- the zero set inside the rectangle
  set Tr : Set ℂ := (fun j : ℕ => (-2 * ((j : ℂ) + 1))) '' ↑(Finset.range K) with hTr
  have hset : {u : ℂ | u ∈ rect (-U) 2 (-T) T ∧ zt u = 0} = StripSet T ∪ Tr := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩, hz⟩
      rw [zt_eq_zero_iff] at hz
      by_cases hpos : 0 < u.re
      · left
        refine ⟨⟨hpos, ?_, hz.2⟩, abs_le.mpr ⟨him1, him2⟩⟩
        by_contra h
        exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz.2
      · right
        obtain ⟨j, hj⟩ := zeta_zero_of_re_nonpos hz.2 (not_lt.mp hpos)
        refine ⟨j, ?_, hj.symm⟩
        have := congrArg Complex.re hj
        simp at this
        rw [Finset.coe_range, Set.mem_Iio]
        have h' : ((2 * (j + 1) : ℕ) : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by
          push_cast; rw [hU] at hre1; linarith
        have h'' : 2 * (j + 1) ≤ 2 * K + 1 := by exact_mod_cast h'
        omega
    · rintro (⟨⟨h0, h1, hz⟩, habs⟩ | ⟨j, hj, rfl⟩)
      · have hu1 : u ≠ 1 := by
          intro h
          rw [h, one_re] at h1
          exact lt_irrefl _ h1
        exact ⟨⟨⟨by linarith, by linarith⟩, abs_le.mp habs⟩, zt_eq_zero_iff.mpr ⟨hu1, hz⟩⟩
      · rw [Finset.coe_range, Set.mem_Iio] at hj
        have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
        have hre : (-2 * ((j : ℂ) + 1)).re = -2 * ((j : ℝ) + 1) := by simp
        have him : (-2 * ((j : ℂ) + 1)).im = 0 := by simp
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, zt_eq_zero_iff.mpr ⟨?_, zeta_trivial_zero j⟩⟩
        · rw [hre, hU]; linarith
        · rw [hre]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        · rw [him]; linarith
        · rw [him]; linarith
        · intro h
          have := congrArg Complex.re h
          rw [hre, one_re] at this
          linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hdisj : Disjoint (StripSet T) Tr := by
    rw [Set.disjoint_left]
    rintro u ⟨⟨h0, _, _⟩, _⟩ ⟨j, _, rfl⟩
    simp at h0
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hTrfin : Tr.Finite := (Finset.finite_toSet _).image _
  have hinj : Set.InjOn (fun j : ℕ => (-2 * ((j : ℂ) + 1))) ↑(Finset.range K) := by
    intro a _ b _ h
    have := congrArg Complex.re h
    simp at this
    exact_mod_cast this
  rw [hset, finsum_mem_union hdisj (stripSet_finite T) hTrfin, finsum_mem_image hinj,
    finsum_mem_coe_finset]
  have hstrip : (∑ᶠ u ∈ StripSet T, (analyticOrderNatAt zt u : ℂ) * (k u / (u - 0))) = Ssum X T := by
    unfold Ssum
    refine finsum_mem_congr rfl fun ρ hρ => ?_
    have hρ1 : ρ ≠ 1 := by
      intro h
      have := hρ.1.2.1
      rw [h, one_re] at this
      exact lt_irrefl _ this
    rw [analyticOrderNatAt_zt hρ1]
    simp only [hk, sub_zero, hL]
    ring
  have htriv : ∑ j ∈ Finset.range K, (analyticOrderNatAt zt (-2 * ((j : ℂ) + 1)) : ℂ) *
      (k (-2 * ((j : ℂ) + 1)) / (-2 * ((j : ℂ) + 1) - 0)) =
      -∑ j ∈ Finset.range K, ((((X ^ 2)⁻¹) ^ (j + 1) / (2 * ((j : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (-2 * ((j : ℂ) + 1)) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [analyticOrderNatAt_zt hne, analyticOrderAt_zeta_trivial, ENat.toNat_one, Nat.cast_one,
      one_mul]
    simp only [hk, hL]
    rw [exp_trivial hX0 j]
    have hj1 : ((j : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
    push_cast
    field_simp
    ring
  rw [hstrip, htriv]
  have hk0 : k 0 = 1 := by simp [hk]
  have hk1 : k 1 = X := by
    simp only [hk, mul_one]
    rw [← Complex.ofReal_exp, hL, Real.exp_log hX0]
  rw [hk0, hk1]
  ring

end Assembly1

/-! ## Assembly: estimates, limits and the three conjuncts (new) -/
section Assembly2
open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

noncomputable def Jsum (X T : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * perronInt (X / (n : ℝ)) 2 T

noncomputable def Lim (X : ℝ) : ℂ :=
  X - Real.log (2 * Real.pi) - psi0 X - (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)

theorem wt_conj (X : ℝ) (s : ℂ) : wt X (conj s) = conj (wt X s) := by
  unfold wt
  rw [map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem F_conj (X : ℝ) (s : ℂ) :
    logDeriv riemannZeta (conj s) * wt X (conj s) = conj (logDeriv riemannZeta s * wt X s) := by
  rw [logDeriv_zeta_conj, wt_conj, map_mul]

theorem right_side {X T : ℝ} (hX : 1 < X) (hT : 0 < T) :
    (∫ y : ℝ in (-T)..T, logDeriv riemannZeta (((2 : ℝ) : ℂ) + y * I) *
      wt X (((2 : ℝ) : ℂ) + y * I)) = -(2 * π) * Jsum X T := by
  have h := perron_swap_vM (x := X) (c := 2) (by linarith) (by norm_num) hT
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hpt : ∀ t ∈ Set.uIcc (-T) T, logDeriv riemannZeta (((2 : ℝ) : ℂ) + t * I) *
      wt X (((2 : ℝ) : ℂ) + t * I) =
      -(-logDeriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (X : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I) / (((2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    intro t _
    unfold wt
    rw [Complex.cpow_def_of_ne_zero hX0, ← Complex.ofReal_log (by linarith)]
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_neg]
  unfold Jsum
  rw [← h, ← mul_assoc]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : -(2 * (π : ℂ)) * (1 / (2 * π)) = -1 := by field_simp
  rw [e, neg_one_mul]

theorem line_continuous {X T : ℝ} (hX : 1 < X) (hT : 0 < T)
    (hreg : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    Continuous (fun x : ℝ => logDeriv riemannZeta (x + T * I) * wt X (x + T * I)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hne1 : (x : ℂ) + T * I ≠ 1 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne0 : (x : ℂ) + T * I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hz : riemannZeta ((x : ℂ) + T * I) ≠ 0 := fun h => hreg _ h (by simp)
  have h1 : ContinuousAt (fun x : ℝ => logDeriv riemannZeta (x + T * I)) x :=
    (continuousAt_logDeriv_zeta hne1 hz).comp (f := fun x : ℝ => (x : ℂ) + T * I) (by fun_prop)
  have h2 : ContinuousAt (fun x : ℝ => wt X (x + T * I)) x := by
    unfold wt
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hne0
  exact h1.mul h2

theorem main_estimate {X : ℝ} (hX : 1 < X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 20 ≤ T →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) →
    ‖Ssum X T - (X - Real.log (2 * Real.pi) - Jsum X T -
      (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹))‖ ≤ C * Real.log T / T := by
  obtain ⟨CE, hCE0, hCE⟩ := middle_bound hX
  obtain ⟨CD, hCD0, hCD⟩ := left_horizontal_bound hX
  refine ⟨(CD + CE) / π, by positivity, fun T hT hreg => ?_⟩
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have hy0 : 0 ≤ (X ^ 2)⁻¹ := by positivity
  have hy1 : (X ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hser : HasSum (fun j : ℕ => ((X ^ 2)⁻¹) ^ (j + 1) / (j + 1)) (-Real.log (1 - (X ^ 2)⁻¹)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hy0]; exact hy1)
  have hser2 : Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K,
      ((X ^ 2)⁻¹) ^ (j + 1) / (2 * ((j : ℝ) + 1)))
      atTop (𝓝 (-(1 / 2) * Real.log (1 - (X ^ 2)⁻¹))) := by
    have h := (hser.mul_left (1 / 2)).tendsto_sum_nat
    rw [show (1 / 2 : ℝ) * -Real.log (1 - (X ^ 2)⁻¹) = -(1 / 2) * Real.log (1 - (X ^ 2)⁻¹) by ring]
      at h
    refine h.congr fun K => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    field_simp
  set M : ℂ := X - Real.log (2 * Real.pi) - Jsum X T - (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)
    with hM
  set B : ℝ := (CD + CE) / π * Real.log T / T with hB
  set Top : ℕ → ℂ := fun K => ∫ x : ℝ in (-(2 * (K : ℝ) + 1))..2,
    logDeriv riemannZeta (x + T * I) * wt X (x + T * I) with hTop
  set Left : ℕ → ℂ := fun K => ∫ y : ℝ in (-T)..T,
      logDeriv riemannZeta (((-(2 * (K : ℝ) + 1) : ℝ) : ℂ) + y * I) *
        wt X (((-(2 * (K : ℝ) + 1) : ℝ) : ℂ) + y * I) with hLeft
  set Sk : ℕ → ℂ := fun K =>
    ∑ j ∈ Finset.range K, ((((X ^ 2)⁻¹) ^ (j + 1) / (2 * ((j : ℝ) + 1)) : ℝ) : ℂ) with hSk
  have hcont := line_continuous hX hT0 hreg
  have hTopb : ∀ K : ℕ, ‖Top K‖ ≤ (CD + CE) * Real.log T / T := by
    intro K
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    simp only [hTop]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := -1 / 4)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h1 := hCD T hT (2 * (K : ℝ) + 1) (by linarith)
    have h2 := hCE T hT hreg
    calc _ ≤ ‖∫ x : ℝ in (-(2 * (K : ℝ) + 1))..(-1 / 4),
            logDeriv riemannZeta (x + T * I) * wt X (x + T * I)‖ +
          ‖∫ x : ℝ in (-1 / 4 : ℝ)..2,
            logDeriv riemannZeta (x + T * I) * wt X (x + T * I)‖ := norm_add_le _ _
      _ ≤ CD * Real.log T / T + CE * Real.log T / T := add_le_add h1 h2
      _ = (CD + CE) * Real.log T / T := by ring
  have hBot : ∀ K : ℕ, (∫ x : ℝ in (-(2 * (K : ℝ) + 1))..2,
      logDeriv riemannZeta (x + ((-T : ℝ) : ℂ) * I) * wt X (x + ((-T : ℝ) : ℂ) * I)) =
      conj (Top K) := by
    intro K
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hpt : ∀ x : ℝ, logDeriv riemannZeta (x + ((-T : ℝ) : ℂ) * I) *
        wt X (x + ((-T : ℝ) : ℂ) * I) =
        conj (logDeriv riemannZeta (x + T * I) * wt X (x + T * I)) := by
      intro x
      rw [← F_conj]
      congr 2 <;> apply Complex.ext <;> simp
    simp only [hTop, hpt]
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      integral_conj]
  have hkey : ∀ K : ℕ, ‖Ssum X T - M‖ ≤
      (‖Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)‖ + ‖Left K‖ / (2 * π)) + B := by
    intro K
    have hR := rect_identity hX hT hreg K
    have hR2 := right_side hX hT0
    simp only [bdry] at hR
    rw [hBot K, hR2] at hR
    -- hR : conj Top - Top + I * (-(2π) J) - I * Left = 2πI (S - Sk + log 2π - X)
    set D : ℂ := Ssum X T - M - (Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)) with hD
    have hDid : (2 * π * I) * D = conj (Top K) - Top K - I * Left K := by
      simp only [hD, hM, hSk, hTop, hLeft] at hR ⊢
      linear_combination -hR
    have hnorm2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    have hDb : ‖D‖ ≤ (2 * ‖Top K‖ + ‖Left K‖) / (2 * π) := by
      rw [le_div_iff₀ (by positivity), show ‖D‖ * (2 * π) = ‖(2 * π * I : ℂ)‖ * ‖D‖ by
        rw [hnorm2]; ring, ← norm_mul, hDid]
      calc ‖conj (Top K) - Top K - I * Left K‖ ≤ ‖conj (Top K)‖ + ‖Top K‖ + ‖I * Left K‖ := by
            have t1 := norm_sub_le (conj (Top K) - Top K) (I * Left K)
            have t2 := norm_sub_le (conj (Top K)) (Top K)
            linarith
        _ = 2 * ‖Top K‖ + ‖Left K‖ := by
            rw [Complex.norm_conj, norm_mul, Complex.norm_I]; ring
    have hS : Ssum X T - M = (Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)) + D := by rw [hD]; ring
    rw [hS]
    have hTb := hTopb K
    have hB' : 2 * ‖Top K‖ / (2 * π) ≤ B := by
      rw [hB, div_le_iff₀ (by positivity)]
      have : (CD + CE) / π * Real.log T / T * (2 * π) = 2 * ((CD + CE) * Real.log T / T) := by
        field_simp
      rw [this]
      linarith
    calc ‖(Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)) + D‖
        ≤ ‖Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)‖ + ‖D‖ := norm_add_le _ _
      _ ≤ ‖Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)‖ + (2 * ‖Top K‖ + ‖Left K‖) / (2 * π) := by
          gcongr
      _ = ‖Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)‖ + ‖Left K‖ / (2 * π) +
          2 * ‖Top K‖ / (2 * π) := by ring
      _ ≤ _ := by linarith
  have hlimSk : Tendsto (fun K => ‖Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)‖) atTop (𝓝 0) := by
    have e : ∀ K : ℕ, ‖Sk K + (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹)‖ =
        |∑ j ∈ Finset.range K, ((X ^ 2)⁻¹) ^ (j + 1) / (2 * ((j : ℝ) + 1)) +
          (1 / 2) * Real.log (1 - (X ^ 2)⁻¹)| := by
      intro K
      have h : Sk K + ((1 / 2 : ℝ) : ℂ) * (Real.log (1 - (X ^ 2)⁻¹) : ℂ) =
          ((∑ j ∈ Finset.range K, ((X ^ 2)⁻¹) ^ (j + 1) / (2 * ((j : ℝ) + 1)) +
            (1 / 2) * Real.log (1 - (X ^ 2)⁻¹) : ℝ) : ℂ) := by
        simp only [hSk]
        push_cast
        ring
      rw [h, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [e]
    have := (hser2.add_const ((1 / 2) * Real.log (1 - (X ^ 2)⁻¹))).abs
    rw [show -(1 / 2) * Real.log (1 - (X ^ 2)⁻¹) + 1 / 2 * Real.log (1 - (X ^ 2)⁻¹) = 0 by ring,
      abs_zero] at this
    exact this
  have hlimL : Tendsto (fun K => ‖Left K‖ / (2 * π)) atTop (𝓝 0) := by
    have := ((left_vertical_tendsto hX hT).norm).div_const (2 * π)
    rw [norm_zero, zero_div] at this
    exact this
  have hlim := (hlimSk.add hlimL).add_const B
  rw [zero_add, zero_add] at hlim
  have hfin : ‖Ssum X T - M‖ ≤ B := ge_of_tendsto hlim (Eventually.of_forall hkey)
  exact hfin

theorem strip_limit {X : ℝ} (hX : 1 < X) : ∀ ε > 0, ∃ T₀ : ℝ, 20 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) → ‖Ssum X T - Lim X‖ < ε := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := main_estimate hX
  have h1 : Tendsto (fun T : ℝ => C * (Real.log T ^ 1 / (1 * T + 0))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul C
  rw [mul_zero] at h1
  have h2 := perron_limit (x := X) (by linarith)
  have e1 : ∀ᶠ T : ℝ in atTop, C * (Real.log T ^ 1 / (1 * T + 0)) < ε / 2 :=
    h1.eventually (gt_mem_nhds (by linarith))
  have e2 : ∀ᶠ T : ℝ in atTop, ‖Jsum X T - psi0 X‖ < ε / 2 := by
    have := tendsto_iff_norm_sub_tendsto_zero.mp h2
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (e1.and e2)
  refine ⟨max T₁ 20, le_max_right _ _, fun T hT hreg => ?_⟩
  have hT20 : 20 ≤ T := le_trans (le_max_right _ _) hT
  obtain ⟨h1', h2'⟩ := hT₁ T (le_trans (le_max_left _ _) hT)
  have hm := hC T hT20 hreg
  have e : Ssum X T - Lim X = (Ssum X T - (X - Real.log (2 * Real.pi) - Jsum X T -
      (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹))) + (psi0 X - Jsum X T) := by
    unfold Lim; ring
  rw [e]
  have h1'' : C * Real.log T / T < ε / 2 := by
    have : C * (Real.log T ^ 1 / (1 * T + 0)) = C * Real.log T / T := by ring
    linarith
  calc _ ≤ ‖Ssum X T - (X - Real.log (2 * Real.pi) - Jsum X T -
      (1 / 2 : ℝ) * Real.log (1 - (X ^ 2)⁻¹))‖ + ‖psi0 X - Jsum X T‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        have : ‖psi0 X - Jsum X T‖ = ‖Jsum X T - psi0 X‖ := norm_sub_rev _ _
        linarith
    _ = ε := by ring

/-- A height slightly above an integer, free of zero ordinates, with the same strip sum. -/
theorem good_height (N : ℕ) : ∃ T : ℝ, (N : ℝ) < T ∧ T < N + 1 ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) ∧ StripSet T = StripSet N := by
  set O : Set ℝ := (fun ρ : ℂ => |ρ.im|) '' StripSet (N + 1) with hO
  have hOf : O.Finite := (stripSet_finite _).image _
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (N : ℝ), ∀ o ∈ O, (N : ℝ) < o → t < o := by
    rw [Filter.eventually_all_finite hOf]
    intro o _
    by_cases ho : (N : ℝ) < o
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ho)] with t ht using fun _ => ht
    · exact Filter.Eventually.of_forall fun _ h => absurd h ho
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (N : ℝ), t < (N : ℝ) + 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨T, ⟨h1, h2⟩, h3⟩ := ((hev.and hlt).and self_mem_nhdsWithin).exists
  have h3' : (N : ℝ) < T := h3
  refine ⟨T, h3', h2, ?_, ?_⟩
  · intro ρ hρ him
    have hpos : 0 < ρ.im := by rw [him]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hre0 := zero_re_pos hρ hpos.ne'
    have hre1 : ρ.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ
    have hmem : |ρ.im| ∈ O := ⟨ρ, ⟨⟨hre0, hre1, hρ⟩, by rw [abs_of_pos hpos]; linarith⟩, rfl⟩
    have := h1 _ hmem (by rw [abs_of_pos hpos]; linarith)
    rw [abs_of_pos hpos] at this
    linarith
  · ext ρ
    constructor
    · rintro ⟨hs, habs⟩
      refine ⟨hs, ?_⟩
      by_contra hc
      push Not at hc
      have hmem : |ρ.im| ∈ O := ⟨ρ, ⟨hs, by linarith⟩, rfl⟩
      have := h1 _ hmem hc
      linarith
    · rintro ⟨hs, habs⟩
      exact ⟨hs, by linarith⟩

theorem zerosThrough_eq (X : ℝ) (N : ℕ) :
    OMA.S_mo_357739.zerosThrough X N = (Ssum X N).re := by
  unfold OMA.S_mo_357739.zerosThrough Ssum
  rw [finsum_mem_def]
  congr 1
  refine finsum_congr fun ρ => ?_
  by_cases h : OMA.S_mo_357739.InStrip ρ ∧ |ρ.im| ≤ (N : ℝ)
  · rw [if_pos h, Set.indicator_of_mem (show ρ ∈ StripSet (N : ℝ) from h)]
  · rw [if_neg h, Set.indicator_of_notMem (show ρ ∉ StripSet (N : ℝ) from h)]

theorem zerosThrough_tendsto {X : ℝ} (hX : 1 < X) :
    Tendsto (OMA.S_mo_357739.zerosThrough X) atTop (𝓝 (Lim X).re) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀20, hT₀⟩ := strip_limit hX ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge T₀
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨T, hT1, hT2, hreg, hset⟩ := good_height N
  have hNT : T₀ ≤ T := by
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hb := hT₀ T hNT hreg
  have hS : Ssum X T = Ssum X N := by unfold Ssum; rw [hset]
  rw [zerosThrough_eq, Real.dist_eq, ← hS, ← Complex.sub_re]
  exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hb

theorem chebyshevFromZeros_eq {X : ℝ} (hX : 1 < X) :
    OMA.S_mo_357739.chebyshevFromZeros X = (psi0 X).re := by
  unfold OMA.S_mo_357739.chebyshevFromZeros
  rw [(zerosThrough_tendsto hX).limUnder_eq]
  unfold Lim
  simp only [sub_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
  ring

theorem jump_eq {m : ℕ} (hm : 2 ≤ m) :
    OMA.S_mo_357739.chebyshevFromZeros ((m : ℝ) + 1 / 2) -
      OMA.S_mo_357739.chebyshevFromZeros ((m : ℝ) - 1 / 2) = ArithmeticFunction.vonMangoldt m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [chebyshevFromZeros_eq (X := (m : ℝ) + 1 / 2) (by linarith),
    chebyshevFromZeros_eq (X := (m : ℝ) - 1 / 2) (by linarith), ← Complex.sub_re,
    psi0_jump m (by omega), ofReal_re]

theorem primeFromZeros_iff (m : ℕ) : OMA.S_mo_357739.PrimeFromZeros m ↔ Nat.Prime m := by
  unfold OMA.S_mo_357739.PrimeFromZeros
  constructor
  · rintro ⟨hm, hlt⟩
    rw [jump_eq hm] at hlt
    have hm' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hlog : 0 < Real.log m := Real.log_pos hm'
    rw [ArithmeticFunction.vonMangoldt_apply] at hlt
    split_ifs at hlt with hpp
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      rw [Nat.Prime.pow_minFac hp hk.ne'] at hlt
      have hk1 : k = 1 := by
        by_contra hk1
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
        rw [Nat.cast_pow, Real.log_pow] at hlt
        nlinarith
      rw [hk1, pow_one]
      exact hp
    · linarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rw [jump_eq hp.two_le, ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hp.one_lt)
    linarith

theorem countBelow_eq (m : ℕ) : OMA.S_mo_357739.countBelow m = Nat.count Nat.Prime m := by
  classical
  unfold OMA.S_mo_357739.countBelow
  rw [Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr fun n _ => primeFromZeros_iff n

theorem nth_prime_le (n : ℕ) : Nat.nth Nat.Prime n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => rw [Nat.nth_prime_zero_eq_two]; norm_num
  | succ n ih =>
    set p := Nat.nth Nat.Prime n with hp
    have hpp : p.Prime := Nat.prime_nth_prime n
    obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hpp.ne_zero
    have hcp : Nat.count Nat.Prime p = n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
    have hc1 : Nat.count Nat.Prime (p + 1) = n + 1 := by
      rw [Nat.count_succ, hcp, if_pos hpp]
    have hc2 : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime q := Nat.count_monotone _ hpq
    have hc3 : Nat.count Nat.Prime (q + 1) = Nat.count Nat.Prime q + 1 := by
      rw [Nat.count_succ, if_pos hq]
    have hlt : n + 1 < Nat.count Nat.Prime (q + 1) := by omega
    have h1 : Nat.nth Nat.Prime (n + 1) < q + 1 := Nat.nth_lt_of_lt_count hlt
    calc Nat.nth Nat.Prime (n + 1) ≤ q := Nat.le_of_lt_succ h1
      _ ≤ 2 * p := hq2
      _ ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1 + 1) := by ring

end Assembly2

end OMA.P_mo_357739

open OMA.P_mo_357739 in
theorem OMA.solution : type_of% @OMA.S_mo_357739.main := by
  refine ⟨fun x hx => ⟨_, zerosThrough_tendsto hx⟩, primeFromZeros_iff, fun n => ?_⟩
  refine ⟨Nat.nth Nat.Prime n, ⟨nth_prime_le n, (primeFromZeros_iff _).mpr (Nat.prime_nth_prime n),
    ?_⟩, ?_⟩
  · rw [countBelow_eq]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  · rintro m ⟨_, hpm, hc⟩
    rw [countBelow_eq] at hc
    rw [← hc, Nat.nth_count ((primeFromZeros_iff m).mp hpm)]
