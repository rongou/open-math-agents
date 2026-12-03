import OMAReductions.R_arxiv_2509_07792_R1_H1_R1

namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H1

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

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


theorem rect_subset_ball {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    rect a b c d ⊆ Metric.ball ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)
      ((b - a) + (d - c) + 1) := by
  intro s hs
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hs
  rw [Metric.mem_ball, Complex.dist_eq]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : (s - ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)).re =
      s.re - (a + b) / 2 := by simp
  have him : (s - ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)).im =
      s.im - (c + d) / 2 := by simp
  rw [hre, him]
  have e1 : |s.re - (a + b) / 2| ≤ (b - a) / 2 := by rw [abs_le]; constructor <;> linarith
  have e2 : |s.im - (c + d) / 2| ≤ (d - c) / 2 := by rw [abs_le]; constructor <;> linarith
  linarith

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

theorem arg_principle {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hfin : ∀ z, analyticOrderAt f z ≠ ⊤)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hb : ∀ z ∈ bset a b c d, f z ≠ 0) :
    bdry (logDeriv f) a b c d =
      2 * π * I * ∑ᶠ u ∈ {u : ℂ | u ∈ rect a b c d ∧ f u = 0}, (analyticOrderNatAt f u : ℂ) := by
  classical
  have han : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  set c0 : ℂ := (((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I with hc0
  set r : ℝ := (b - a) + (d - c) + 1 with hr
  set U : Set ℂ := Metric.ball c0 r with hU
  have hRU : rect a b c d ⊆ U := rect_subset_ball hab.le hcd.le
  have hBR : bset a b c d ⊆ rect a b c d := bset_subset_rect a b c d hab.le hcd.le
  have hanU : AnalyticOnNhd ℂ f U := han.mono (subset_univ U)
  have hfinD : (MeromorphicOn.divisor f U).support.Finite :=
    MeromorphicOn.divisor_ball_support_finite (han.mono (subset_univ _)).meromorphicOn
  have hord : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(han u trivial).meromorphicOrderAt_eq]
    rw [← Nat.cast_analyticOrderNatAt (hfin u), ENat.map_natCast]
    exact WithTop.coe_ne_top
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := hanU.meromorphicOn.extract_zeros_poles hord hfinD
  set D := MeromorphicOn.divisor f U with hD
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ D u with hP
  have hDnn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hanU
  have hPan : ∀ x, AnalyticAt ℂ P x := fun x => Function.FactorizedRational.analyticAt (hDnn x)
  have hDval : ∀ u ∈ U, D u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hanU hu, ← Nat.cast_analyticOrderNatAt (hfin u), ENat.map_natCast,
      WithTop.untop₀_coe]
  have hDne : ∀ u ∈ U, (D u ≠ 0 ↔ f u = 0) := by
    intro u hu
    rw [hDval u hu, Nat.cast_ne_zero]
    have h1 := (han u trivial).analyticOrderAt_eq_zero
    rw [← Nat.cast_analyticOrderNatAt (hfin u), Nat.cast_eq_zero] at h1
    rw [ne_eq, h1, not_not]
  have heqU : EqOn f (P • g) U := by
    intro x hx
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hfg) x hx
    have h2 : f =ᶠ[𝓝[≠] x] (P • g) := by
      filter_upwards [h1, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx)] with z hz hzU
      exact hz.resolve_right (not_not_intro hzU)
    have t1 : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
      (hf x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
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
  have hsi : ∀ s ∈ bset a b c d, ∀ i ∈ Fs, s ≠ i := by
    intro s hs i hi h
    exact hb s hs (h ▸ hFs0 i hi)
  have hPfun : P = fun x => ∏ i ∈ Fs, (x - i) ^ D i := by
    rw [hP, Function.FactorizedRational.finprod_eq_fun hfinD]
    funext x
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro u hu
    rw [hFs, Set.Finite.coe_toFinset]
    intro h0
    apply hu
    simp [h0]
  have hlog : ∀ s ∈ bset a b c d,
      logDeriv f s = ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹ + logDeriv g s := by
    intro s hs
    have hsU : s ∈ U := hRU (hBR hs)
    have hev : f =ᶠ[𝓝 s] (fun z => P z * g z) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hsU) fun z hz => heqU hz
    have hfs : f s = P s * g s := heqU hsU
    have hPs : P s ≠ 0 := by
      intro h0
      apply hb s hs
      rw [hfs, h0, zero_mul]
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul s hPs (hg_ne ⟨s, hsU⟩)
      (hPan s).differentiableAt (hg_an s hsU).differentiableAt]
    congr 1
    rw [hPfun, logDeriv_prod]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hsi' : s - i ≠ 0 := sub_ne_zero.mpr (hsi s hs i hi)
      rw [logDeriv_fun_zpow (f := fun x : ℂ => x - i) (by fun_prop), logDeriv_sub_const, one_div]
    · intro i hi
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hsi s hs i hi))
    · intro i hi
      exact (differentiableAt_id.sub_const i).zpow (Or.inl (sub_ne_zero.mpr (hsi s hs i hi)))
  have hgd : DifferentiableOn ℂ (logDeriv g) (rect a b c d) := by
    intro s hs
    have hsU := hRU hs
    have h1 : DifferentiableAt ℂ (fun z => deriv g z / g z) s :=
      (hg_an s hsU).deriv.differentiableAt.div (hg_an s hsU).differentiableAt (hg_ne ⟨s, hsU⟩)
    exact h1.differentiableWithinAt
  have hBIi : ∀ i ∈ Fs, BI (fun s => (D i : ℂ) * (s - i)⁻¹) a b c d := by
    intro i hi
    refine BI_of_continuousOn hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsi s hs i hi))
  have hBIsum : BI (fun s => ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹) a b c d := by
    refine BI_of_continuousOn hab.le hcd.le ?_
    refine continuousOn_finsetSum _ fun i hi => ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsi s hs i hi))
  have hBIg : BI (logDeriv g) a b c d :=
    BI_of_continuousOn hab.le hcd.le (hgd.continuousOn.mono hBR)
  have hwind : ∀ i ∈ Fs, bdry (fun s => (D i : ℂ) * (s - i)⁻¹) a b c d =
      if i ∈ rect a b c d then (D i : ℂ) * (2 * π * I) else 0 := by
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
  rw [bdry_congr hab.le hcd.le hlog, bdry_add hBIsum hBIg, bdry_cauchy hab.le hcd.le hgd, add_zero,
    bdry_sum Fs _ hBIi, Finset.sum_congr rfl hwind, ← Finset.sum_filter]
  have hset : {u : ℂ | u ∈ rect a b c d ∧ f u = 0} = ↑(Fs.filter (· ∈ rect a b c d)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hFs, Set.Finite.mem_toFinset,
      Function.mem_support]
    constructor
    · rintro ⟨huR, hu0⟩
      exact ⟨(hDne u (hRU huR)).2 hu0, huR⟩
    · rintro ⟨hu0, huR⟩
      exact ⟨huR, (hDne u (hRU huR)).1 hu0⟩
  rw [hset, finsum_mem_coe_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huU : u ∈ U := hRU (Finset.mem_filter.1 hu).2
  rw [hDval u huU]
  push_cast
  ring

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


noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem xi_differentiable : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xi_one : xi 1 = 1 := by
  simp [xi]

theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [xi, completedRiemannZeta_eq]
  field_simp
  ring

theorem re_pos_ne_zero {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  rintro rfl
  simp at hs

theorem xi_eq_zeta {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have h0 := re_pos_ne_zero hs
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  rw [xi_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp

theorem xi_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    xi s ≠ 0 := by
  rw [xi_eq_zeta hs h1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (re_pos_ne_zero hs) (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos hs)) hz

theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) : xi s ≠ 0 :=
  xi_ne_zero_of_re_pos (by linarith) h1 (riemannZeta_ne_zero_of_one_le_re hs)

theorem xi_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) (h0 : s ≠ 0) : xi s ≠ 0 := by
  rw [← xi_one_sub]
  refine xi_ne_zero_of_one_le_re (by simp; linarith) ?_
  intro h
  apply h0
  linear_combination -h

theorem Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have harg : (π : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e1 : -(conj s) / 2 = conj (-s / 2) := by rw [map_div₀, map_neg, h2]
  have e2 : conj s / 2 = conj (s / 2) := by rw [map_div₀, h2]
  rw [Gammaℝ_def, Gammaℝ_def, e1, e2, cpow_conj _ _ harg, conj_ofReal, Gamma_conj, map_mul]

theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  have hA : AnalyticOnNhd ℂ xi univ := fun z _ => xi_differentiable.analyticAt z
  have hB : AnalyticOnNhd ℂ (fun z => conj (xi (conj z))) univ := by
    intro z _
    have hd : Differentiable ℂ (fun z => conj (xi (conj z))) := by
      intro w
      have := (xi_differentiable (conj w)).conj_conj
      rw [conj_conj] at this
      exact this
    exact hd.analyticAt z
  have hev : xi =ᶠ[𝓝 2] (fun z => conj (xi (conj z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz' : (1 : ℝ) < z.re := hz
    have hc : 1 < (conj z).re := by simpa using hz'
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
    have hc1 : conj z ≠ 1 := by
      intro h
      apply hz1
      rw [← conj_conj z, h, map_one]
    rw [xi_eq_zeta (by linarith) hz1, xi_eq_zeta (by linarith) hc1, riemannZeta_conj,
      Gammaℝ_conj]
    simp only [map_mul, map_sub, map_one, conj_conj]
  have := hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (mem_univ _) hev
    (mem_univ s)
  rw [this]
  simp

theorem xi_order_ne_top (z : ℂ) : analyticOrderAt xi z ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ xi univ := fun z _ => xi_differentiable.analyticAt z
  refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 1)
    (mem_univ z) ?_
  rw [(hA 1 trivial).analyticOrderAt_eq_zero.2 (by rw [xi_one]; exact one_ne_zero)]
  exact ENat.zero_ne_top

theorem deriv_conj_symm {f : ℂ → ℂ} (h : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by
  have hf : (conj ∘ f ∘ conj) = f := by
    funext w
    simp [Function.comp, h]
  by_cases hd : DifferentiableAt ℂ f z
  · have := hd.hasDerivAt.conj_conj
    rw [hf] at this
    exact this.deriv
  · have hd' : ¬ DifferentiableAt ℂ f (conj z) := by
      intro h'
      apply hd
      have := h'.conj_conj
      rw [hf, conj_conj] at this
      exact this
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', map_zero]

theorem logDeriv_conj_symm {f : ℂ → ℂ} (h : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    logDeriv f (conj z) = conj (logDeriv f z) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_conj_symm h, h, map_div₀]

theorem logDeriv_one_sub_symm {f : ℂ → ℂ} (h : ∀ z, f (1 - z) = f z) (z : ℂ) :
    logDeriv f (1 - z) = -logDeriv f z := by
  have hd := deriv_comp_const_sub f 1 z
  simp only [h] at hd
  rw [logDeriv_apply, logDeriv_apply, h]
  have hd' : deriv f (1 - z) = -deriv f z := by linear_combination hd
  rw [hd', neg_div]

theorem zeta_eq_on_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta σ = σ * (1 / (σ - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1))) := by
  have hσ1 : (σ : ℂ) - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hσne : (σ : ℂ) ≠ 1 := fun h => hσ1 (by rw [h, sub_self])
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin zremI (-z)) with hF
  have hFc : ContinuousAt F σ := by
    refine (differentiableAt_id.mul (DifferentiableAt.add ?_
      (mellin_zremI_differentiableAt (by simpa using h0)))).continuousAt
    exact (differentiableAt_const _).div (differentiableAt_id.sub_const 1) hσ1
  have hζ : ContinuousAt riemannZeta σ := (differentiableAt_riemannZeta hσne).continuousAt
  have hseq : Tendsto (fun n : ℕ => (σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop
      (𝓝 (σ : ℂ)) := by
    have h2 := (((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const
      I).const_add (σ : ℂ)
    simpa using h2
  have heq : ∀ n : ℕ, riemannZeta ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) =
      F ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) := by
    intro n
    have hre : 0 < ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).re := by simpa using h0
    have him : 0 < ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).im := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      positivity
    rw [zeta_eq_on hre him, hF]
    simp only
    rw [mellin_zremI]
  have hlim := tendsto_nhds_unique (hζ.tendsto.comp hseq)
    ((hFc.tendsto.comp hseq).congr fun n => (heq n).symm)
  rw [hlim, hF]
  simp only
  rw [mellin_zremI]

theorem zeta_ne_zero_of_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta σ ≠ 0 := by
  have hint := zrem_integrableOn (s := (σ : ℂ)) (by simpa using h0) one_pos
  set J := ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1)) with hJ
  have hJre : J.re ≤ 0 := by
    have e := integral_re hint
    simp only [RCLike.re_to_complex] at e
    rw [hJ, ← e]
    refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have hc : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0.le]
      push_cast
      ring_nf
    rw [hc, zrem, ← ofReal_mul, ofReal_re]
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht0.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
  have hre : (riemannZeta σ).re = σ * (1 / (σ - 1) + J.re) := by
    rw [zeta_eq_on_real h0 h1, ← hJ, re_ofReal_mul, add_re]
    congr 2
    rw [show (1 : ℂ) / ((σ : ℂ) - 1) = ((1 / (σ - 1) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have hneg : 1 / (σ - 1) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  intro h
  rw [h, zero_re] at hre
  nlinarith

theorem xi_real_ne_zero_aux {x : ℝ} (hx1 : 1 / 2 ≤ x) : xi x ≠ 0 := by
  have hre : 0 < (x : ℂ).re := by simp; linarith
  rcases lt_trichotomy x 1 with h | h | h
  · refine xi_ne_zero_of_re_pos hre ?_ (zeta_ne_zero_of_real (by linarith) h)
    intro h'
    have := congrArg Complex.re h'
    simp at this
    linarith
  · rw [h, ofReal_one, xi_one]
    exact one_ne_zero
  · refine xi_ne_zero_of_one_le_re (by simp; linarith) ?_
    intro h'
    have := congrArg Complex.re h'
    simp at this
    linarith

theorem xi_real_ne_zero (x : ℝ) : xi x ≠ 0 := by
  by_cases hx : 1 / 2 ≤ x
  · exact xi_real_ne_zero_aux hx
  · have := xi_real_ne_zero_aux (x := 1 - x) (by linarith)
    rwa [ofReal_sub, ofReal_one, xi_one_sub] at this

theorem Gammaℝ_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (π : ℂ) ^ (-z / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s := by
    refine (differentiableAt_Gamma (s / 2) ?_).comp s (differentiableAt_id.div_const 2)
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Gamma (z / 2) := by
    funext z
    rw [Gammaℝ_def]
  rw [this]
  exact h1.mul h2

theorem xi_eventually_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi =ᶠ[𝓝 s] (fun z => z * (z - 1) * Gammaℝ z * riemannZeta z) := by
  have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {1}ᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  filter_upwards [hopen.mem_nhds ⟨hs, h1⟩] with z hz
  exact xi_eq_zeta hz.1 hz.2

theorem order_xi_eq {ρ : ℂ} (hs : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderNatAt xi ρ = analyticOrderNatAt riemannZeta ρ := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hh : AnalyticAt ℂ (fun z => z * (z - 1) * Gammaℝ z) ρ := by
    have hd : DifferentiableOn ℂ (fun z => z * (z - 1) * Gammaℝ z) {z : ℂ | 0 < z.re} := by
      intro z hz
      exact ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (Gammaℝ_differentiableAt hz)).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hs)
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ h1
  have hh0 : analyticOrderAt (fun z => z * (z - 1) * Gammaℝ z) ρ = 0 :=
    hh.analyticOrderAt_eq_zero.2 (mul_ne_zero (mul_ne_zero (re_pos_ne_zero hs)
      (sub_ne_zero.mpr h1)) (Gammaℝ_ne_zero_of_re_pos hs))
  have hev := xi_eventually_eq hs h1
  have e : analyticOrderAt xi ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr hev]
    have := analyticOrderAt_mul hh hζ
    simp only [Pi.mul_def] at this
    rw [this, hh0, zero_add]
  unfold analyticOrderNatAt
  rw [e]

theorem xi_ne_zero_bset {T : ℝ} (hT : 0 < T) (hzT : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    ∀ z ∈ bset (-1) 2 0 T, xi z ≠ 0 := by
  rintro z (⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩)
  · have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h3])
    rw [this]
    exact xi_real_ne_zero _
  · have hz1 : z ≠ 1 := by
      intro h
      rw [h, one_im] at h3
      linarith
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_im] at h3
      linarith
    by_cases hre : 0 < z.re
    · exact xi_ne_zero_of_re_pos hre hz1 (fun h => hzT z h h3)
    · exact xi_ne_zero_of_re_nonpos (not_lt.mp hre) hz0
  · have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_re] at h3
      norm_num at h3
    exact xi_ne_zero_of_re_nonpos (by rw [h3]; norm_num) hz0
  · have hz1 : z ≠ 1 := by
      intro h
      rw [h, one_re] at h3
      norm_num at h3
    exact xi_ne_zero_of_one_le_re (by rw [h3]; norm_num) hz1

theorem zero_set_eq {T : ℝ} :
    {u : ℂ | u ∈ rect (-1) 2 0 T ∧ xi u = 0} =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  ext u
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hx⟩
    have him : u.im ≠ 0 := by
      intro h0
      apply xi_real_ne_zero u.re
      have : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [h0])
      rw [← this]
      exact hx
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, zero_im] at him
      exact him rfl
    have hu1 : u ≠ 1 := by
      intro h
      rw [h, one_im] at him
      exact him rfl
    have hre : 0 < u.re := by
      by_contra hc
      exact xi_ne_zero_of_re_nonpos (not_lt.mp hc) hu0 hx
    refine ⟨?_, lt_of_le_of_ne h3 (Ne.symm him), h4⟩
    by_contra hz
    exact xi_ne_zero_of_re_pos hre hu1 hz hx
  · rintro ⟨hz, h0, hT'⟩
    have hre0 := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz h0.ne'
    have hre1 : u.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
    have hu1 : u ≠ 1 := by
      intro h
      rw [h, one_im] at h0
      exact lt_irrefl _ h0
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨h0.le, hT'⟩⟩, ?_⟩
    rw [xi_eq_zeta hre0 hu1, hz, mul_zero]

theorem count_eq (T : ℝ) :
    ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℝ) : ℝ) : ℂ) =
      ∑ᶠ u ∈ {u : ℂ | u ∈ rect (-1) 2 0 T ∧ xi u = 0}, (analyticOrderNatAt xi u : ℂ) := by
  rw [OMA.R_arxiv_2509_07792_R1.ofReal_finsum_mem, zero_set_eq]
  refine finsum_mem_congr rfl fun ρ hρ => ?_
  obtain ⟨hz, h0, _⟩ := hρ
  have hre0 := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz h0.ne'
  have hu1 : ρ ≠ 1 := by
    intro h
    rw [h, one_im] at h0
    exact lt_irrefl _ h0
  rw [order_xi_eq hre0 hu1]
  push_cast
  rfl

theorem continuous_deriv_xi : Continuous (deriv xi) :=
  continuous_iff_continuousAt.2 fun z => (xi_differentiable.analyticAt z).deriv.continuousAt

theorem L_contAt {z : ℂ} (hz : xi z ≠ 0) : ContinuousAt (logDeriv xi) z :=
  continuous_deriv_xi.continuousAt.div (xi_differentiable z).continuousAt hz

theorem ii_of_cont {F : ℂ → ℂ} {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, ContinuousAt F (γ t)) :
    IntervalIntegrable (fun t => F (γ t)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  exact ((hF t ht).comp hγ.continuousAt).continuousWithinAt

theorem ii_im {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  have := ContinuousLinearMap.intervalIntegral_comp_comm imCLM hf
  simpa using this.symm

theorem ii_re {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  have := ContinuousLinearMap.intervalIntegral_comp_comm reCLM hf
  simpa using this.symm

theorem L_real (x : ℝ) : (logDeriv xi (x : ℂ)).im = 0 := by
  have h := logDeriv_conj_symm xi_conj (x : ℂ)
  rw [conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem L_left (y : ℝ) :
    (logDeriv xi (((-1 : ℝ) : ℂ) + y * I)).re = -(logDeriv xi (((2 : ℝ) : ℂ) + y * I)).re := by
  have e : ((-1 : ℝ) : ℂ) + y * I = 1 - conj (((2 : ℝ) : ℂ) + y * I) := by
    apply Complex.ext <;> norm_num
  rw [e, logDeriv_one_sub_symm xi_one_sub, logDeriv_conj_symm xi_conj, neg_re, conj_re]

theorem L_top (T x : ℝ) :
    (logDeriv xi ((x : ℂ) + T * I)).im = (logDeriv xi (((1 - x : ℝ) : ℂ) + T * I)).im := by
  have e : (x : ℂ) + T * I = 1 - conj (((1 - x : ℝ) : ℂ) + T * I) := by
    apply Complex.ext <;> simp
  rw [e, logDeriv_one_sub_symm xi_one_sub, logDeriv_conj_symm xi_conj, neg_im, conj_im, neg_neg]

theorem main_identity {T : ℝ} (hT : 0 < T) (hzT : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    π * (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      (∫ y in (0 : ℝ)..T, (logDeriv xi (((2 : ℝ) : ℂ) + y * I)).re) -
        ∫ x in (1 / 2 : ℝ)..2, (logDeriv xi ((x : ℂ) + T * I)).im := by
  set N := ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
    (analyticOrderNatAt riemannZeta ρ : ℝ) with hN
  have hne := xi_ne_zero_bset hT hzT
  have hB := arg_principle xi_differentiable xi_order_ne_top (a := -1) (b := 2) (c := 0) (d := T)
    (by norm_num) hT hne
  rw [← count_eq T, ← hN] at hB
  have hcont : ContinuousOn (logDeriv xi) (bset (-1) 2 0 T) := fun z hz =>
    (L_contAt (hne z hz)).continuousWithinAt
  have hBI := BI_of_continuousOn (a := -1) (b := 2) (c := 0) (d := T) (by norm_num) hT.le hcont
  have him := congrArg Complex.im hB
  unfold bdry at him
  rw [sub_im, add_im, sub_im, I_mul_im, I_mul_im, ii_im hBI.h1, ii_im hBI.h2, ii_re hBI.h3,
    ii_re hBI.h4] at him
  have e1 : ∀ x : ℝ, (logDeriv xi ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    intro x
    rw [ofReal_zero, zero_mul, add_zero]
    exact L_real x
  simp only [e1, L_left, intervalIntegral.integral_zero, intervalIntegral.integral_neg] at him
  have htopc : ContinuousOn (fun x : ℝ => (logDeriv xi ((x : ℂ) + T * I)).im) (Icc (-1) 2) := by
    intro x hx
    have hz : xi ((x : ℂ) + T * I) ≠ 0 := hne _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
    have hγ : ContinuousAt (fun x : ℝ => (x : ℂ) + T * I) x := by fun_prop
    exact (Complex.continuous_im.continuousAt.comp
      ((L_contAt hz).comp_of_eq hγ rfl)).continuousWithinAt
  have hi1 : IntervalIntegrable (fun x : ℝ => (logDeriv xi ((x : ℂ) + T * I)).im) volume (-1)
      (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact htopc.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable (fun x : ℝ => (logDeriv xi ((x : ℂ) + T * I)).im) volume (1 / 2)
      2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact htopc.mono (Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at him
  have hrefl : ∫ x in (-1 : ℝ)..(1 / 2), (logDeriv xi ((x : ℂ) + T * I)).im =
      ∫ x in (1 / 2 : ℝ)..2, (logDeriv xi ((x : ℂ) + T * I)).im := by
    have hc : ∫ x in (-1 : ℝ)..(1 / 2), (logDeriv xi ((x : ℂ) + T * I)).im =
        ∫ x in (-1 : ℝ)..(1 / 2), (fun u : ℝ => (logDeriv xi ((u : ℂ) + T * I)).im) (1 - x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      exact L_top T x
    rw [hc, intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (logDeriv xi ((u : ℂ) + T * I)).im) 1]
    norm_num
  rw [hrefl] at him
  have hr : (2 * (π : ℂ) * I * (N : ℂ)).im = 2 * π * N := by simp
  rw [hr] at him
  linarith

noncomputable def GG (s : ℂ) : ℂ := -((Real.log π : ℝ) : ℂ) / 2 + digamma (s / 2) / 2

noncomputable def AA (s : ℂ) : ℂ := (s - 0)⁻¹ + (s - 1)⁻¹

theorem half_re_pos {s : ℂ} (hs : 0 < s.re) : 0 < (s / 2).re := by
  rw [div_ofNat_re]
  linarith

theorem Gamma_diffAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gamma w := by
  refine differentiableAt_Gamma w fun m hm => ?_
  have := congrArg Complex.re hm
  simp at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem digamma_diffAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ digamma w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (Gamma_diffAt hz).differentiableWithinAt
  have hdd : DifferentiableAt ℂ (deriv Gamma) w :=
    (hd.deriv hopen).differentiableAt (hopen.mem_nhds hw)
  rw [digamma_def]
  show DifferentiableAt ℂ (fun z => deriv Gamma z / Gamma z) w
  exact hdd.div (Gamma_diffAt hw) (Gamma_ne_zero_of_re_pos hw)

theorem GG_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ GG s := by
  have h : DifferentiableAt ℂ (fun z : ℂ => digamma (z / 2)) s :=
    (digamma_diffAt (half_re_pos hs)).comp s (differentiableAt_id.div_const 2)
  show DifferentiableAt ℂ (fun z : ℂ => -((Real.log π : ℝ) : ℂ) / 2 + digamma (z / 2) / 2) s
  exact (differentiableAt_const _).add (h.div_const 2)

theorem digamma_conj (w : ℂ) : digamma (conj w) = conj (digamma w) := by
  rw [digamma_def]
  exact logDeriv_conj_symm Gamma_conj w

theorem GG_conj (s : ℂ) : GG (conj s) = conj (GG s) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e : conj s / 2 = conj (s / 2) := by rw [map_div₀, h2]
  rw [GG, GG, e, digamma_conj, map_add, map_div₀, map_div₀, map_neg, conj_ofReal, h2]

theorem GG_real (x : ℝ) : (GG (x : ℂ)).im = 0 := by
  have h := GG_conj (x : ℂ)
  rw [conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) : logDeriv Gammaℝ s = GG s := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfun : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Gamma (z / 2) := funext Gammaℝ_def
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  rw [Gammaℝ_def] at hG
  have hc : (π : ℂ) ^ (-s / 2) ≠ 0 := left_ne_zero_of_mul hG
  have hg : Gamma (s / 2) ≠ 0 := right_ne_zero_of_mul hG
  have h1 : HasDerivAt (fun z : ℂ => (π : ℂ) ^ (-z / 2))
      ((π : ℂ) ^ (-s / 2) * log π * (-1 / 2)) s :=
    ((hasDerivAt_id' s).neg.div_const 2).const_cpow (c := (π : ℂ)) (Or.inl hpi)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s :=
    (Gamma_diffAt (half_re_pos hs)).comp s (differentiableAt_id.div_const 2)
  rw [hfun, logDeriv_mul s hc hg h1.differentiableAt h2]
  have e1 : logDeriv (fun z : ℂ => (π : ℂ) ^ (-z / 2)) s = -((Real.log π : ℝ) : ℂ) / 2 := by
    rw [logDeriv_apply, h1.deriv, ofReal_log Real.pi_pos.le]
    field_simp
  have e2 : logDeriv (fun z : ℂ => Gamma (z / 2)) s = digamma (s / 2) / 2 := by
    have hc2 := logDeriv_comp (f := Gamma) (g := fun z : ℂ => z / 2) (x := s)
      (Gamma_diffAt (half_re_pos hs)) (differentiableAt_id.div_const 2)
    have hd : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
      rw [deriv_div_const, deriv_id'']
    rw [show (fun z : ℂ => Gamma (z / 2)) = Gamma ∘ fun z : ℂ => z / 2 from rfl, hc2, hd,
      digamma_def]
    ring
  rw [e1, e2, GG]

theorem logDeriv_xi_decomp {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv xi s = AA s + GG s + logDeriv riemannZeta s := by
  have h0 := re_pos_ne_zero hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  have hdG := Gammaℝ_differentiableAt hs
  have hdζ := differentiableAt_riemannZeta h1
  rw [(logDeriv_congr_nhds (xi_eventually_eq hs h1)).eq_of_nhds]
  rw [logDeriv_mul (f := fun z => z * (z - 1) * Gammaℝ z) (g := riemannZeta) s
    (mul_ne_zero (mul_ne_zero h0 hs1) hG) hz (by fun_prop) hdζ]
  rw [logDeriv_mul (f := fun z => z * (z - 1)) (g := Gammaℝ) s (mul_ne_zero h0 hs1) hG
    (by fun_prop) hdG]
  rw [logDeriv_mul (f := fun z => z) (g := fun z => z - 1) s h0 hs1 (by fun_prop) (by fun_prop)]
  rw [logDeriv_id', logDeriv_sub_const, logDeriv_Gammaℝ hs, AA, sub_zero]
  ring

theorem Z_contAt {s : ℂ} (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have hd : ContinuousAt (deriv riemannZeta) s :=
    (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds h1)
  exact hd.div (differentiableAt_riemannZeta h1).continuousAt hz

theorem AA_contAt {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : ContinuousAt AA s := by
  show ContinuousAt (fun z : ℂ => (z - 0)⁻¹ + (z - 1)⁻¹) s
  exact ((continuousAt_id.sub continuousAt_const).inv₀ (by simpa using h0)).add
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr h1))

theorem arg_half_sum {T : ℝ} (hT : 0 < T) :
    (((1 / 2 : ℝ) : ℂ) + T * I - 0).arg + (((1 / 2 : ℝ) : ℂ) + T * I - 1).arg = π := by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + T * I with hzdef
  have hz : z.im = T := by simp [z]
  have e : z - 1 = -(conj z) := by
    apply Complex.ext <;> norm_num [z]
  have hci : (conj z).im < 0 := by
    rw [conj_im, hz]
    linarith
  rw [sub_zero, e, arg_neg_eq_arg_add_pi_of_im_neg hci, arg_conj]
  have : z.arg ≠ π := by
    intro h
    rw [arg_eq_pi_iff, hz] at h
    linarith [h.2]
  rw [if_neg this]
  ring

theorem A_right (T : ℝ) :
    (∫ y in (0 : ℝ)..T, AA (((2 : ℝ) : ℂ) + y * I)).re =
      (((2 : ℝ) : ℂ) + T * I - 0).arg + (((2 : ℝ) : ℂ) + T * I - 1).arg := by
  have i1 : IntervalIntegrable (fun y : ℝ => (((2 : ℝ) : ℂ) + y * I - 0)⁻¹) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.re h
    simp at this
  have i2 : IntervalIntegrable (fun y : ℝ => (((2 : ℝ) : ℂ) + y * I - 1)⁻¹) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.re h
    simp at this
    norm_num at this
  have h1 := ver_int_pos (ρ := 0) (e := 2) (by simp) 0 T
  have h2 := ver_int_pos (ρ := 1) (e := 2) (by norm_num) 0 T
  rw [intervalIntegral.integral_const_mul] at h1 h2
  have hre : ∀ w : ℂ, w.re = (I * w).im := fun w => by simp
  simp only [AA]
  rw [intervalIntegral.integral_add i1 i2, hre, mul_add, h1, h2]
  have e0 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - 0 = ((2 : ℝ) : ℂ) := by simp
  have e1 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - 1 = ((1 : ℝ) : ℂ) := by push_cast; ring
  rw [e0, e1, add_im, sub_im, sub_im, log_im, log_im, log_im, log_im,
    arg_ofReal_of_nonneg (by norm_num), arg_ofReal_of_nonneg (by norm_num)]
  ring

theorem A_top {T : ℝ} (hT : 0 < T) :
    (∫ x in (1 / 2 : ℝ)..2, AA ((x : ℂ) + T * I)).im =
      ((((2 : ℝ) : ℂ) + T * I - 0).arg - (((1 / 2 : ℝ) : ℂ) + T * I - 0).arg) +
        ((((2 : ℝ) : ℂ) + T * I - 1).arg - (((1 / 2 : ℝ) : ℂ) + T * I - 1).arg) := by
  have i1 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + T * I - 0)⁻¹) volume (1 / 2) 2 := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  have i2 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + T * I - 1)⁻¹) volume (1 / 2) 2 := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  simp only [AA]
  rw [intervalIntegral.integral_add i1 i2,
    hor_int (ρ := 0) (e := T) (by simp; linarith) (1 / 2) 2,
    hor_int (ρ := 1) (e := T) (by simp; linarith) (1 / 2) 2]
  simp only [add_im, sub_im, log_im]

theorem A_part {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T, AA (((2 : ℝ) : ℂ) + y * I)).re -
      (∫ x in (1 / 2 : ℝ)..2, AA ((x : ℂ) + T * I)).im = π := by
  rw [A_right, A_top hT]
  linarith [arg_half_sum hT]

theorem G_part {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T, GG (((2 : ℝ) : ℂ) + y * I)).re -
      (∫ x in (1 / 2 : ℝ)..2, GG ((x : ℂ) + T * I)).im =
      (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
        T / 2 * Real.log Real.pi := by
  have hpos : ∀ z ∈ rect (1 / 2) 2 0 T, 0 < z.re := fun z hz => by
    have := hz.1.1
    linarith
  have hcont : ContinuousOn GG (bset (1 / 2) 2 0 T) := fun z hz =>
    (GG_diffAt (hpos z (bset_subset_rect _ _ _ _ (by norm_num) hT.le hz))).continuousAt.continuousWithinAt
  have hBI := BI_of_continuousOn (by norm_num) hT.le hcont
  have hC := bdry_cauchy (F := GG) (a := 1 / 2) (b := 2) (c := 0) (d := T) (by norm_num) hT.le
    (fun z hz => (GG_diffAt (hpos z hz)).differentiableWithinAt)
  have him := congrArg Complex.im hC
  unfold bdry at him
  rw [sub_im, add_im, sub_im, I_mul_im, I_mul_im, ii_im hBI.h1, ii_im hBI.h2, ii_re hBI.h3,
    ii_re hBI.h4, zero_im] at him
  have e1 : ∀ x : ℝ, (GG ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    intro x
    rw [ofReal_zero, zero_mul, add_zero]
    exact GG_real x
  simp only [e1, intervalIntegral.integral_zero] at him
  have e4 : ∀ y : ℝ, (GG (((1 / 2 : ℝ) : ℂ) + y * I)).re =
      -Real.log π / 2 + (digamma (1 / 4 + y / 2 * I)).re / 2 := by
    intro y
    have ha : (((1 / 2 : ℝ) : ℂ) + y * I) / 2 = 1 / 4 + y / 2 * I := by push_cast; ring
    rw [GG, ha, add_re, div_ofNat_re, div_ofNat_re, neg_re, ofReal_re]
  simp only [e4] at him
  have hdi : IntervalIntegrable (fun y : ℝ => (digamma (1 / 4 + y / 2 * I)).re / 2) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine (Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun y => ?_)).div_const 2
    have hγ : ContinuousAt (fun y : ℝ => (1 / 4 : ℂ) + y / 2 * I) y := by fun_prop
    exact (digamma_diffAt (by norm_num)).continuousAt.comp_of_eq hγ rfl
  rw [intervalIntegral.integral_add intervalIntegrable_const hdi, intervalIntegral.integral_const,
    intervalIntegral.integral_div, smul_eq_mul] at him
  simp only [ofReal_ofNat] at *
  have hT2 : (T - 0) * (-Real.log π / 2) = -(T / 2 * Real.log π) := by ring
  rw [hT2] at him
  have hfin : (∫ x in (1 / 2 : ℝ)..2, (GG ((x : ℂ) + T * I)).im) =
      (∫ x in (1 / 2 : ℝ)..2, GG ((x : ℂ) + T * I)).im := (ii_im hBI.h2).symm
  have hfin2 : (∫ y in (0 : ℝ)..T, (GG (2 + y * I)).re) =
      (∫ y in (0 : ℝ)..T, GG (2 + y * I)).re := by
    have := (ii_re hBI.h3).symm
    simpa using this
  linarith

theorem solution_core : OMA.R_arxiv_2509_07792_R1_H1_R1.H1 := by
  intro T hT hzT
  have hmain := main_identity hT hzT
  have hR2 : ∀ y : ℝ, 0 < (((2 : ℝ) : ℂ) + y * I).re ∧ (((2 : ℝ) : ℂ) + y * I) ≠ 1 ∧
      (((2 : ℝ) : ℂ) + y * I) ≠ 0 ∧ riemannZeta (((2 : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro y
    have hre : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
    refine ⟨by rw [hre]; norm_num, ?_, ?_,
      riemannZeta_ne_zero_of_one_lt_re (by rw [hre]; norm_num)⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre, one_re] at this
      norm_num at this
    · intro h
      have := congrArg Complex.re h
      rw [hre, zero_re] at this
      norm_num at this
  have hTp : ∀ x ∈ Icc (1 / 2 : ℝ) 2, 0 < ((x : ℂ) + T * I).re ∧ ((x : ℂ) + T * I) ≠ 1 ∧
      ((x : ℂ) + T * I) ≠ 0 ∧ riemannZeta ((x : ℂ) + T * I) ≠ 0 := by
    intro x hx
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have him : ((x : ℂ) + T * I).im = T := by simp
    refine ⟨by rw [hre]; linarith [hx.1], ?_, ?_, fun h => hzT _ h him⟩
    · intro h
      have := congrArg Complex.im h
      rw [him, one_im] at this
      linarith
    · intro h
      have := congrArg Complex.im h
      rw [him, zero_im] at this
      linarith
  have cR : Continuous fun y : ℝ => ((2 : ℝ) : ℂ) + y * I := by fun_prop
  have cT : Continuous fun x : ℝ => (x : ℂ) + T * I := by fun_prop
  have h12 : (1 / 2 : ℝ) ≤ 2 := by norm_num
  have iLR : IntervalIntegrable (fun y : ℝ => logDeriv xi (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    ii_of_cont cR hT.le fun y _ =>
      L_contAt (xi_ne_zero_of_re_pos (hR2 y).1 (hR2 y).2.1 (hR2 y).2.2.2)
  have iAR : IntervalIntegrable (fun y : ℝ => AA (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    ii_of_cont cR hT.le fun y _ => AA_contAt (hR2 y).2.2.1 (hR2 y).2.1
  have iGR : IntervalIntegrable (fun y : ℝ => GG (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    ii_of_cont cR hT.le fun y _ => (GG_diffAt (hR2 y).1).continuousAt
  have iZR : IntervalIntegrable
      (fun y : ℝ => logDeriv riemannZeta (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    ii_of_cont cR hT.le fun y _ => Z_contAt (hR2 y).2.1 (hR2 y).2.2.2
  have iLT : IntervalIntegrable (fun x : ℝ => logDeriv xi ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    ii_of_cont cT h12 fun x hx =>
      L_contAt (xi_ne_zero_of_re_pos (hTp x hx).1 (hTp x hx).2.1 (hTp x hx).2.2.2)
  have iAT : IntervalIntegrable (fun x : ℝ => AA ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    ii_of_cont cT h12 fun x hx => AA_contAt (hTp x hx).2.2.1 (hTp x hx).2.1
  have iGT : IntervalIntegrable (fun x : ℝ => GG ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    ii_of_cont cT h12 fun x hx => (GG_diffAt (hTp x hx).1).continuousAt
  have iZT : IntervalIntegrable (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + T * I))
      volume (1 / 2) 2 :=
    ii_of_cont cT h12 fun x hx => Z_contAt (hTp x hx).2.1 (hTp x hx).2.2.2
  have hRdec : ∫ y in (0 : ℝ)..T, logDeriv xi (((2 : ℝ) : ℂ) + y * I) =
      (∫ y in (0 : ℝ)..T, AA (((2 : ℝ) : ℂ) + y * I)) +
        (∫ y in (0 : ℝ)..T, GG (((2 : ℝ) : ℂ) + y * I)) +
          ∫ y in (0 : ℝ)..T, logDeriv riemannZeta (((2 : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_add iAR iGR,
      ← intervalIntegral.integral_add (iAR.add iGR) iZR]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact logDeriv_xi_decomp (hR2 y).1 (hR2 y).2.1 (hR2 y).2.2.2
  have hTdec : ∫ x in (1 / 2 : ℝ)..2, logDeriv xi ((x : ℂ) + T * I) =
      (∫ x in (1 / 2 : ℝ)..2, AA ((x : ℂ) + T * I)) +
        (∫ x in (1 / 2 : ℝ)..2, GG ((x : ℂ) + T * I)) +
          ∫ x in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((x : ℂ) + T * I) := by
    rw [← intervalIntegral.integral_add iAT iGT,
      ← intervalIntegral.integral_add (iAT.add iGT) iZT]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h12] at hx
    exact logDeriv_xi_decomp (hTp x hx).1 (hTp x hx).2.1 (hTp x hx).2.2.2
  rw [← ii_re iLR, ← ii_im iLT, hRdec, hTdec, add_re, add_re, add_im, add_im, ii_re iZR,
    ii_im iZT] at hmain
  have hA := A_part hT
  have hG := G_part hT
  simp only [ofReal_ofNat] at hmain hA hG
  have hpi0 : π ≠ 0 := Real.pi_ne_zero
  set N := ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
    (analyticOrderNatAt riemannZeta ρ : ℝ) with hN
  set X := (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
    T / 2 * Real.log Real.pi with hX
  set V := ∫ t in (0 : ℝ)..T, (logDeriv riemannZeta (2 + t * I)).re with hV
  set W := ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im with hW
  have key : π * N = X + π + (V - W) := by linarith
  have e : X / π + 1 + (V - W) / π = (X + π + (V - W)) / π := by
    rw [add_div, add_div, div_self hpi0]
  rw [e, eq_div_iff hpi0]
  linear_combination key

end OMA.P_arxiv_2509_07792_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H1 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H1.solution_core
