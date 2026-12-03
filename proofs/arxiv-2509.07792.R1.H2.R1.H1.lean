import OMAReductions.R_arxiv_2509_07792_R1_H2_R1

namespace OMA.P_arxiv_2509_07792_R1_H2_R1_H1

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

theorem arg_principle_weighted {f h : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hh : DifferentiableOn ℂ h U)
    (hfin : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤)
    (hfinD : (MeromorphicOn.divisor f U).support.Finite)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hRU : rect a b c d ⊆ U)
    (hb : ∀ z ∈ bset a b c d, f z ≠ 0) :
    bdry (fun s => logDeriv f s * h s) a b c d =
      2 * π * I * ∑ᶠ u ∈ {u : ℂ | u ∈ rect a b c d ∧ f u = 0},
        (analyticOrderNatAt f u : ℂ) * h u := by
  classical
  have hBR : bset a b c d ⊆ rect a b c d := bset_subset_rect a b c d hab.le hcd.le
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
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hsU) fun z hz => heqU hz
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
  have hdsl : ∀ i ∈ Fs, DifferentiableOn ℂ (dslope h i) U := fun i hi =>
    (differentiableOn_dslope (hUo.mem_nhds (hFsU i hi))).mpr hh
  have hlogd : ∀ s ∈ bset a b c d,
      logDeriv f s * h s = ∑ i ∈ Fs, ((D i : ℂ) * h i) * (s - i)⁻¹ +
        (∑ i ∈ Fs, (D i : ℂ) * dslope h i s + logDeriv g s * h s) := by
    intro s hs
    rw [hlog s hs, add_mul, Finset.sum_mul, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsi' : s - i ≠ 0 := sub_ne_zero.mpr (hsi s hs i hi)
    rw [dslope_of_ne _ (hsi s hs i hi), slope_def_field]
    field_simp
    ring
  have hgd : DifferentiableOn ℂ (logDeriv g) (rect a b c d) := by
    intro s hs
    have hsU := hRU hs
    have h1 : DifferentiableAt ℂ (fun z => deriv g z / g z) s :=
      (hg_an s hsU).deriv.differentiableAt.div (hg_an s hsU).differentiableAt (hg_ne ⟨s, hsU⟩)
    exact h1.differentiableWithinAt
  have hrest : DifferentiableOn ℂ
      (fun s => ∑ i ∈ Fs, (D i : ℂ) * dslope h i s + logDeriv g s * h s) (rect a b c d) := by
    refine DifferentiableOn.add ?_ (hgd.mul (hh.mono hRU))
    have := DifferentiableOn.fun_sum (u := Fs) (fun i hi =>
      ((hdsl i hi).mono hRU).const_mul (D i : ℂ))
    exact this
  have hBIsum : BI (fun s => ∑ i ∈ Fs, ((D i : ℂ) * h i) * (s - i)⁻¹) a b c d := by
    refine BI_of_continuousOn hab.le hcd.le ?_
    refine continuousOn_finsetSum _ fun i hi => ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsi s hs i hi))
  have hBIi : ∀ i ∈ Fs, BI (fun s => ((D i : ℂ) * h i) * (s - i)⁻¹) a b c d := by
    intro i hi
    refine BI_of_continuousOn hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsi s hs i hi))
  have hBIr : BI (fun s => ∑ i ∈ Fs, (D i : ℂ) * dslope h i s + logDeriv g s * h s) a b c d :=
    BI_of_continuousOn hab.le hcd.le (hrest.continuousOn.mono hBR)
  have hwind : ∀ i ∈ Fs, bdry (fun s => ((D i : ℂ) * h i) * (s - i)⁻¹) a b c d =
      if i ∈ rect a b c d then ((D i : ℂ) * h i) * (2 * π * I) else 0 := by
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
  rw [bdry_congr hab.le hcd.le hlogd, bdry_add hBIsum hBIr, bdry_cauchy hab.le hcd.le hrest,
    add_zero, bdry_sum Fs _ hBIi, Finset.sum_congr rfl hwind, ← Finset.sum_filter]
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

theorem convex_thick (a b c d : ℝ) :
    Convex ℝ (Ioo a b ×ℂ Ioo c d) := by
  have h : (Ioo a b ×ℂ Ioo c d) =
      ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b}) ∩ ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < d}) := by
    ext z
    simp [Complex.mem_reProdIm, Set.mem_Ioo]
  rw [h]
  exact Convex.inter (Convex.inter (convex_halfSpace_re_gt a) (convex_halfSpace_re_lt b))
    (Convex.inter (convex_halfSpace_im_gt c) (convex_halfSpace_im_lt d))

theorem zeta_rect {n : ℕ} {c d : ℝ} (hc : 0 < c) (hcd : c < d)
    (hreg : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ c ∧ ρ.im ≠ d) :
    bdry (fun s => logDeriv riemannZeta s * iteratedDeriv n riemannZeta s) (-1 / 4) 2 c d =
      2 * π * I * ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ c < ρ.im ∧ ρ.im ≤ d},
        (analyticOrderNatAt riemannZeta ρ : ℂ) * iteratedDeriv n riemannZeta ρ := by
  set δ : ℝ := c / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set U : Set ℂ := Ioo (-1 / 4 - δ) (2 + δ) ×ℂ Ioo (c - δ) (d + δ) with hU
  set K : Set ℂ := Icc (-1 / 4 - δ) (2 + δ) ×ℂ Icc (c - δ) (d + δ) with hK
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hUK : U ⊆ K := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hK1 : K ⊆ ({1}ᶜ : Set ℂ) := by
    intro z hz h1
    rw [Set.mem_singleton_iff.mp h1] at hz
    have := hz.2.1
    simp only [one_im] at this
    linarith
  have han : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := analyticOn_riemannZeta
  have hfU : AnalyticOnNhd ℂ riemannZeta U := han.mono (hUK.trans hK1)
  have hhU : DifferentiableOn ℂ (iteratedDeriv n riemannZeta) U := by
    rw [iteratedDeriv_eq_iterate]
    exact ((han.iterated_deriv n).mono (hUK.trans hK1)).differentiableOn
  have hpt : (2 + c * I : ℂ) ∈ U := by
    have h1 : (2 + c * I : ℂ).re = 2 := by simp
    have h2 : (2 + c * I : ℂ).im = c := by simp
    refine ⟨?_, ?_⟩
    · show (2 + c * I : ℂ).re ∈ Ioo (-1 / 4 - δ) (2 + δ)
      rw [h1]
      constructor <;> linarith
    · show (2 + c * I : ℂ).im ∈ Ioo (c - δ) (d + δ)
      rw [h2]
      constructor <;> linarith
  have hpt0 : analyticOrderAt riemannZeta (2 + c * I) ≠ ⊤ := by
    have hz : riemannZeta (2 + c * I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by norm_num)
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hz)]
    exact ENat.zero_ne_top
  have hfin : ∀ z ∈ U, analyticOrderAt riemannZeta z ≠ ⊤ := fun z hz =>
    hfU.analyticOrderAt_ne_top_of_isPreconnected (convex_thick _ _ _ _).isPreconnected hpt hz hpt0
  have hfinD : (MeromorphicOn.divisor riemannZeta U).support.Finite :=
    MeromorphicOn.divisor_support_finite_of_subset ((han.mono hK1).meromorphicOn) hKc hUK
  have hRU : rect (-1 / 4) 2 c d ⊆ U := by
    rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hb : ∀ z ∈ bset (-1 / 4) 2 c d, riemannZeta z ≠ 0 := by
    rintro z (⟨_, h2 | h2⟩ | ⟨h1, h2 | h2⟩) hz
    · exact (hreg z hz).1 h2
    · exact (hreg z hz).2 h2
    · have him : z.im ≠ 0 := by linarith [h1.1]
      have := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz him
      linarith
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [h2]; norm_num) hz
  have hset : {u : ℂ | u ∈ rect (-1 / 4) 2 c d ∧ riemannZeta u = 0} =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ c < ρ.im ∧ ρ.im ≤ d} := by
    ext ρ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, ⟨h3, h4⟩⟩, hz⟩
      refine ⟨hz, lt_of_le_of_ne h3 (fun h => (hreg ρ hz).1 h.symm), h4⟩
    · rintro ⟨hz, h3, h4⟩
      have hre1 : ρ.re < 1 := by
        by_contra h
        exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
      have hre0 := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz (by linarith)
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h3.le, h4⟩⟩, hz⟩
  rw [arg_principle_weighted hUo hfU hhU hfin hfinD (by norm_num) hcd hRU hb, hset]

theorem solution_core : OMA.R_arxiv_2509_07792_R1_H2_R1.H1 := by
  intro n c d hc hcd hreg
  rw [← zeta_rect hc hcd hreg, bdry]
  push_cast
  ring

end OMA.P_arxiv_2509_07792_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1.H1 :=
  OMA.P_arxiv_2509_07792_R1_H2_R1_H1.solution_core
