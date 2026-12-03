import OMAReductions.R_arxiv_2509_07792_R1_H2_R1

namespace OMA.P_arxiv_2509_07792_R1_H2_R1_H3

open Complex Filter Topology MeasureTheory Set Metric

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

theorem zeta_bound_15 {T : ℝ} (hT : 20 ≤ T) {s : ℂ} (h1 : -3 / 8 ≤ s.re)
    (h3 : |s.im - T| ≤ 4) : ‖riemannZeta s‖ ≤ KA * T ^ (15 / 16 : ℝ) := by
  have hZ := Z3_nonneg
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hpos : 0 ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 := by positivity
  have hP1 : 1 ≤ T ^ (15 / 16 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  rcases le_or_gt s.re (3 / 2) with h2 | h2
  · have h := zeta_growth_aux hT (by linarith) h2 h3
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
    have he : Real.exp ((3 / 4 - s.re / 2) * Real.log T) ≤ T ^ (15 / 16 : ℝ) := by
      rw [Real.rpow_def_of_pos hT0]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ 15 / 16 - (3 / 4 - s.re / 2) by linarith) hL0]
    calc ‖riemannZeta s‖ ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 *
          Real.exp ((3 / 4 - s.re / 2) * Real.log T) := h
      _ ≤ 12 * Real.exp (9 / 4) * (Z3 + 1) * Real.exp 16 * T ^ (15 / 16 : ℝ) := by gcongr
      _ ≤ KA * T ^ (15 / 16 : ℝ) := by unfold KA; nlinarith
  · have h := norm_zeta_le_Z3 h2.le
    calc ‖riemannZeta s‖ ≤ Z3 := h
      _ ≤ Z3 * T ^ (15 / 16 : ℝ) := by nlinarith
      _ ≤ KA * T ^ (15 / 16 : ℝ) := by unfold KA; nlinarith

theorem iteratedDeriv_zeta_bound (k : ℕ) {T : ℝ} (hT : 20 ≤ T) {s : ℂ} (h1 : -1 / 4 ≤ s.re)
    (h3 : |s.im - T| ≤ 3) :
    ‖iteratedDeriv k riemannZeta s‖ ≤ k.factorial * KA / (1 / 8) ^ k * T ^ (15 / 16 : ℝ) := by
  have hre : ∀ z ∈ closedBall s (1 / 8), -3 / 8 ≤ z.re ∧ |z.im - T| ≤ 4 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1' := abs_re_le_norm (z - s)
    have h2' := abs_im_le_norm (z - s)
    rw [sub_re] at h1'
    rw [sub_im] at h2'
    constructor
    · linarith [neg_abs_le (z.re - s.re)]
    · calc |z.im - T| = |(z.im - s.im) + (s.im - T)| := by ring_nf
        _ ≤ |z.im - s.im| + |s.im - T| := abs_add_le _ _
        _ ≤ 4 := by linarith
  have hd : DiffContOnCl ℂ riemannZeta (ball s (1 / 8)) := by
    refine differentiableOn_riemannZeta.diffContOnCl_ball ?_
    intro z hz hz1
    have := (hre z hz).2
    rw [Set.mem_singleton_iff.mp hz1, one_im, zero_sub, abs_neg, abs_of_pos (by linarith)] at this
    linarith
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num) hd
    (C := KA * T ^ (15 / 16 : ℝ)) (fun z hz =>
      zeta_bound_15 hT (hre z (sphere_subset_closedBall hz)).1
        (hre z (sphere_subset_closedBall hz)).2)
  calc ‖iteratedDeriv k riemannZeta s‖ ≤ k.factorial * (KA * T ^ (15 / 16 : ℝ)) / (1 / 8) ^ k := h
    _ = k.factorial * KA / (1 / 8) ^ k * T ^ (15 / 16 : ℝ) := by ring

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

theorem diff_bound (n : ℕ) {T : ℝ} (hT : 20 ≤ T) {ρ s : ℂ} (hρre : 0 < ρ.re)
    (hρim : |ρ.im - T| ≤ 3) (hsre : -1 / 4 ≤ s.re) (hsim : s.im = T) :
    ‖iteratedDeriv n riemannZeta s - iteratedDeriv n riemannZeta ρ‖ ≤
      (n + 1).factorial * KA / (1 / 8) ^ (n + 1) * T ^ (15 / 16 : ℝ) * ‖s - ρ‖ := by
  have hseg : ∀ w ∈ segment ℝ ρ s, -1 / 4 ≤ w.re ∧ |w.im - T| ≤ 3 := by
    intro w hw
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
    constructor
    · nlinarith
    · have e : a * ρ.im + b * s.im - T = a * (ρ.im - T) := by
        rw [hsim]
        linear_combination T * hab
      rw [e, abs_mul, abs_of_nonneg ha]
      nlinarith [abs_nonneg (ρ.im - T)]
  have han : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := analyticOn_riemannZeta
  have hd : ∀ w ∈ segment ℝ ρ s, DifferentiableAt ℂ (iteratedDeriv n riemannZeta) w := by
    intro w hw
    have hw1 : w ∈ ({1}ᶜ : Set ℂ) := by
      intro h
      have := (hseg w hw).2
      rw [Set.mem_singleton_iff.mp h, one_im, zero_sub, abs_neg, abs_of_pos (by linarith)] at this
      linarith
    rw [iteratedDeriv_eq_iterate]
    exact (han.iterated_deriv n w hw1).differentiableAt
  have hb : ∀ w ∈ segment ℝ ρ s, ‖deriv (iteratedDeriv n riemannZeta) w‖ ≤
      (n + 1).factorial * KA / (1 / 8) ^ (n + 1) * T ^ (15 / 16 : ℝ) := by
    intro w hw
    rw [← iteratedDeriv_succ]
    exact iteratedDeriv_zeta_bound (n + 1) hT (hseg w hw).1 (hseg w hw).2
  exact Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_segment ρ s)
    (left_mem_segment ℝ ρ s) (right_mem_segment ℝ ρ s)


theorem integral_bound (n : ℕ) {T : ℝ} (hT : 20 ≤ T)
    (hz : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) (Z : Finset ℂ) (m : ℂ → ℕ) (BL : ℝ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ T ∧ |ρ.im - T| ≤ 3)
    (hE : ∀ x : ℝ, -1 / 4 ≤ x → x ≤ 2 →
      ‖logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)‖ ≤ BL) :
    ‖∫ x : ℝ in (-1 / 4 : ℝ)..2,
        logDeriv riemannZeta (x + T * I) * iteratedDeriv n riemannZeta (x + T * I)‖ ≤
      (∑ ρ ∈ Z, (m ρ : ℝ)) * (n.factorial * KA / (1 / 8) ^ n * T ^ (15 / 16 : ℝ)) *
          (2 * (4 + Real.pi)) +
        (BL * (n.factorial * KA / (1 / 8) ^ n * T ^ (15 / 16 : ℝ)) +
          (∑ ρ ∈ Z, (m ρ : ℝ)) * ((n + 1).factorial * KA / (1 / 8) ^ (n + 1) *
            T ^ (15 / 16 : ℝ))) * |2 - (-1 / 4 : ℝ)| := by
  set Bn := n.factorial * KA / (1 / 8) ^ n * T ^ (15 / 16 : ℝ) with hBn
  set Bn1 := (n + 1).factorial * KA / (1 / 8) ^ (n + 1) * T ^ (15 / 16 : ℝ) with hBn1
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
  have hFc : Continuous fun x : ℝ =>
      logDeriv riemannZeta (x + T * I) * iteratedDeriv n riemannZeta (x + T * I) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (OMA.R_arxiv_2509_07792_R1_H2_R1.continuousAt_F n (hsne1 x) (hsz x)).comp
      (f := fun x : ℝ => (x : ℂ) + T * I) (by fun_prop)
  have hmc : ∀ ρ ∈ Z, Continuous fun x : ℝ =>
      ((m ρ : ℂ) * iteratedDeriv n riemannZeta ρ) * (1 / ((x : ℂ) + T * I - ρ)) :=
    fun ρ hρ => continuous_const.mul (continuous_const.div (by fun_prop) fun x => hsρ x ρ hρ)
  have hmainc : Continuous fun x : ℝ => ∑ ρ ∈ Z,
      ((m ρ : ℂ) * iteratedDeriv n riemannZeta ρ) * (1 / ((x : ℂ) + T * I - ρ)) :=
    continuous_finsetSum _ hmc
  have hint_main : (∫ x : ℝ in (-1 / 4 : ℝ)..2, ∑ ρ ∈ Z,
      ((m ρ : ℂ) * iteratedDeriv n riemannZeta ρ) * (1 / ((x : ℂ) + T * I - ρ))) =
      ∑ ρ ∈ Z, ((m ρ : ℂ) * iteratedDeriv n riemannZeta ρ) *
        ∫ x : ℝ in (-1 / 4 : ℝ)..2, 1 / ((x : ℂ) + T * I - ρ) := by
    rw [intervalIntegral.integral_finsetSum (fun ρ hρ => (hmc ρ hρ).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hsplit : (∫ x : ℝ in (-1 / 4 : ℝ)..2,
      logDeriv riemannZeta (x + T * I) * iteratedDeriv n riemannZeta (x + T * I)) =
      (∫ x : ℝ in (-1 / 4 : ℝ)..2, ∑ ρ ∈ Z,
        ((m ρ : ℂ) * iteratedDeriv n riemannZeta ρ) * (1 / ((x : ℂ) + T * I - ρ))) +
      ∫ x : ℝ in (-1 / 4 : ℝ)..2,
        (logDeriv riemannZeta (x + T * I) * iteratedDeriv n riemannZeta (x + T * I) -
          ∑ ρ ∈ Z, ((m ρ : ℂ) * iteratedDeriv n riemannZeta ρ) *
            (1 / ((x : ℂ) + T * I - ρ))) := by
    rw [intervalIntegral.integral_sub (hFc.intervalIntegrable _ _)
      (hmainc.intervalIntegrable _ _)]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hint_main]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hZ ρ hρ
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hb := iteratedDeriv_zeta_bound n hT (by linarith : -1 / 4 ≤ ρ.re) h4
    have hp := pole_integral_bound h1 h2 h3 h4
    have hBn0 : 0 ≤ Bn := (norm_nonneg _).trans hb
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hp (norm_nonneg _)
      (mul_nonneg (by positivity) hBn0)
  · refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hx1 : -1 / 4 ≤ x := hx.1.le
    have hx2 : x ≤ 2 := hx.2
    have hid : logDeriv riemannZeta (x + T * I) * iteratedDeriv n riemannZeta (x + T * I) -
        ∑ ρ ∈ Z, ((m ρ : ℂ) * iteratedDeriv n riemannZeta ρ) * (1 / ((x : ℂ) + T * I - ρ)) =
        (logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)) *
            iteratedDeriv n riemannZeta (x + T * I) +
          ∑ ρ ∈ Z, (m ρ : ℂ) * ((iteratedDeriv n riemannZeta (x + T * I) -
            iteratedDeriv n riemannZeta ρ) / ((x : ℂ) + T * I - ρ)) := by
      have h1 : ∑ ρ ∈ Z, (m ρ : ℂ) * ((iteratedDeriv n riemannZeta (x + T * I) -
            iteratedDeriv n riemannZeta ρ) / ((x : ℂ) + T * I - ρ)) =
          (∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)) * iteratedDeriv n riemannZeta (x + T * I) -
            ∑ ρ ∈ Z, ((m ρ : ℂ) * iteratedDeriv n riemannZeta ρ) *
              (1 / ((x : ℂ) + T * I - ρ)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        ring
      rw [h1]
      ring
    rw [hid]
    have hEx := hE x hx1 hx2
    have hBL : 0 ≤ BL := (norm_nonneg _).trans hEx
    have hζx : ‖iteratedDeriv n riemannZeta ((x : ℂ) + T * I)‖ ≤ Bn :=
      iteratedDeriv_zeta_bound n hT (by simpa using hx1) (by simp)
    have hsum : ‖∑ ρ ∈ Z, (m ρ : ℂ) * ((iteratedDeriv n riemannZeta (x + T * I) -
        iteratedDeriv n riemannZeta ρ) / ((x : ℂ) + T * I - ρ))‖ ≤
        (∑ ρ ∈ Z, (m ρ : ℝ)) * Bn1 := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hZ ρ hρ
      rw [norm_mul, Complex.norm_natCast]
      gcongr
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hsρ x ρ hρ))]
      have hd := diff_bound n hT (s := (x : ℂ) + T * I) h1 h4 (by simpa using hx1) (by simp)
      rw [show (x : ℂ) + T * I - ρ = (x : ℂ) + T * I - ρ from rfl]
      exact hd
    calc ‖(logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)) *
            iteratedDeriv n riemannZeta (x + T * I) +
          ∑ ρ ∈ Z, (m ρ : ℂ) * ((iteratedDeriv n riemannZeta (x + T * I) -
            iteratedDeriv n riemannZeta ρ) / ((x : ℂ) + T * I - ρ))‖
        ≤ ‖logDeriv riemannZeta (x + T * I) - ∑ ρ ∈ Z, (m ρ : ℂ) / ((x : ℂ) + T * I - ρ)‖ *
            ‖iteratedDeriv n riemannZeta (x + T * I)‖ +
          ‖∑ ρ ∈ Z, (m ρ : ℂ) * ((iteratedDeriv n riemannZeta (x + T * I) -
            iteratedDeriv n riemannZeta ρ) / ((x : ℂ) + T * I - ρ))‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ BL * Bn + (∑ ρ ∈ Z, (m ρ : ℝ)) * Bn1 := by gcongr

theorem main_bound (n : ℕ) : ∃ C₁ C₂ : ℝ, ∀ T : ℝ, 20 ≤ T →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) →
    ‖∫ x : ℝ in (-1 / 4 : ℝ)..2,
        logDeriv riemannZeta (x + T * I) * iteratedDeriv n riemannZeta (x + T * I)‖ ≤
      T ^ (15 / 16 : ℝ) * (C₁ * Real.log T + C₂) := by
  have hKA := KA_ge
  set Dn : ℝ := n.factorial * KA / (1 / 8) ^ n with hDn
  set Dn1 : ℝ := (n + 1).factorial * KA / (1 / 8) ^ (n + 1) with hDn1
  have hDn0 : 0 ≤ Dn := by positivity
  have hDn10 : 0 ≤ Dn1 := by positivity
  have hl2019 : 0 < Real.log (20 / 19) := Real.log_pos (by norm_num)
  set q : ℝ := 1 / Real.log (20 / 19) with hq
  have hq0 : 0 < q := by positivity
  have hl19 : 0 ≤ Real.log 19 := Real.log_nonneg (by norm_num)
  set α : ℝ := q * (2 * (4 + Real.pi) * Dn + 9 / 4 * Dn1) +
    9 / 4 * 1184 * Dn * (1 + q * Real.log 19) with hα
  set β : ℝ := 9 / 4 * 1184 * Dn with hβ
  set a : ℝ := Real.log (3 * KA) with ha
  have hα0 : 0 ≤ α := by positivity
  refine ⟨α, α * a + β, fun T hT hz => ?_⟩
  have hT0 : 0 < T := by linarith
  set c : ℂ := 2 + T * I with hc
  have hP0 : 0 ≤ T ^ (15 / 16 : ℝ) := by positivity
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
  obtain ⟨Z, hZ, hN, hL⟩ := landau hball hc0 hM1 hM
  set ℓ := Real.log (KA * T / ‖riemannZeta c‖) with hℓ
  have hcn0 : 0 < ‖riemannZeta c‖ := by linarith
  have hℓa : ℓ ≤ a + Real.log T := by
    rw [hℓ, ha, ← Real.log_mul (by positivity) hT0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hcn0]
    nlinarith
  have hZprop : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ T ∧ |ρ.im - T| ≤ 3 := by
    intro ρ hρ
    obtain ⟨hρb, hρ0⟩ := hZ ρ hρ
    rw [mem_closedBall, dist_eq_norm] at hρb
    have h2 := abs_im_le_norm (ρ - c)
    have e2 : (ρ - c).im = ρ.im - T := by rw [hc]; simp
    rw [e2] at h2
    have himpos : 0 < ρ.im := by linarith [neg_abs_le (ρ.im - T)]
    refine ⟨OMA.R_arxiv_2509_07792_R1.zero_re_pos hρ0 himpos.ne', ?_, hz ρ hρ0, by linarith⟩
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
    exact hL _ hmem (fun h => hz _ h (by simp))
  have hb := integral_bound n hT hz Z (analyticOrderNatAt riemannZeta) BL hZprop hE
  set N : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) with hNdef
  have hNq : N ≤ ℓ * q := by
    rw [hq, ← div_eq_mul_one_div]
    exact hN
  rw [show |2 - (-1 / 4 : ℝ)| = 9 / 4 by norm_num] at hb
  calc _ ≤ N * (Dn * T ^ (15 / 16 : ℝ)) * (2 * (4 + Real.pi)) +
        (BL * (Dn * T ^ (15 / 16 : ℝ)) + N * (Dn1 * T ^ (15 / 16 : ℝ))) * (9 / 4) := hb
    _ = T ^ (15 / 16 : ℝ) * (N * (2 * (4 + Real.pi) * Dn + 9 / 4 * Dn1) + 9 / 4 * BL * Dn) := by
        ring
    _ ≤ T ^ (15 / 16 : ℝ) * (ℓ * q * (2 * (4 + Real.pi) * Dn + 9 / 4 * Dn1) +
          9 / 4 * BL * Dn) := by gcongr
    _ = T ^ (15 / 16 : ℝ) * (ℓ * α + β) := by
        rw [hBL, hα, hβ, hq]
        ring
    _ ≤ T ^ (15 / 16 : ℝ) * ((a + Real.log T) * α + β) := by gcongr
    _ = T ^ (15 / 16 : ℝ) * (α * Real.log T + (α * a + β)) := by ring

theorem solution_core : OMA.R_arxiv_2509_07792_R1_H2_R1.H3 := by
  intro n ε hε
  obtain ⟨C₁, C₂, hC⟩ := main_bound n
  have h1 : ∀ᶠ T : ℝ in atTop, |C₁| * Real.log T ≤ ε / 2 * T ^ (1 / 16 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).bound
      (show 0 < ε / 2 / (|C₁| + 1) by positivity)
    filter_upwards [hlo, eventually_ge_atTop 1] with T hT hT1
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ T ^ (1 / 16 : ℝ))] at hT
    calc |C₁| * Real.log T ≤ (|C₁| + 1) * Real.log T := by gcongr; linarith
      _ ≤ (|C₁| + 1) * (ε / 2 / (|C₁| + 1) * T ^ (1 / 16 : ℝ)) := by gcongr
      _ = ε / 2 * T ^ (1 / 16 : ℝ) := by field_simp
  have h2 : ∀ᶠ T : ℝ in atTop, |C₂| ≤ ε / 2 * T ^ (1 / 16 : ℝ) := by
    have ht : Tendsto (fun T : ℝ => T ^ (1 / 16 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [ht.eventually_ge_atTop (2 * |C₂| / ε)] with T hT
    calc |C₂| = ε / 2 * (2 * |C₂| / ε) := by field_simp
      _ ≤ ε / 2 * T ^ (1 / 16 : ℝ) := by gcongr
  filter_upwards [h1, h2, eventually_ge_atTop 20] with T hT1 hT2 hT20 hz
  have hb := hC T hT20 hz
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hP : T ^ (15 / 16 : ℝ) * T ^ (1 / 16 : ℝ) = T := by
    rw [← Real.rpow_add hT0]
    norm_num
  have hP0 : 0 ≤ T ^ (15 / 16 : ℝ) := by positivity
  have hle : C₁ * Real.log T + C₂ ≤ ε / 2 * T ^ (1 / 16 : ℝ) + ε / 2 * T ^ (1 / 16 : ℝ) := by
    have e1 : C₁ * Real.log T ≤ |C₁| * Real.log T :=
      mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0
    have e2 : C₂ ≤ |C₂| := le_abs_self C₂
    linarith
  calc _ ≤ T ^ (15 / 16 : ℝ) * (C₁ * Real.log T + C₂) := hb
    _ ≤ T ^ (15 / 16 : ℝ) * (ε / 2 * T ^ (1 / 16 : ℝ) + ε / 2 * T ^ (1 / 16 : ℝ)) := by gcongr
    _ = ε * (T ^ (15 / 16 : ℝ) * T ^ (1 / 16 : ℝ)) := by ring
    _ = ε * T := by rw [hP]

end OMA.P_arxiv_2509_07792_R1_H2_R1_H3

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1.H3 :=
  OMA.P_arxiv_2509_07792_R1_H2_R1_H3.solution_core
