import OMAReductions.R_arxiv_2509_07792_R1_H1_R1

namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H2

open Complex Filter Topology Asymptotics

noncomputable def term (w : ℂ) : ℂ := Complex.log (w + 1) - Complex.log w - 1 / w

noncomputable def R (s : ℂ) : ℂ := ∑' j : ℕ, term (s + j)

noncomputable def D (s : ℂ) : ℂ := Complex.digamma s - Complex.log s - R s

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

theorem norm_term_le {w : ℂ} (hw : 0 < w.re) (h2 : 2 ≤ ‖w‖) : ‖term w‖ ≤ 1 / ‖w‖ ^ 2 := by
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
  have ht : term w = Complex.log (1 + 1 / w) - 1 / w := by
    unfold term
    rw [log_add_one_sub_log hw]
  rw [ht]
  calc ‖Complex.log (1 + 1 / w) - 1 / w‖ ≤ ‖1 / w‖ ^ 2 * (1 - ‖1 / w‖)⁻¹ / 2 := hb
    _ ≤ ‖1 / w‖ ^ 2 * 2 / 2 := by gcongr
    _ = 1 / ‖w‖ ^ 2 := by rw [hz]; ring

theorem differentiableAt_term {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ term w := by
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

theorem summable_term {s : ℂ} (hs : 0 < s.re) : Summable fun j : ℕ => term (s + j) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ => 1 / (j : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hn := nat_le_norm_add hs j
  have hb := norm_term_le (re_pos_add_nat hs j) (hj2.trans hn)
  refine hb.trans ?_
  gcongr

theorem R_eq {s : ℂ} (hs : 0 < s.re) : R s = term s + R (s + 1) := by
  unfold R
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

theorem differentiableOn_R : DifferentiableOn ℂ R {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have htail : DifferentiableOn ℂ (fun s => ∑' j : ℕ, term (s + ((j + 2 : ℕ) : ℂ)))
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
  have heq : Set.EqOn R (fun s => term s + term (s + 1) + ∑' j : ℕ, term (s + ((j + 2 : ℕ) : ℂ)))
      {s : ℂ | 0 < s.re} := by
    intro s hs
    unfold R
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

theorem differentiableOn_D : DifferentiableOn ℂ D {s : ℂ | 0 < s.re} := by
  refine (differentiableOn_digamma.sub ?_).sub differentiableOn_R
  intro s hs
  exact (differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hs))).differentiableWithinAt

theorem D_add_one {s : ℂ} (hs : 0 < s.re) : D (s + 1) = D s := by
  have hR := R_eq hs
  have hψ := Complex.digamma_apply_add_one s (ne_neg_nat_of_re_pos hs)
  unfold D
  rw [hψ, hR]
  unfold term
  rw [one_div]
  ring

theorem D_add_nat {s : ℂ} (hs : 0 < s.re) (n : ℕ) : D (s + n) = D s := by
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

theorem norm_R_le {s : ℂ} (hs : 0 < s.re) (h2 : 2 ≤ ‖s‖) : ‖R s‖ ≤ 2 / (‖s‖ - 1) := by
  unfold R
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

theorem norm_D_real_le {a : ℝ} (ha : 2 ≤ a) : ‖D (a : ℂ)‖ ≤ 3 / (a - 1) := by
  have hre : 0 < ((a : ℝ) : ℂ).re := by simp; linarith
  have hnorm : ‖((a : ℝ) : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 := norm_digamma_sub_log_real ha
  have h2 := norm_R_le hre (by rw [hnorm]; exact ha)
  rw [hnorm] at h2
  unfold D
  calc ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ) - R (a : ℂ)‖
      ≤ ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ)‖ + ‖R (a : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 / (a - 1) + 2 / (a - 1) := add_le_add h1 h2
    _ = 3 / (a - 1) := by ring

theorem D_eq_zero_real {x : ℝ} (hx : 0 < x) : D (x : ℂ) = 0 := by
  have hb : ∀ n : ℕ, 2 ≤ n → ‖D (x : ℂ)‖ ≤ 3 / (x + n - 1) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : D (x : ℂ) = D ((x + n : ℝ) : ℂ) := by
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
  have hle : ‖D (x : ℂ)‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨2, hb⟩)
  exact norm_le_zero_iff.mp hle

theorem D_eq_zero {s : ℂ} (hs : 0 < s.re) : D s = 0 := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ D {s : ℂ | 0 < s.re} := differentiableOn_D.analyticOnNhd hU
  have hP : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), D z = 0 := by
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

theorem digamma_re_sub_log_le {y : ℝ} (hy : 2 ≤ y) :
    |(Complex.digamma (1 / 4 + y * I)).re - Real.log y| ≤ 5 / y := by
  have hsre : (1 / 4 + y * I : ℂ).re = 1 / 4 := by simp
  have hsim : (1 / 4 + y * I : ℂ).im = y := by simp
  have hre : 0 < (1 / 4 + y * I : ℂ).re := by rw [hsre]; norm_num
  have hy0 : 0 < y := by linarith
  have hny : y ≤ ‖(1 / 4 + y * I : ℂ)‖ := by
    have := abs_im_le_norm (1 / 4 + y * I : ℂ)
    rwa [hsim, abs_of_pos hy0] at this
  have hns : ‖(1 / 4 + y * I : ℂ)‖ ≤ 1 / 4 + y := by
    have := norm_le_abs_re_add_abs_im (1 / 4 + y * I : ℂ)
    rw [hsre, hsim, abs_of_pos hy0] at this
    norm_num at this ⊢
    linarith
  have hD := D_eq_zero hre
  unfold D at hD
  have hψ : Complex.digamma (1 / 4 + y * I) =
      Complex.log (1 / 4 + y * I) + R (1 / 4 + y * I) := by
    linear_combination hD
  rw [hψ, add_re, log_re]
  have hR := norm_R_le hre (by linarith)
  have hRre : |(R (1 / 4 + y * I)).re| ≤ 2 / (‖(1 / 4 + y * I : ℂ)‖ - 1) :=
    (abs_re_le_norm _).trans hR
  have h2 : 2 / (‖(1 / 4 + y * I : ℂ)‖ - 1) ≤ 4 / y := by
    rw [div_le_div_iff₀ (by linarith) hy0]
    linarith
  have hl1 : 0 ≤ Real.log ‖(1 / 4 + y * I : ℂ)‖ - Real.log y := by
    have := Real.log_le_log hy0 hny
    linarith
  have hl2 : Real.log ‖(1 / 4 + y * I : ℂ)‖ - Real.log y ≤ 1 / y := by
    rw [← Real.log_div (by linarith) hy0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < ‖(1 / 4 + y * I : ℂ)‖) hy0)
    have e : ‖(1 / 4 + y * I : ℂ)‖ / y - 1 ≤ 1 / y := by
      rw [div_sub_one hy0.ne', div_le_div_iff_of_pos_right hy0]
      linarith
    linarith
  rw [abs_le] at hRre ⊢
  have e5 : 5 / y = 4 / y + 1 / y := by ring
  constructor <;> linarith

noncomputable def phi (t : ℝ) : ℝ := (Complex.digamma (1 / 4 + t / 2 * I)).re

theorem continuous_phi : Continuous phi := by
  have hmap : Continuous fun t : ℝ => (1 / 4 + t / 2 * I : ℂ) := by fun_prop
  have hin : ∀ t : ℝ, (1 / 4 + t / 2 * I : ℂ) ∈ {s : ℂ | 0 < s.re} := by
    intro t
    simp
  exact Complex.continuous_re.comp (differentiableOn_digamma.continuousOn.comp_continuous hmap hin)

theorem phi_bound {t : ℝ} (ht : 4 ≤ t) : |phi t - Real.log (t / 2)| ≤ 10 / t := by
  have h := digamma_re_sub_log_le (y := t / 2) (by linarith)
  have e : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I : ℂ) = 1 / 4 + (t : ℂ) / 2 * I := by
    push_cast
    ring
  rw [e] at h
  have e2 : 5 / (t / 2) = 10 / t := by
    field_simp
    ring
  rw [e2] at h
  exact h

theorem integral_log_half (T : ℝ) :
    ∫ t in (4 : ℝ)..T, Real.log (t / 2) = T * Real.log (T / 2) - T - (4 * Real.log 2 - 4) := by
  rw [intervalIntegral.integral_comp_div (fun x => Real.log x) two_ne_zero, integral_log]
  simp only [smul_eq_mul]
  norm_num
  ring

theorem stirling_theta :
    (fun T : ℝ => (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
      T / 2 * Real.log Real.pi - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2)) =O[atTop]
    Real.log := by
  change (fun T : ℝ => (∫ t in (0 : ℝ)..T, phi t) / 2 -
      T / 2 * Real.log Real.pi - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2)) =O[atTop]
    Real.log
  have hφc : Continuous phi := continuous_phi
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 ≤ (|∫ t in (0 : ℝ)..4, phi t| + 4 * Real.log 2 + 4) / 2 := by positivity
  refine IsBigO.of_bound ((|∫ t in (0 : ℝ)..4, phi t| + 4 * Real.log 2 + 4) / 2 + 5) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
  have hT0 : 0 < T := by linarith
  have hlog4 : 1 ≤ Real.log 4 := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [e]
    linarith [Real.log_two_gt_d9]
  have hlogT : 1 ≤ Real.log T := hlog4.trans (Real.log_le_log (by norm_num) hT)
  have hsplit : ∫ t in (0 : ℝ)..T, phi t =
      (∫ t in (0 : ℝ)..4, phi t) + ∫ t in (4 : ℝ)..T, phi t :=
    (intervalIntegral.integral_add_adjacent_intervals (hφc.intervalIntegrable _ _)
      (hφc.intervalIntegrable _ _)).symm
  have hpos : ∀ t ∈ Set.uIcc (4 : ℝ) T, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    linarith [ht.1]
  have hlogc : ContinuousOn (fun t : ℝ => Real.log (t / 2)) (Set.uIcc 4 T) :=
    (continuousOn_id.div_const 2).log fun t ht => by
      have := hpos t ht
      simp only [id]
      positivity
  have hint2 : IntervalIntegrable (fun t => Real.log (t / 2)) MeasureTheory.volume 4 T :=
    hlogc.intervalIntegrable
  have hsub : ∫ t in (4 : ℝ)..T, phi t =
      (∫ t in (4 : ℝ)..T, (phi t - Real.log (t / 2))) + ∫ t in (4 : ℝ)..T, Real.log (t / 2) := by
    rw [intervalIntegral.integral_sub (hφc.intervalIntegrable _ _) hint2]
    ring
  have hbound : |∫ t in (4 : ℝ)..T, (phi t - Real.log (t / 2))| ≤ 10 * Real.log (T / 4) := by
    have hg : IntervalIntegrable (fun t : ℝ => 10 / t) MeasureTheory.volume 4 T :=
      (continuousOn_const.div continuousOn_id fun t ht => (hpos t ht).ne').intervalIntegrable
    have := intervalIntegral.norm_integral_le_of_norm_le (g := fun t => 10 / t) hT
      (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs]
        exact phi_bound ht.1.le) hg
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    have e : (fun t : ℝ => 10 / t) = fun t => 10 * t⁻¹ := by
      funext t
      ring
    rw [e, intervalIntegral.integral_const_mul, integral_inv]
    rw [Set.uIcc_of_le hT]
    intro h
    linarith [h.1]
  have hlogT4 : Real.log (T / 4) ≤ Real.log T :=
    Real.log_le_log (by positivity) (by linarith)
  have hmain : T / 2 * Real.log (T / (2 * Real.pi)) =
      T / 2 * Real.log (T / 2) - T / 2 * Real.log Real.pi := by
    rw [show T / (2 * Real.pi) = T / 2 / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_ne_zero]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Real.log T)]
  rw [hsplit, hsub, integral_log_half, hmain]
  have hKl : (|∫ t in (0 : ℝ)..4, phi t| + 4 * Real.log 2 + 4) / 2 ≤
      (|∫ t in (0 : ℝ)..4, phi t| + 4 * Real.log 2 + 4) / 2 * Real.log T :=
    le_mul_of_one_le_right hK hlogT
  have hA := abs_le.mp (le_refl |∫ t in (0 : ℝ)..4, phi t|)
  rw [abs_le] at hbound ⊢
  constructor <;> nlinarith

end OMA.P_arxiv_2509_07792_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H1_R1.H2 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H2.stirling_theta
