import OMAStatements.S_mo_387554

/-
Crux. For every a b s : ℝ with 23/50 ≤ a ≤ 2, 0 ≤ b ≤ π and s ∈ {2, 4},
let x = sπ²a/(a²+b²), y = sπ²b/(a²+b²), r = exp(-x), u = 1-2r cos y,
v = -2r sin y, and e = 3r⁴. At least one of the following holds:
  -21/10 ≤ exp(a) cos b ≤ 11/10 and exp(a) sin b ≤ 8/5;
  7/2 ≤ x;
  r ≤ 1/3 and (a+b)e(2(1+2r)+e) < a(u²-v²)+2buv.
This bounds the real part selecting the principal AGM root.
-/

namespace OMA.Brent

open Complex Filter Topology OMA.S_mo_387554

private noncomputable def mean (z : ℂ) : ℂ := (Real.pi : ℂ) / Complex.log z

private noncomputable def dual (z : ℂ) : ℂ := (Real.pi : ℂ) * I / Complex.log z

private noncomputable def thetaFour (t : ℂ) : ℂ := jacobiTheta (t + 1)

private lemma positive_log_re {z : ℂ} (hn : 1 < ‖z‖) : 0 < (Complex.log z).re := by
  rw [Complex.log_re]
  exact Real.log_pos hn

private lemma log_ne_zero {z : ℂ} (hn : 1 < ‖z‖) : Complex.log z ≠ 0 :=
  ne_of_apply_ne re (by simpa using (positive_log_re hn).ne')

private lemma dual_im_pos {z : ℂ} (hn : 1 < ‖z‖) : 0 < (dual z).im := by
  rw [dual, div_eq_mul_inv, mul_assoc, Complex.mul_im, ofReal_re, ofReal_im,
    zero_mul, add_zero, Complex.mul_im, I_re, I_im, zero_mul, one_mul, zero_add, inv_re]
  exact mul_pos Real.pi_pos (div_pos (positive_log_re hn)
    (normSq_pos.mpr (log_ne_zero hn)))

private lemma scaled_im (t : ℂ) (n : ℕ) :
    ((2 : ℂ) ^ n * t).im = (2 : ℝ) ^ n * t.im := by
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow, Complex.im_ofReal_mul]

private noncomputable def phase (n : ℤ) : ℂ := Complex.exp ((Real.pi : ℂ) * I * n)

private lemma phase_eq (n : ℤ) : phase n = (-1 : ℂ) ^ n := by
  rw [phase, mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma phase_sq_index (n : ℤ) : phase (n ^ 2) = phase n := by
  simp [phase_eq, neg_one_zpow_eq_ite, Int.even_pow]

private lemma phase_add (x y : ℤ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma phase_mul_self (n : ℤ) : phase n * phase n = 1 := by
  rw [← phase_add, phase_eq, Even.neg_one_zpow ⟨n, rfl⟩]

private lemma thetaFour_eq (t : ℂ) : thetaFour t = jacobiTheta₂ (1 / 2) t := by
  unfold thetaFour jacobiTheta jacobiTheta₂ jacobiTheta₂_term
  apply tsum_congr
  intro n
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_add, mul_comm]
  congr 1
  rw [show ((Real.pi : ℂ) * I * (n : ℂ) ^ 2) =
    (Real.pi : ℂ) * I * ((n ^ 2 : ℤ) : ℂ) by push_cast; ring]
  rw [← phase, phase_sq_index, phase]
  congr 1
  ring

private noncomputable def thetaHalf (t : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * I * t / 4) * jacobiTheta₂ (t / 2) t

private lemma thetaHalf_eq (t : ℂ) :
    thetaHalf t =
      ∑' n : ℤ, Complex.exp ((Real.pi : ℂ) * I * ((n : ℂ) + 1 / 2) ^ 2 * t) := by
  unfold thetaHalf jacobiTheta₂ jacobiTheta₂_term
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma theta_inversion {t : ℂ} (ht : t ≠ 0) :
    thetaHalf t ^ 2 = (-I * t)⁻¹ * thetaFour (-1 / t) ^ 2 ∧
    jacobiTheta t ^ 2 = (-I * t)⁻¹ * jacobiTheta (-1 / t) ^ 2 := by
  have hsqrt : ((-I * t) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = -I * t := by
    rw [one_div, Complex.cpow_ofNat_inv_pow]
  have hhalf : t / 2 / t = 1 / 2 := by field_simp
  have hexp : Complex.exp ((Real.pi : ℂ) * I * t / 4) *
      Complex.exp (-(Real.pi : ℂ) * I * (t / 2) ^ 2 / t) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  constructor
  · unfold thetaHalf
    rw [jacobiTheta₂_functional_equation (t / 2) t, hhalf, ← thetaFour_eq]
    rw [show ∀ (a b c d : ℂ), a * (b * c * d) = (a * c) * b * d by intros; ring, hexp,
      one_mul, mul_pow, one_div, inv_pow, hsqrt]
  · simp only [jacobiTheta_eq_jacobiTheta₂]
    rw [jacobiTheta₂_functional_equation 0 t]
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    rw [mul_pow, one_div, inv_pow, hsqrt]

private lemma theta_initial {z : ℂ} (hz : z ∈ slitPlane) (hn : 1 < ‖z‖) :
    theta₂ (1 / z) ^ 2 = mean z * thetaFour (dual z) ^ 2 ∧
    theta₃ (1 / z) ^ 2 = mean z * jacobiTheta (dual z) ^ 2 := by
  let t : ℂ := I * Complex.log z / (Real.pi : ℂ)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero (log_ne_zero hn)) hπ
  have hlog : Complex.log (1 / z) = -Complex.log z := by
    rw [one_div, Complex.log_inv z (Complex.slitPlane_arg_ne_pi hz)]
  have hq : 1 / z ≠ 0 := div_ne_zero one_ne_zero (Complex.slitPlane_ne_zero hz)
  have he (x : ℂ) : (1 / z) ^ x = Complex.exp ((Real.pi : ℂ) * I * x * t) := by
    rw [Complex.cpow_def_of_ne_zero hq, hlog]
    congr 1
    dsimp [t]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have h₂ : theta₂ (1 / z) = thetaHalf t := by
    rw [thetaHalf_eq]
    exact tsum_congr (fun n => he ((n + 1 / 2) ^ (2 : ℕ)))
  have h₃ : theta₃ (1 / z) = jacobiTheta t := by
    unfold theta₃ jacobiTheta
    apply tsum_congr
    intro n
    rw [← Complex.cpow_intCast, Int.cast_pow]
    exact he _
  have hu : -1 / t = dual z := by
    dsimp [t, dual]
    field_simp [I_ne_zero, log_ne_zero hn]
    exact I_sq.symm
  have hm : (-I * t)⁻¹ = mean z := by
    dsimp [t, mean]
    rw [← mul_div_assoc, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, inv_div]
  simpa only [← h₂, ← h₃, hu, hm] using theta_inversion ht

private def evenSum : Set (ℤ × ℤ) := {p | Even (p.1 + p.2)}

private def evenSumEquiv : (ℤ × ℤ) ≃ evenSum where
  toFun p := ⟨(p.1 + p.2, p.1 - p.2), ⟨p.1, by dsimp; ring⟩⟩
  invFun p := ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
  left_inv p := by
    apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    obtain ⟨k, hk⟩ := (show Even (p.1.1 + p.1.2) from p.property)
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

private noncomputable def thetaTerm (t : ℂ) (n : ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * I * (n : ℂ) ^ 2 * t)

private lemma thetaTerm_parity (t : ℂ) (x y : ℤ) :
    thetaTerm t (x + y) * thetaTerm t (x - y) =
      thetaTerm (2 * t) x * thetaTerm (2 * t) y := by
  unfold thetaTerm
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma hasSum_thetaTerm {t : ℂ} (ht : 0 < t.im) :
    HasSum (thetaTerm t) (jacobiTheta t) := by
  rw [jacobiTheta_eq_jacobiTheta₂]
  refine (hasSum_jacobiTheta₂_term 0 ht).congr_fun (fun n => ?_)
  simp [thetaTerm, jacobiTheta₂_term]

private lemma hasSum_thetaFour {t : ℂ} (ht : 0 < t.im) :
    HasSum (fun n => phase n * thetaTerm t n) (thetaFour t) := by
  rw [thetaFour_eq]
  refine (hasSum_jacobiTheta₂_term (1 / 2) ht).congr_fun (fun n => ?_)
  rw [phase, thetaTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

private lemma hasSum_pair {f g : ℤ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℤ × ℤ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private lemma evenSum_indicator (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    evenSum.indicator f p = (1 + phase (p.1 + p.2)) * f p / 2 := by
  by_cases hp : p ∈ evenSum
  · have he : Even (p.1 + p.2) := hp
    rw [Set.indicator_of_mem hp, phase_eq, he.neg_one_zpow]
    ring
  · have ho : Odd (p.1 + p.2) := Int.not_even_iff_odd.mp hp
    rw [Set.indicator_of_notMem hp, phase_eq, ho.neg_one_zpow]
    ring

private lemma theta_duplication {t : ℂ} (ht : 0 < t.im) :
    (jacobiTheta t ^ 2 + thetaFour t ^ 2) / 2 = jacobiTheta (2 * t) ^ 2 ∧
    jacobiTheta t * thetaFour t = thetaFour (2 * t) ^ 2 := by
  have ht₂ : 0 < (2 * t).im := by
    simpa only [pow_one, one_ne_zero] using
      (show 0 < ((2 : ℂ) ^ 1 * t).im by rw [scaled_im]; positivity)
  have hf := hasSum_thetaTerm ht
  have hg := hasSum_thetaFour ht
  have hf₂ := hasSum_thetaTerm ht₂
  have hg₂ := hasSum_thetaFour ht₂
  constructor
  · let f : ℤ × ℤ → ℂ := fun p => thetaTerm t p.1 * thetaTerm t p.2
    have hsum : HasSum (evenSum.indicator f)
        ((jacobiTheta t ^ 2 + thetaFour t ^ 2) / 2) := by
      rw [sq, sq]
      refine (((hasSum_pair hf hf).add (hasSum_pair hg hg)).div_const 2).congr_fun
        (fun p => ?_)
      rw [evenSum_indicator, phase_add]
      dsimp [f]
      ring
    rw [← hsum.tsum_eq, ← tsum_subtype, ← evenSumEquiv.tsum_eq, sq,
      ← (hasSum_pair hf₂ hf₂).tsum_eq]
    apply tsum_congr
    intro p
    exact thetaTerm_parity t p.1 p.2
  · let f : ℤ × ℤ → ℂ := fun p => phase p.1 * (thetaTerm t p.1 * thetaTerm t p.2)
    have hsum : HasSum (evenSum.indicator f) (jacobiTheta t * thetaFour t) := by
      have havg : (jacobiTheta t * thetaFour t + thetaFour t * jacobiTheta t) / 2 =
          jacobiTheta t * thetaFour t := by ring
      rw [← havg]
      refine (((hasSum_pair hf hg).add (hasSum_pair hg hf)).div_const 2).congr_fun
        (fun p => ?_)
      rw [evenSum_indicator, phase_add]
      dsimp [f]
      calc
        _ = (phase p.1 + (phase p.1 * phase p.1) * phase p.2) *
            (thetaTerm t p.1 * thetaTerm t p.2) / 2 := by ring
        _ = _ := by rw [phase_mul_self, one_mul]; ring
    rw [← hsum.tsum_eq, ← tsum_subtype, ← evenSumEquiv.tsum_eq, sq,
      ← (hasSum_pair hg₂ hg₂).tsum_eq]
    apply tsum_congr
    intro p
    change phase (p.1 + p.2) * (thetaTerm t (p.1 + p.2) * thetaTerm t (p.1 - p.2)) = _
    rw [phase_add, thetaTerm_parity]
    ring

private lemma theta_limit {t : ℂ} (ht : 0 < t.im) (c : ℂ) (hc : c.im = 0) :
    Tendsto (fun n : ℕ => jacobiTheta ((2 : ℂ) ^ n * t + c)) atTop (𝓝 1) := by
  have him : Tendsto (fun n : ℕ => ((2 : ℂ) ^ n * t + c).im) atTop atTop := by
    simp only [Complex.add_im, scaled_im, hc, add_zero]
    exact Tendsto.atTop_mul_const ht (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto (tendsto_comap_iff.mpr him)
  have he := Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos) him)
  have hzero := h.trans_tendsto he
  simpa only [Function.comp_apply, zero_add, sub_add_cancel] using hzero.add_const (1 : ℂ)

private lemma sqrt_of_sq_of_re_pos {x : ℂ} (hx : 0 < x.re) :
    Complex.sqrt (x ^ 2) = x := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  exact Complex.pow_cpow_nat_inv (by norm_num : (2 : ℕ) ≠ 0)
    (by exact_mod_cast hl) (by exact_mod_cast hu.le)

private lemma a_step {z t : ℂ} (ht : 0 < t.im) :
    (mean z * thetaFour t ^ 2 + mean z * jacobiTheta t ^ 2) / 2 =
      mean z * jacobiTheta (2 * t) ^ 2 := by
  rw [← (theta_duplication ht).1]
  ring

private lemma b_step {z t : ℂ} (ht : 0 < t.im)
    (hp : 0 < (mean z * thetaFour (2 * t) ^ 2).re) :
    Complex.sqrt ((mean z * thetaFour t ^ 2) * (mean z * jacobiTheta t ^ 2)) =
      mean z * thetaFour (2 * t) ^ 2 := by
  rw [← sqrt_of_sq_of_re_pos hp, ← (theta_duplication ht).2]
  ring_nf

private lemma square_error (A B : ℂ) (e : ℝ) (he : ‖A - B‖ ≤ e) :
    ‖A ^ 2 - B ^ 2‖ ≤ e * (2 * ‖B‖ + e) := by
  have hid : A ^ 2 - B ^ 2 = (A - B) * (B + B + (A - B)) := by ring
  have hb : ‖B + B + (A - B)‖ ≤ 2 * ‖B‖ + e := by
    calc
      _ ≤ ‖B + B‖ + ‖A - B‖ := norm_add_le _ _
      _ ≤ (‖B‖ + ‖B‖) + e := add_le_add (norm_add_le _ _) he
      _ = _ := by ring
  rw [hid, norm_mul]
  exact mul_le_mul he hb (norm_nonneg _) ((norm_nonneg _).trans he)

private lemma re_pos_of_perturb (W D : ℂ) (h : ‖W‖ * ‖D - 1‖ < W.re) :
    0 < (W * D).re := by
  have hh := (abs_re_le_norm (W * (D - 1)))
  rw [norm_mul, mul_sub, mul_one, sub_re] at hh
  linarith [(abs_le.mp hh).1]

private noncomputable def tauAt (w : ℂ) (s : ℝ) : ℂ :=
  (s : ℂ) * ((Real.pi : ℂ) * I / w)

private lemma tauAt_im (w : ℂ) (s : ℝ) :
    (tauAt w s).im = s * Real.pi * w.re / normSq w := by
  rw [tauAt, im_ofReal_mul, div_eq_mul_inv, mul_assoc, im_ofReal_mul, mul_im,
    I_re, I_im, zero_mul, one_mul, zero_add, inv_re]
  ring

private lemma tauAt_re (w : ℂ) (s : ℝ) :
    (tauAt w s).re = s * Real.pi * w.im / normSq w := by
  rw [tauAt, re_ofReal_mul, div_eq_mul_inv, mul_assoc, re_ofReal_mul, mul_re,
    I_re, I_im, zero_mul, one_mul, zero_sub, inv_im]
  ring

private lemma weighted_re_iff {w : ℂ} (hw : w ≠ 0) (D : ℂ) :
    0 < (((Real.pi : ℂ) / w) * D).re ↔ 0 < (star w * D).re := by
  rw [div_eq_mul_inv, Complex.inv_def]
  change 0 < ((Real.pi : ℂ) * (star w * ((normSq w)⁻¹ : ℝ)) * D).re ↔ _
  have hid : (Real.pi : ℂ) * (star w * ((normSq w)⁻¹ : ℝ)) * D =
      ((Real.pi / normSq w : ℝ) : ℂ) * (star w * D) := by
    push_cast
    ring
  rw [hid, re_ofReal_mul]
  exact mul_pos_iff_of_pos_left (div_pos Real.pi_pos (normSq_pos.mpr hw))

private lemma basic_exp_bounds :
    (33 : ℝ) < Real.exp (7 / 2) ∧ (12 : ℝ) < Real.exp (5 / 2) ∧
      (7 : ℝ) < Real.exp 2 ∧ Real.exp (19 / 200) < 11 / 10 ∧
      Real.exp (23 / 50) < 8 / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (7 / 2 : ℝ)) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (5 / 2 : ℝ)) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply lt_of_le_of_lt (Real.exp_bound' (by norm_num : 0 ≤ (19 / 200 : ℝ))
      (by norm_num) (n := 6) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply lt_of_le_of_lt (Real.exp_bound' (by norm_num : 0 ≤ (23 / 50 : ℝ))
      (by norm_num) (n := 6) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma theta_error_of_radius {t : ℂ} (ht : 0 < t.im) {c : ℝ}
    (hc : c < 1) (hr : Real.exp (-Real.pi * t.im) ≤ c) :
    ‖thetaFour t ^ 2 - 1‖ ≤ (2 * c / (1 - c)) * (2 + 2 * c / (1 - c)) := by
  have hr0 := Real.exp_pos (-Real.pi * t.im)
  have he := norm_jacobiTheta_sub_one_le (τ := t + 1) (by simpa using ht)
  simp only [add_im, one_im, add_zero] at he
  change ‖thetaFour t - 1‖ ≤ _ at he
  have hc0 := hr0.le.trans hr
  have hd : ‖thetaFour t - 1‖ ≤ 2 * c / (1 - c) := by
    apply he.trans
    rw [div_mul_eq_mul_div]
    gcongr
  simpa using square_error (thetaFour t) 1 _ hd

private lemma theta_error_small {t : ℂ} (ht : 0 < t.im) :
    (7 / 2 ≤ Real.pi * t.im → ‖thetaFour t ^ 2 - 1‖ < 13 / 100) ∧
    (5 / 2 ≤ Real.pi * t.im → ‖thetaFour t ^ 2 - 1‖ < 1 / 2) := by
  have hbound {x c : ℝ} (hx : x ≤ Real.pi * t.im) (hc : 0 < c)
      (he : c < Real.exp x) : Real.exp (-Real.pi * t.im) ≤ 1 / c := by
    have he' : c < Real.exp (Real.pi * t.im) := he.trans_le (Real.exp_le_exp.mpr hx)
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact (one_div_lt_one_div_of_lt hc he').le
  constructor
  · intro h
    exact (theta_error_of_radius ht (by norm_num : (1 / 33 : ℝ) < 1)
      (hbound h (by norm_num) basic_exp_bounds.1)).trans_lt (by norm_num)
  · intro h
    exact (theta_error_of_radius ht (by norm_num : (1 / 12 : ℝ) < 1)
      (hbound h (by norm_num) basic_exp_bounds.2.1)).trans_lt (by norm_num)

private lemma normSq_components (w : ℂ) : normSq w = w.re ^ 2 + w.im ^ 2 := by
  rw [normSq_apply, sq, sq]

private lemma pi_sq_bounds : (49 / 5 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 10 := by
  constructor <;> nlinarith [Real.pi_gt_d2, Real.pi_lt_d2, Real.pi_pos]

private lemma exp_exterior_lower {w : ℂ} (he : Complex.exp w ∉ validitySquare) :
    (19 / 200 : ℝ) < w.re := by
  by_contra! h
  have hnorm : ‖Complex.exp w‖ < 11 / 10 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr h).trans_lt basic_exp_bounds.2.2.2.1
  have hr := abs_le.mp (abs_re_le_norm (Complex.exp w))
  have hi := abs_le.mp (abs_im_le_norm (Complex.exp w))
  apply he
  change -(21 : ℝ) / 10 ≤ (Complex.exp w).re ∧ (Complex.exp w).re ≤ 11 / 10 ∧
    -(8 : ℝ) / 5 ≤ (Complex.exp w).im ∧ (Complex.exp w).im ≤ 8 / 5
  exact ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hi.1], by linarith [hi.2]⟩

private lemma exp_exterior_small {w : ℂ} (he : Complex.exp w ∉ validitySquare)
    (ha : w.re ≤ 23 / 50) (hb : |w.im| ≤ Real.pi) : normSq w < (11 / 2) * w.re := by
  have hpos : 0 < w.re := by linarith [exp_exterior_lower he]
  have hnorm : ‖Complex.exp w‖ < 8 / 5 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ha).trans_lt basic_exp_bounds.2.2.2.2
  have hr := abs_le.mp (abs_re_le_norm (Complex.exp w))
  have hi := abs_le.mp (abs_im_le_norm (Complex.exp w))
  have hright : 11 / 10 < (Complex.exp w).re := by
    by_contra! hh
    apply he
    change -(21 : ℝ) / 10 ≤ (Complex.exp w).re ∧ (Complex.exp w).re ≤ 11 / 10 ∧
      -(8 : ℝ) / 5 ≤ (Complex.exp w).im ∧ (Complex.exp w).im ≤ 8 / 5
    exact ⟨by linarith [hr.1], hh, by linarith [hi.1], by linarith [hi.2]⟩
  rw [Complex.exp_re] at hright
  have hcos : Real.exp (-w.re) < Real.cos w.im := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _), mul_comm]
    linarith
  have hb2 : w.im ^ 2 < 5 * w.re := by
    have hc := Real.cos_le_one_sub_mul_cos_sq hb
    have h : 2 / Real.pi ^ 2 * w.im ^ 2 < w.re := by
      linarith [Real.one_sub_lt_exp_neg hpos.ne']
    have hπ : 0 < Real.pi ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hπ] at h
    nlinarith [mul_lt_mul_of_pos_right pi_sq_bounds.2 hpos]
  rw [normSq_components]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hpos.le]

private lemma root_pos_of_small_error {w : ℂ} {s c : ℝ} (ha : 0 < w.re)
    (hr : c * ‖w‖ < w.re) (he : ‖thetaFour (tauAt w s) ^ 2 - 1‖ ≤ c) :
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  apply (weighted_re_iff (ne_of_apply_ne re (by simpa using ha.ne')) _).mpr
  apply re_pos_of_perturb
  change ‖(starRingEnd ℂ) w‖ * ‖thetaFour (tauAt w s) ^ 2 - 1‖ < ((starRingEnd ℂ) w).re
  rw [Complex.norm_conj, Complex.conj_re]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_lt (by simpa [mul_comm] using hr)

private lemma tauAt_im_pos {w : ℂ} {s : ℝ} (ha : 0 < w.re) (hs : 0 < s) :
    0 < (tauAt w s).im := by
  rw [tauAt_im]
  have hw : w ≠ 0 := ne_of_apply_ne re (by simpa using ha.ne')
  have hd := normSq_pos.mpr hw
  positivity

private lemma tauAt_decay (w : ℂ) (s : ℝ) :
    Real.pi * (tauAt w s).im = (s * Real.pi ^ 2 * w.re) / normSq w := by
  rw [tauAt_im, ← mul_div_assoc]
  congr 1
  ring

private lemma root_pos_small_log {w : ℂ} {s : ℝ} (he : Complex.exp w ∉ validitySquare)
    (ha : w.re ≤ 23 / 50) (hb : |w.im| ≤ Real.pi) (hs : 2 ≤ s) :
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  have hal := exp_exterior_lower he
  have hpos : 0 < w.re := by linarith
  have hspos : 0 < s := by linarith
  have ht := tauAt_im_pos hpos hspos
  have hd := exp_exterior_small he ha hb
  have hrad : 7 / 2 ≤ Real.pi * (tauAt w s).im := by
    have hn : 0 < normSq w := normSq_pos.mpr (ne_of_apply_ne re (by simpa using hpos.ne'))
    rw [tauAt_decay, le_div_iff₀ hn]
    have hπ := mul_le_mul_of_nonneg_right hs (sq_nonneg Real.pi)
    have hπ' : (7 / 2) * (11 / 2) ≤ s * Real.pi ^ 2 := by linarith [pi_sq_bounds.1]
    calc
      _ ≤ (7 / 2) * ((11 / 2) * w.re) := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hπ' hpos.le]
  apply root_pos_of_small_error hpos _ ((theta_error_small ht).1 hrad).le
  have hn := Complex.sq_norm w
  have hsq : ((13 / 100 : ℝ) * ‖w‖) ^ 2 < w.re ^ 2 := by
    rw [mul_pow, hn]
    nlinarith [mul_pos (sub_pos.mpr hal) hpos]
  exact lt_of_pow_lt_pow_left₀ 2 hpos.le hsq

private lemma root_pos_of_decay {w : ℂ} {s : ℝ} (ha : 23 / 50 ≤ w.re)
    (hb : |w.im| ≤ Real.pi) (hs : 0 < s) (hr : 7 / 2 ≤ Real.pi * (tauAt w s).im) :
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  have hap : 0 < w.re := by linarith
  have hbs : w.im ^ 2 ≤ Real.pi ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg Real.pi_pos.le] using hb)
  have ha2 : (23 / 50 : ℝ) ^ 2 ≤ w.re ^ 2 := by gcongr
  apply root_pos_of_small_error hap _ ((theta_error_small (tauAt_im_pos hap hs)).1 hr).le
  apply lt_of_pow_lt_pow_left₀ 2 hap.le
  rw [mul_pow, Complex.sq_norm, normSq_components]
  nlinarith [pi_sq_bounds.2]

private lemma root_pos_many_steps {w : ℂ} {s : ℝ} (ha : 23 / 50 ≤ w.re)
    (ha' : w.re ≤ 2) (hb : |w.im| ≤ Real.pi) (hs : 8 ≤ s) :
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  have hap : 0 < w.re := by linarith
  have hbs : w.im ^ 2 ≤ Real.pi ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg Real.pi_pos.le] using hb)
  have hw : w ≠ 0 := ne_of_apply_ne re (by simpa using hap.ne')
  have hπ := mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.pi ^ 2 * w.re by positivity)
  have hπ' := mul_le_mul_of_nonneg_right pi_sq_bounds.1.le (show 0 ≤ 8 * w.re by positivity)
  have hsquare := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')
  refine root_pos_of_decay ha hb (by linarith) ?_
  rw [tauAt_decay, le_div_iff₀ (normSq_pos.mpr hw), normSq_components]
  nlinarith [pi_sq_bounds.2]

private lemma root_pos_intermediate_log {w : ℂ} {s : ℝ} (ha : 2 ≤ w.re)
    (has : w.re ≤ s) (hb : |w.im| ≤ Real.pi) :
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  have hap : 0 < w.re := by linarith
  have hsp : 0 < s := by linarith
  have hw : w ≠ 0 := ne_of_apply_ne re (by simpa using hap.ne')
  have hbs : w.im ^ 2 ≤ Real.pi ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg Real.pi_pos.le] using hb)
  have ha2 : 4 ≤ w.re ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hap.le]
  have hrad : 5 / 2 ≤ Real.pi * (tauAt w s).im := by
    rw [tauAt_decay, le_div_iff₀ (normSq_pos.mpr hw), normSq_components]
    have hm := mul_le_mul_of_nonneg_right has (show 0 ≤ Real.pi ^ 2 * w.re by positivity)
    have hm' := mul_le_mul_of_nonneg_right pi_sq_bounds.1.le (sq_nonneg w.re)
    nlinarith [pi_sq_bounds.2]
  apply root_pos_of_small_error hap _ ((theta_error_small (tauAt_im_pos hap hsp)).2 hrad).le
  apply lt_of_pow_lt_pow_left₀ 2 hap.le
  rw [mul_pow, Complex.sq_norm, normSq_components]
  nlinarith [pi_sq_bounds.2]

private lemma thetaHalf_gaussian {v : ℂ} (hv : 0 < v.re) :
    thetaHalf (I * v / (Real.pi : ℂ)) =
      2 * Complex.exp (-v / 4) *
        (1 + ∑' n : ℕ, Complex.exp (-v * ((n : ℂ) + 1) * ((n : ℂ) + 2))) := by
  let t := I * v / (Real.pi : ℂ)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht : 0 < t.im := by
    simp only [t, div_ofReal_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    exact div_pos hv Real.pi_pos
  let f : ℤ → ℂ := fun n => Complex.exp (-v * ((n : ℂ) + 1 / 2) ^ 2)
  let g : ℕ → ℂ := fun n => Complex.exp (-v * ((n : ℂ) + 1) * ((n : ℂ) + 2))
  have hf : HasSum f (thetaHalf t) := by
    refine ((hasSum_jacobiTheta₂_term (t / 2) ht).mul_left
      (Complex.exp ((Real.pi : ℂ) * I * t / 4))).congr_fun ?_
    intro n
    dsimp [f, jacobiTheta₂_term, t]
    rw [← Complex.exp_add]
    congr 1
    field_simp
    rw [I_sq]
    ring
  have hpair : HasSum (fun n : ℕ => 2 * f n) (thetaHalf t) := by
    refine hf.nat_add_neg_add_one.congr_fun (fun n => ?_)
    rw [two_mul]
    congr 1
    push_cast [f]
    congr 1
    ring
  have hfn : Summable (fun n : ℕ => f n) := summable_mul_left_iff (two_ne_zero' ℂ) |>.mp hpair.summable
  have htail : ∀ n : ℕ, f (n + 1 : ℕ) = Complex.exp (-v / 4) * g n := by
    intro n
    dsimp [f, g]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  change thetaHalf t = 2 * Complex.exp (-v / 4) * (1 + ∑' n, g n)
  rw [← hpair.tsum_eq, tsum_mul_left, hfn.tsum_eq_zero_add, tsum_congr htail,
    tsum_mul_left]
  have hz : f (0 : ℕ) = Complex.exp (-v / 4) := by
    simp only [f, Nat.cast_zero, Int.cast_zero, zero_add]
    congr 1
    ring
  rw [hz]
  ring

private lemma gaussian_tail (v : ℂ) (k : ℕ → ℕ) (m d : ℕ)
    (hv : 0 < v.re) (hd : 0 < d) (hk : ∀ n, m + d * n ≤ k n) :
    ‖∑' n : ℕ, Complex.exp (-v * (k n : ℂ))‖ ≤
      Real.exp (-v.re) ^ m / (1 - Real.exp (-v.re) ^ d) := by
  let r := Real.exp (-v.re)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  have hrd : r ^ d < 1 := pow_lt_one₀ hr0.le hr1 hd.ne'
  have hgeom : HasSum (fun n : ℕ => r ^ m * (r ^ d) ^ n) (r ^ m / (1 - r ^ d)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (by positivity) hrd).mul_left _
  have hterm (n : ℕ) : ‖Complex.exp (-v * (k n : ℂ))‖ ≤ r ^ m * (r ^ d) ^ n := by
    have hnorm : ‖Complex.exp (-v * (k n : ℂ))‖ = r ^ k n := by
      rw [Complex.norm_exp, ← ofReal_natCast, Complex.mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero, neg_re, ← Real.exp_nat_mul]
      rw [mul_comm]
    rw [hnorm, ← pow_mul, ← pow_add]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hk n)
    rw [hj, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1.le)
  have hsum := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hgeom.summable
  exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_mono hgeom.summable hterm).trans_eq hgeom.tsum_eq)

private lemma thetaHalf_gaussian_pos {v : ℂ} (ha : 1 ≤ v.re) (hb : |v.im| ≤ Real.pi / 2) :
    0 < (thetaHalf (I * v / (Real.pi : ℂ)) ^ 2).re := by
  have hap : 0 < v.re := by linarith
  let E := ∑' n : ℕ, Complex.exp (-v * ((n : ℂ) + 1) * ((n : ℂ) + 2))
  have hE : ‖E‖ ≤ 1 / 6 := by
    have ht := gaussian_tail v (fun n => (n + 1) * (n + 2)) 2 2 hap (by decide)
      (fun n => by nlinarith)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← mul_assoc] at ht
    change ‖E‖ ≤ _ at ht
    have hr : Real.exp (-v.re) ^ 2 ≤ 1 / 7 := by
      have hlo := basic_exp_bounds.2.2.1.trans_le (Real.exp_le_exp.mpr (show 2 ≤ 2 * v.re by linarith))
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg, Real.exp_neg, ← one_div]
      exact (one_div_lt_one_div_of_lt (by norm_num) hlo).le
    refine ht.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - Real.exp (-v.re) ^ 2)]
    linarith
  have herror : ‖(1 + E) ^ 2 - 1‖ < 1 / 2 := by
    have h := square_error (1 + E) 1 (1 / 6) (by simpa using hE)
    exact (by simpa using h : ‖(1 + E) ^ 2 - 1‖ ≤ (1 / 6 : ℝ) * (2 + 1 / 6)).trans_lt (by norm_num)
  let W := Complex.exp (-v / 2)
  have hW : ‖W‖ / 2 < W.re := by
    have hcos : (1 / 2 : ℝ) < Real.cos ((-v / 2).im) := by
      rw [show (-v / 2).im = -v.im / 2 by simpa only [ofReal_ofNat, neg_im] using div_ofReal_im (-v) 2,
        ← Real.cos_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    dsimp [W]
    rw [Complex.exp_re, Complex.norm_exp, div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left hcos (Real.exp_pos _)
  have hpos : 0 < (W * (1 + E) ^ 2).re := by
    apply re_pos_of_perturb
    exact (mul_le_mul_of_nonneg_left herror.le (norm_nonneg W)).trans_lt (by
      rw [← div_eq_mul_one_div]
      exact hW)
  rw [thetaHalf_gaussian hap]
  change 0 < ((2 * Complex.exp (-v / 4) * (1 + E)) ^ 2).re
  have hexp : Complex.exp (-v / 4) ^ 2 = W := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  rw [mul_pow, mul_pow, hexp, mul_assoc (2 ^ 2 : ℂ),
    ← ofReal_ofNat (n := 2), ← Complex.ofReal_pow, re_ofReal_mul]
  exact mul_pos (by norm_num) hpos

private lemma root_pos_large_log {w : ℂ} {s : ℝ} (ha : s ≤ w.re) (hs : 2 ≤ s)
    (hb : |w.im| ≤ Real.pi) :
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  have hsp : 0 < s := by linarith
  have hc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsp.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hw : w ≠ 0 := ne_of_apply_ne re (by simpa using (show 0 < w.re by linarith).ne')
  let v := w / (s : ℂ)
  let t := I * v / (Real.pi : ℂ)
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero (div_ne_zero hw hc)) hπ
  have hdual : -1 / t = tauAt w s := by
    dsimp [t, v, tauAt]
    field_simp
    ring_nf
    rw [I_sq]
  have hscale : -I * t = w / ((s : ℂ) * (Real.pi : ℂ)) := by
    dsimp [t, v]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hi := (theta_inversion ht).1
  rw [hdual, hscale, inv_div] at hi
  have hrescale : thetaHalf t ^ 2 / (s : ℂ) =
      ((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2 := by
    rw [hi]
    field_simp
  have hpos : 0 < (thetaHalf t ^ 2).re := by
    apply thetaHalf_gaussian_pos
    · dsimp [v]
      rw [div_ofReal_re, le_div_iff₀ hsp, one_mul]
      exact ha
    · dsimp [v]
      rw [div_ofReal_im, abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) Real.pi_pos.le]
  rw [← hrescale, div_ofReal_re]
  exact div_pos hpos hsp

private lemma thetaFour_neg_conj (t : ℂ) :
    thetaFour (-star t) = star (thetaFour t) := by
  rw [thetaFour_eq, thetaFour_eq]
  unfold jacobiTheta₂
  rw [tsum_star]
  refine ((Equiv.neg ℤ).tsum_eq (fun n => jacobiTheta₂_term n (1 / 2) (-star t))).symm.trans ?_
  apply tsum_congr
  intro n
  change jacobiTheta₂_term (-n) (1 / 2) (-(starRingEnd ℂ) t) =
    (starRingEnd ℂ) (jacobiTheta₂_term n (1 / 2) t)
  rw [jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_conj]
  congr 1
  simp only [map_add, map_mul, map_pow, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, map_intCast, Int.cast_neg]
  ring

private lemma root_pos_conj {w : ℂ} {s : ℝ} :
    0 < (((Real.pi : ℂ) / star w) * thetaFour (tauAt (star w) s) ^ 2).re ↔
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  have ht : tauAt (star w) s = -star (tauAt w s) := by
    change tauAt ((starRingEnd ℂ) w) s = -(starRingEnd ℂ) (tauAt w s)
    simp only [tauAt, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      neg_div, neg_neg]
  rw [ht, thetaFour_neg_conj]
  change 0 < (((Real.pi : ℂ) / (starRingEnd ℂ) w) *
    ((starRingEnd ℂ) (thetaFour (tauAt w s))) ^ 2).re ↔ _
  have hre := Complex.conj_re (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2)
  simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal] at hre
  rw [hre]

private lemma exp_conj_exterior {w : ℂ} (h : Complex.exp w ∉ validitySquare) :
    Complex.exp (star w) ∉ validitySquare := by
  change Complex.exp ((starRingEnd ℂ) w) ∉ validitySquare
  rw [Complex.exp_conj]
  intro hc
  apply h
  change -(21 : ℝ) / 10 ≤ _ ∧ _ ≤ 11 / 10 ∧ -(8 : ℝ) / 5 ≤ _ ∧ _ ≤ 8 / 5 at hc ⊢
  simp only [Complex.conj_re, Complex.conj_im] at hc
  exact ⟨hc.1, hc.2.1, by linarith [hc.2.2.2], by linarith [hc.2.2.1]⟩

private lemma thetaFour_first_error {t : ℂ} (ht : 0 < t.im)
    (hr : Real.exp (-Real.pi * t.im) ≤ 1 / 3) :
    ‖thetaFour t - (1 - 2 * Complex.exp ((Real.pi : ℂ) * I * t))‖ ≤
      3 * Real.exp (-Real.pi * t.im) ^ 4 := by
  have ht' : 0 < (t + 1).im := by simpa using ht
  let v := -((Real.pi : ℂ) * I * (t + 1))
  have hv : v.re = Real.pi * t.im := by
    simp [v, mul_re, I_re, I_im, add_im, one_im]
  let f := fun n : ℕ => Complex.exp ((Real.pi : ℂ) * I * ((n : ℂ) + 1) ^ 2 * (t + 1))
  have hf : Summable f := (hasSum_nat_jacobiTheta ht').summable
  have hzero : f 0 = -Complex.exp ((Real.pi : ℂ) * I * t) := by
    simp only [f, Nat.cast_zero, zero_add, one_pow, mul_one, mul_add, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg, mul_one]
  have htail : ∀ n : ℕ, f (n + 1) = Complex.exp (-v * (((n + 2) ^ 2 : ℕ) : ℂ)) := by
    intro n
    dsimp [f, v]
    push_cast
    congr 1
    ring
  have htheta : thetaFour t - (1 - 2 * Complex.exp ((Real.pi : ℂ) * I * t)) =
      2 * ∑' n : ℕ, Complex.exp (-v * (((n + 2) ^ 2 : ℕ) : ℂ)) := by
    rw [thetaFour, jacobiTheta_eq_tsum_nat ht']
    change 1 + 2 * (∑' n, f n) - _ = _
    rw [hf.tsum_eq_zero_add, hzero, tsum_congr htail]
    ring
  have hbound := gaussian_tail v (fun n => (n + 2) ^ 2) 4 4 (by rw [hv]; positivity)
    (by decide) (fun n => by nlinarith)
  rw [hv, ← neg_mul] at hbound
  rw [htheta, norm_mul, Complex.norm_two]
  apply (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans
  let r := Real.exp (-Real.pi * t.im)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hfour := pow_le_pow_left₀ hr0 hr 4
  have hd : 0 < 1 - r ^ 4 := by norm_num at hfour; linarith
  change 2 * (r ^ 4 / (1 - r ^ 4)) ≤ 3 * r ^ 4
  rw [← mul_div_assoc, div_le_iff₀ hd]
  have hfactor : (2 : ℝ) ≤ 3 * (1 - r ^ 4) := by norm_num at hfour ⊢; linarith
  nlinarith only [mul_le_mul_of_nonneg_left hfactor (pow_nonneg hr0 4)]

private def insideUpper (a b : ℝ) : Prop :=
  -(21 : ℝ) / 10 ≤ Real.exp a * Real.cos b ∧ Real.exp a * Real.cos b ≤ 11 / 10 ∧
    Real.exp a * Real.sin b ≤ 8 / 5

private def compactCondition (a b s : ℝ) : Prop :=
  let x := s * Real.pi ^ 2 * a / (a ^ 2 + b ^ 2)
  let y := s * Real.pi ^ 2 * b / (a ^ 2 + b ^ 2)
  let r := Real.exp (-x)
  let u := 1 - 2 * r * Real.cos y
  let v := -(2 * r * Real.sin y)
  let e := 3 * r ^ 4
  insideUpper a b ∨ 7 / 2 ≤ x ∨
    (r ≤ 1 / 3 ∧ (a + b) * (e * (2 * (1 + 2 * r) + e)) < a * (u ^ 2 - v ^ 2) + 2 * b * u * v)

private structure RationalInterval where
  lo : ℚ
  hi : ℚ

namespace RationalInterval

private def contains (j : RationalInterval) (x : ℝ) : Prop :=
  (j.lo : ℝ) ≤ x ∧ x ≤ (j.hi : ℝ)

private def point (q : ℚ) : RationalInterval := ⟨q, q⟩

private lemma point_contains (q : ℚ) : (point q).contains (q : ℝ) := ⟨le_rfl, le_rfl⟩

private def add (i j : RationalInterval) : RationalInterval := ⟨i.lo + j.lo, i.hi + j.hi⟩

private lemma add_contains {i j : RationalInterval} {x y : ℝ} (hx : i.contains x)
    (hy : j.contains y) : (i.add j).contains (x + y) := by
  simpa only [contains, add, Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

private def neg (i : RationalInterval) : RationalInterval := ⟨-i.hi, -i.lo⟩

private lemma neg_contains {i : RationalInterval} {x : ℝ} (hx : i.contains x) :
    i.neg.contains (-x) := by
  simpa only [contains, neg, Rat.cast_neg] using
    And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

private def mul (i j : RationalInterval) : RationalInterval :=
  ⟨min (min (i.lo * j.lo) (i.lo * j.hi)) (min (i.hi * j.lo) (i.hi * j.hi)),
   max (max (i.lo * j.lo) (i.lo * j.hi)) (max (i.hi * j.lo) (i.hi * j.hi))⟩

private lemma mul_scalar {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (c : ℝ) :
    min (c * l) (c * h) ≤ c * x ∧ c * x ≤ max (c * l) (c * h) := by
  rcases le_or_gt 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hh hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh hc.le),
      (mul_le_mul_of_nonpos_left hl hc.le).trans (le_max_left _ _)⟩

private lemma mul_contains {i j : RationalInterval} {x y : ℝ} (hx : i.contains x)
    (hy : j.contains y) : (i.mul j).contains (x * y) := by
  have hw := mul_scalar hx.1 hx.2 y
  rw [mul_comm y (i.lo : ℝ), mul_comm y (i.hi : ℝ), mul_comm y x] at hw
  have hl := mul_scalar hy.1 hy.2 (i.lo : ℝ)
  have hh := mul_scalar hy.1 hy.2 (i.hi : ℝ)
  simp only [contains, mul, Rat.cast_mul, Rat.cast_min, Rat.cast_max]
  exact ⟨(le_min ((min_le_left _ _).trans hl.1) ((min_le_right _ _).trans hh.1)).trans hw.1,
    hw.2.trans (max_le (hl.2.trans (le_max_left _ _)) (hh.2.trans (le_max_right _ _)))⟩

private def inv (i : RationalInterval) : RationalInterval := ⟨i.hi⁻¹, i.lo⁻¹⟩

private lemma inv_contains {i : RationalInterval} {x : ℝ} (hx : i.contains x)
    (hi : 0 < i.lo) : i.inv.contains x⁻¹ := by
  have hl : 0 < (i.lo : ℝ) := by exact_mod_cast hi
  simpa only [contains, inv, Rat.cast_inv] using
    And.intro ((inv_le_inv₀ (hl.trans_le (hx.1.trans hx.2)) (hl.trans_le hx.1)).mpr hx.2)
      ((inv_le_inv₀ (hl.trans_le hx.1) hl).mpr hx.1)

private def div (i j : RationalInterval) : RationalInterval := i.mul j.inv

private lemma div_contains {i j : RationalInterval} {x y : ℝ} (hx : i.contains x)
    (hy : j.contains y) (hj : 0 < j.lo) : (i.div j).contains (x / y) := by
  rw [div_eq_mul_inv]
  exact mul_contains hx (inv_contains hy hj)

private def center (i : RationalInterval) : ℚ := (i.lo + i.hi) / 2

private def width (i : RationalInterval) : ℚ := i.hi - i.lo

private def left (i : RationalInterval) : RationalInterval := ⟨i.lo, i.center⟩

private def right (i : RationalInterval) : RationalInterval := ⟨i.center, i.hi⟩

private lemma split_contains {i : RationalInterval} {x : ℝ} (hx : i.contains x) :
    i.left.contains x ∨ i.right.contains x := by
  rcases le_or_gt x (i.center : ℝ) with hc | hc
  · exact Or.inl ⟨hx.1, hc⟩
  · exact Or.inr ⟨hc.le, hx.2⟩

private def pi : RationalInterval := ⟨3.14159265358979323846, 3.14159265358979323847⟩

private lemma pi_contains : pi.contains Real.pi := by
  constructor
  · simpa only [pi, Rat.cast_ofScientific] using Real.pi_gt_d20.le
  · simpa only [pi, Rat.cast_ofScientific] using Real.pi_lt_d20.le

private def grid : ℚ := 2 ^ 25

private def roundOut (i : RationalInterval) : RationalInterval :=
  ⟨(⌊i.lo * grid⌋ : ℤ) / grid, (⌈i.hi * grid⌉ : ℤ) / grid⟩

private lemma roundOut_contains {i : RationalInterval} {x : ℝ} (hx : i.contains x) :
    i.roundOut.contains x := by
  have hg : 0 < grid := by norm_num [grid]
  have h₁ : i.roundOut.lo ≤ i.lo := (div_le_iff₀ hg).mpr (Int.floor_le _)
  have h₂ : i.hi ≤ i.roundOut.hi := (le_div_iff₀ hg).mpr (Int.le_ceil _)
  exact ⟨(Rat.cast_le.mpr h₁).trans hx.1, hx.2.trans (Rat.cast_le.mpr h₂)⟩

private def approxError : ℚ := 1 / 10000000

private def taylor (k : ℕ) (q : ℚ) (coef : ℕ → ℚ) : ℚ :=
  ∑ n ∈ Finset.range k, coef n * q ^ n / (n.factorial : ℚ)

private def cosCoef (n : ℕ) : ℚ :=
  if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

private def sinCoef (n : ℕ) : ℚ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma I_pow_components (n : ℕ) :
    (I ^ n).re = (cosCoef n : ℝ) ∧ (I ^ n).im = (sinCoef n : ℝ) := by
  rw [I_pow_eq_pow_mod]
  unfold cosCoef sinCoef
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize n % 4 = k at *
  interval_cases k <;> norm_num [pow_succ, I_mul_I, Complex.neg_re, Complex.neg_im]

private lemma exp_taylor_error (q : ℚ) (hq : |(q : ℝ)| ≤ 6) :
    |Real.exp (q : ℝ) - (taylor 30 q (fun _ => 1) : ℝ)| ≤ (approxError : ℝ) := by
  have hn : ‖((q : ℝ) : ℂ)‖ ≤ 6 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have h := Complex.exp_bound' (x := ((q : ℝ) : ℂ)) (n := 30)
    (by norm_num; linarith : ‖((q : ℝ) : ℂ)‖ / ((30 : ℕ).succ : ℝ) ≤ 1 / 2)
  have htop : ‖((q : ℝ) : ℂ)‖ ^ 30 / ((30 : ℕ).factorial : ℝ) * 2 ≤ (approxError : ℝ) := by
    refine le_trans ?_ (show (6 : ℝ) ^ 30 / ((30 : ℕ).factorial : ℝ) * 2 ≤ (approxError : ℝ) by
      norm_num [approxError, Nat.factorial])
    gcongr
  have he := h.trans htop
  have hs : (∑ m ∈ Finset.range 30, ((q : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) =
      (((taylor 30 q (fun _ => 1) : ℝ)) : ℂ) := by
    simp only [taylor, Rat.cast_sum, Rat.cast_div, one_mul,
      Rat.cast_pow, Rat.cast_natCast, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast]
  rwa [hs, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he

private lemma trig_taylor_error (q : ℚ) (hq : |(q : ℝ)| ≤ 4) :
    |Real.cos (q : ℝ) - (taylor 24 q cosCoef : ℝ)| ≤ (approxError : ℝ) ∧
    |Real.sin (q : ℝ) - (taylor 24 q sinCoef : ℝ)| ≤ (approxError : ℝ) := by
  let z : ℂ := (q : ℝ) * I
  let P := ∑ n ∈ Finset.range 24, z ^ n / (n.factorial : ℂ)
  have hn : ‖z‖ ≤ 4 := by simpa [z, norm_mul, Complex.norm_real, Real.norm_eq_abs] using hq
  have h := Complex.exp_bound' (x := z) (n := 24)
    (by norm_num; linarith : ‖z‖ / ((24 : ℕ).succ : ℝ) ≤ 1 / 2)
  have htop : ‖z‖ ^ 24 / ((24 : ℕ).factorial : ℝ) * 2 ≤ (approxError : ℝ) := by
    refine le_trans ?_ (show (4 : ℝ) ^ 24 / ((24 : ℕ).factorial : ℝ) * 2 ≤ (approxError : ℝ) by
      norm_num [approxError, Nat.factorial])
    gcongr
  have hnorm : ‖Complex.exp z - P‖ ≤ (approxError : ℝ) := h.trans htop
  have htrig : (Complex.exp z).re = Real.cos (q : ℝ) ∧ (Complex.exp z).im = Real.sin (q : ℝ) := by
    simp [Complex.exp_re, Complex.exp_im, z, Complex.mul_re, Complex.mul_im]
  have hcos : P.re = (taylor 24 q cosCoef : ℝ) := by
    simp only [P, re_sum, taylor, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro n _
    simp only [z, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, div_ofReal_re,
      re_ofReal_mul, (I_pow_components n).1]
    ring
  have hsin : P.im = (taylor 24 q sinCoef : ℝ) := by
    simp only [P, im_sum, taylor, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro n _
    simp only [z, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, div_ofReal_im,
      im_ofReal_mul, (I_pow_components n).2]
    ring
  constructor
  · simpa only [sub_re, htrig.1, hcos] using (abs_re_le_norm (Complex.exp z - P)).trans hnorm
  · simpa only [sub_im, htrig.2, hsin] using (abs_im_le_norm (Complex.exp z - P)).trans hnorm

private def expValid (i : RationalInterval) : Prop := -6 ≤ i.roundOut.hi ∧ i.roundOut.hi ≤ 6

private def expRange (i : RationalInterval) : RationalInterval :=
  let j := i.roundOut
  let lower := if -6 ≤ j.lo then max 0 (taylor 30 j.lo (fun _ => 1) - approxError) else 0
  (RationalInterval.mk lower (taylor 30 j.hi (fun _ => 1) + approxError)).roundOut

private lemma expRange_contains {i : RationalInterval} {x : ℝ} (hx : i.contains x)
    (hi : i.expValid) : i.expRange.contains (Real.exp x) := by
  let j := i.roundOut
  have hj : j.contains x := roundOut_contains hx
  have hhi : |(j.hi : ℝ)| ≤ 6 := abs_le.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  unfold expRange
  apply roundOut_contains
  constructor
  · change (↑(if -6 ≤ j.lo then max 0 (taylor 30 j.lo (fun _ => 1) - approxError) else 0) : ℝ) ≤ _
    split_ifs with h
    · simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, max_le_iff]
      have hlo : |(j.lo : ℝ)| ≤ 6 := abs_le.mpr
        ⟨by exact_mod_cast h, (hj.1.trans hj.2).trans (abs_le.mp hhi).2⟩
      have happrox := (abs_le.mp (exp_taylor_error j.lo hlo)).1
      have hmono := Real.exp_le_exp.mpr hj.1
      exact ⟨(Real.exp_pos _).le, by linarith⟩
    · exact_mod_cast (Real.exp_pos x).le
  · change Real.exp x ≤ (↑(taylor 30 j.hi (fun _ => 1) + approxError) : ℝ)
    rw [Rat.cast_add]
    have happrox := (abs_le.mp (exp_taylor_error j.hi hhi)).2
    linarith [Real.exp_le_exp.mpr hj.2]

private def trigIndex (i : RationalInterval) : ℤ :=
  ⌊(i.center + pi.center) / (2 * pi.center)⌋

private def trigReduced (i : RationalInterval) : RationalInterval :=
  (i.add ((point (-2 * (i.trigIndex : ℚ))).mul pi)).roundOut

private def trigRange (i : RationalInterval) (isSin : Bool) : RationalInterval :=
  let j := i.trigReduced
  if |j.center| ≤ 4 then
    let v := taylor 24 j.center (if isSin then sinCoef else cosCoef)
    let e := j.width / 2 + approxError
    (RationalInterval.mk (max (-1) (v - e)) (min 1 (v + e))).roundOut
  else ⟨-1, 1⟩

private lemma trigReduced_contains {i : RationalInterval} {x : ℝ} (hx : i.contains x) :
    i.trigReduced.contains (x - (i.trigIndex : ℝ) * (2 * Real.pi)) := by
  have h := roundOut_contains (add_contains hx
    (mul_contains (point_contains (-2 * (i.trigIndex : ℚ))) pi_contains))
  change i.trigReduced.contains _ at h
  rw [show x - (i.trigIndex : ℝ) * (2 * Real.pi) =
      x + (((-2 * (i.trigIndex : ℚ)) : ℚ) : ℝ) * Real.pi by push_cast; ring]
  exact h

private lemma trigRange_contains {i : RationalInterval} {x : ℝ} (hx : i.contains x)
    (isSin : Bool) : (i.trigRange isSin).contains (if isSin then Real.sin x else Real.cos x) := by
  let y := x - (i.trigIndex : ℝ) * (2 * Real.pi)
  let f := if isSin then Real.sin else Real.cos
  let coef := if isSin then sinCoef else cosCoef
  let j := i.trigReduced
  have hj : j.contains y := trigReduced_contains hx
  have hper : f y = f x := by
    cases isSin <;> simp [y, f, Real.sin_sub_int_mul_two_pi, Real.cos_sub_int_mul_two_pi]
  have hfull : (-1 : ℝ) ≤ f y ∧ f y ≤ 1 := by
    cases isSin
    · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    · exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hf : f x = (if isSin then Real.sin x else Real.cos x) := by cases isSin <;> rfl
  rw [← hf, ← hper]
  change (if |j.center| ≤ 4 then
    (RationalInterval.mk (max (-1) (taylor 24 j.center coef - (j.width / 2 + approxError)))
      (min 1 (taylor 24 j.center coef + (j.width / 2 + approxError)))).roundOut
    else ⟨-1, 1⟩).contains (f y)
  by_cases h : |j.center| ≤ 4
  · rw [if_pos h]
    apply roundOut_contains
    have hc : |(j.center : ℝ)| ≤ 4 := by exact_mod_cast h
    have hdist : |y - (j.center : ℝ)| ≤ (j.width : ℝ) / 2 := by
      rw [abs_le]
      simp only [center, width, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hlip : |f y - f (j.center : ℝ)| ≤ |y - (j.center : ℝ)| := by
      cases isSin
      · exact Real.abs_cos_sub_cos_le _ _
      · exact Real.abs_sin_sub_sin_le _ _
    have hcenter : |f (j.center : ℝ) - (taylor 24 j.center coef : ℝ)| ≤ (approxError : ℝ) := by
      cases isSin
      · exact (trig_taylor_error j.center hc).1
      · exact (trig_taylor_error j.center hc).2
    have htotal := (abs_sub_le (f y) (f (j.center : ℝ)) (taylor 24 j.center coef : ℝ)).trans
      (add_le_add (hlip.trans hdist) hcenter)
    simp only [contains, Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_add,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one, max_le_iff, le_min_iff]
    exact ⟨⟨hfull.1, by linarith [(abs_le.mp htotal).1]⟩,
      ⟨hfull.2, by linarith [(abs_le.mp htotal).2]⟩⟩
  · rw [if_neg h]
    simpa only [contains, Rat.cast_neg, Rat.cast_one] using hfull

private def expRangeUsable (i : RationalInterval) : Bool :=
  decide (-6 ≤ i.roundOut.hi ∧ i.roundOut.hi ≤ 6)

private def boxAccept (a b : RationalInterval) (s : ℚ) : Bool :=
  let expA := a.expRange
  let re := expA.mul (b.trigRange false)
  let im := expA.mul (b.trigRange true)
  if a.expRangeUsable && decide (-21 / 10 ≤ re.lo ∧ re.hi ≤ 11 / 10 ∧ im.hi ≤ 8 / 5) then
    true
  else
    let d := (a.mul a).add (b.mul b)
    let c := (point s).mul (pi.mul pi)
    let x := (c.mul a).div d
    let y := (c.mul b).div d
    if d.lo ≤ 0 then false
    else if 7 / 2 ≤ x.lo then true
    else if y.width > 2 || !x.neg.expRangeUsable then false
    else
      let r := x.neg.expRange
      let u := (point 1).add ((point (-2)).mul (r.mul (y.trigRange false)))
      let v := (point (-2)).mul (r.mul (y.trigRange true))
      let q := (a.mul ((u.mul u).add (v.mul v).neg)).add ((point 2).mul (b.mul (u.mul v)))
      let e := 3 * r.hi ^ 4
      decide (r.hi < 28 / 100 ∧ (a.hi + b.hi) * (e * (2 * (1 + 2 * r.hi) + e)) < q.lo)

set_option maxHeartbeats 1000000 in
private lemma boxAccept_sound {i j : RationalInterval} {a b : ℝ} {s : ℚ}
    (h : boxAccept i j s = true) (ha : i.contains a) (hb : j.contains b)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) : compactCondition a b s := by
  let re := i.expRange.mul (j.trigRange false)
  let im := i.expRange.mul (j.trigRange true)
  let d := (i.mul i).add (j.mul j)
  let c := (point s).mul (pi.mul pi)
  let x := (c.mul i).div d
  let y := (c.mul j).div d
  let r := x.neg.expRange
  let u := (point 1).add ((point (-2)).mul (r.mul (y.trigRange false)))
  let v := (point (-2)).mul (r.mul (y.trigRange true))
  let q := (i.mul ((u.mul u).add (v.mul v).neg)).add ((point 2).mul (j.mul (u.mul v)))
  let e := 3 * r.hi ^ 4
  change (if i.expRangeUsable &&
      decide (-21 / 10 ≤ re.lo ∧ re.hi ≤ 11 / 10 ∧ im.hi ≤ 8 / 5) then true
    else if d.lo ≤ 0 then false
    else if 7 / 2 ≤ x.lo then true
    else if y.width > 2 || !x.neg.expRangeUsable then false
    else decide (r.hi < 28 / 100 ∧
      (i.hi + j.hi) * (e * (2 * (1 + 2 * r.hi) + e)) < q.lo)) = true at h
  split at h
  · rename_i hinside
    simp only [Bool.and_eq_true, expRangeUsable, decide_eq_true_eq] at hinside
    have hexp := expRange_contains ha hinside.1
    have hre : re.contains (Real.exp a * Real.cos b) :=
      mul_contains hexp (trigRange_contains hb false)
    have him : im.contains (Real.exp a * Real.sin b) :=
      mul_contains hexp (trigRange_contains hb true)
    apply Or.inl
    exact ⟨(show -(21 : ℝ) / 10 ≤ (re.lo : ℝ) by
        simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr hinside.2.1).trans hre.1,
      hre.2.trans (show (re.hi : ℝ) ≤ 11 / 10 by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr hinside.2.2.1),
      him.2.trans (show (im.hi : ℝ) ≤ 8 / 5 by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr hinside.2.2.2)⟩
  · split at h
    · contradiction
    rename_i hd
    have hd₀ : 0 < d.lo := lt_of_not_ge hd
    have hden : d.contains (a ^ 2 + b ^ 2) := by
      simpa only [pow_two] using add_contains (mul_contains ha ha) (mul_contains hb hb)
    have hc : c.contains ((s : ℝ) * Real.pi ^ 2) := by
      simpa only [pow_two] using mul_contains (point_contains s) (mul_contains pi_contains pi_contains)
    let xr := (s : ℝ) * Real.pi ^ 2 * a / (a ^ 2 + b ^ 2)
    let yr := (s : ℝ) * Real.pi ^ 2 * b / (a ^ 2 + b ^ 2)
    have hx : x.contains xr := div_contains (mul_contains hc ha) hden hd₀
    have hy : y.contains yr := div_contains (mul_contains hc hb) hden hd₀
    split at h
    · rename_i hx₀
      exact Or.inr (Or.inl ((show (7 : ℝ) / 2 ≤ (x.lo : ℝ) by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr hx₀).trans hx.1))
    · split at h
      · contradiction
      rename_i hvalid
      have husable : x.neg.expValid := by
        by_cases hbad : x.neg.expRangeUsable = true
        · unfold expValid
          exact of_decide_eq_true hbad
        · simp [Bool.eq_false_iff.mpr hbad] at hvalid
      have haccept := of_decide_eq_true h
      let rr := Real.exp (-xr)
      let ur := 1 - 2 * rr * Real.cos yr
      let vr := -(2 * rr * Real.sin yr)
      let er := 3 * rr ^ 4
      have hr : r.contains rr := expRange_contains (neg_contains hx) husable
      have hrr : 0 ≤ rr := (Real.exp_pos _).le
      have hu : u.contains ur := by
        convert add_contains (point_contains 1)
          (mul_contains (point_contains (-2)) (mul_contains hr (trigRange_contains hy false))) using 1
        push_cast
        dsimp [ur]
        ring
      have hv : v.contains vr := by
        convert mul_contains (point_contains (-2))
          (mul_contains hr (trigRange_contains hy true)) using 1
        push_cast
        dsimp [vr]
        ring
      have hq : q.contains (a * (ur ^ 2 - vr ^ 2) + 2 * b * ur * vr) := by
        convert add_contains (mul_contains ha
          (add_contains (mul_contains hu hu) (neg_contains (mul_contains hv hv))))
          (mul_contains (point_contains 2) (mul_contains hb (mul_contains hu hv))) using 1
        push_cast
        ring
      have he : er ≤ (e : ℝ) := by
        dsimp [er, e]
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrr hr.2 4) (by norm_num)
      have herror : (a + b) * (er * (2 * (1 + 2 * rr) + er)) ≤
          ((i.hi + j.hi) * (e * (2 * (1 + 2 * r.hi) + e)) : ℚ) := by
        push_cast
        have her₀ : 0 ≤ er := mul_nonneg (by norm_num) (pow_nonneg hrr _)
        have hsum : a + b ≤ (i.hi : ℝ) + (j.hi : ℝ) := add_le_add ha.2 hb.2
        have hlin : 1 + 2 * rr ≤ 1 + 2 * (r.hi : ℝ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2 (show (0 : ℝ) ≤ 2 by norm_num))
        have hfac := add_le_add (mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ 2 by norm_num)) he
        have hlin₀ : 0 ≤ 1 + 2 * rr :=
          add_nonneg zero_le_one (mul_nonneg (by norm_num) hrr)
        have hfac₀ : 0 ≤ 2 * (1 + 2 * rr) + er :=
          add_nonneg (mul_nonneg (by norm_num) hlin₀) her₀
        exact mul_le_mul hsum
          (mul_le_mul he hfac hfac₀ (her₀.trans he))
          (mul_nonneg her₀ hfac₀) ((add_nonneg ha₀ hb₀).trans hsum)
      exact Or.inr (Or.inr ⟨hr.2.trans (by
        have hthird : r.hi ≤ 1 / 3 :=
          haccept.1.le.trans (show (28 : ℚ) / 100 ≤ 1 / 3 by norm_num)
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr hthird),
        herror.trans_lt ((Rat.cast_lt.mpr haccept.2).trans_le hq.1)⟩)

private def cover (s : ℚ) : ℕ → RationalInterval → RationalInterval → Bool
  | 0, a, b => boxAccept a b s
  | fuel + 1, a, b =>
    if boxAccept a b s then true
    else if b.width < a.width then cover s fuel a.left b && cover s fuel a.right b
    else cover s fuel a b.left && cover s fuel a b.right

private lemma cover_sound {s : ℚ} {a b : ℝ}
    (sound : ∀ {i j : RationalInterval}, boxAccept i j s = true →
      i.contains a → j.contains b → compactCondition a b s)
    {i j : RationalInterval} (fuel : ℕ) (h : cover s fuel i j = true)
    (ha : i.contains a) (hb : j.contains b) : compactCondition a b s := by
  induction fuel generalizing i j with
  | zero => exact sound h ha hb
  | succ k ih =>
    rw [cover] at h
    split at h
    · exact sound (by assumption) ha hb
    · split at h
      · simp only [Bool.and_eq_true] at h
        rcases split_contains ha with ha | ha
        · exact ih h.1 ha hb
        · exact ih h.2 ha hb
      · simp only [Bool.and_eq_true] at h
        rcases split_contains hb with hb | hb
        · exact ih h.1 ha hb
        · exact ih h.2 ha hb

private def domainA : RationalInterval := ⟨23 / 50, 2⟩

private def domainB : RationalInterval := ⟨0, 1571 / 500⟩

private lemma cover_join_a {s : ℚ} {fuel : ℕ} {i j : RationalInterval}
    (h : j.width < i.width) (hl : cover s fuel i.left j = true)
    (hr : cover s fuel i.right j = true) : cover s (fuel + 1) i j = true := by
  simp [cover, h, hl, hr]

private lemma cover_join_b {s : ℚ} {fuel : ℕ} {i j : RationalInterval}
    (h : ¬ j.width < i.width) (hl : cover s fuel i j.left = true)
    (hr : cover s fuel i j.right = true) : cover s (fuel + 1) i j = true := by
  simp [cover, h, hl, hr]

-- Check the larger cover in independent subtrees to bound kernel memory.
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
private lemma cover_two : cover 2 22 domainA domainB = true := by
  apply cover_join_b (by decide +kernel)
  · decide +kernel
  · apply cover_join_b (by decide +kernel)
    · apply cover_join_a (by decide +kernel)
      · apply cover_join_b (by decide +kernel)
        · decide +kernel
        · apply cover_join_a (by decide +kernel)
          · apply cover_join_b (by decide +kernel)
            · apply cover_join_a (by decide +kernel)
              · apply cover_join_b (by decide +kernel)
                · decide +kernel
                · decide +kernel
              · decide +kernel
            · apply cover_join_a (by decide +kernel)
              · decide +kernel
              · apply cover_join_b (by decide +kernel)
                · apply cover_join_a (by decide +kernel)
                  · apply cover_join_b (by decide +kernel)
                    · apply cover_join_a (by decide +kernel)
                      · apply cover_join_b (by decide +kernel)
                        · decide +kernel
                        · decide +kernel
                      · decide +kernel
                    · apply cover_join_a (by decide +kernel)
                      · decide +kernel
                      · apply cover_join_b (by decide +kernel)
                        · decide +kernel
                        · apply cover_join_a (by decide +kernel)
                          · apply cover_join_b (by decide +kernel)
                            · apply cover_join_a (by decide +kernel)
                              · decide +kernel
                              · decide +kernel
                            · decide +kernel
                          · decide +kernel
                  · decide +kernel
                · apply cover_join_a (by decide +kernel)
                  · apply cover_join_b (by decide +kernel)
                    · apply cover_join_a (by decide +kernel)
                      · decide +kernel
                      · apply cover_join_b (by decide +kernel)
                        · apply cover_join_a (by decide +kernel)
                          · decide +kernel
                          · apply cover_join_b (by decide +kernel)
                            · decide +kernel
                            · decide +kernel
                        · decide +kernel
                    · decide +kernel
                  · apply cover_join_b (by decide +kernel)
                    · apply cover_join_a (by decide +kernel)
                      · apply cover_join_b (by decide +kernel)
                        · decide +kernel
                        · decide +kernel
                      · decide +kernel
                    · apply cover_join_a (by decide +kernel)
                      · decide +kernel
                      · decide +kernel
          · decide +kernel
      · decide +kernel
    · apply cover_join_a (by decide +kernel)
      · apply cover_join_b (by decide +kernel)
        · apply cover_join_a (by decide +kernel)
          · apply cover_join_b (by decide +kernel)
            · decide +kernel
            · decide +kernel
          · apply cover_join_b (by decide +kernel)
            · decide +kernel
            · apply cover_join_a (by decide +kernel)
              · apply cover_join_b (by decide +kernel)
                · decide +kernel
                · decide +kernel
              · decide +kernel
        · apply cover_join_a (by decide +kernel)
          · apply cover_join_b (by decide +kernel)
            · apply cover_join_a (by decide +kernel)
              · decide +kernel
              · apply cover_join_b (by decide +kernel)
                · apply cover_join_a (by decide +kernel)
                  · decide +kernel
                  · apply cover_join_b (by decide +kernel)
                    · decide +kernel
                    · decide +kernel
                · decide +kernel
            · decide +kernel
          · decide +kernel
      · decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma cover_four : cover 4 10 domainA domainB = true := by
  decide +kernel

end RationalInterval

private lemma compact_certificate {a b s : ℝ} (ha : 23 / 50 ≤ a) (ha' : a ≤ 2)
    (hb : 0 ≤ b) (hb' : b ≤ Real.pi) (hs : s = 2 ∨ s = 4) :
    compactCondition a b s := by
  open RationalInterval in
  have hA : domainA.contains a := by
    simpa only [domainA, contains, Rat.cast_div, Rat.cast_ofNat] using And.intro ha ha'
  have hB : domainB.contains b := by
    have hpi : Real.pi ≤ (1571 : ℝ) / 500 := by linarith [Real.pi_lt_d20]
    simpa only [domainB, contains, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using
      And.intro hb (hb'.trans hpi)
  have ha₀ : 0 ≤ a := by linarith
  have sound {t : ℚ} {i j : RationalInterval} (h : boxAccept i j t = true)
      (hi : i.contains a) (hj : j.contains b) : compactCondition a b t :=
    boxAccept_sound h hi hj ha₀ hb
  rcases hs with rfl | rfl
  · simpa only [Rat.cast_ofNat] using cover_sound (sound (t := 2)) 22 cover_two hA hB
  · simpa only [Rat.cast_ofNat] using cover_sound (sound (t := 4)) 10 cover_four hA hB

private lemma root_pos_compact_upper {w : ℂ} {s : ℝ} (ha : 23 / 50 ≤ w.re)
    (ha' : w.re ≤ 2) (hb : 0 ≤ w.im) (hb' : w.im ≤ Real.pi)
    (he : Complex.exp w ∉ validitySquare) (hs : s = 2 ∨ s = 4) :
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  obtain h | h | ⟨hr, h⟩ := compact_certificate ha ha' hb hb' hs
  · exfalso
    apply he
    change -(21 : ℝ) / 10 ≤ (Complex.exp w).re ∧ (Complex.exp w).re ≤ 11 / 10 ∧
      -(8 : ℝ) / 5 ≤ (Complex.exp w).im ∧ (Complex.exp w).im ≤ 8 / 5
    rw [Complex.exp_re, Complex.exp_im]
    exact ⟨h.1, h.2.1, by linarith [mul_nonneg (Real.exp_pos w.re).le (Real.sin_nonneg_of_nonneg_of_le_pi hb hb')], h.2.2⟩
  · have hsp : 0 < s := by rcases hs with rfl | rfl <;> norm_num
    apply root_pos_of_decay ha (by rwa [abs_of_nonneg hb]) hsp
    rwa [tauAt_decay, normSq_components]
  · have hap : 0 < w.re := by linarith
    have hsp : 0 < s := by rcases hs with rfl | rfl <;> norm_num
    have hw : w ≠ 0 := ne_of_apply_ne re (by simpa using hap.ne')
    let t := tauAt w s
    let p := Complex.exp ((Real.pi : ℂ) * I * t)
    let r := Real.exp (-Real.pi * t.im)
    let y := Real.pi * t.re
    let B := 1 - 2 * p
    let e := 3 * r ^ 4
    have hrc : r = Real.exp (-(s * Real.pi ^ 2 * w.re / (w.re ^ 2 + w.im ^ 2))) := by
      dsimp [r, t]
      rw [neg_mul, tauAt_decay, normSq_components]
    have hyc : y = s * Real.pi ^ 2 * w.im / (w.re ^ 2 + w.im ^ 2) := by
      dsimp [y, t]
      rw [tauAt_re, ← mul_div_assoc, normSq_components]
      congr 1
      ring
    have hpr : ((Real.pi : ℂ) * I * t).re = -Real.pi * t.im := by
      rw [mul_assoc, re_ofReal_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, mul_neg, neg_mul]
    have hpi : ((Real.pi : ℂ) * I * t).im = y := by
      rw [mul_assoc, im_ofReal_mul, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    have hp : ‖p‖ = r := by dsimp only [p]; rw [Complex.norm_exp, hpr]
    have hBre : B.re = 1 - 2 * r * Real.cos y := by
      dsimp only [B, p]
      rw [sub_re, one_re, ← ofReal_ofNat (n := 2), re_ofReal_mul, Complex.exp_re, hpr, hpi]
      change 1 - 2 * (r * Real.cos y) = _
      ring
    have hBim : B.im = -(2 * r * Real.sin y) := by
      dsimp only [B, p]
      rw [sub_im, one_im, ← ofReal_ofNat (n := 2), im_ofReal_mul, Complex.exp_im, hpr, hpi, zero_sub]
      change -(2 * (r * Real.sin y)) = _
      ring
    have hA : ‖thetaFour t - B‖ ≤ e := by
      apply thetaFour_first_error (tauAt_im_pos hap hsp)
      change r ≤ 1 / 3
      rwa [hrc]
    have hBn : ‖B‖ ≤ 1 + 2 * r := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, norm_one, Complex.norm_two, hp]
    have hsq : ‖thetaFour t ^ 2 - B ^ 2‖ ≤ e * (2 * (1 + 2 * r) + e) := by
      refine (square_error _ _ _ hA).trans ?_
      have he0 := (norm_nonneg _).trans hA
      gcongr
    have hwn : ‖w‖ ≤ w.re + w.im := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [Complex.sq_norm, normSq_components]
      nlinarith [mul_nonneg hap.le hb]
    have hBpos : (w.re + w.im) * (e * (2 * (1 + 2 * r) + e)) < (star w * B ^ 2).re := by
      have hreal : (star w * B ^ 2).re = w.re * (B.re ^ 2 - B.im ^ 2) + 2 * w.im * B.re * B.im := by
        change (((starRingEnd ℂ) w) * B ^ 2).re = _
        simp only [pow_two, mul_re, mul_im, Complex.conj_re, Complex.conj_im]
        ring
      dsimp only [e]
      rw [hreal, hBre, hBim, hrc, hyc]
      exact h
    refine (weighted_re_iff hw _).mpr ?_
    have hnorm := abs_re_le_norm (star w * (thetaFour t ^ 2 - B ^ 2))
    rw [norm_mul, mul_sub, sub_re] at hnorm
    change |(star w * thetaFour t ^ 2).re - (star w * B ^ 2).re| ≤
      ‖(starRingEnd ℂ) w‖ * ‖thetaFour t ^ 2 - B ^ 2‖ at hnorm
    rw [Complex.norm_conj] at hnorm
    have hprod : ‖w‖ * ‖thetaFour t ^ 2 - B ^ 2‖ ≤
        (w.re + w.im) * (e * (2 * (1 + 2 * r) + e)) := by gcongr
    change 0 < (star w * thetaFour t ^ 2).re
    linarith [(abs_le.mp hnorm).1]

private lemma root_pos_compact {w : ℂ} {s : ℝ} (ha : 23 / 50 ≤ w.re)
    (ha' : w.re ≤ 2) (hb : |w.im| ≤ Real.pi) (he : Complex.exp w ∉ validitySquare)
    (hs : s = 2 ∨ s = 4) :
    0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re := by
  rcases le_or_gt 0 w.im with hi | hi
  · exact root_pos_compact_upper ha ha' hi ((abs_le.mp hb).2) he hs
  · apply root_pos_conj.mp
    apply root_pos_compact_upper (w := star w) (s := s) ha ha' _ _ (exp_conj_exterior he) hs
    · exact neg_nonneg.mpr hi.le
    · linarith only [(abs_le.mp hb).1, show (star w : ℂ).im = -w.im from rfl]

private lemma principal_root_pos {z : ℂ} (hz : z ∈ slitPlane) (_hn : 1 < ‖z‖)
    (hbox : z ∉ validitySquare) (n : ℕ) :
    0 < (mean z * thetaFour ((2 : ℂ) ^ (n + 1) * dual z) ^ 2).re := by
  let w := Complex.log z
  let s := (2 : ℝ) ^ (n + 1)
  have he : Complex.exp w ∉ validitySquare := by
    dsimp [w]
    rw [Complex.exp_log (ne_of_mem_of_not_mem hz zero_notMem_slitPlane)]
    exact hbox
  have hb : |w.im| ≤ Real.pi := by dsimp [w]; rw [Complex.log_im]; exact Complex.abs_arg_le_pi z
  have hs : 2 ≤ s := le_self_pow₀ (by norm_num) (by omega)
  have hτ : (2 : ℂ) ^ (n + 1) * dual z = tauAt w s := by
    simp only [tauAt, w, s, ofReal_pow, ofReal_ofNat, dual]
  rw [hτ]
  change 0 < (((Real.pi : ℂ) / w) * thetaFour (tauAt w s) ^ 2).re
  rcases le_or_gt w.re (23 / 50) with ha | ha
  · exact root_pos_small_log he ha hb hs
  rcases le_or_gt w.re 2 with ha' | ha'
  · by_cases hn' : 2 ≤ n
    · have hs8 : (2 : ℝ) ^ 3 ≤ s := pow_le_pow_right₀ (by norm_num) (by omega)
      exact root_pos_many_steps ha.le ha' hb (by norm_num at hs8; exact hs8)
    · apply root_pos_compact ha.le ha' hb he
      have hsmall : n = 0 ∨ n = 1 := by omega
      rcases hsmall with rfl | rfl <;> norm_num [s]
  · rcases le_or_gt s w.re with h | h
    · exact root_pos_large_log h hs hb
    · exact root_pos_intermediate_log ha'.le h.le hb

private lemma AGM_steps {z : ℂ} (hz : z ∈ slitPlane) (hn : 1 < ‖z‖)
    (hs : z ∉ validitySquare) (n : ℕ) :
    agpIter (theta₂ (1 / z) ^ 2) (theta₃ (1 / z) ^ 2) (n + 1) =
      (mean z * jacobiTheta ((2 : ℂ) ^ (n + 1) * dual z) ^ 2,
       mean z * thetaFour ((2 : ℂ) ^ (n + 1) * dual z) ^ 2) := by
  have him (k : ℕ) : 0 < ((2 : ℂ) ^ k * dual z).im := by
    rw [scaled_im]
    exact mul_pos (by positivity) (dual_im_pos hn)
  have hsuc (k : ℕ) : (2 : ℂ) ^ (k + 1) * dual z = 2 * ((2 : ℂ) ^ k * dual z) := by
    rw [pow_succ', mul_assoc]
  induction n with
  | zero =>
    obtain ⟨h₂, h₃⟩ := theta_initial hz hn
    have hp := principal_root_pos hz hn hs 0
    rw [hsuc] at hp ⊢
    simp only [pow_zero, one_mul] at hp ⊢
    rw [agpIter, agpIter, h₂, h₃]
    change ((mean z * thetaFour _ ^ 2 + mean z * jacobiTheta _ ^ 2) / 2,
      Complex.sqrt ((mean z * thetaFour _ ^ 2) * (mean z * jacobiTheta _ ^ 2))) = _
    rw [a_step (dual_im_pos hn), b_step (dual_im_pos hn) hp]
  | succ n ih =>
    have hp := principal_root_pos hz hn hs (n + 1)
    rw [hsuc (n + 1)] at hp ⊢
    rw [agpIter, ih]
    change ((mean z * jacobiTheta _ ^ 2 + mean z * thetaFour _ ^ 2) / 2,
      Complex.sqrt ((mean z * jacobiTheta _ ^ 2) * (mean z * thetaFour _ ^ 2))) = _
    rw [add_comm, a_step (him (n + 1))]
    rw [mul_comm (mean z * jacobiTheta _ ^ 2) (mean z * thetaFour _ ^ 2),
      b_step (him (n + 1)) hp]

private lemma agp_mean {z : ℂ} (hz : z ∈ slitPlane) (hn : 1 < ‖z‖)
    (hs : z ∉ validitySquare) :
    IsAGP (theta₂ (1 / z) ^ 2) (theta₃ (1 / z) ^ 2) (mean z) := by
  have h₃ := ((theta_limit (dual_im_pos hn) 0 Complex.zero_im).pow 2).const_mul (mean z)
  have h₄ := ((theta_limit (dual_im_pos hn) 1 Complex.one_im).pow 2).const_mul (mean z)
  simp only [add_zero, one_pow, mul_one] at h₃ h₄
  have h := (h₃.prodMk_nhds h₄).comp (tendsto_add_atTop_nat 1)
  unfold IsAGP
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h.congr (fun n => (AGM_steps hz hn hs n).symm)

end OMA.Brent

theorem OMA.solution : type_of% @OMA.S_mo_387554.main := by
  intro z hz hn hs
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hl : Complex.log z ≠ 0 := ne_of_apply_ne Complex.re
    (by simpa using (OMA.Brent.positive_log_re hn).ne')
  refine ⟨OMA.Brent.mean z, OMA.Brent.agp_mean hz hn hs, div_ne_zero hπ hl, ?_⟩
  unfold OMA.Brent.mean
  field_simp
