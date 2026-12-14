import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1

namespace ZG

open Complex Filter Finset
open scoped Topology

lemma half_line (t : ℝ) : ‖Gamma (1/2 + t * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  set s : ℂ := 1/2 + t * I with hs
  have h1 : 1 - s = (starRingEnd ℂ) s := by
    rw [hs]
    apply Complex.ext
    · simp; norm_num
    · simp
  have h2 := Gamma_mul_Gamma_one_sub s
  rw [h1, Gamma_conj, mul_conj'] at h2
  have h3 : sin (Real.pi * s) = (Real.cosh (Real.pi * t) : ℂ) := by
    have : (Real.pi : ℂ) * s = (Real.pi * t : ℝ) * I + Real.pi / 2 := by
      rw [hs]; push_cast; ring
    rw [this, sin_add_pi_div_two, cos_mul_I, ofReal_cosh]
  rw [h3] at h2
  exact_mod_cast h2

lemma term_ineq (a d t : ℝ) (ha : 1/2 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    d * (Real.log ‖((a+1 : ℝ) : ℂ) + t * I‖ - Real.log ‖(a : ℂ) + t * I‖) - 1 / a ^ 2
      ≤ Real.log ‖((a+d : ℝ) : ℂ) + t * I‖ - Real.log ‖(a : ℂ) + t * I‖ := by
  have ha0 : 0 < a := by linarith
  have nl : ∀ x : ℝ, 0 < x → Real.log ‖(x : ℂ) + t * I‖ = Real.log (x^2 + t^2) / 2 := by
    intro x _
    rw [norm_add_mul_I, Real.log_sqrt (by positivity)]
  rw [nl a ha0, nl (a+1) (by linarith), nl (a+d) (by linarith)]
  set w := a^2 + t^2 with hw
  have hw0 : 0 < w := by positivity
  have haw : a^2 ≤ w := by rw [hw]; nlinarith [sq_nonneg t]
  set u := (2*a*d + d^2) / w with hu
  set v := (2*a+1) / w with hv
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have e1 : Real.log ((a+d)^2 + t^2) = Real.log w + Real.log (1+u) := by
    rw [← Real.log_mul hw0.ne' (by positivity)]
    congr 1
    rw [hu]; field_simp; rw [hw]; ring
  have e2 : Real.log ((a+1)^2 + t^2) = Real.log w + Real.log (1+v) := by
    rw [← Real.log_mul hw0.ne' (by positivity)]
    congr 1
    rw [hv]; field_simp; rw [hw]; ring
  have l1 : u - u^2/2 ≤ Real.log (1+u) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hu0)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu0 3]
  have l2 : Real.log (1+v) ≤ v := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+v by linarith)
    linarith
  have b1 : u - d * v = -((d - d^2) / w) := by
    rw [hu, hv]; field_simp; ring
  have b2 : (d - d^2) / w ≤ (1/4) / a^2 := by
    apply div_le_div₀ (by norm_num) (by nlinarith [sq_nonneg (d - 1/2)]) (by positivity) haw
  have b3 : u ≤ (3/2) / a := by
    have : u ≤ (3/2 * a) / a^2 := by
      rw [hu]
      apply div_le_div₀ (by positivity) (by nlinarith) (by positivity) haw
    refine le_trans this (le_of_eq ?_)
    field_simp
  have b4 : u^2 ≤ (9/4) / a^2 := by
    have := pow_le_pow_left₀ hu0 b3 2
    refine le_trans this (le_of_eq ?_)
    rw [div_pow]; norm_num
  have b5 : (1/4) / a^2 + (9/4) / a^2 / 2 ≤ 2 * (1 / a^2) := by
    have : 0 ≤ 1 / a^2 := by positivity
    have e : (1/4) / a^2 + (9/4) / a^2 / 2 = (11/8) * (1 / a^2) := by ring
    rw [e]; nlinarith
  have m2 : d * Real.log (1+v) ≤ d * v := mul_le_mul_of_nonneg_left l2 hd
  rw [e1, e2]
  nlinarith

lemma sumsq (n : ℕ) : ∑ j ∈ range (n+1), 1 / ((j : ℝ) + 1/2)^2 ≤ 5 - 1 / ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have h : 1 / (((n+1 : ℕ) : ℝ) + 1/2)^2 ≤ 1 / ((n:ℝ)+1) - 1 / (((n+1 : ℕ) : ℝ)+1) := by
      push_cast
      have e : 1 / ((n:ℝ)+1) - 1 / ((n:ℝ)+1+1) = 1 / (((n:ℝ)+1) * ((n:ℝ)+1+1)) := by
        field_simp; ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

lemma ratio (d t : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/2) (ht : t ≠ 0) :
    ‖Gamma (((1/2 + d : ℝ) : ℂ) + t * I)‖ ≤
      Real.exp 5 * ‖((1/2 : ℝ) : ℂ) + t * I‖ ^ d * ‖Gamma (((1/2 : ℝ) : ℂ) + t * I)‖ := by
  refine le_of_tendsto_of_tendsto (GammaSeq_tendsto_Gamma _).norm
    ((GammaSeq_tendsto_Gamma _).norm.const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ne : ∀ x : ℝ, ‖(x : ℂ) + t * I‖ ≠ 0 := by
    intro x
    rw [norm_ne_zero_iff]
    intro h
    have := congrArg Complex.im h
    simp at this
    exact ht this
  have pos : ∀ x : ℝ, 0 < ‖(x : ℂ) + t * I‖ := fun x => lt_of_le_of_ne (norm_nonneg _) (ne x).symm
  have ng : ∀ x : ℝ, ‖GammaSeq ((x : ℂ) + t * I) n‖
      = (n : ℝ) ^ x * (n.factorial : ℝ) / ∏ j ∈ range (n+1), ‖((x + j : ℝ) : ℂ) + t * I‖ := by
    intro x
    unfold GammaSeq
    rw [norm_div, norm_mul, norm_prod, norm_natCast_cpow_of_pos (by omega), norm_natCast]
    congr 1
    · simp
    · refine prod_congr rfl fun j _ => ?_
      congr 1
      push_cast; ring
  rw [ng, ng]
  set P := ∏ j ∈ range (n+1), ‖((1/2 + j : ℝ) : ℂ) + t * I‖ with hP
  set Q := ∏ j ∈ range (n+1), ‖((1/2 + d + j : ℝ) : ℂ) + t * I‖ with hQ
  have hP0 : 0 < P := prod_pos fun j _ => pos _
  have hQ0 : 0 < Q := prod_pos fun j _ => pos _
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have key : (n:ℝ)^d * P ≤ Real.exp 5 * ‖((1/2 : ℝ) : ℂ) + t * I‖ ^ d * Q := by
    have h0 := pos (1/2)
    rw [← Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hn0 _) hP0)
      (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h0 _)) hQ0)]
    rw [Real.log_mul (Real.rpow_pos_of_pos hn0 _).ne' hP0.ne',
      Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h0 _)).ne' hQ0.ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos h0 _).ne',
      Real.log_exp, Real.log_rpow hn0, Real.log_rpow h0, hP, hQ,
      Real.log_prod (fun j _ => ne _), Real.log_prod (fun j _ => ne _)]
    set f : ℕ → ℝ := fun j => Real.log ‖((1/2 + j : ℝ) : ℂ) + t * I‖ with hf
    set g : ℕ → ℝ := fun j => Real.log ‖((1/2 + d + j : ℝ) : ℂ) + t * I‖ with hg
    have step : ∀ j ∈ range (n+1), d * (f (j+1) - f j) - 1 / ((j:ℝ)+1/2)^2 ≤ g j - f j := by
      intro j _
      have := term_ineq (1/2 + j) d t (by have := Nat.cast_nonneg (α := ℝ) j; linarith) hd hd'
      have e1 : (1/2 + (j:ℝ) + 1) = 1/2 + ((j+1 : ℕ) : ℝ) := by push_cast; ring
      have e2 : (1/2 + (j:ℝ) + d) = 1/2 + d + (j:ℝ) := by ring
      have e3 : ((j:ℝ)+1/2) = 1/2 + (j:ℝ) := by ring
      rw [e1, e2] at this
      rw [e3]
      exact this
    have S := sum_le_sum step
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_range_sub] at S
    have S2 := sumsq n
    have f0 : f 0 = Real.log ‖((1/2 : ℝ) : ℂ) + t * I‖ := by simp [hf]
    have fn : Real.log n ≤ f (n+1) := by
      apply Real.log_le_log hn0
      refine le_trans ?_ (Complex.re_le_norm _)
      simp
      linarith
    have : 0 ≤ 1 / ((n:ℝ)+1) := by positivity
    have m := mul_le_mul_of_nonneg_left fn hd
    rw [mul_sub, f0] at S
    change d * Real.log n + ∑ j ∈ range (n+1), f j
      ≤ 5 + d * Real.log ‖((1/2 : ℝ) : ℂ) + t * I‖ + ∑ j ∈ range (n+1), g j
    linarith
  rw [Real.rpow_add hn0, ← mul_div_assoc, div_le_div_iff₀ hQ0 hP0]
  have hh : 0 ≤ (n:ℝ)^(1/2 : ℝ) * (n.factorial : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left key hh
  nlinarith

lemma part2 : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →
    ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ := by
  refine ⟨4 * Real.exp 5 * Real.sqrt (2 * Real.pi), by positivity, fun s h1 h2 h3 => ?_⟩
  set t := s.im with ht
  set d := s.re - 1/2 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d ≤ 1/2 := by rw [hd]; linarith
  have ht0 : t ≠ 0 := by
    intro h; rw [h, abs_zero] at h3; linarith
  have hs : s = ((1/2 + d : ℝ) : ℂ) + t * I := by
    have : (1/2 + d : ℝ) = s.re := by rw [hd]; ring
    rw [this, ht, re_add_im]
  have hn : ∀ n : ℕ, s ≠ -n := by
    intro n h
    apply ht0
    rw [ht, h]; simp
  have hs1 : s ≠ 1 := by
    intro h
    apply ht0
    rw [ht, h]; simp
  rw [riemannZeta_one_sub hn hs1, norm_mul, norm_mul, norm_mul, norm_mul]
  have a1 : ‖((2:ℂ) * Real.pi) ^ (-s)‖ ≤ 1 := by
    have : ((2:ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.two_le_pi]
    · rw [neg_re]; linarith
  have a2 : ‖cos (Real.pi * s / 2)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    have im : (Real.pi * s / 2 : ℂ).im = Real.pi * t / 2 := by
      rw [ht]; simp [Complex.mul_im]
    have e : ∀ z : ℂ, z.re ≤ Real.pi * |t| / 2 → ‖exp z‖ ≤ Real.exp (Real.pi * |t| / 2) := by
      intro z hz
      rw [norm_exp]; exact Real.exp_le_exp.mpr hz
    have b : |Real.pi * t / 2| = Real.pi * |t| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    have c1 := e (Real.pi * s / 2 * I) (by
      rw [mul_I_re, im, ← b]; exact neg_le_abs _)
    have c2 := e (-(Real.pi * s / 2) * I) (by
      rw [mul_I_re, neg_im, neg_neg, im, ← b]; exact le_abs_self _)
    unfold Complex.cos
    rw [norm_div]
    have : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [this, div_le_iff₀ two_pos]
    refine le_trans (norm_add_le _ _) ?_
    linarith
  have a3 : ‖Gamma (((1/2 : ℝ) : ℂ) + t * I)‖
      ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2)) := by
    have h := half_line t
    have e : (((1/2 : ℝ) : ℂ) + t * I) = 1/2 + t * I := by push_cast; ring
    rw [e]
    have c : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
      have := Real.exp_pos (-(Real.pi * |t|))
      linarith
    have hb : ‖Gamma (1/2 + t * I)‖ ^ 2
        ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2))) ^ 2 := by
      rw [h, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have : ((2:ℕ):ℝ) * -(Real.pi * |t| / 2) = -(Real.pi * |t|) := by push_cast; ring
      rw [this, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.cosh_pos _) (Real.exp_pos _)]
      have := mul_le_mul_of_nonneg_left c (show 0 ≤ 2 * Real.pi by positivity)
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb
  have a4 : ‖((1/2 : ℝ) : ℂ) + t * I‖ ^ d ≤ 2 * |t| ^ d := by
    have : ‖((1/2 : ℝ) : ℂ) + t * I‖ ≤ 2 * |t| := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith
    refine le_trans (Real.rpow_le_rpow (norm_nonneg _) this hd0) ?_
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
    calc (2:ℝ)^d ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have a5 : ‖Gamma s‖ ≤ Real.exp 5 * (2 * |t|^d)
      * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2))) := by
    have r := ratio d t hd0 hd1 ht0
    rw [← hs] at r
    refine le_trans r ?_
    apply mul_le_mul _ a3 (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left a4 (Real.exp_pos _).le
  have two : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [two]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have p1 : 2 * ‖((2:ℂ) * Real.pi) ^ (-s)‖ ≤ 2 := by linarith
  have p2 : ‖Gamma s‖ * ‖cos (Real.pi * s / 2)‖ ≤ 2 * Real.exp 5 * Real.sqrt (2 * Real.pi) * |t|^d := by
    refine le_trans (mul_le_mul a5 a2 (norm_nonneg _) (by positivity)) (le_of_eq ?_)
    have : Real.exp (-(Real.pi * |t| / 2)) * Real.exp (Real.pi * |t| / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (2 * Real.exp 5 * Real.sqrt (2 * Real.pi) * |t|^d) * this
  calc 2 * ‖((2:ℂ) * Real.pi) ^ (-s)‖ * ‖Gamma s‖ * ‖cos (Real.pi * s / 2)‖
      = (2 * ‖((2:ℂ) * Real.pi) ^ (-s)‖) * (‖Gamma s‖ * ‖cos (Real.pi * s / 2)‖) := by ring
    _ ≤ 2 * (2 * Real.exp 5 * Real.sqrt (2 * Real.pi) * |t|^d) :=
        mul_le_mul p1 p2 (by positivity) (by norm_num)
    _ = 4 * Real.exp 5 * Real.sqrt (2 * Real.pi) * |t|^d := by ring

noncomputable def term (n : ℕ) (s : ℂ) : ℂ :=
  (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s) - ∫ x in ((n:ℝ)+1)..((n:ℝ)+2), (x:ℂ) ^ (-s)

lemma term_bound (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖term n s‖ ≤ ‖s‖ * ((n:ℝ)+1) ^ (-s.re - 1) := by
  set a : ℝ := (n:ℝ)+1 with ha
  have ha0 : 0 < a := by positivity
  have hab : (n:ℝ)+2 = a + 1 := by rw [ha]; ring
  have hs0 : -s ≠ 0 := by
    intro h
    rw [neg_eq_zero] at h
    rw [h] at hs; simp at hs
  have hint : IntervalIntegrable (fun x : ℝ => (x:ℂ) ^ (-s)) MeasureTheory.volume a (a+1) := by
    apply intervalIntegral.intervalIntegrable_cpow
    right
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  have e : term n s = ∫ x in a..(a+1), ((a:ℂ) ^ (-s) - (x:ℂ) ^ (-s)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const]
    unfold term
    rw [hab, ← ha]
    simp
  rw [e]
  have bound : ∀ x ∈ Set.uIoc a (a+1), ‖(a:ℂ) ^ (-s) - (x:ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hder : ∀ y ∈ Set.Icc a (a+1), HasDerivWithinAt (fun y : ℝ => (y:ℂ) ^ (-s))
        ((-s) * (y:ℂ) ^ (-s - 1)) (Set.Icc a (a+1)) y := by
      intro y hy
      have hy0 : y ≠ 0 := by
        have := hy.1; intro h; linarith
      exact (hasDerivAt_ofReal_cpow_const hy0 hs0).hasDerivWithinAt
    have hb : ∀ y ∈ Set.Ico a (a+1), ‖(-s) * (y:ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le ha0 hy.1
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0]
      have : (-s - 1).re = -s.re - 1 := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha0 hy.1 (by linarith)) (norm_nonneg _)
    have := norm_image_sub_le_of_norm_deriv_le_segment' hder hb x ⟨hx.1.le, hx.2⟩
    rw [norm_sub_rev]
    refine le_trans this ?_
    have : x - a ≤ 1 := by linarith [hx.2]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ha0.le _)) this
  have := intervalIntegral.norm_integral_le_of_norm_le_const bound
  simpa using this

lemma psum (p : ℝ) (hp : p < -1) : Summable (fun n : ℕ => ((n:ℝ)+1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  simpa using h

lemma term_diff (n : ℕ) (U : Set ℂ) (hU : ∀ s ∈ U, s ≠ 1) : DifferentiableOn ℂ (term n) U := by
  have e : Set.EqOn (term n) (fun s => (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s)
      - ((((n:ℝ)+2 : ℝ) : ℂ) ^ (-s+1) - (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s+1)) / (-s+1)) U := by
    intro s hs
    unfold term
    rw [integral_cpow]
    right
    refine ⟨?_, ?_⟩
    · intro h
      exact hU s hs (neg_injective h)
    · rw [Set.uIcc_of_le (by linarith)]
      intro h
      have := h.1
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
  refine DifferentiableOn.congr ?_ e
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have h1 : (((n:ℝ)+1 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  have h2 : (((n:ℝ)+2 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  have h3 : -s + 1 ≠ 0 := by
    intro h
    apply hU s hs
    linear_combination -h
  have d0 : DifferentiableAt ℂ (fun s : ℂ => -s + 1) s := differentiableAt_id.neg.add_const 1
  refine (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub ?_
  exact ((d0.const_cpow (Or.inl h2)).sub (d0.const_cpow (Or.inl h1))).div d0 h3

noncomputable def G (s : ℂ) : ℂ := ∑' n, term n s

lemma G_diff (z : ℂ) (hz : 0 < z.re) (hi : z.im ≠ 0) : AnalyticAt ℂ G z := by
  set W : Set ℂ := {s | z.re/2 < s.re ∧ ‖s‖ < ‖z‖ + 1 ∧ s.im ≠ 0} with hW
  have hWo : IsOpen W := by
    refine (isOpen_lt continuous_const continuous_re).inter ?_
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_ne_fun continuous_im continuous_const)
  have hzW : z ∈ W := ⟨by linarith, by linarith, hi⟩
  have d : DifferentiableOn ℂ G W := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ => (‖z‖+1) * ((n:ℝ)+1) ^ (-(z.re/2) - 1)) ?_ ?_ hWo ?_
    · exact (psum _ (by linarith)).mul_left _
    · intro n
      apply term_diff
      intro s hs h
      apply hs.2.2
      rw [h]; simp
    · intro n w hw
      have w0 : 0 < w.re := lt_trans (by linarith) hw.1
      refine le_trans (term_bound n w w0) ?_
      apply mul_le_mul hw.2.1.le _ (Real.rpow_nonneg (by positivity) _) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le
      · have := Nat.cast_nonneg (α := ℝ) n; linarith
      · linarith [hw.1]
  exact d.analyticAt (hWo.mem_nhds hzW)

lemma eq_right (s : ℂ) (hs : 1 < s.re) : riemannZeta s = G s + 1 / (s - 1) := by
  have h0 : 0 < s.re := by linarith
  have sm : Summable (fun n => term n s) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖s‖ * ((n:ℝ)+1) ^ (-s.re - 1)) ?_
      (fun n => term_bound n s h0)
    exact (psum _ (by linarith)).mul_left _
  have sa : Summable (fun n : ℕ => (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((n:ℝ)+1) ^ (-s.re))
      (psum _ (by linarith)) (fun n => ?_)
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  have z : riemannZeta s = ∑' n : ℕ, (((n:ℝ)+1 : ℝ) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine tsum_congr fun n => ?_
    rw [cpow_neg, one_div]
    push_cast
    rfl
  have T1 := sm.hasSum.tendsto_sum_nat
  have T2 := sa.hasSum.tendsto_sum_nat
  rw [← z] at T2
  have T3 : Tendsto (fun N : ℕ => ∑ n ∈ range N, ∫ x in ((n:ℝ)+1)..((n:ℝ)+2), (x:ℂ) ^ (-s))
      atTop (𝓝 (1 / (s-1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ range N, ∫ x in ((n:ℝ)+1)..((n:ℝ)+2), (x:ℂ) ^ (-s)
        = ((((N:ℝ)+1 : ℝ) : ℂ) ^ (-s+1) - 1) / (-s+1) := by
      intro N
      have hni : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → (0:ℝ) ∉ Set.uIcc a b := by
        intro a b ha hb h
        have := (Set.mem_uIcc.mp h)
        rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hne : -s ≠ -1 := by
        intro h
        rw [neg_inj] at h
        rw [h] at hs; simp at hs
      have := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun x : ℝ => (x:ℂ) ^ (-s)) (μ := MeasureTheory.volume) (a := fun k : ℕ => (k:ℝ)+1) (n := N)
        (by
          intro k _
          apply intervalIntegral.intervalIntegrable_cpow
          right
          apply hni
          · have := Nat.cast_nonneg (α := ℝ) k; linarith
          · have := Nat.cast_nonneg (α := ℝ) (k+1); linarith)
      have e2 : ∀ n : ℕ, (((n+1 : ℕ) : ℝ)+1) = (n:ℝ)+2 := by
        intro n; push_cast; ring
      simp only [e2] at this
      rw [this, integral_cpow]
      · simp
      · right
        refine ⟨hne, hni _ _ (by simp) ?_⟩
        have := Nat.cast_nonneg (α := ℝ) N; linarith
    simp only [e]
    have v : Tendsto (fun N : ℕ => (((N:ℝ)+1 : ℝ) : ℂ) ^ (-s+1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : ∀ N : ℕ, ‖(((N:ℝ)+1 : ℝ) : ℂ) ^ (-s+1)‖ = ((N:ℝ)+1) ^ (-(s.re - 1)) := by
        intro N
        rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]
        congr 1
        simp; ring
      simp only [this]
      exact (tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have := (v.sub_const 1).div_const (-s+1)
    have e3 : (0 - 1) / (-s+1) = 1 / (s-1) := by
      rw [zero_sub, show -s+1 = -(s-1) by ring, neg_div_neg_eq]
    rw [e3] at this
    exact this
  have T4 : Tendsto (fun N : ℕ => ∑ n ∈ range N, term n s) atTop (𝓝 (riemannZeta s - 1/(s-1))) := by
    refine (T2.sub T3).congr fun N => ?_
    rw [← sum_sub_distrib]
    rfl
  have := tendsto_nhds_unique T1 T4
  unfold G
  rw [this]; ring

lemma eq_all (s : ℂ) (hs : 0 < s.re) (hi : s.im ≠ 0) : riemannZeta s = G s + 1 / (s - 1) := by
  have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 < e * s.im → riemannZeta s = G s + 1 / (s - 1) := by
    intro e he hes
    set U : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < e * z.im} with hU
    have hconv : Convex ℝ U := by
      refine (convex_halfSpace_re_gt 0).inter ?_
      have : IsLinearMap ℝ (fun z : ℂ => e * z.im) := by
        constructor
        · intro x y; simp [mul_add]
        · intro c x; simp; ring
      exact convex_halfSpace_gt this 0
    have em : ∀ z ∈ U, z.im ≠ 0 := by
      intro z hz h
      have := hz.2
      simp only [Set.mem_setOf_eq, h, mul_zero] at this
      exact lt_irrefl _ this
    have ne1 : ∀ z ∈ U, z ≠ 1 := by
      intro z hz h
      apply em z hz
      rw [h]; simp
    have f1 : AnalyticOnNhd ℂ riemannZeta U := by
      intro z hz
      have o : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
      have : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun w hw =>
        (differentiableAt_riemannZeta hw).differentiableWithinAt
      exact this.analyticAt (o.mem_nhds (ne1 z hz))
    have f2 : AnalyticOnNhd ℂ (fun z => G z + 1 / (z - 1)) U := by
      intro z hz
      refine (G_diff z hz.1 (em z hz)).add ?_
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (ne1 z hz))
    set z0 : ℂ := 2 + e * I with hz0
    have z0U : z0 ∈ U := by
      refine ⟨by simp [hz0], ?_⟩
      rcases he with rfl | rfl <;> simp [hz0]
    have ev : riemannZeta =ᶠ[𝓝 z0] (fun z => G z + 1 / (z - 1)) := by
      have : {z : ℂ | 1 < z.re} ∈ 𝓝 z0 :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (by simp [hz0])
      filter_upwards [this] with z hz
      exact eq_right z hz
    exact f1.eqOn_of_preconnected_of_eventuallyEq f2 hconv.isPreconnected z0U ev ⟨hs, hes⟩
  rcases lt_or_gt_of_ne hi with h | h
  · exact key (-1) (Or.inr rfl) (by linarith)
  · exact key 1 (Or.inl rfl) (by linarith)

lemma part1 : ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * |s.im| ^ A := by
  set K : ℝ := ∑' n : ℕ, ((n:ℝ)+1) ^ (-(3/2) : ℝ) with hK
  have sK := psum (-(3/2) : ℝ) (by norm_num)
  have K0 : 0 ≤ K := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  refine ⟨1, 2*K+1, by linarith, fun s h1 h2 => ?_⟩
  rw [Real.rpow_one]
  have n1 : ∀ n : ℕ, (1:ℝ) ≤ (n:ℝ)+1 := by
    intro n; have := Nat.cast_nonneg (α := ℝ) n; linarith
  rcases le_total 2 s.re with h | h
  · have : ‖riemannZeta s‖ ≤ K := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
      refine tsum_of_norm_bounded sK.hasSum fun n => ?_
      have e : ((n:ℂ)+1) = (((n:ℝ)+1 : ℝ) : ℂ) := by push_cast; ring
      rw [e, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos (by positivity), one_div,
        ← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (n1 n) (by linarith)
    have m := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*K+1 by linarith)
    linarith
  · have hi : s.im ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h2; linarith
    rw [eq_all s (by linarith) hi]
    have g : ‖G s‖ ≤ ‖s‖ * K := by
      refine tsum_of_norm_bounded (sK.hasSum.mul_left ‖s‖) fun n => ?_
      refine le_trans (term_bound n s (by linarith)) ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (n1 n) (by linarith)
    have ns : ‖s‖ ≤ 2 * |s.im| := by
      refine le_trans (norm_le_abs_re_add_abs_im s) ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]
      linarith
    have q : ‖1 / (s - 1)‖ ≤ 1/2 := by
      rw [norm_div, norm_one]
      apply one_div_le_one_div_of_le two_pos
      refine le_trans h2 ?_
      have := abs_im_le_norm (s - 1)
      simpa using this
    refine le_trans (norm_add_le _ _) ?_
    have m := mul_le_mul_of_nonneg_right ns K0
    nlinarith

end ZG

theorem OMA.solution : OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R1.H2 :=
  by
  exact ⟨ZG.part1, ZG.part2⟩
