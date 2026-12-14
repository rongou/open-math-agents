import OMAReductions.R_oeis_a351510_R1

open Complex Filter Set Metric MeasureTheory Asymptotics
open scoped Topology FourierTransform ComplexConjugate

namespace A351510H2

noncomputable def root (z : ℂ) : ℂ := exp (log z / 2)

noncomputable def step (t p : ℂ) : ℂ := (1+t*(p-1))^(-(1:ℂ)/2)

noncomputable def orbit (t : ℂ) : ℕ → ℂ := Nat.rec 0 (fun _ p => step t p)

noncomputable def radicand (t : ℂ) (k : ℕ) : ℂ := 1+t*(orbit t k-1)

lemma root_nonzero (z : ℂ) : root z ≠ 0 := exp_ne_zero _

lemma root_sq {z : ℂ} (hz : z ≠ 0) : root z ^ 2 = z := by
  rw [root, pow_two, ← exp_add, ← add_div, add_self_div_two, exp_log hz]

lemma root_re_nonneg (z : ℂ) : 0 ≤ (root z).re := by
  rw [root, exp_re, div_ofNat_re, div_ofNat_im, log_im]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨by linarith [neg_pi_lt_arg z], by linarith [arg_le_pi z]⟩

lemma invroot_eq {z : ℂ} (hz : z ≠ 0) : z^(-(1:ℂ)/2) = (root z)⁻¹ := by
  rw [cpow_def_of_ne_zero hz, root, ← exp_neg]
  congr 1
  ring

lemma step_diff {t w : ℂ} (hz : 1+t*w ≠ 0) :
    step t (1+w)-1 = -(t*w)/(root (1+t*w)*(root (1+t*w)+1)) := by
  let q := root (1+t*w)
  have hq : q ^ 2 = 1+t*w := root_sq hz
  have hqn : q ≠ 0 := root_nonzero _
  have hqp : q+1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at h'
    linarith [root_re_nonneg (1+t*w)]
  have h : 1+t*(1+w-1) = 1+t*w := by ring
  rw [step, h, invroot_eq hz]
  change q⁻¹ - 1 = _
  apply (eq_div_iff (mul_ne_zero hqn hqp)).2
  have hqi : q⁻¹ * q = 1 := inv_mul_cancel₀ hqn
  calc
    (q⁻¹-1)*(q*(q+1)) = (q⁻¹*q-1*q)*(q+1) := by ring
    _ = -(t*w) := by rw [hqi]; linear_combination -hq

lemma root_add_lower (z : ℂ) : 1 ≤ ‖root z+1‖ := by
  calc
    1 ≤ (root z+1).re := by simpa using root_re_nonneg z
    _ ≤ ‖root z+1‖ := re_le_norm _

lemma root_re_lower {z : ℂ} {c : ℝ} (_hc : 0 ≤ c) (hz : z ≠ 0)
    (h : c^2 ≤ z.re) : c ≤ (root z).re := by
  have hr := congrArg Complex.re (root_sq hz)
  rw [pow_two, mul_re] at hr
  by_contra! hlt
  nlinarith [root_re_nonneg z, sq_nonneg (root z).im,
    mul_pos (sub_pos.mpr hlt) (show 0 < c + (root z).re by linarith [root_re_nonneg z])]

lemma step_bound {t w : ℂ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hw : c^2 + ‖t*w‖ ≤ 1) (hcc : 1 ≤ C*c*(c+1)) :
    ‖step t (1+w)-1‖ ≤ C*‖t‖*‖w‖ := by
  have hz' : c^2 ≤ (1+t*w).re := by
    rw [add_re, one_re]
    have hh := re_le_norm (-(t*w))
    rw [neg_re, norm_neg] at hh
    linarith
  have hz : 1+t*w ≠ 0 := by
    intro e
    rw [e, zero_re] at hz'
    nlinarith
  let q := root (1+t*w)
  have hq : c ≤ ‖q‖ := (root_re_lower hc.le hz hz').trans (re_le_norm _)
  have hq' : c+1 ≤ ‖q+1‖ := by
    calc c+1 ≤ (q+1).re := by simpa only [add_re, one_re] using add_le_add_left (root_re_lower hc.le hz hz') 1
         _ ≤ ‖q+1‖ := re_le_norm _
  rw [step_diff hz, norm_div, norm_neg, norm_mul, norm_mul]
  change (‖t‖*‖w‖)/(‖q‖*‖q+1‖) ≤ _
  have hden : 0 < ‖q‖*‖q+1‖ := mul_pos (hc.trans_le hq) (by linarith)
  apply (div_le_iff₀ hden).2
  have hbound : 1 ≤ C*(‖q‖*‖q+1‖) := calc
    1 ≤ C*(c*(c+1)) := by simpa only [mul_assoc] using hcc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hq hq' (by positivity) (norm_nonneg _)) hC
  calc
    ‖t‖ * ‖w‖ ≤ (C*(‖q‖*‖q+1‖))*(‖t‖ * ‖w‖) :=
      le_mul_of_one_le_left (by positivity) hbound
    _ = _ := by ring

lemma step_trap {t w : ℂ} (ht : ‖t‖ ≤ 1) (hw : ‖w‖ ≤ 3/5) :
    ‖step t (1+w)-1‖ ≤ (49/50)*‖w‖ := by
  have hv : ‖t*w‖ ≤ 3/5 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hw
  refine (step_bound (c := 63/100) (C := 49/50) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)).trans ?_
  calc
    (49/50)*‖t‖*‖w‖ = (49/50)*(‖t‖*‖w‖) := by ring
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) ht

lemma step_small {t w : ℂ} (ht : ‖t‖ ≤ 11/10) (hw : ‖w‖ ≤ 1/8) :
    ‖step t (1+w)-1‖ ≤ (3/5)*‖t‖*‖w‖ := by
  have hv : ‖t*w‖ ≤ (11:ℝ)/80 := by
    rw [norm_mul]
    nlinarith [mul_le_mul ht hw (norm_nonneg w) (show (0:ℝ) ≤ 11/10 by norm_num)]
  exact step_bound (c := 9/10) (C := 3/5) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)

lemma step_quad {t w : ℂ} (h : ‖t*w‖ ≤ 1/4) :
    ‖step t (1+w)-1-(-t/2)*w‖ ≤ 4*‖t*w‖^2 := by
  let z := 1+t*w
  let q := root z
  have hz' : (3:ℝ)/4 ≤ z.re := by
    have hh := re_le_norm (-(t*w))
    rw [neg_re, norm_neg] at hh
    simp only [z, add_re, one_re]
    linarith
  have hz : z ≠ 0 := by
    intro e
    rw [e, zero_re] at hz'
    linarith
  have hq : q^2 = 1+t*w := root_sq hz
  have hq0 : q ≠ 0 := root_nonzero z
  have hq1 : q+1 ≠ 0 := by
    exact norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (root_add_lower z)))
  have hqre := root_re_lower (c := 1/2) (by norm_num) hz (by linarith)
  have hqlo : (1:ℝ)/2 ≤ ‖q‖ := hqre.trans (re_le_norm _)
  have hqhi : ‖q‖ ≤ 2 := by
    have hqn : ‖q‖^2 = ‖z‖ := by rw [← norm_pow]; exact congrArg norm hq
    have hzn := norm_add_le (1:ℂ) (t*w)
    rw [norm_one] at hzn
    change ‖z‖ ≤ 1+‖t*w‖ at hzn
    nlinarith [norm_nonneg q]
  have he : step t (1+w)-1-(-t/2)*w = (t*w)^2*(q+2)/(2*q*(q+1)^2) := by
    rw [step_diff hz]
    change -(t*w)/(q*(q+1))-(-t/2)*w = _
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hq0) (pow_ne_zero _ hq1))).2
    have hh (a b : ℂ) (hb : b ≠ 0) : a / b * b = a := div_mul_cancel₀ a hb
    calc
      (-(t*w)/(q*(q+1))-(-t/2)*w)*(2*q*(q+1)^2)
          = (-(t*w)/(q*(q+1))*(q*(q+1)))*(2*(q+1)) +
            (t*w)*q*(q+1)^2 := by ring
      _ = _ := by
        rw [hh _ _ (mul_ne_zero hq0 hq1)]
        linear_combination (t*w*(q+2))*hq
  rw [he]
  simp only [norm_div, norm_mul, norm_pow, norm_ofNat]
  have hd : 1 ≤ 2*‖q‖*‖q+1‖^2 := by
    have hqp := root_add_lower z
    change 1 ≤ ‖q+1‖ at hqp
    nlinarith [mul_le_mul (a := (1:ℝ)) (b := 2*‖q‖) (c := (1:ℝ)) (d := ‖q+1‖^2)
      (by linarith) (by nlinarith) (by norm_num) (by positivity)]
  refine (div_le_self (mul_nonneg (sq_nonneg _) (norm_nonneg _)) hd).trans ?_
  have hn : ‖q+2‖ ≤ 4 := by
    have := norm_add_le q (2:ℂ)
    norm_num only [norm_ofNat] at this
    linarith
  calc
    (‖t‖*‖w‖)^2*‖q+2‖ ≤ (‖t‖*‖w‖)^2*4 := by gcongr
    _ = _ := mul_comm _ _

lemma ball_eps_re {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖1-t‖^2 ≤ 2*(1-t).re := by
  have hn : ‖t‖^2 ≤ 1 := by nlinarith [norm_nonneg t]
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im] at hn ⊢
  nlinarith

lemma ball_eps_pos {t : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1) : 0 < (1-t).re := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ht') : 1-t ≠ 0)
  nlinarith [ball_eps_re ht]

lemma square_real_part {z : ℂ} (hz : z ≠ 0) :
    2*(root z).re^2 = ‖z‖ + z.re := by
  have h := congrArg Complex.re (root_sq hz)
  rw [pow_two, mul_re] at h
  have h' := congrArg norm (root_sq hz)
  rw [norm_pow, ← normSq_eq_norm_sq, normSq_apply] at h'
  nlinarith

lemma root_one_norm_sq {z : ℂ} (hz : z ≠ 0) :
    ‖root z+1‖^2 = ‖z‖ + 2*(root z).re + 1 := by
  have h := congrArg norm (root_sq hz)
  rw [norm_pow, ← normSq_eq_norm_sq, normSq_apply] at h
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im]
  linarith

lemma orbit_zero (t : ℂ) : orbit t 0 = 0 := rfl

lemma orbit_succ (t : ℂ) (k : ℕ) : orbit t (k+1) = step t (orbit t k) := rfl

/- Away from the singularity, the first iterate enters the contracting ball. -/
lemma orbit_one_trap {t : ℂ} (ht : ‖t‖ ≤ 1) (h : 6/7 ≤ ‖1-t‖) :
    ‖orbit t 1-1‖ ≤ 3/5 := by
  let z : ℂ := 1-t
  have hz : z ≠ 0 := norm_pos_iff.mp (by change 0 < ‖1-t‖; linarith)
  let q := root z
  have hq' : ‖q‖^2 = ‖z‖ := by rw [← norm_pow, root_sq hz]
  have hq : (23:ℝ)/25 ≤ ‖q‖ := by
    change 6/7 ≤ ‖z‖ at h
    nlinarith [norm_nonneg q]
  have hzr : (18:ℝ)/49 ≤ z.re := by
    change 6/7 ≤ ‖z‖ at h
    have hb := ball_eps_re ht
    change ‖z‖^2 ≤ 2*z.re at hb
    nlinarith [norm_nonneg z]
  have hqr : (39:ℝ)/50 ≤ q.re := by
    change 6/7 ≤ ‖z‖ at h
    have hh : 2*q.re^2 = ‖z‖+z.re := square_real_part hz
    nlinarith [root_re_nonneg z]
  have hqp : (46:ℝ)/25 ≤ ‖q+1‖ := by
    change 6/7 ≤ ‖z‖ at h
    have hh : ‖q+1‖^2 = ‖z‖+2*q.re+1 := root_one_norm_sq hz
    nlinarith [norm_nonneg (q+1)]
  have he := step_diff (w := -1) (t := t) (by simpa [z, sub_eq_add_neg] using hz)
  rw [add_neg_cancel, mul_neg_one, ← sub_eq_add_neg, neg_neg] at he
  rw [orbit_succ, orbit_zero, he, norm_div, norm_mul]
  change ‖t‖ / (‖q‖*‖q+1‖) ≤ _
  have hd : (23:ℝ)/25*((46:ℝ)/25) ≤ ‖q‖*‖q+1‖ :=
    mul_le_mul hq hqp (by norm_num) (norm_nonneg _)
  have hd' : 0 < ‖q‖*‖q+1‖ := by linarith
  apply (div_le_iff₀ hd').2
  linarith

lemma rotate_polar (z : ℂ) (a : ℝ) :
    exp ((a:ℂ)*I)*z = (‖z‖:ℂ)*exp (((a+z.arg:ℝ):ℂ)*I) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add, ofReal_add, add_mul]

lemma rotate_re (z : ℂ) (a : ℝ) :
    (exp ((a:ℂ)*I)*z).re = ‖z‖*Real.cos (a+z.arg) := by
  rw [rotate_polar, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]

lemma rotate_im (z : ℂ) (a : ℝ) :
    (exp ((a:ℂ)*I)*z).im = ‖z‖*Real.sin (a+z.arg) := by
  rw [rotate_polar, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, exp_ofReal_mul_I_im]

lemma product_polar (t p : ℂ) :
    t*p = ((‖t‖*‖p‖:ℝ):ℂ)*exp (((t.arg+p.arg:ℝ):ℂ)*I) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I t, mul_assoc, rotate_polar]
  rw [ofReal_mul, mul_assoc]

lemma principal_arg {z : ℂ} (hz : z ≠ 0) :
    (z^(-(1:ℂ)/2)).arg = -z.arg/2 := by
  rw [cpow_def_of_ne_zero hz]
  set u := log z * (-(1:ℂ)/2)
  have hu : u.im = -z.arg/2 := by
    simp only [u, div_ofNat_im, div_ofNat_re, mul_im, neg_im, neg_re, one_im, one_re, log_im]
    ring
  have he : log (exp u) = u := log_exp
    (by rw [hu]; linarith [arg_le_pi z, Real.pi_pos])
    (by rw [hu]; linarith [neg_pi_lt_arg z, Real.pi_pos])
  simpa only [log_im] using (congrArg Complex.im he).trans hu

lemma angle_bound {t : ℂ} (hi : 0 ≤ t.im) (hnear : ‖1-t‖ < 6/7) :
    0 ≤ t.arg ∧ t.arg ≤ Real.pi/3 := by
  have hre : 0 < t.re := by
    have hh := re_le_norm (1-t)
    rw [sub_re, one_re] at hh
    linarith
  have h0 := arg_nonneg_iff.mpr hi
  have h1 : t.arg ≤ Real.pi/2 := arg_le_pi_div_two_iff.mpr (Or.inl hre.le)
  refine ⟨h0, ?_⟩
  have htp : exp (((-t.arg:ℝ):ℂ)*I)*t = (‖t‖:ℂ) := by
    rw [rotate_polar, neg_add_cancel, ofReal_zero, zero_mul, exp_zero, mul_one]
  have him : (exp (((-t.arg:ℝ):ℂ)*I)*(1-t)).im = -Real.sin t.arg := by
    rw [mul_sub, mul_one, htp, sub_im, ofReal_im, sub_zero, exp_ofReal_mul_I_im, Real.sin_neg]
  have hn' := im_le_norm (-(exp (((-t.arg:ℝ):ℂ)*I)*(1-t)))
  rw [neg_im, him, neg_neg, norm_neg, norm_mul, norm_exp_ofReal_mul_I, one_mul] at hn'
  by_contra! hc
  have hs := Real.strictMonoOn_sin (show Real.pi/3 ∈ Icc (-(Real.pi/2)) (Real.pi/2) by
    constructor <;> linarith [Real.pi_pos]) ⟨by linarith [Real.pi_pos], h1⟩ hc
  rw [Real.sin_pi_div_three] at hs
  have hs' := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

lemma ball_eps_arg {t : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1)
    (hθ₀ : 0 ≤ t.arg) (hθ : t.arg ≤ Real.pi/3) :
    -Real.pi/2+t.arg/2 ≤ (1-t).arg := by
  have heps := ball_eps_pos ht ht'
  have hz : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht')
  let a := -t.arg/2
  have hA : a+t.arg = t.arg/2 := by dsimp [a]; ring
  have hcos : 0 ≤ Real.cos (t.arg/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hrot : 0 ≤ (exp ((a:ℂ)*I)*(1-t)).re := by
    rw [mul_sub, sub_re, mul_one, exp_ofReal_mul_I_re, rotate_re, hA]
    have hneg : a = -(t.arg/2) := by dsimp [a]; ring
    rw [hneg, Real.cos_neg]
    exact sub_nonneg.mpr (mul_le_of_le_one_left hcos ht)
  rw [rotate_re] at hrot
  have harg := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr heps.le)
  by_contra! h
  have hcos' : Real.cos (a+(1-t).arg) < 0 := by
    rw [← Real.cos_neg (a+(1-t).arg)]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by dsimp [a]; linarith)
      (by dsimp [a]; linarith [harg.1, Real.pi_pos])
  exact (not_lt_of_ge hrot) (mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz) hcos')

lemma radicand_arg_near {t p : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1)
    (hθ₀ : 0 ≤ t.arg) (hθ : t.arg ≤ Real.pi/3)
    (hpr : 0 ≤ (t*p).re)
    (hpi : 0 ≤ (exp (((-max (-Real.pi/2) (-Real.pi+2*t.arg):ℝ):ℂ)*I)*(t*p)).im) :
    0 < (1+t*(p-1)).re ∧
      -Real.pi/4 ≤ ((1+t*(p-1))^(-(1:ℂ)/2)).arg ∧
      ((1+t*(p-1))^(-(1:ℂ)/2)).arg ≤ Real.pi/2-t.arg := by
  let l := max (-Real.pi/2) (-Real.pi+2*t.arg)
  let z := 1+t*(p-1)
  have hl₀ : -Real.pi/2 ≤ l := le_max_left _ _
  have hl : l ≤ 0 := max_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have heps := ball_eps_pos ht ht'
  have he := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr heps.le)
  have he' := ball_eps_arg ht ht' hθ₀ hθ
  have hel : l ≤ (1-t).arg := max_le (by linarith [he.1]) (by linarith)
  have heq : z = (1-t)+t*p := by dsimp [z]; ring
  have hzr : 0 < z.re := by rw [heq, add_re]; linarith
  have hza := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hzr.le)
  have hzi : 0 ≤ (exp (((-l:ℝ):ℂ)*I)*z).im := by
    rw [heq, mul_add, add_im]
    refine add_nonneg ?_ hpi
    rw [rotate_im]
    apply mul_nonneg (norm_nonneg _)
    apply Real.sin_nonneg_of_mem_Icc
    exact ⟨by linarith, by linarith [he.2]⟩
  rw [rotate_im] at hzi
  have hzn : z ≠ 0 := fun e => by simp [e] at hzr
  have hzal : l ≤ z.arg := by
    by_contra! hh
    have hs := Real.sin_neg_of_neg_of_neg_pi_lt (x := -l+z.arg)
      (by linarith) (by linarith [hza.1, Real.pi_pos])
    exact (not_lt_of_ge hzi) (mul_neg_of_pos_of_neg (norm_pos_iff.mpr hzn) hs)
  refine ⟨hzr, ?_, ?_⟩ <;> rw [principal_arg hzn]
  · linarith [hza.2]
  · linarith [le_max_right (-Real.pi/2) (-Real.pi+2*t.arg)]

lemma rot_product_im (t p : ℂ) (a : ℝ) :
    (exp ((a:ℂ)*I)*(t*p)).im = (‖t‖*‖p‖)*Real.sin (a+(t.arg+p.arg)) := by
  have hp := product_polar t p
  rw [hp]
  rw [← mul_assoc, mul_comm (exp ((a:ℂ)*I)), mul_assoc, ← exp_add, ← add_mul,
    ← ofReal_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, exp_ofReal_mul_I_im]

lemma orbit_near_geometry {t : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1)
    (hθ₀ : 0 ≤ t.arg) (hθ : t.arg ≤ Real.pi/3) :
    ∀ k, 0 ≤ (t*orbit t k).re ∧
      0 ≤ (exp (((-max (-Real.pi/2) (-Real.pi+2*t.arg):ℝ):ℂ)*I)*(t*orbit t k)).im := by
  let l := max (-Real.pi/2) (-Real.pi+2*t.arg)
  intro k
  induction k with
  | zero => simp [orbit_zero]
  | succ k ih =>
    obtain ⟨_, hp, hp'⟩ := radicand_arg_near ht ht' hθ₀ hθ ih.1 ih.2
    change -Real.pi/4 ≤ (orbit t (k+1)).arg at hp
    change (orbit t (k+1)).arg ≤ Real.pi/2-t.arg at hp'
    constructor
    · rw [product_polar, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        exp_ofReal_mul_I_re]
      apply mul_nonneg (by positivity)
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    · rw [rot_product_im]
      apply mul_nonneg (by positivity)
      apply Real.sin_nonneg_of_mem_Icc
      have hl : l ≤ t.arg+(orbit t (k+1)).arg := max_le
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      exact ⟨by change 0 ≤ -l+_; linarith,
        by change -l+_ ≤ Real.pi; linarith [le_max_left (-Real.pi/2) (-Real.pi+2*t.arg)]⟩

lemma near_real_part {t : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1)
    (hθ₀ : 0 ≤ t.arg) (hθ : t.arg ≤ Real.pi/3) (k : ℕ) :
    (1-t).re ≤ (radicand t k).re := by
  have h := (orbit_near_geometry ht ht' hθ₀ hθ k).1
  have he : radicand t k = (1-t)+t*orbit t k := by dsimp [radicand]; ring
  rw [he, add_re]
  linarith

lemma principal_re {z : ℂ} (hz : 0 < z.re) : 0 < (z^(-(1:ℂ)/2)).re := by
  have hn : z ≠ 0 := fun e => by simp [e] at hz
  have hr := root_re_lower (Real.sqrt_nonneg _) hn
    (le_of_eq (Real.sq_sqrt hz.le))
  rw [invroot_eq hn, Complex.inv_re]
  exact div_pos ((Real.sqrt_pos.2 hz).trans_le hr)
    (normSq_pos.mpr (root_nonzero z))

/- For the remaining points of the disk, use the disk distance to the fixed point
   obtained from the right half-plane coordinate. -/
noncomputable def halfDist (p : ℂ) : ℝ := ‖p-1‖ / ‖p+1‖

lemma halfDist_nonneg (p : ℂ) : 0 ≤ halfDist p := by
  unfold halfDist
  positivity

lemma plus_norm_pos {p : ℂ} (hp : 0 ≤ p.re) : 0 < ‖p+1‖ := by
  have h := re_le_norm (p+1)
  rw [add_re, one_re] at h
  linarith

lemma halfDist_lt {p : ℂ} (hp : 0 < p.re) : halfDist p < 1 := by
  rw [halfDist, div_lt_one (plus_norm_pos hp.le)]
  have h : ‖p-1‖^2 < ‖p+1‖^2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, add_re, add_im]
    nlinarith
  nlinarith [norm_nonneg (p-1), norm_nonneg (p+1)]

lemma halfDist_bound {p : ℂ} {d : ℝ} (hp : 0 ≤ p.re)
    (hd : halfDist p ≤ d) (hd' : d < 1) :
    ‖p‖ ≤ (1+d)/(1-d) := by
  have hd₀ := (halfDist_nonneg p).trans hd
  have h := (div_le_iff₀ (plus_norm_pos hp)).1 hd
  have h₁ := norm_sub_le p (1:ℂ)
  have h₂ := norm_add_le p (1:ℂ)
  have h₃ := norm_add_le (p-1) (1:ℂ)
  rw [sub_add_cancel, norm_one] at h₃
  rw [norm_one] at h₂
  exact (le_div_iff₀ (by linarith)).2 (by nlinarith [mul_le_mul_of_nonneg_left h₂ hd₀])

lemma halfDist_step {t p : ℂ} (hp : 0 ≤ p.re)
    (hz : 0 < (1+t*(p-1)).re) :
    halfDist (step t p) =
      halfDist p * (‖t‖*‖p+1‖)/‖root (1+t*(p-1))+1‖^2 := by
  set z := 1+t*(p-1)
  have hzn : z ≠ 0 := fun e => by simp [e] at hz
  set q := root z
  have hq : q ≠ 0 := root_nonzero z
  have hq' : q+1 ≠ 0 := norm_ne_zero_iff.mp (by
    have h := root_add_lower z
    change 1 ≤ ‖q+1‖ at h
    linarith)
  have hq2 : q^2 = 1+t*(p-1) := root_sq hzn
  rw [halfDist, halfDist, step, invroot_eq hzn, ← norm_div]
  change ‖(q⁻¹-1)/(q⁻¹+1)‖ = _
  have eq : (q⁻¹-1)/(q⁻¹+1) = -(t*(p-1))/(q+1)^2 := by
    have e₁ : q⁻¹-1 = (1-q)/q := by field_simp [hq]
    have e₂ : q⁻¹+1 = (q+1)/q := by field_simp [hq]; ring
    rw [e₁, e₂, div_div_div_cancel_right₀ hq]
    apply (div_eq_div_iff hq' (pow_ne_zero _ hq')).2
    linear_combination -(q+1)*hq2
  rw [eq, norm_div, norm_neg, norm_mul, norm_pow]
  congr 1
  field_simp [ne_of_gt (plus_norm_pos hp)]

lemma near_converges {t : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1)
    (hθ₀ : 0 ≤ t.arg) (hθ : t.arg ≤ Real.pi/3) :
    Tendsto (orbit t) atTop (𝓝 1) := by
  let c := 1+2*Real.sqrt (1-t).re
  let h := ‖2*t-1‖
  have he := ball_eps_pos ht ht'
  have hs := Real.sqrt_pos.2 he
  have hsq := Real.sq_sqrt he.le
  have hc : h < c := by
    have hh : h^2 ≤ 1+4*(1-t).re := by
      have ht2 : ‖t‖^2 ≤ 1 := by nlinarith [norm_nonneg t]
      change ‖2*t-1‖^2 ≤ 1+4*(1-t).re
      have h2 : (2:ℂ).re = 2 := by norm_num
      have h2i : (2:ℂ).im = 0 := by norm_num
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, one_re, mul_re, h2,
        h2i, zero_mul, sub_zero, sub_im, mul_im, add_zero, one_im] at ht2 ⊢
      nlinarith
    have hc' : h^2 < c^2 := by
      change h^2 < (1+2*Real.sqrt (1-t).re)^2
      nlinarith
    by_contra! hh'
    exact (not_le_of_gt hc') (pow_le_pow_left₀ (by change 0 ≤ 1+2*Real.sqrt (1-t).re; linarith) hh' 2)
  have hrad (k : ℕ) : 0 < (radicand t k).re :=
    he.trans_le (near_real_part ht ht' hθ₀ hθ k)
  have hp (k : ℕ) : 0 < (orbit t (k+1)).re := principal_re (hrad k)
  let d := halfDist (orbit t 1)
  have hd : d < 1 := halfDist_lt (hp 0)
  have hd₀ : 0 ≤ d := halfDist_nonneg _
  let B := (1+d)/(1-d)
  have hB : 0 ≤ B := div_nonneg (by linarith) (by linarith)
  let κ := 1 - (c-h)/(B+2+c)
  have hc₀ : 0 < c := by change 0 < 1+2*Real.sqrt (1-t).re; linarith
  have hk : κ < 1 := by dsimp [κ]; linarith [div_pos (sub_pos.2 hc) (by linarith : 0<B+2+c)]
  have hk₀ : 0 ≤ κ := by
    unfold κ
    have h0 : 0 ≤ h := norm_nonneg _
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0<B+2+c)).2 (by linarith))
  have recur (k : ℕ) (hb : halfDist (orbit t (k+1)) ≤ d) :
      halfDist (orbit t (k+2)) ≤ κ * halfDist (orbit t (k+1)) := by
    let p := orbit t (k+1)
    let z := radicand t (k+1)
    have hzn : z ≠ 0 := fun e => by have hh := hrad (k+1); change 0 < z.re at hh; simp [e] at hh
    have hqr : Real.sqrt (1-t).re ≤ (root z).re :=
      root_re_lower hs.le hzn (hsq.trans_le (near_real_part ht ht' hθ₀ hθ (k+1)))
    have hden : ‖z‖+c ≤ ‖root z+1‖^2 := by rw [root_one_norm_sq hzn]; change ‖z‖+(1+2*Real.sqrt (1-t).re) ≤ _; linarith
    have hpB : ‖p‖ ≤ B := halfDist_bound (hp k).le hb hd
    have hzB : ‖z‖ ≤ B+2 := by
      have hm := norm_add_le 1 (t*(p-1))
      have hh := norm_sub_le p (1:ℂ)
      rw [norm_one, norm_mul] at hm
      rw [norm_one] at hh
      change ‖z‖ ≤ 1+‖t‖*‖p-1‖ at hm
      linarith [mul_le_of_le_one_left (norm_nonneg (p-1)) ht]
    have hnum : ‖t‖*‖p+1‖ ≤ ‖z‖+h := by
      rw [← norm_mul]
      have eq : t*(p+1) = z+(2*t-1) := by dsimp [z, radicand, p]; ring
      rw [eq]
      exact norm_add_le _ _
    have hr : ‖z‖+h ≤ κ*(‖z‖+c) := by
      have h₁ : (c-h)/(B+2+c)*(‖z‖+c) ≤ c-h := by
        calc
          (c-h)/(B+2+c)*(‖z‖+c) ≤ (c-h)/(B+2+c)*(B+2+c) := by
            gcongr
          _ = _ := div_mul_cancel₀ _ (by linarith)
      dsimp [κ]
      nlinarith
    have hmain := hnum.trans (hr.trans (mul_le_mul_of_nonneg_left hden hk₀))
    rw [show orbit t (k+2) = step t p from rfl, halfDist_step (hp k).le (hrad (k+1))]
    change halfDist p * (‖t‖*‖p+1‖)/‖root z+1‖^2 ≤ _
    -- All denominators are positive on the right half-plane.
    apply (div_le_iff₀ (lt_of_lt_of_le (by linarith [norm_nonneg z]) hden)).2
    calc
      halfDist p * (‖t‖*‖p+1‖) ≤ halfDist p * (κ*‖root z+1‖^2) :=
        mul_le_mul_of_nonneg_left hmain (halfDist_nonneg p)
      _ = _ := by ring
  have hgeom (k : ℕ) : halfDist (orbit t (k+1)) ≤ κ^k*d := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      have hdk : halfDist (orbit t (k+1)) ≤ d :=
        ih.trans (mul_le_of_le_one_left hd₀ (pow_le_one₀ hk₀ hk.le))
      calc
        _ ≤ κ * halfDist (orbit t (k+1)) := recur k hdk
        _ ≤ κ * (κ^k*d) := mul_le_mul_of_nonneg_left ih hk₀
        _ = κ^(k+1)*d := by rw [pow_succ]; ring
  have hGeom (k : ℕ) : ‖orbit t (k+1)-1‖ ≤ κ^k*(d*(B+1)) := by
    have hn := plus_norm_pos (hp k).le
    have hdk := (hgeom k).trans (mul_le_of_le_one_left hd₀ (pow_le_one₀ hk₀ hk.le))
    have hb := halfDist_bound (hp k).le hdk hd
    have hh := norm_add_le (orbit t (k+1)) (1:ℂ)
    rw [norm_one] at hh
    calc
      _ ≤ κ^k*d*‖orbit t (k+1)+1‖ := (div_le_iff₀ hn).1 (hgeom k)
      _ ≤ κ^k*d*(B+1) := mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (by positivity)
      _ = _ := by ring
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hGeom
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk₀ hk).mul_const (d*(B+1)))

lemma right_radicand {t w : ℂ} (h : ‖t*w‖ < 1) : 0 < (1+t*w).re := by
  have hh := re_le_norm (-(t*w))
  rw [neg_re, norm_neg] at hh
  rw [add_re, one_re]
  linarith

lemma far_orbit {t : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1) (h : 6/7 ≤ ‖1-t‖) :
    (∀ k, 0 < (radicand t k).re) ∧ Tendsto (orbit t) atTop (𝓝 1) := by
  have hs (k : ℕ) : ‖orbit t (k+1)-1‖ ≤ (49/50)^k*(3/5) := by
    induction k with
    | zero => simpa using orbit_one_trap ht h
    | succ k ih =>
      have hw : ‖orbit t (k+1)-1‖ ≤ 3/5 :=
        ih.trans (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
      have hh := step_trap ht hw
      rw [add_sub_cancel] at hh
      calc
        _ ≤ (49/50)*‖orbit t (k+1)-1‖ := hh
        _ ≤ (49/50)*((49/50)^k*(3/5)) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  constructor
  · intro k
    cases k with
    | zero => simpa [radicand, orbit_zero, sub_eq_add_neg] using ball_eps_pos ht ht'
    | succ k =>
      apply right_radicand
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt
        ((hs k).trans_lt ((mul_le_of_le_one_left (by norm_num)
          (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (by norm_num)))
  · rw [← tendsto_add_atTop_iff_nat 1]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hs (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 49/50 by norm_num)
        (by norm_num)).mul_const (3/5))

lemma disk_orbit_upper {t : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1) (hi : 0 ≤ t.im) :
    (∀ k, 0 < (radicand t k).re) ∧ Tendsto (orbit t) atTop (𝓝 1) := by
  by_cases h : 6/7 ≤ ‖1-t‖
  · exact far_orbit ht ht' h
  · obtain ⟨hθ₀,hθ⟩ := angle_bound hi (lt_of_not_ge h)
    exact ⟨fun k => (ball_eps_pos ht ht').trans_le (near_real_part ht ht' hθ₀ hθ k),
      near_converges ht ht' hθ₀ hθ⟩

lemma conj_principal {z : ℂ} (hz : 0 < z.re) :
    (conj z)^(-(1:ℂ)/2) = conj (z^(-(1:ℂ)/2)) := by
  have hz' : z ∈ slitPlane := Or.inl hz
  rw [conj_cpow _ _ (slitPlane_arg_ne_pi hz')]
  simp [conj_ofNat]

lemma disk_orbit {t : ℂ} (ht : ‖t‖ ≤ 1) (ht' : t ≠ 1) :
    (∀ k, 0 < (radicand t k).re) ∧ Tendsto (orbit t) atTop (𝓝 1) := by
  by_cases hi : 0 ≤ t.im
  · exact disk_orbit_upper ht ht' hi
  have hu : ‖conj t‖ ≤ 1 := by simpa
  have hu' : conj t ≠ 1 := by
    intro e
    apply ht'
    simpa using congrArg (conj : ℂ → ℂ) e
  obtain ⟨hr,hl⟩ := disk_orbit_upper hu hu' (by simpa using le_of_lt (lt_of_not_ge hi))
  have ho (k : ℕ) : orbit t k = conj (orbit (conj t) k) := by
    induction k with
    | zero => simp [orbit_zero]
    | succ k ih =>
      rw [orbit_succ, orbit_succ]
      have he : radicand t k = conj (radicand (conj t) k) := by simp [radicand, ih]
      change (radicand t k)^_ = conj ((radicand (conj t) k)^_)
      rw [he, conj_principal (hr k)]
  constructor
  · intro k
    have he : radicand t k = conj (radicand (conj t) k) := by simp [radicand, ho k]
    rw [he, conj_re]
    exact hr k
  · simpa only [Function.comp_def, ← ho, map_one] using continuous_conj.continuousAt.tendsto.comp hl

/- Use the finite orbit up to entry into the small ball to obtain an open
   parameter domain for locally uniform convergence. -/
def allowable : ℕ → Set ℂ
  | 0 => Set.univ
  | k+1 => allowable k ∩ (fun t => radicand t k) ⁻¹' slitPlane

lemma allowable_open (k : ℕ) :
    IsOpen (allowable k) ∧ DifferentiableOn ℂ (fun t => orbit t k) (allowable k) := by
  induction k with
  | zero => exact ⟨isOpen_univ, differentiableOn_const 0⟩
  | succ k ih =>
    have hrd : DifferentiableOn ℂ (fun t => radicand t k) (allowable k) :=
      (differentiableOn_const 1).add (differentiableOn_id.mul (ih.2.sub (differentiableOn_const 1)))
    exact ⟨hrd.continuousOn.isOpen_inter_preimage ih.1 isOpen_slitPlane,
      (hrd.mono inter_subset_left).cpow_const fun _ h => h.2⟩

lemma allowable_of_slit {t : ℂ} (h : ∀ k, radicand t k ∈ slitPlane) (n : ℕ) :
    t ∈ allowable n := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,h n⟩

noncomputable def smallRegion (n : ℕ) : Set ℂ :=
  (allowable n ∩ (fun t => orbit t n-1) ⁻¹' ball 0 (1/8)) ∩
    ((fun t : ℂ => ‖t‖) ⁻¹' Ioo 0 (11/10))

noncomputable def domain : Set ℂ := ⋃ n, smallRegion n

lemma smallRegion_open (n : ℕ) : IsOpen (smallRegion n) :=
  (((allowable_open n).2.sub (differentiableOn_const 1)).continuousOn.isOpen_inter_preimage
    (allowable_open n).1 isOpen_ball).inter (isOpen_Ioo.preimage continuous_norm)

lemma domain_open : IsOpen domain := isOpen_iUnion smallRegion_open

lemma domain_of_orbit {t : ℂ} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 11/10)
    (hslit : ∀ k, radicand t k ∈ slitPlane) (hl : Tendsto (orbit t) atTop (𝓝 1)) :
    t ∈ domain := by
  obtain ⟨n, hn⟩ := (hl.eventually (ball_mem_nhds 1 (show (0:ℝ)<1/8 by norm_num))).exists
  exact Set.mem_iUnion.mpr ⟨n, ⟨⟨allowable_of_slit hslit n, by
    simpa [mem_ball, dist_eq_norm] using hn⟩, ht, ht'⟩⟩

lemma disk_in_domain {t : ℂ} (ht : ‖t‖ ≤ 1) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    t ∈ domain := by
  obtain ⟨hr,hl⟩ := disk_orbit ht h1
  exact domain_of_orbit (norm_pos_iff.mpr h0) (by linarith) (fun k => Or.inl (hr k)) hl

noncomputable def normalized (k : ℕ) (t : ℂ) : ℂ := (1-orbit t k)/(-t/2)^k

noncomputable def limitOrbit (t : ℂ) : ℂ := limUnder atTop (fun k => normalized k t)

lemma smallRegion_geom {n : ℕ} {t : ℂ} (ht : t ∈ smallRegion n) :
    ∀ k : ℕ, ‖orbit t (n+k)-1‖ ≤ ((3/5)*‖t‖)^k*(1/8) ∧
      t ∈ allowable (n+k) := by
  have htn : ‖t‖ < 11/10 := ht.2.2
  intro k
  induction k with
  | zero =>
    have hball : orbit t n-1 ∈ ball 0 (1/8) := ht.1.2
    have hnorm : ‖orbit t n-1‖ < 1/8 := by simpa [mem_ball, dist_eq_norm] using hball
    exact ⟨by simpa using hnorm.le, by simpa using ht.1.1⟩
  | succ k ih =>
    have hq0 : 0 ≤ (3/5)*‖t‖ := by positivity
    have hq1 : (3/5)*‖t‖ ≤ 1 := by linarith
    have hw : ‖orbit t (n+k)-1‖ ≤ 1/8 :=
      ih.1.trans (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ hq0 hq1))
    have hh := step_small htn.le hw
    rw [add_sub_cancel] at hh
    have hv : ‖t*(orbit t (n+k)-1)‖ ≤ (11:ℝ)/80 := by
      rw [norm_mul]
      exact (mul_le_mul htn.le hw (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    refine ⟨?_, ih.2, Or.inl (right_radicand (hv.trans_lt (by norm_num)))⟩
    calc
      _ ≤ (3/5)*‖t‖*‖orbit t (n+k)-1‖ := hh
      _ ≤ (3/5)*‖t‖*(((3/5)*‖t‖)^k*(1/8)) := mul_le_mul_of_nonneg_left ih.1 hq0
      _ = _ := by rw [pow_succ]; ring

lemma norm_lambda (t : ℂ) : ‖-t/2‖ = ‖t‖/2 := by simp

lemma norm_normalized_diff {n : ℕ} {t : ℂ} (ht : t ∈ smallRegion n) (k : ℕ)
    {m : ℝ} (hm : 0 < m) (hmt : m ≤ ‖-t/2‖) :
    ‖normalized (n+k+1) t-normalized (n+k) t‖ ≤
      (1/m^(n+1))*(4/5)^k := by
  let l : ℂ := -t/2
  let w : ℂ := orbit t (n+k)-1
  have hl : l ≠ 0 := norm_pos_iff.mp (hm.trans_le hmt)
  have htn : ‖t‖ < 11/10 := ht.2.2
  have hq0 : 0 ≤ (3/5)*‖t‖ := by positivity
  have hq1 : (3/5)*‖t‖ ≤ 1 := by linarith
  have hg := (smallRegion_geom ht k).1
  have hw : ‖w‖ ≤ 1/8 :=
    hg.trans (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ hq0 hq1))
  have hv : ‖t*w‖ ≤ (11:ℝ)/80 := by
    rw [norm_mul]
    exact (mul_le_mul htn.le hw (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hquad := step_quad (hv.trans (by norm_num))
  rw [add_sub_cancel, ← orbit_succ] at hquad
  have hh : normalized (n+k+1) t-normalized (n+k) t =
      -(orbit t (n+k+1)-1-l*w)/l^(n+k+1) := by
    change (1-orbit t (n+k+1))/l^(n+k+1)-(1-orbit t (n+k))/l^(n+k) = _
    rw [pow_succ]
    field_simp [hl, pow_ne_zero _ hl]
    dsimp [w]
    ring
  rw [hh, norm_div, norm_neg, norm_pow]
  have hlpos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hratio : ((3/5)*‖t‖)^2/‖l‖ ≤ 4/5 := by
    apply (div_le_iff₀ hlpos).2
    change _ ≤ _ * ‖-t/2‖
    rw [norm_lambda]
    have h1 := mul_le_mul_of_nonneg_left htn.le (norm_nonneg t)
    nlinarith
  have hfirst : 4*‖t*w‖^2 ≤ ((((3/5)*‖t‖)^2)^k) := by
    rw [norm_mul]
    have h1 : ‖t‖*‖w‖ ≤ (11/80)*((3/5)*‖t‖)^k := by
      calc
        _ ≤ (11/10)*(((3/5)*‖t‖)^k*(1/8)) :=
          mul_le_mul htn.le hg (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ 4*((11/80)*((3/5)*‖t‖)^k)^2 := by gcongr
      _ = (121/1600)*(((3/5)*‖t‖)^2)^k := by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)
  have hge : m^(n+1) ≤ ‖l‖^(n+1) := pow_le_pow_left₀ hm.le hmt _
  calc
    _ ≤ (((3/5)*‖t‖)^2)^k / ‖l‖^(n+k+1) :=
      div_le_div_of_nonneg_right (hquad.trans hfirst) (by positivity)
    _ = (1/‖l‖^(n+1))*((((3/5)*‖t‖)^2/‖l‖)^k) := by
      rw [show n+k+1 = n+1+k by omega, pow_add, div_pow]
      ring
    _ ≤ _ := by gcongr

lemma normalized_local {n : ℕ} {V : Set ℂ} (ho : IsOpen V) (hv : V ⊆ smallRegion n)
    {m : ℝ} (hm : 0 < m) (hmt : ∀ t ∈ V, m ≤ ‖-t/2‖) :
    DifferentiableOn ℂ limitOrbit V ∧
      ∀ t ∈ V, Tendsto (fun k => normalized k t) atTop (𝓝 (limitOrbit t)) := by
  let D : ℕ → ℂ → ℂ := fun k t => normalized (n+k+1) t-normalized (n+k) t
  let L : ℂ → ℂ := fun t => normalized n t + ∑' k, D k t
  have hf (k : ℕ) : DifferentiableOn ℂ (normalized (n+k)) V := by
    have ha : V ⊆ allowable (n+k) := fun t ht => (smallRegion_geom (hv ht) k).2
    apply ((differentiableOn_const 1).sub ((allowable_open (n+k)).2.mono ha)).div
    · exact ((differentiableOn_id.neg).div_const 2).pow _
    · exact fun t ht => pow_ne_zero _ (norm_pos_iff.mp (hm.trans_le (hmt t ht)))
  have hu := tendstoUniformlyOn_tsum_nat
    ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 4/5 by norm_num) (by norm_num)).mul_left
      (1/m^(n+1))) (f := D)
    (fun k t ht => norm_normalized_diff (hv ht) k hm (hmt t ht))
  have he (k : ℕ) :
      (fun t => normalized n t + ∑ j ∈ Finset.range k, D j t) = normalized (n+k) := by
    funext t
    rw [show (∑ j ∈ Finset.range k, D j t) =
      normalized (n+k) t-normalized n t by
      simpa only [D, Nat.add_zero, Nat.add_assoc] using Finset.sum_range_sub (fun j => normalized (n+j) t) k]
    abel
  have hl : TendstoUniformlyOn (fun k => normalized (n+k)) L atTop V := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with k hk t ht
    rw [← he k]
    simpa only [L, dist_add_left] using hk t ht
  have hpoint (t : ℂ) (ht : t ∈ V) : Tendsto (fun k => normalized k t) atTop (𝓝 (L t)) := by
    apply (tendsto_add_atTop_iff_nat n).1
    simpa only [Nat.add_comm] using hl.tendsto_at ht
  have heq : EqOn L limitOrbit V := fun t ht => (hpoint t ht).limUnder_eq.symm
  exact ⟨(hl.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hf) ho).congr heq.symm,
    fun t ht => heq ht ▸ hpoint t ht⟩

lemma normalized_domain {t : ℂ} (ht : t ∈ domain) :
    DifferentiableAt ℂ limitOrbit t ∧
      Tendsto (fun k => normalized k t) atTop (𝓝 (limitOrbit t)) := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
  let m : ℝ := ‖t‖/4
  have hm : 0 < m := by have := hn.2.1; dsimp [m]; linarith
  let V := smallRegion n ∩ ((fun x : ℂ => ‖-x/2‖) ⁻¹' Ioi m)
  have hV : IsOpen V := (smallRegion_open n).inter
    (isOpen_Ioi.preimage ((continuous_id.neg.div_const 2).norm))
  have htv : t ∈ V := ⟨hn, by change m < ‖-t/2‖; rw [norm_lambda]; dsimp [m]; linarith [show 0<‖t‖ from hn.2.1]⟩
  have h := normalized_local hV inter_subset_left hm
    (fun x hx => (show m < ‖-x/2‖ from hx.2).le)
  exact ⟨h.1.differentiableAt (hV.mem_nhds htv), h.2 t htv⟩

/- The logarithmic coordinate keeps the iterates near the singular parameter
   under control. A separate bound for the first step leaves a square-root remainder. -/
noncomputable def logRadius (r : ℝ) : ℝ := -Real.log r/2+Real.pi/2

lemma rpow_tendsto_right {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ => r^p) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 p (.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma local_bounds : ∃ M > (0:ℝ), ∃ δ > (0:ℝ), ∀ r : ℝ, 0 < r → r < δ →
    r < 1/10 ∧
    r*Real.exp (logRadius r)*(logRadius r+1) < 1/20 ∧
    r*(logRadius r+2) ≤ M*Real.sqrt r ∧
    r*Real.exp ((3/5)*logRadius r)*(logRadius r)^2 ≤ M*Real.sqrt r := by
  let K : ℝ := (1+Real.pi)/2
  let E := Real.exp (Real.pi/2)
  let E' := Real.exp ((3/5)*(Real.pi/2))
  let M := K+2+E'*K^2
  have hK : 0 < K := by dsimp [K]; linarith [Real.pi_pos]
  have hE : 0 < E := Real.exp_pos _
  have hE' : 0 < E' := Real.exp_pos _
  have hM : 0 < M := by dsimp [M]; nlinarith [mul_nonneg hE'.le (sq_nonneg K)]
  refine ⟨M,hM,?_⟩
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), E*(K+1)*r^((9:ℝ)/20) < 1/20 :=
    ((rpow_tendsto_right (show (0:ℝ)<9/20 by norm_num)).const_mul (E*(K+1))).eventually
      (Iio_mem_nhds (by norm_num))
  have hlog := (isLittleO_log_rpow_nhdsGT_zero (show (-1/20:ℝ)<0 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  have hr : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < 1/10 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have hall := hsmall.and (hlog.and hr)
  obtain ⟨δ,hδ,hinside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  refine ⟨δ,hδ,fun r hr₀ hrδ => ?_⟩
  obtain ⟨hsmall,hlog,hr⟩ := hinside (show r ∈ Ioo 0 δ from ⟨hr₀,hrδ⟩)
  have hr₁ : r ≤ 1 := by linarith
  have hlog₀ := Real.log_nonpos hr₀.le hr₁
  have hU₀ : 0 ≤ logRadius r := by dsimp [logRadius]; linarith [Real.pi_pos]
  let x := r^(-1/20:ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr₀ hr₁ (by norm_num)
  have hlog' : -Real.log r ≤ x := by
    simpa only [Real.norm_eq_abs, abs_of_nonpos hlog₀, abs_of_nonneg (Real.rpow_nonneg hr₀.le (-1/20:ℝ)),
      one_mul] using hlog
  have hU : logRadius r ≤ K*x := by
    dsimp [logRadius, K]
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have he : Real.exp (logRadius r) = E*r^(-1/2:ℝ) := by
    unfold logRadius E
    rw [Real.exp_add, Real.rpow_def_of_pos hr₀, mul_comm]
    congr 2
    ring
  have he' : Real.exp ((3/5)*logRadius r) = E'*r^(-3/10:ℝ) := by
    have ha : (3/5:ℝ)*logRadius r = Real.log r*(-3/10)+(3/5)*(Real.pi/2) := by
      dsimp [logRadius]; ring
    rw [ha, Real.exp_add, Real.rpow_def_of_pos hr₀, mul_comm]
  have hp (a b : ℝ) : r^a*r^b = r^(a+b) := (Real.rpow_add hr₀ a b).symm
  have hs : Real.sqrt r = r^(1/2:ℝ) := Real.sqrt_eq_rpow r
  have hU1 : logRadius r+1 ≤ (K+1)*x := by nlinarith
  have hU2 : logRadius r+2 ≤ (K+2)*x := by nlinarith
  refine ⟨hr, ?_, ?_, ?_⟩
  · calc
      r*Real.exp (logRadius r)*(logRadius r+1) ≤ r*(E*r^(-1/2:ℝ))*((K+1)*x) := by
        rw [he]; gcongr
      _ = E*(K+1)*(r*r^(-1/2:ℝ)*x) := by ring
      _ = E*(K+1)*r^(9/20:ℝ) := by
        dsimp [x]
        conv_lhs => enter [2, 1, 1]; rw [← Real.rpow_one r]
        rw [hp, hp]
        norm_num
      _ < _ := hsmall
  · calc
      r*(logRadius r+2) ≤ r*((K+2)*x) := by gcongr
      _ = (K+2)*(r*x) := by ring
      _ = (K+2)*r^(19/20:ℝ) := by
        dsimp [x]
        conv_lhs => enter [2, 1]; rw [← Real.rpow_one r]
        rw [hp]
        norm_num
      _ ≤ M*Real.sqrt r := by
        rw [hs]
        have hh := Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (show (1/2:ℝ) ≤ 19/20 by norm_num)
        exact mul_le_mul (by dsimp [M]; nlinarith [mul_nonneg hE'.le (sq_nonneg K)]) hh
          (Real.rpow_nonneg hr₀.le _) hM.le
  · calc
      _ ≤ r*(E'*r^(-3/10:ℝ))*(K*x)^2 := by rw [he']; gcongr
      _ = (E'*K^2)*(r*r^(-3/10:ℝ)*(x*x)) := by ring
      _ = (E'*K^2)*r^(3/5:ℝ) := by
        dsimp [x]
        have e : r*r^(-3/10:ℝ) = r^(7/10:ℝ) := by
          conv_lhs => enter [1]; rw [← Real.rpow_one r]
          rw [hp]
          norm_num
        rw [e, hp, hp]
        norm_num
      _ ≤ M*Real.sqrt r := by
        rw [hs]
        have hh := Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (show (1/2:ℝ) ≤ 3/5 by norm_num)
        exact mul_le_mul (by dsimp [M]; linarith) hh (Real.rpow_nonneg hr₀.le _) hM.le

noncomputable def logStep (e u : ℂ) : ℂ :=
  -(u+log (1+e*(exp (-u)-1)))/2

noncomputable def logOrbit (e : ℂ) : ℕ → ℂ :=
  Nat.rec (-log e/2) (fun _ u => logStep e u)

lemma norm_logRadius {e : ℂ} (he : ‖e‖ < 1) :
    ‖-log e/2‖ ≤ logRadius ‖e‖ := by
  have h := norm_add_le ((Real.log ‖e‖:ℝ):ℂ) ((e.arg:ℂ)*I)
  rw [← log, norm_real, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (norm_nonneg _) he.le)] at h
  have harg := abs_arg_le_pi e
  simp only [norm_div, norm_neg, norm_ofNat, logRadius]
  linarith

lemma exp_sub_bound (u : ℂ) : ‖exp (-u)-1‖ ≤ ‖u‖*Real.exp ‖u‖ := by
  simpa [Finset.sum_range_succ, norm_neg] using norm_exp_sub_sum_le_norm_mul_exp (-u) 1

lemma exp_sub_quad (u : ℂ) : ‖exp (-u)-1+u‖ ≤ ‖u‖^2*Real.exp ‖u‖ := by
  have h := norm_exp_sub_sum_le_norm_mul_exp (-u) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add, norm_neg] at h
  convert h using 2
  ring

lemma logStep_bounds {e u : ℂ} {U : ℝ}
    (hu : ‖u‖ ≤ U) (hsmall : ‖e‖*Real.exp U*(U+1) < 1/20) :
    ‖e*(exp (-u)-1)‖ < 1/20 ∧
    ‖log (1+e*(exp (-u)-1))‖ ≤ (1/10)*‖u‖ ∧
    ‖logStep e u‖ ≤ (3/5)*‖u‖ ∧
    ‖logStep e u-(-(1-e)/2)*u‖ ≤ ‖e‖*Real.exp ‖u‖*‖u‖^2 := by
  let v := e*(exp (-u)-1)
  have hU : 0 ≤ U := (norm_nonneg u).trans hu
  have hE : ‖e‖*Real.exp U < 1/20 := by
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ U+1)).trans_lt hsmall
  have hEv : ‖e‖*Real.exp ‖u‖ < 1/20 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (norm_nonneg _)).trans_lt hE
  have hv : ‖v‖ ≤ (‖e‖*Real.exp ‖u‖)*‖u‖ := by
    rw [show v = e*(exp (-u)-1) from rfl, norm_mul]
    calc
      _ ≤ ‖e‖*(‖u‖*Real.exp ‖u‖) := by gcongr; exact exp_sub_bound u
      _ = _ := by ring
  have hv' : ‖v‖ < 1/20 := hv.trans_lt (calc
    _ ≤ (‖e‖*Real.exp U)*(U+1) := by gcongr; linarith
    _ < _ := hsmall)
  have hl : ‖log (1+v)‖ ≤ (1/10)*‖u‖ := by
    refine (norm_log_one_add_half_le_self (hv'.le.trans (by norm_num))).trans ?_
    have hh := mul_le_mul_of_nonneg_right hEv.le (norm_nonneg u)
    linarith [norm_nonneg u]
  have hl' : ‖log (1+v)‖ < 3/40 :=
    (norm_log_one_add_half_le_self (hv'.le.trans (by norm_num))).trans_lt (by linarith)
  refine ⟨hv',hl,?_,?_⟩
  · rw [logStep, norm_div, norm_neg, norm_ofNat]
    change ‖u+log (1+v)‖/2 ≤ _
    linarith [norm_add_le u (log (1+v)), norm_nonneg u]
  · have h1 : logStep e u-(-(1-e)/2)*u =
          -((log (1+v)-v)+e*(exp (-u)-1+u))/2 := by
      dsimp [logStep, v]; ring
    have h2 : ‖log (1+v)-v‖ ≤ ‖v‖^2 := by
      refine (norm_log_one_add_sub_self_le (hv'.trans (by norm_num))).trans ?_
      have heq : ‖v‖^2*(1-‖v‖)⁻¹/2 = ‖v‖^2/(2*(1-‖v‖)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [heq]
      exact div_le_self (sq_nonneg _) (by linarith)
    have hvq : ‖v‖^2 ≤ (‖e‖*Real.exp ‖u‖)*‖u‖^2 := by
      calc
        _ ≤ ((‖e‖*Real.exp ‖u‖)*‖u‖)^2 := by gcongr
        _ = (‖e‖*Real.exp ‖u‖)*(‖e‖*Real.exp ‖u‖)*‖u‖^2 := by ring
        _ ≤ _ := by
          have hlt : ‖e‖*Real.exp ‖u‖ ≤ 1 := by linarith
          have hn : 0 ≤ ‖e‖*Real.exp ‖u‖*‖u‖^2 := by positivity
          calc
            _ = (‖e‖*Real.exp ‖u‖)*(‖e‖*Real.exp ‖u‖*‖u‖^2) := by ring
            _ ≤ _ := mul_le_of_le_one_left hn hlt
    rw [h1, norm_div, norm_neg, norm_ofNat]
    have h3 := norm_add_le (log (1+v)-v) (e*(exp (-u)-1+u))
    rw [norm_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left (exp_sub_quad u) (norm_nonneg e)
    linarith

lemma logStep_branch {e u : ℂ} (hu : |u.im| ≤ Real.pi/2)
    (hv : ‖e*(exp (-u)-1)‖ < 1/20) :
    1+(1-e)*(exp u-1) ∈ slitPlane ∧
    step (1-e) (exp u) = exp (logStep e u) ∧
    |(logStep e u).im| ≤ Real.pi/2 := by
  let v := e*(exp (-u)-1)
  let z := u+log (1+v)
  have hlog : |(log (1+v)).im| < 3/40 :=
    (abs_im_le_norm _).trans_lt
      ((norm_log_one_add_half_le_self (hv.le.trans (by norm_num))).trans_lt (by linarith))
  have hzim : |z.im| ≤ Real.pi/2+3/40 := by
    change |(u+log (1+v)).im| ≤ _
    rw [add_im]
    exact (abs_add_le ..).trans (add_le_add hu hlog.le)
  have hzim' : |z.im| < Real.pi := hzim.trans_lt (by linarith [Real.pi_gt_three])
  have hzr : log (exp z) = z := log_exp (abs_lt.mp hzim').1 (abs_lt.mp hzim').2.le
  have he : exp z = 1+(1-e)*(exp u-1) := by
    have hvn : 1+v ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (hv.trans (by norm_num)))
    have hh : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [show z = u+log (1+v) from rfl, exp_add, exp_log hvn]
    dsimp [v]
    linear_combination e*hh
  have hslit : exp z ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨by rw [← log_im, hzr]; exact ne_of_lt (abs_lt.mp hzim').2, exp_ne_zero _⟩
  refine ⟨he ▸ hslit, ?_, ?_⟩
  · rw [step, ← he, cpow_def_of_ne_zero (exp_ne_zero z), hzr, logStep]
    change exp (z*(-(1:ℂ)/2)) = exp (-z/2)
    congr 1
    ring
  · change |(-z/2).im| ≤ _
    rw [div_ofNat_im, neg_im, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.pi_gt_three]

lemma logOrbit_bounds {t : ℂ} (e : ℂ) (he : e = 1-t)
    (hslit : e ∈ slitPlane) (hr : ‖e‖ < 1/10)
    (hsmall : ‖e‖*Real.exp (logRadius ‖e‖)*(logRadius ‖e‖+1) < 1/20) :
    ∀ k : ℕ, orbit t (k+1) = exp (logOrbit e k) ∧
      ‖logOrbit e k‖ ≤ (3/5:ℝ)^k*logRadius ‖e‖ ∧
      |(logOrbit e k).im| ≤ Real.pi/2 ∧ radicand t k ∈ slitPlane := by
  have hU : 0 ≤ logRadius ‖e‖ :=
    (norm_nonneg (-log e/2)).trans (norm_logRadius (hr.trans (by norm_num)))
  intro k
  induction k with
  | zero =>
    have hp : orbit t 1 = exp (-log e/2) := by
      rw [orbit_succ, orbit_zero, step, zero_sub, mul_neg_one, ← sub_eq_add_neg, ← he,
        cpow_def_of_ne_zero (slitPlane_ne_zero hslit)]
      congr 1
      ring
    refine ⟨hp, by simpa [logOrbit] using norm_logRadius (hr.trans (by norm_num)), ?_, ?_⟩
    · change |(-log e/2).im| ≤ Real.pi/2
      rw [div_ofNat_im, neg_im, log_im, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_arg_le_pi e]
    · have eq : radicand t 0 = e := by rw [radicand, orbit_zero, he]; ring
      rwa [eq]
  | succ k ih =>
    let u := logOrbit e k
    have hu : ‖u‖ ≤ logRadius ‖e‖ :=
      ih.2.1.trans (mul_le_of_le_one_left hU (pow_le_one₀ (by norm_num) (by norm_num)))
    have hb := logStep_bounds hu hsmall
    obtain ⟨hs,hp,hIm⟩ := logStep_branch ih.2.2.1 hb.1
    have ht : t = 1-e := by rw [he]; ring
    have hq : radicand t (k+1) ∈ slitPlane := by
      unfold radicand
      rw [ih.1, ht]
      exact hs
    have ho : orbit t (k+2) = exp (logOrbit e (k+1)) := by
      rw [orbit_succ, ih.1, ht]
      exact hp
    refine ⟨ho, ?_, hIm, hq⟩
    calc
      _ ≤ (3/5)*‖u‖ := hb.2.2.1
      _ ≤ (3/5)*((3/5)^k*logRadius ‖e‖) :=
        mul_le_mul_of_nonneg_left ih.2.1 (by norm_num)
      _ = _ := by rw [pow_succ]; ring

lemma exp_root_norm {e : ℂ} (he : e ≠ 0) :
    ‖exp (log e/2)‖ = Real.sqrt ‖e‖ := by
  rw [← root]
  have h := congrArg norm (root_sq he)
  rw [norm_pow] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma singular_bound : ∃ M > (0:ℝ), ∃ δ > (0:ℝ), ∀ t : ℂ,
    0 < ‖1-t‖ → ‖1-t‖ < δ → 1-t ∈ slitPlane →
    t ∈ domain ∧ ‖limitOrbit t+log (1-t)‖ ≤ M*Real.sqrt ‖1-t‖ := by
  obtain ⟨M,hM,δ,hδ,hbounds⟩ := local_bounds
  refine ⟨53*M,by positivity,δ,hδ,?_⟩
  intro t hr hrδ hslit
  let e : ℂ := 1-t
  let r := ‖e‖
  let U := logRadius r
  let u := logOrbit e
  let l : ℂ := -t/2
  have ht : t = 1-e := by dsimp [e]; ring
  obtain ⟨hr₁,hsmall,hfirst,htail⟩ := hbounds r hr hrδ
  have hgeom := logOrbit_bounds e rfl hslit hr₁ hsmall
  have hU : 0 ≤ U := (norm_nonneg (u 0)).trans (by simpa using (hgeom 0).2.1)
  have ht₁ : ‖t‖ < 11/10 := by
    have h := norm_sub_le (1:ℂ) e
    rw [norm_one, ← ht] at h
    linarith
  have ht₀ : (9:ℝ)/10 < ‖t‖ := by
    have h := norm_add_le t e
    have eq : t+e = 1 := by dsimp [e]; ring
    rw [eq,norm_one] at h
    linarith
  have hl : (9:ℝ)/20 < ‖l‖ := by change _ < ‖-t/2‖; rw [norm_lambda]; linarith
  have hl₀ : 0 < ‖l‖ := by linarith
  have hln := norm_pos_iff.mp hl₀
  have hu : Tendsto u atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hgeom k).2.1)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num)).mul_const U)
  have hp : Tendsto (orbit t) atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have h := continuous_exp.continuousAt.tendsto.comp hu
    rw [exp_zero] at h
    exact h.congr (fun k => (hgeom k).1.symm)
  have hd : t ∈ domain := domain_of_orbit (by linarith) ht₁ (fun k => (hgeom k).2.2.2) hp
  refine ⟨hd,?_⟩
  have hratio : ((3/5:ℝ)^2)/‖l‖ ≤ 4/5 := by
    apply (div_le_iff₀ hl₀).2
    linarith
  let v : ℕ → ℂ := fun k => -(u k)/l^(k+1)
  have hError (k : ℕ) : ‖u (k+1)-l*u k‖ ≤ 2*M*Real.sqrt r*((3/5:ℝ)^2)^k := by
    have hku := (hgeom k).2.1
    have hku' : ‖u k‖ ≤ U :=
      hku.trans (mul_le_of_le_one_left hU (pow_le_one₀ (by norm_num) (by norm_num)))
    have hb := logStep_bounds hku' hsmall
    cases k with
    | zero =>
      let w := e*(exp (-(u 0))-1)
      have hw : ‖w‖ ≤ 2*r := by
        have he : -(u 0) = log e/2 := by change -(-log e/2) = _; ring
        dsimp [w]
        rw [norm_mul, he]
        have hh := norm_sub_le (exp (log e/2)) (1:ℂ)
        rw [exp_root_norm (slitPlane_ne_zero hslit), norm_one] at hh
        have hs : Real.sqrt r ≤ 1 := by
          have hsq := Real.sq_sqrt (show 0 ≤ r from norm_nonneg _)
          nlinarith [Real.sqrt_nonneg r]
        have h := mul_le_mul_of_nonneg_left (hh.trans (by linarith : Real.sqrt r+1 ≤ 2)) (norm_nonneg e)
        simpa [r, mul_comm] using h
      have hw' : ‖w‖ ≤ 1/2 := by linarith
      have hlog := norm_log_one_add_half_le_self hw'
      have eq : u 1-l*u 0 = -(log (1+w)+e*u 0)/2 := by
        change logStep e (u 0)-l*u 0 = _
        rw [show l = -(1-e)/2 by rw [← ht]]
        dsimp [logStep, w]
        ring
      rw [eq, norm_div, norm_neg, norm_ofNat, pow_zero, mul_one]
      have hh := norm_add_le (log (1+w)) (e*u 0)
      rw [norm_mul] at hh
      have hmul := mul_le_mul_of_nonneg_left hku' (norm_nonneg e)
      change r*‖u 0‖ ≤ r*U at hmul
      nlinarith
    | succ k =>
      have hb' : ‖u (k+2)-l*u (k+1)‖ ≤ r*Real.exp ‖u (k+1)‖*‖u (k+1)‖^2 := by
        change ‖logStep e (u (k+1))-(-t/2)*u (k+1)‖ ≤ _
        rw [ht]
        exact hb.2.2.2
      have hqm : ‖u (k+1)‖ ≤ (3/5)*U := by
        refine hku.trans ?_
        rw [pow_succ]
        have hh := pow_le_one₀ (a := (3/5:ℝ)) (n := k) (by norm_num) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right hh hU]
      calc
        _ ≤ r*Real.exp ((3/5)*U)*(((3/5)^(k+1)*U)^2) := by
          refine hb'.trans ?_
          gcongr
        _ = (r*Real.exp ((3/5)*U)*U^2)*((3/5)^2)^(k+1) := by
          rw [mul_pow, ← pow_mul, mul_comm (k+1), pow_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (htail.trans (by nlinarith [show 0 ≤ M*Real.sqrt r by positivity])) (by positivity)
  have hvlim : Tendsto v atTop (𝓝 (limitOrbit t)) := by
    obtain ⟨S, hS⟩ := OMA.R_oeis_a351510_R1.normalized_iteration u hln
      (show (0:ℝ) ≤ (3/5)^2 by norm_num)
      (show (3/5:ℝ)^2 < ‖l‖ by linarith) hError
    have hv : Tendsto v atTop (𝓝 (-S/l)) := by
      apply (hS.neg.div_const l).congr
      intro k
      change -(u k/l^k)/l = -(u k)/l^(k+1)
      simp only [pow_succ, ← div_div, neg_div]
    have herr : Tendsto (fun k => v k-normalized (k+1) t) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun k : ℕ => (U^2/‖l‖)*(4/5)^k)
        (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [hu.eventually (closedBall_mem_nhds 0 (by norm_num : (0:ℝ)<1))] with k hk
        have hk' : ‖u k‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hk
        have e' : v k-normalized (k+1) t = (exp (u k)-1-u k)/l^(k+1) := by
          dsimp [v, normalized]
          rw [(hgeom k).1, ← sub_div]
          congr 1
          ring
        rw [e', norm_div, norm_pow, pow_succ]
        calc
          _ ≤ ‖u k‖^2/(‖l‖^k*‖l‖) :=
            div_le_div_of_nonneg_right (norm_exp_sub_one_sub_id_le hk') (by positivity)
          _ ≤ ((3/5)^k*U)^2/(‖l‖^k*‖l‖) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hgeom k).2.1 _) (by positivity)
          _ = (U^2/‖l‖)*(((3/5)^2/‖l‖)^k) := by
            have hpow : (((3/5:ℝ)^k)^2) = (((3/5:ℝ)^2)^k) := by
              rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
            rw [mul_pow, hpow, div_pow ((3/5:ℝ)^2)]
            ring
          _ ≤ (U^2/‖l‖)*(4/5)^k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio k) (by positivity)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0:ℝ) ≤ 4/5 by norm_num) (by norm_num)).const_mul (U^2/‖l‖)
    have hn := (hv.sub herr).congr (fun k => show v k-(v k-normalized (k+1) t) =
      normalized (k+1) t by abel)
    rw [sub_zero] at hn
    have hn' : Tendsto (fun k => normalized k t) atTop (𝓝 (-S/l)) :=
      (tendsto_add_atTop_iff_nat 1).mp hn
    have hvalue := hn'.limUnder_eq
    rwa [show limitOrbit t = -S/l from hvalue]
  have hDiff (k : ℕ) : ‖v (k+1)-v k‖ ≤ 10*M*Real.sqrt r*(4/5)^k := by
    have eq : v (k+1)-v k = -(u (k+1)-l*u k)/l^(k+2) := by
      dsimp [v]
      rw [pow_succ l (k+1)]
      field_simp [hln, pow_ne_zero _ hln]
      ring
    rw [eq, norm_div, norm_neg, norm_pow]
    calc
      _ ≤ (2*M*Real.sqrt r*((3/5)^2)^k)/‖l‖^(k+2) :=
        div_le_div_of_nonneg_right (hError k) (by positivity)
      _ = (2/‖l‖^2)*(M*Real.sqrt r)*(((3/5)^2/‖l‖)^k) := by
        rw [pow_add, div_pow]
        ring
      _ ≤ _ := by
        have hh : (2:ℝ)/‖l‖^2 ≤ 10 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        rw [show 10*M*Real.sqrt r = 10*(M*Real.sqrt r) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hh (by positivity))
          (pow_le_pow_left₀ (by positivity) hratio k) (by positivity) (by positivity)
  have hDis (k : ℕ) : ‖v k-v 0‖ ≤ 50*M*Real.sqrt r*(1-(4/5)^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ ‖v (k+1)-v k‖+‖v k-v 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (10*M*Real.sqrt r*(4/5)^k)+(50*M*Real.sqrt r*(1-(4/5)^k)) := add_le_add (hDiff k) ih
        _ = _ := by rw [pow_succ]; ring
  have hD : ‖limitOrbit t-v 0‖ ≤ 50*M*Real.sqrt r := by
    refine le_of_tendsto ((hvlim.sub tendsto_const_nhds).norm) (Eventually.of_forall fun k => ?_)
    refine (hDis k).trans ?_
    exact mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (pow_nonneg (by norm_num) _))
  have hEq : v 0+log e = -(e*log e)/t := by
    have ht' : t ≠ 0 := norm_pos_iff.mp (by linarith)
    change -(-log e/2)/l^1+log e = _
    rw [pow_one]
    dsimp [l]
    field_simp [ht']
    have heq : e+t=1 := by dsimp [e]; ring
    linear_combination (log e)*heq
  have hLog : ‖log e‖ ≤ 2*U := by
    have hh := norm_logRadius (e := e) (hr₁.trans (by norm_num))
    rw [norm_div,norm_neg,norm_ofNat] at hh
    linarith
  have hFin : ‖v 0+log e‖ ≤ 3*M*Real.sqrt r := by
    rw [hEq, norm_div, norm_neg, norm_mul]
    apply (div_le_iff₀ (by linarith : 0 < ‖t‖)).mpr
    have hh := mul_le_mul_of_nonneg_left hLog (norm_nonneg e)
    change r*‖log e‖ ≤ r*(2*U) at hh
    have ht' := mul_le_mul_of_nonneg_left ht₀.le (by positivity : 0 ≤ M*Real.sqrt r)
    nlinarith [mul_nonneg (show 0 ≤ r from norm_nonneg _) hU]
  calc
    _ = ‖(limitOrbit t-v 0)+(v 0+log e)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

def hasOrbitSeries (b : ℕ → ℂ) : Prop := ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1/8 →
    ∃ S : ℂ, HasSum (fun n : ℕ => b n*t^n) S ∧
      Tendsto (fun k => normalized k t) atTop (𝓝 S)

noncomputable def extension (b : ℕ → ℂ) (t : ℂ) : ℂ :=
    if t = 0 then b 0 else limitOrbit t

noncomputable def remainder (b : ℕ → ℂ) (t : ℂ) : ℂ :=
    extension b t+log (1-t)

noncomputable def adjusted (b : ℕ → ℂ) (n : ℕ) : ℂ := b n-(n:ℂ)⁻¹

lemma hasSum_extension {b : ℕ → ℂ} (hb : hasOrbitSeries b) {t : ℂ}
    (ht : ‖t‖ < 1/8) : HasSum (fun n => b n*t^n) (extension b t) := by
  by_cases hz : t = 0
  · subst t
    have h : (fun n => b n*(0:ℂ)^n) = fun n => if n=0 then b 0 else 0 := by
      funext n
      cases n <;> simp
    rw [h, extension, if_pos (rfl : (0:ℂ)=0)]
    exact hasSum_ite_eq 0 (b 0) _
  · obtain ⟨S,hs,hl⟩ := hb t (norm_pos_iff.mpr hz) ht
    have hd := disk_in_domain (ht.le.trans (by norm_num)) hz (fun e => by rw [e, norm_one] at ht; norm_num at ht)
    rw [extension, if_neg hz, tendsto_nhds_unique (normalized_domain hd).2 hl]
    exact hs

lemma remainder_series {b : ℕ → ℂ} (hb : hasOrbitSeries b) :
    HasFPowerSeriesAt (remainder b) (FormalMultilinearSeries.ofScalars ℂ (adjusted b)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [ball_mem_nhds (0:ℂ) (show (0:ℝ)<1/8 by norm_num)] with t ht
  have htn : ‖t‖ < 1/8 := by simpa [mem_ball,dist_eq_norm] using ht
  have hsum := (hasSum_extension hb htn).sub
    (hasSum_taylorSeries_neg_log (htn.trans (by norm_num)))
  simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul]
  rw [remainder, ← sub_neg_eq_add]
  have he : (fun n => t^n*adjusted b n) =
      (fun n => b n*t^n-t^n/(n:ℂ)) := by
    funext n
    simp only [adjusted, div_eq_mul_inv]
    ring
  rwa [he]

lemma remainder_differentiable {b : ℕ → ℂ} {t : ℂ}
    (ht : t ∈ domain) (hs : 1-t ∈ slitPlane) :
    DifferentiableAt ℂ (remainder b) t := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht
  have ht' : t ≠ 0 := norm_pos_iff.mp hn.2.1
  have hd : DifferentiableAt ℂ (fun z : ℂ => log (1-z)) t :=
    ((differentiableAt_const (c := (1:ℂ))).sub differentiableAt_id).clog hs
  have he : extension b =ᶠ[𝓝 t] limitOrbit := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show t ∈ ({0}:Set ℂ)ᶜ from ht')] with z hz
    simp [extension, (show z ≠ 0 from hz)]
  exact ((normalized_domain ht).1.congr_of_eventuallyEq he).add hd

lemma remainder_analytic_disk {b : ℕ → ℂ} (hb : hasOrbitSeries b) {t : ℂ}
    (ht : ‖t‖ ≤ 1) (h1 : t ≠ 1) : AnalyticAt ℂ (remainder b) t := by
  by_cases h0 : t=0
  · rw [h0]
    exact (remainder_series hb).analyticAt
  let V := domain ∩ ((fun z : ℂ => 1-z) ⁻¹' slitPlane)
  have ho : IsOpen V := domain_open.inter
    (isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
  have hm : t ∈ V := ⟨disk_in_domain ht h0 h1, Or.inl (ball_eps_pos ht h1)⟩
  have hd : DifferentiableOn ℂ (remainder b) V :=
    fun _ hz => (remainder_differentiable hz.1 hz.2).differentiableWithinAt
  exact hd.analyticAt (ho.mem_nhds hm)

noncomputable def traceValue (b : ℕ → ℂ) (t : ℂ) : ℂ :=
    t*deriv (remainder b) t

lemma trace_continuous {b : ℕ → ℂ} (hb : hasOrbitSeries b) {t : ℂ}
    (ht : ‖t‖ ≤ 1) (h1 : t ≠ 1) : ContinuousAt (traceValue b) t := by
  exact continuousAt_id.mul (remainder_analytic_disk hb ht h1).deriv.continuousAt

lemma trace_series {b : ℕ → ℂ} (hb : hasOrbitSeries b) :
    HasFPowerSeriesAt (traceValue b)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (n:ℂ)*adjusted b n)) 0 := by
  obtain ⟨r, h⟩ := remainder_series hb
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [eball_mem_nhds (0:ℂ) h.r_pos] with t ht
  have hf := h.fderiv.hasSum ht
  have hs := (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).hasSum hf
  simp only [ContinuousLinearMap.apply_apply, zero_add] at hs
  have hs' : HasSum (fun n : ℕ => t^n*((n+1:ℕ):ℂ)*adjusted b (n+1))
      (deriv (remainder b) t) := by
    change HasSum _ ((fderiv ℂ (remainder b) t) 1)
    have he : (fun n : ℕ => t^n*((n+1:ℕ):ℂ)*adjusted b (n+1)) =
        (fun n => ((FormalMultilinearSeries.ofScalars ℂ (adjusted b)).derivSeries n
          (fun _ => t)) 1) := by
      funext n
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_apply,
        FormalMultilinearSeries.derivSeries_coeff_one, FormalMultilinearSeries.coeff_ofScalars,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    rwa [he]
  simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, traceValue]
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  have he : (fun n : ℕ => t^(n+1)*(((n+1:ℕ):ℂ)*adjusted b (n+1))) =
      (fun n : ℕ => t*(t^n*((n+1:ℕ):ℂ)*adjusted b (n+1))) := by
    funext n
    rw [pow_succ]
    ring
  rw [he]
  exact hs'.mul_left t

lemma singular_disk_geometry {t w : ℂ} (ht : ‖t‖ ≤ 1) (h1 : t ≠ 1)
    (hw : w ∈ closedBall t (‖1-t‖/2)) :
    ‖1-t‖/2 ≤ ‖1-w‖ ∧ ‖1-w‖ ≤ 3*‖1-t‖/2 ∧ 1-w ∈ slitPlane := by
  have hwt : ‖w-t‖ ≤ ‖1-t‖/2 := by simpa [mem_closedBall,dist_eq_norm] using hw
  have htw : ‖t-w‖ ≤ ‖1-t‖/2 := by rwa [norm_sub_rev]
  have hleft := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) w t
  have hright := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) t w
  refine ⟨by linarith, by linarith,?_⟩
  by_contra! h
  have he := ball_eps_pos ht h1
  obtain ⟨hneg, him⟩ := not_or.mp h
  have hnot : (1-w).re ≤ 0 ∧ (1-w).im = 0 := ⟨le_of_not_gt hneg, not_ne_iff.mp him⟩
  have hh : ‖1-t‖^2 ≤ ‖w-t‖^2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im] at *
    have ht' : 0 < 1-t.re := he
    have hnon : 1 ≤ w.re := by linarith [hnot.1]
    have hm : w.im = 0 := by linarith [hnot.2]
    rw [hm]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnon) (show 0 ≤ w.re+1-2*t.re by linarith)]
  have hr : 0 < ‖1-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1))
  nlinarith [sq_nonneg ‖w-t‖, norm_nonneg (w-t)]

/- Cauchy estimates on disks of radius proportional to the distance from 1
   yield an integrable bound for the trace. -/
lemma boundary_estimate {b : ℕ → ℂ} (hb : hasOrbitSeries b) :
    ∃ C > (0:ℝ), ∀ t : ℂ, ‖t‖ ≤ 1 → t ≠ 1 →
      ‖traceValue b t‖ ≤ C+C/Real.sqrt ‖1-t‖ := by
  obtain ⟨M,hM,δ,hδ,hS⟩ := singular_bound
  let a : ℝ := min (δ/2) (1/4)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have haδ : a ≤ δ/2 := min_le_left _ _
  have ha₁ : a ≤ 1/4 := min_le_right _ _
  let K := closedBall (0:ℂ) 1 ∩ ((fun t : ℂ => ‖1-t‖) ⁻¹' Ici a)
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) 1).inter_right
    (isClosed_Ici.preimage ((continuous_const.sub continuous_id).norm))
  have hk (t : ℂ) (ht : t ∈ K) : ‖t‖ ≤ 1 ∧ t ≠ 1 := by
    have ht₁ : a ≤ ‖1-t‖ := ht.2
    exact ⟨by simpa [mem_closedBall,dist_eq_norm] using ht.1, fun eq => by
      rw [eq,sub_self,norm_zero] at ht₁; linarith⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (traceValue b) K from fun t ht =>
      (trace_continuous hb (hk t ht).1 (hk t ht).2).continuousWithinAt)
  let A := max (max C (4*M)) 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A,hA,fun t ht h1 => ?_⟩
  let r := ‖1-t‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1))
  have hrS : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  by_cases hsmall : r < a
  · have aux (w : ℂ) (hw : w ∈ closedBall t (r/2)) :
        DifferentiableAt ℂ (remainder b) w ∧ ‖remainder b w‖ ≤ 2*M*Real.sqrt r := by
      obtain ⟨hr₁,hr₂,hws⟩ := singular_disk_geometry ht h1 hw
      have hrw : 0 < ‖1-w‖ := by change r/2 ≤ ‖1-w‖ at hr₁; linarith
      change ‖1-w‖ ≤ 3*r/2 at hr₂
      obtain ⟨hd,hwB⟩ := hS w hrw (by linarith) hws
      have h0 : w ≠ 0 := (norm_pos_iff.mp (show 0 < ‖w‖ from by
        obtain ⟨n,hn⟩ := mem_iUnion.mp hd
        exact hn.2.1))
      have hsq : Real.sqrt ‖1-w‖ ≤ 2*Real.sqrt r := by
        have hx := Real.sq_sqrt hrw.le
        have hy := Real.sq_sqrt hr.le
        nlinarith [Real.sqrt_nonneg ‖1-w‖, Real.sqrt_nonneg r]
      refine ⟨remainder_differentiable hd hws, ?_⟩
      rw [remainder, extension, if_neg h0]
      exact hwB.trans (by nlinarith [mul_le_mul_of_nonneg_left hsq hM.le])
    have hf : DifferentiableOn ℂ (remainder b) (closedBall t (r/2)) :=
      fun w hw => (aux w hw).1.differentiableWithinAt
    have hD := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
      (show 0 < r/2 by positivity) (hf.mono closure_ball_subset_closedBall).diffContOnCl
      (fun w hw => (aux w (sphere_subset_closedBall hw)).2)
    have hD' : ‖deriv (remainder b) t‖ ≤ 4*M/Real.sqrt r := by
      simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hD
      refine hD.trans_eq ?_
      apply (div_eq_div_iff (by positivity) hrS.ne').2
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hr.le]
      ring
    have hF : ‖traceValue b t‖ ≤ 4*M/Real.sqrt r := by
      rw [traceValue, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hD'
    calc
      _ ≤ 4*M/Real.sqrt r := hF
      _ ≤ A/Real.sqrt r := div_le_div_of_nonneg_right
        ((le_max_right C (4*M)).trans (le_max_left _ 1)) hrS.le
      _ ≤ _ := by linarith
  · have hkt : t ∈ K := ⟨by simpa [mem_closedBall,dist_eq_norm] using ht, le_of_not_gt hsmall⟩
    have hh := (hC t hkt).trans ((le_max_left C (4*M)).trans (le_max_left _ 1))
    exact hh.trans (le_add_of_nonneg_right (div_nonneg hA.le hrS.le))

noncomputable def phase (x : ℝ) : ℂ := exp (((2*Real.pi*x:ℝ):ℂ)*I)

noncomputable def ray (r x : ℝ) : ℂ := (r:ℂ)*phase x

noncomputable def kernel (n : ℕ) (x : ℝ) : ℂ :=
  exp (((-2*Real.pi*x*(n:ℝ):ℝ):ℂ)*I)

lemma continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

lemma continuous_kernel (n : ℕ) : Continuous (kernel n) := by
  unfold kernel
  fun_prop

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := norm_exp_ofReal_mul_I _

lemma norm_ray (r x : ℝ) : ‖ray r x‖ = |r| := by rw [ray, norm_mul, norm_real, norm_phase, mul_one, Real.norm_eq_abs]

lemma norm_kernel (n : ℕ) (x : ℝ) : ‖kernel n x‖ = 1 := norm_exp_ofReal_mul_I _

lemma radial_coefficient {F : ℂ → ℂ} {c : ℕ → ℂ}
    (hF : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ F z)
    (hc : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    (∫ x in (0:ℝ)..1, kernel n x * F (ray r x)) = (r:ℂ)^n * c n := by
  let R : NNReal := ⟨r, hr.le⟩
  have hd : DifferentiableOn ℂ F (closedBall 0 (R:ℝ)) := by
    intro z hz
    apply (hF z ?_).differentiableWithinAt
    have hzn : ‖z‖ ≤ (R:ℝ) := by simpa [mem_closedBall,dist_eq_norm] using hz
    exact hzn.trans_lt hr'
  have heq := (hd.hasFPowerSeriesOnBall (show 0<R from hr)).hasFPowerSeriesAt.eq_formalMultilinearSeries hc
  have hcauchy : c n = (2*(Real.pi:ℂ)*I)⁻¹ *
      circleIntegral (fun z => (1/z)^n * (z⁻¹*F z)) 0 r := by
    rw [← FormalMultilinearSeries.coeff_ofScalars (p := c) (n := n), ← heq]
    change (cauchyPowerSeries F 0 r n (fun _ => (1:ℂ))) = _
    rw [cauchyPowerSeries_apply]
    simp [smul_eq_mul]
  let J : ℝ → ℂ := fun θ => exp (-(n:ℂ)*(θ:ℂ)*I) * F (circleMap 0 r θ)
  have hJ (x : ℝ) : J (2*Real.pi*x) = kernel n x * F (ray r x) := by
    dsimp [J, kernel, ray, phase, circleMap]
    rw [zero_add]
    push_cast
    congr 2
    ring
  have hpi : 2*Real.pi ≠ 0 := by positivity
  have hc' (θ : ℝ) : deriv (circleMap 0 r) θ •
      ((1/circleMap 0 r θ)^n * ((circleMap 0 r θ)⁻¹*F (circleMap 0 r θ))) =
       (((r:ℂ)^n)⁻¹*I)*J θ := by
    let z := circleMap 0 r θ
    have hz : z = (r:ℂ)*exp ((θ:ℂ)*I) := by simp [z, circleMap]
    have hrn : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hzn : z ≠ 0 := hz ▸ mul_ne_zero hrn (exp_ne_zero _)
    have hp : (1/z)^n = ((r:ℂ)^n)⁻¹*exp (-(n:ℂ)*(θ:ℂ)*I) := by
      have he : exp (-(n:ℂ)*(θ:ℂ)*I) = (exp ((θ:ℂ)*I)^n)⁻¹ := by
        rw [← exp_nat_mul, ← exp_neg]
        congr 1
        ring
      rw [hz, one_div, mul_inv_rev, mul_pow, inv_pow, inv_pow, he, mul_comm]
    rw [deriv_circleMap, smul_eq_mul]
    change (z*I)*((1/z)^n*(z⁻¹*F z)) = _
    rw [hp]
    calc
      _ = (z*z⁻¹)*((((r:ℂ)^n)⁻¹*I)*J θ) := by dsimp [J]; ring
      _ = _ := by rw [mul_inv_cancel₀ hzn, one_mul]
  rw [circleIntegral, intervalIntegral.integral_congr (fun θ _ => hc' θ),
    intervalIntegral.integral_const_mul] at hcauchy
  calc
    _ = ∫ x in (0:ℝ)..1, J (2*Real.pi*x) :=
      intervalIntegral.integral_congr (fun x _ => (hJ x).symm)
    _ = (2*Real.pi)⁻¹ • ∫ θ in (0:ℝ)..(2*Real.pi), J θ := by
      rw [intervalIntegral.integral_comp_mul_left _ hpi, mul_zero, mul_one]
    _ = _ := by
      rw [Complex.real_smul, ofReal_inv, hcauchy]
      have hrn : (r:ℂ)^n ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')
      push_cast
      have hA : (2*(Real.pi:ℂ)*I)⁻¹ = (-I)*(2*(Real.pi:ℂ))⁻¹ := by rw [mul_inv_rev, inv_I]
      rw [hA]
      have hi : -I*I = (1:ℂ) := by linear_combination -I_mul_I
      symm
      calc
        _ = ((r:ℂ)^n*((r:ℂ)^n)⁻¹) *
            ((-I*I)*((2*(Real.pi:ℂ))⁻¹*(∫ θ in (0:ℝ)..(2*Real.pi), J θ))) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hrn, hi, one_mul, one_mul]

lemma phase_distance {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    4*min x (1-x) ≤ ‖1-phase x‖ := by
  have hπ := Real.pi_pos
  have hx₀ : 0 < x := hx.1
  have hx₁ : x < 1 := hx.2
  have hbase (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
      2*y ≤ Real.sin (Real.pi*y) := by
    have h := Real.mul_le_sin (x := Real.pi*y) (mul_nonneg hπ.le hy)
      (by nlinarith [mul_le_mul_of_nonneg_left hy' hπ.le])
    have he : 2/Real.pi*(Real.pi*y) = 2*y := by field_simp
    rwa [he] at h
  have hsin : 0 ≤ Real.sin (Real.pi*x) := Real.sin_nonneg_of_mem_Icc
    ⟨by positivity, mul_le_of_le_one_right hπ.le hx₁.le⟩
  rw [norm_sub_rev, phase, mul_comm _ I, norm_exp_I_mul_ofReal_sub_one]
  have he : (2*Real.pi*x)/2 = Real.pi*x := by ring
  rw [he, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases h : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    linarith [hbase x hx₀.le h]
  · rw [min_eq_right (by linarith)]
    have eq : Real.pi*(1-x) = Real.pi-Real.pi*x := by ring
    have hh := hbase (1-x) (by linarith) (by linarith)
    rw [eq, Real.sin_pi_sub] at hh
    linarith

lemma ray_distance_sq (r x : ℝ) :
    ‖1-ray r x‖^2 = (1-r)^2+r*‖1-phase x‖^2 := by
  have h := norm_phase x
  have h' : (phase x).re*(phase x).re+(phase x).im*(phase x).im = 1 := by
    have he : ‖phase x‖^2 = 1 := by rw [h]; norm_num
    simpa only [← normSq_eq_norm_sq, normSq_apply] using he
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im,
    ray, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (r^2-r)*h'

lemma ray_distance {r x : ℝ} (hr : 1/2 ≤ r) (hx : x ∈ Ioo (0:ℝ) 1) :
    min x (1-x) ≤ ‖1-ray r x‖ := by
  have hs : ‖1-phase x‖^2/4 ≤ ‖1-ray r x‖^2 := by
    rw [ray_distance_sq]
    have hh := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖1-phase x‖)
    nlinarith [sq_nonneg (1-r)]
  have he : ‖1-phase x‖/2 ≤ ‖1-ray r x‖ := by
    by_contra! hh
    have hhh := pow_lt_pow_left₀ hh (norm_nonneg (1-ray r x)) (by norm_num : (2:ℕ) ≠ 0)
    nlinarith
  have hpos : 0 < min x (1-x) := lt_min hx.1 (sub_pos.mpr hx.2)
  linarith [phase_distance hx]

lemma ray_in_disk {r x : ℝ} (hr : r ∈ Icc (1/2:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖ray r x‖ ≤ 1 ∧ ray r x ≠ 1 := by
  have h₀ : 0 ≤ r := (show (0:ℝ) ≤ 1/2 by norm_num).trans hr.1
  refine ⟨by rw [norm_ray, abs_of_nonneg h₀]; exact hr.2,?_⟩
  intro e
  have h := ray_distance hr.1 hx
  rw [e,sub_self,norm_zero] at h
  exact (not_lt_of_ge h) (lt_min hx.1 (sub_pos.mpr hx.2))

noncomputable def majorant (C : ℝ) (x : ℝ) : ℝ :=
    C+C*(x^(-1/2:ℝ)+(1-x)^(-1/2:ℝ))

lemma majorant_integrable (C : ℝ) :
    Integrable (majorant C) (volume.restrict (Ioo 0 1)) := by
  have h : IntervalIntegrable (fun x : ℝ => x^(-1/2:ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' : IntervalIntegrable (fun x : ℝ => (1-x)^(-1/2:ℝ)) volume 0 1 := by
    simpa only [sub_self, sub_zero, Function.comp_def] using (h.comp_sub_left 1).symm
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (integrable_const C).add ((h.1.add h'.1).const_mul C)

lemma ray_dominates {b : ℕ → ℂ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ t : ℂ, ‖t‖ ≤ 1 → t ≠ 1 →
      ‖traceValue b t‖ ≤ C+C/Real.sqrt ‖1-t‖)
    {r x : ℝ} (hr : r ∈ Icc (1/2:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖traceValue b (ray r x)‖ ≤ majorant C x := by
  have hdisk := ray_in_disk hr hx
  have h := hbound _ hdisk.1 hdisk.2
  have hdist := ray_distance hr.1 hx
  have hpos : 0 < 1-x := sub_pos.mpr hx.2
  have hbound' : (Real.sqrt ‖1-ray r x‖)⁻¹ ≤ x^(-1/2:ℝ)+(1-x)^(-1/2:ℝ) := by
    have left (y : ℝ) (hy : 0 < y) (ht : y ≤ ‖1-ray r x‖) :
        (Real.sqrt ‖1-ray r x‖)⁻¹ ≤ y^(-1/2:ℝ) := by
      rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
      simpa only [one_div] using one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr hy) (Real.sqrt_le_sqrt ht)
    by_cases h : x ≤ 1-x
    · rw [min_eq_left h] at hdist
      exact (left x hx.1 hdist).trans (le_add_of_nonneg_right (Real.rpow_nonneg hpos.le _))
    · rw [min_eq_right (le_of_not_ge h)] at hdist
      exact (left (1-x) hpos hdist).trans (le_add_of_nonneg_left (Real.rpow_nonneg hx.1.le _))
  exact h.trans (by rw [majorant, div_eq_mul_inv]; gcongr)

lemma continuous_radial {b : ℕ → ℂ} (hb : hasOrbitSeries b) {r : ℝ}
    (hr : r ∈ Icc (1/2:ℝ) 1) :
    ContinuousOn (fun x => traceValue b (ray r x)) (Ioo 0 1) := by
  intro x hx
  have hh := ray_in_disk hr hx
  have hc : Continuous (ray r) := continuous_const.mul continuous_phase
  exact ((trace_continuous hb hh.1 hh.2).comp hc.continuousAt).continuousWithinAt

lemma trace_exists (b : ℕ → ℂ) (hb : hasOrbitSeries b) :
    ∃ g : ℝ → ℂ, Integrable g ∧ ∀ n : ℕ, 0 < n → (𝓕 g) (n:ℝ) = (n:ℂ)*b n-1 := by
  obtain ⟨C,hC,hbound⟩ := boundary_estimate hb
  let f : ℝ → ℝ → ℂ := fun r x => traceValue b (ray r x)
  let s := Ioo (0:ℝ) 1
  let μ : Measure ℝ := volume.restrict s
  let g : ℝ → ℂ := s.indicator (f 1)
  have hR₁ : (1:ℝ) ∈ Icc (1/2:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hdom {r : ℝ} (hr : r ∈ Icc (1/2:ℝ) 1) :
      ∀ᵐ x ∂μ, ‖f r x‖ ≤ majorant C x :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hx => ray_dominates hC hbound hr hx)
  have hmajor : Integrable (majorant C) μ := majorant_integrable C
  have hmeas {r : ℝ} (hr : r ∈ Icc (1/2:ℝ) 1) :
      AEStronglyMeasurable (f r) μ :=
    (continuous_radial hb hr).aestronglyMeasurable measurableSet_Ioo
  refine ⟨g,(integrable_indicator_iff measurableSet_Ioo).2 (hmajor.mono' (hmeas hR₁) (hdom hR₁)), ?_⟩
  intro n hn
  let L := 𝓝[<] (1:ℝ)
  let F : ℝ → ℝ → ℂ := fun r x => kernel n x * f r x
  have hrad : ∀ᶠ r in L, r ∈ Ioo (1/2:ℝ) 1 := by
    exact Ioo_mem_nhdsLT (by norm_num)
  have hFm : ∀ᶠ r in L, AEStronglyMeasurable (F r) μ :=
    hrad.mono (fun r hr => (continuous_kernel n).aestronglyMeasurable.mul
      (hmeas (Ioo_subset_Icc_self hr)))
  have hFb : ∀ᶠ r in L, ∀ᵐ x ∂μ, ‖F r x‖ ≤ majorant C x := hrad.mono
    (fun r hr => (hdom (Ioo_subset_Icc_self hr)).mono fun x hx => by
      simpa [F, norm_mul, norm_kernel] using hx)
  have hFl : ∀ᵐ x ∂μ, Tendsto (fun r => F r x) L (𝓝 (F 1 x)) := by
    apply (ae_restrict_mem measurableSet_Ioo).mono
    intro x hx
    have h := ray_in_disk hR₁ hx
    have hc : Continuous (fun r : ℝ => ray r x) := continuous_ofReal.mul continuous_const
    have hl : Tendsto (fun r => f r x) L (𝓝 (f 1 x)) :=
      ((trace_continuous hb h.1 h.2).tendsto.comp hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact hl.const_mul _
  have hlim := tendsto_integral_filter_of_dominated_convergence (majorant C) hFm hFb hmajor hFl
  let c : ℂ := (n:ℂ)*adjusted b n
  have hcoef : ∀ᶠ r in L, (∫ x, F r x ∂μ) = (r:ℂ)^n*c := by
    filter_upwards [hrad] with r hr
    have hd : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ (traceValue b) z := by
      intro z hz
      have h1 : z ≠ 1 := fun e => by rw [e,norm_one] at hz; exact (lt_irrefl _ hz)
      unfold traceValue
      exact differentiableAt_id.mul (remainder_analytic_disk hb hz.le h1).deriv.differentiableAt
    have hr₀ : 0 < r := (show (0:ℝ)<1/2 by norm_num).trans hr.1
    have h := radial_coefficient hd (trace_series hb) hr₀ hr.2 n
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
    exact h
  have hC_lim : Tendsto (fun r : ℝ => (r:ℂ)^n*c) L (𝓝 c) := by
    have hcont : Continuous (fun r : ℝ => (r:ℂ)^n*c) := by fun_prop
    have h : Tendsto (fun r : ℝ => (r:ℂ)^n*c) (𝓝 (1:ℝ)) (𝓝 (((1:ℝ):ℂ)^n*c)) :=
      hcont.continuousAt
    simp only [ofReal_one, one_pow, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hval : (∫ x, F 1 x ∂μ) = c := tendsto_nhds_unique hlim (hC_lim.congr' (hcoef.mono (fun _ e => e.symm)))
  have hcn : c = (n:ℂ)*b n-1 := by
    have hnn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    dsimp [c, adjusted]
    rw [mul_sub, mul_inv_cancel₀ hnn]
  rw [← hcn, ← hval, Real.fourier_real_eq_integral_exp_smul]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ Ioo (0:ℝ) 1 <;> simp [F, g, s, hx, kernel, smul_eq_mul]

end A351510H2

theorem OMA.solution : OMA.R_oeis_a351510_R1.H2 := by
  exact A351510H2.trace_exists
