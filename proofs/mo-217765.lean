import OMAStatements.S_mo_217765
import Mathlib
open OMA.S_mo_217765
open Real
private def good (a : ℂ) := 0 < ‖a‖ + a.re
private lemma ok {a : ℂ} (h : 0 < a.re ∨ a.im ≠ 0) : good a := by
  unfold good
  rcases h with h|h
  · linarith [norm_nonneg a]
  · have e := Complex.sq_norm a
    rw [Complex.normSq_apply] at e
    nlinarith [sq_pos_of_ne_zero h, norm_nonneg a, abs_le.mp (Complex.abs_re_le_norm a)]
private lemma parts (m : ℂ) (x : ℝ) : (rad m x).re = 1-m.re * sin x^2 ∧ (rad m x).im = -m.im * sin x^2 := by simp only [rad,Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.one_im,Complex.mul_im]; constructor <;> ring
private lemma sinBound (x : ℝ) : sin x^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (cos x)]
private lemma regular {m : ℂ} (hm : m.im ≠ 0 ∨ m.re < 1) (x : ℝ) : good (rad m x) := by
  apply ok
  rw [(parts m x).1, (parts m x).2]
  rcases hm with h|h
  · by_cases hs : sin x=0
    · left; simp [hs]
    · right; exact mul_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero _ hs)
  · left; by_cases hs : sin x=0
    · simp [hs]
    · linarith [mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hs), sinBound x]
private lemma nz {a : ℂ} (h : good a) : ‖a‖ ≠ 0 := by intro e; have := norm_eq_zero.mp e; subst a; simpa [good] using h
private lemma apos {a : ℂ} (h : good a) : 0 < amp a := Real.sqrt_pos.2 (by unfold good at h; linarith)
private lemma cont {m : ℂ} (h : ∀ x, good (rad m x)) : Continuous (fun x => R (rad m x)) ∧ Continuous (fun x => J (rad m x)) := by
  have c : Continuous (rad m) := by unfold rad; fun_prop
  have d : Continuous (fun x => amp (rad m x)) := by unfold amp; fun_prop
  constructor
  · exact d.div c.norm (fun x => nz (h x))
  · exact (Complex.continuous_im.comp c).neg.div ((continuous_const.mul d).mul c.norm) (fun x => by have := apos (h x); have := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (nz (h x))); positivity)
private lemma posint {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ x, 0 < f x) : 0 < ∫ x in 0..π/2, f x := by
  apply intervalIntegral.integral_pos (by positivity) hc.continuousOn (fun x _ => (h x).le)
  exact ⟨0, ⟨le_rfl, by positivity⟩, h 0⟩
private lemma rePos {m : ℂ} (hm : m.im ≠ 0 ∨ m.re < 1) : 0 < (leg m).re := by
  apply posint (cont (regular hm)).1
  intro x; exact div_pos (apos (regular hm x)) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (nz (regular hm x))))
private lemma cross {a b : ℂ} (ha : good a) (hb : good b) (hc : 0 < a.re * |b.im| + b.re * |a.im| ∨ a.im*b.im=0) : 0 < R a * R b + J a * J b := by
  have pa := apos ha; have pb := apos hb
  have na := lt_of_le_of_ne (norm_nonneg a) (Ne.symm (nz ha)); have nb := lt_of_le_of_ne (norm_nonneg b) (Ne.symm (nz hb))
  have ea : (amp a)^2 = (‖a‖+a.re)/2 := Real.sq_sqrt (by unfold good at ha; linarith)
  have eb : (amp b)^2 = (‖b‖+b.re)/2 := Real.sq_sqrt (by unfold good at hb; linarith)
  have sa := Complex.sq_norm a; have sb := Complex.sq_norm b
  rw [Complex.normSq_apply] at sa sb
  have claim : 0 < (‖a‖+a.re)*(‖b‖+b.re) + a.im*b.im := by
    rcases hc with h|h
    · have ca : (‖a‖+a.re)^2 - |a.im|^2 = 2*a.re*(‖a‖+a.re) := by rw [sq_abs]; nlinarith
      have cb : (‖b‖+b.re)^2 - |b.im|^2 = 2*b.re*(‖b‖+b.re) := by rw [sq_abs]; nlinarith
      let p := ‖a‖+a.re; let q := ‖b‖+b.re; let u := |a.im|; let v := |b.im|
      change p^2-u^2 = 2*a.re*p at ca; change q^2-v^2 = 2*b.re*q at cb
      have e : (p*q-u*v)*(p*v+q*u) = 2*p*q*(a.re*v+b.re*u) := by linear_combination q*v*ca + p*u*cb
      have hp : 0<p := ha; have hq : 0<q := hb
      have : 0 < (p*q-u*v)*(p*v+q*u) := e ▸ (mul_pos (mul_pos (by positivity) hq) h)
      have t : 0 < p*q-u*v := pos_of_mul_pos_left this (by dsimp [u,v]; positivity)
      change 0 < p*q+a.im*b.im
      have L := neg_abs_le (a.im*b.im); rw [abs_mul] at L; dsimp [u,v] at t; linarith
    · rw [h, add_zero]; exact mul_pos ha hb
  unfold R J
  field_simp [ne_of_gt pa, ne_of_gt pb, ne_of_gt na, ne_of_gt nb]
  nlinarith [show 4*(amp a)^2*(amp b)^2=(‖a‖+a.re)*(‖b‖+b.re) by rw [ea,eb]; ring]
private lemma integrate (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) (a b : ℝ) (h : ∀ x, 0 < a*f x + b*g x) : 0 < a*(∫ x in 0..π/2, f x)+b*(∫ x in 0..π/2, g x) := by
  have L : 0 < ∫ x in 0..π/2, a*f x + b*g x := posint ((continuous_const.mul cf).add (continuous_const.mul cg)) h
  rw [intervalIntegral.integral_add (f := fun x => a*f x) (g := fun x => b*g x) ((continuous_const.mul cf).intervalIntegrable _ _) ((continuous_const.mul cg).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at L
  exact L
private lemma dotleg {m : ℂ} (hm : m.im ≠ 0) : 0 < (leg m).re*(leg (1-m)).re + (leg m).im*(leg (1-m)).im := by
  have hn : (1-m).im ≠ 0 := by simpa using hm
  have A := regular (Or.inl hm); have B := regular (Or.inl hn)
  have C := cont A; have D := cont B
  have point (x y : ℝ) : 0 < R (rad m x)*R (rad (1-m) y) + J (rad m x)*J (rad (1-m) y) := by
    apply cross (A x) (B y)
    simp only [(parts _ _).1, (parts _ _).2, Complex.sub_im, Complex.one_im, Complex.sub_re, Complex.one_re, zero_sub, neg_neg, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (sin x)),abs_of_nonneg (sq_nonneg (sin y))]
    by_cases h : sin x = 0
    · right; simp [h]
    · left
      have : 0 < |m.im| * (sin x^2 + sin y^2 * (1-sin x^2)) := by have := sq_pos_of_ne_zero h; have := mul_nonneg (sq_nonneg (sin y)) (sub_nonneg.mpr (sinBound x)); exact mul_pos (abs_pos.mpr hm) (by linarith)
      linarith only [this]
  have inner (x : ℝ) : 0 < R (rad m x)*(leg (1-m)).re + J (rad m x)*(leg (1-m)).im := integrate _ _ D.1 D.2 _ _ (point x)
  have outer := integrate _ _ C.1 C.2 (leg (1-m)).re (leg (1-m)).im (fun x => by simpa only [mul_comm] using inner x)
  change 0 < (leg (1-m)).re * (leg m).re + (leg (1-m)).im * (leg m).im at outer
  linarith only [outer]
private lemma realleg (r : ℝ) : (leg (r:ℂ)).im = 0 := by simp [leg,J, (parts _ _).2]
theorem OMA.solution : type_of% @OMA.S_mo_217765.main := by
  intro k hk hp hn
  let m := k^2
  have n : ‖m‖ = 1 := by simp [m, norm_pow,hk]
  have ne : m ≠ 1 := by intro h; change k^2=1 at h; rcases sq_eq_one_iff.mp h with h|h <;> contradiction
  have dot : 0 < (K m).re*(K (1-m)).re + (K m).im*(K (1-m)).im := by
    by_cases h : m.im = 0
    · have s := Complex.sq_norm m; rw [n,Complex.normSq_apply,h] at s
      have mr : m.re ≠ 1 := by intro t; apply ne; apply Complex.ext <;> simp [t,h]
      have t : m.re^2=1 := by nlinarith
      have e : m = -1 := Complex.ext (by simpa using (sq_eq_one_iff.mp t).resolve_left mr) (by simp [h])
      have i1 : (leg (-1)).im=0 := by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using realleg (-1)
      have i2 : (leg (1/2)).im=0 := by simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using realleg (1/2)
      have p1 : 0 < (leg (-1)).re := rePos (Or.inr (by norm_num))
      have p2 : 0 < (leg (1/2)).re := rePos (Or.inr (by norm_num [Complex.div_re]))
      rw [e]; norm_num [K,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.div_im,i1,i2]; positivity
    · have h' : (1-m).im ≠ 0 := by simpa using h
      simpa [K,h,h'] using dotleg h
  have kn : K m ≠ 0 := by intro e; simp [e] at dot
  rw [nome,Complex.norm_exp,Real.exp_lt_one_iff,Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  apply mul_neg_of_neg_of_pos (by linarith [Real.pi_pos])
  rw [Complex.div_re, ← add_div]; apply div_pos _ (Complex.normSq_pos.mpr kn); linarith only [dot]
