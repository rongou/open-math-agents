import OMAStatements.S_mo_200408

open Complex MeasureTheory
open OMA.S_mo_200408

namespace OMA.Mo200408

noncomputable section

private abbrev period : ℝ := 2 * Real.pi

private def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

private lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  simp only [rot, ofReal_add, add_mul, Complex.exp_add]

private lemma rot_period (k : ℤ) : rot ((k : ℝ) * period) = 1 := by
  unfold rot
  push_cast
  rw [show (k : ℂ) * (2 * (Real.pi : ℂ)) * I =
      (k : ℂ) * (2 * (Real.pi : ℂ) * I) by ring, Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I, one_zpow]

private def wave (k : ℤ) (t : ℝ) : ℂ := rot (2 * (k : ℝ) * t)

private lemma wave_add (j k : ℤ) (t : ℝ) :
    wave (j + k) t = wave j t * wave k t := by
  unfold wave
  rw [← rot_add]
  push_cast
  congr 1
  ring

private lemma wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave, rot]

private lemma wave_end (k : ℤ) : wave k period = wave k 0 := by
  have hh : 2 * (k : ℝ) * period = ((2 * k : ℤ) : ℝ) * period := by push_cast; ring
  rw [wave, hh, rot_period]
  simp [wave, rot]

private lemma wave_reflect (k : ℤ) (t : ℝ) : wave k (period - t) = wave (-k) t := by
  have hh : 2 * (k : ℝ) * (period - t) =
      ((2 * k : ℤ) : ℝ) * period + 2 * ((-k : ℤ) : ℝ) * t := by push_cast; ring
  unfold wave
  rw [hh, rot_add, rot_period, one_mul]

private lemma wave_trig (t : ℝ) :
    wave 1 t = (Real.cos (2*t) : ℂ) + (Real.sin (2*t) : ℂ) * I ∧
    wave (-1) t = (Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ) * I := by
  constructor
  · rw [wave, Int.cast_one, mul_one, rot, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · rw [wave, show 2 * ((-1 : ℤ) : ℝ) * t = -(2*t) by push_cast; ring, rot,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, ofReal_neg, neg_mul, sub_eq_add_neg]

private lemma wave_deriv (k : ℤ) (t : ℝ) :
    HasDerivAt (wave k) (wave k t * (2 * (k : ℂ) * I)) t := by
  have h := ((((hasDerivAt_id t).const_mul (2 * (k : ℝ))).ofReal_comp).mul_const I).cexp
  unfold wave rot
  simpa using h

private lemma wave_cont (k : ℤ) : Continuous (wave k) :=
  continuous_iff_continuousAt.mpr fun t => (wave_deriv k t).continuousAt

private def radicand (q t : ℝ) := 1 + q^2 - 2*q*Real.cos (2*t)

private def speed (q t : ℝ) := Real.sqrt (radicand q t)

private lemma radicand_pos {q : ℝ} (hq : |q| < 1) (t : ℝ) : 0 < radicand q t := by
  have h := abs_lt.mp hq
  unfold radicand
  rcases le_or_gt 0 q with hp | hn
  · have hh := mul_nonneg hp (sub_nonneg.mpr (Real.cos_le_one (2*t)))
    nlinarith [sq_pos_of_pos (sub_pos.mpr h.2)]
  · have hh' := mul_nonneg (neg_nonneg.mpr hn.le) (show 0 ≤ 1 + Real.cos (2*t) by
      linarith [Real.neg_one_le_cos (2*t)])
    nlinarith [sq_pos_of_pos (show 0 < 1+q by linarith [h.1])]

private lemma speed_pos {q : ℝ} (hq : |q| < 1) (t : ℝ) : 0 < speed q t :=
  Real.sqrt_pos.2 (radicand_pos hq t)

private lemma speed_cont (q : ℝ) : Continuous (speed q) := by
  unfold speed radicand
  fun_prop

private lemma speed_reflect (q t : ℝ) : speed q (period - t) = speed q t := by
  have hcos : Real.cos (2 * period) = 1 := by
    rw [show 2 * period = period + period by ring, Real.cos_add]
    simp
  have hsin : Real.sin (2 * period) = 0 := by
    rw [show 2 * period = period + period by ring, Real.sin_add]
    simp
  simp only [speed, radicand, mul_sub, Real.cos_sub, hcos, hsin, one_mul, zero_mul, add_zero]

private def moment (q : ℝ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..period, wave k t * (speed q t : ℂ)

private lemma moment_neg (q : ℝ) (k : ℤ) : moment q (-k) = moment q k := by
  simpa only [moment, wave_reflect, speed_reflect, sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := period)
      (fun t => wave k t * (speed q t : ℂ)) period)

private lemma moment_zero_ne {q : ℝ} (hq : |q| < 1) : moment q 0 ≠ 0 := by
  have hp : (0 : ℝ) < period := by positivity
  have hpos : 0 < ∫ t in (0 : ℝ)..period, speed q t :=
    intervalIntegral.integral_pos hp (speed_cont q).continuousOn
      (fun t _ => (speed_pos hq t).le) ⟨0, ⟨le_rfl, hp.le⟩, speed_pos hq 0⟩
  simpa only [moment, wave_zero, one_mul, intervalIntegral.integral_ofReal, ofReal_ne_zero]
    using hpos.ne'

private lemma radicand_deriv (q t : ℝ) :
    HasDerivAt (radicand q) (4*q*Real.sin (2*t)) t := by
  have hh := (((Real.hasDerivAt_cos (2*t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul
      (2*q)).const_sub (1+q^2)
  convert hh using 1 <;> first | rfl | ring

private lemma speed_cube_deriv {q : ℝ} (hq : |q| < 1) (t : ℝ) :
    HasDerivAt (fun x => speed q x ^ 3) (6*q*Real.sin (2*t)*speed q t) t := by
  have hs := speed_pos hq t
  have hh := ((radicand_deriv q t).sqrt (radicand_pos hq t).ne').pow 3
  change HasDerivAt (fun x => speed q x ^ 3)
    (3 * speed q t ^ 2 * (4*q*Real.sin (2*t) / (2 * speed q t))) t at hh
  convert hh using 1
  field_simp [hs.ne']
  ring

private lemma integrand_deriv {q : ℝ} (hq : |q| < 1) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun x => wave k x * (speed q x : ℂ)^3)
      (((I * (2 * (k : ℂ) * (1+(q : ℂ)^2))) * (wave k t * (speed q t : ℂ)) +
        (-(I * (q : ℂ) * (2 * (k : ℂ) + 3))) * (wave (k+1) t * (speed q t : ℂ))) +
        (-(I * (q : ℂ) * (2 * (k : ℂ) - 3))) * (wave (k-1) t * (speed q t : ℂ))) t := by
  have hh' : HasDerivAt (fun x => (speed q x : ℂ)^3)
      (6*(q : ℂ)*(Real.sin (2*t) : ℂ)*(speed q t : ℂ)) t := by
    exact_mod_cast (speed_cube_deriv hq t).ofReal_comp
  have hh := (wave_deriv k t).mul hh'
  convert hh using 1 <;> try rfl
  have hs : (speed q t : ℂ)^2 = (radicand q t : ℂ) := by
    exact_mod_cast Real.sq_sqrt (radicand_pos hq t).le
  have htr := wave_trig t
  rw [sub_eq_add_neg k 1, wave_add, wave_add, htr.1, htr.2,
    show (speed q t : ℂ)^3 = (speed q t : ℂ)^2 * (speed q t : ℂ) by ring, hs, radicand]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

-- The integral of the derivative of the wave times the cubed speed vanishes over one period.
private lemma moment_recurrence {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    (q : ℂ) * (2 * (n : ℂ) + 5) * moment q (↑(n+2)) -
    (2 * (n : ℂ) + 2) * (1 + (q : ℂ)^2) * moment q (↑(n+1)) +
    (q : ℂ) * (2 * (n : ℂ) - 1) * moment q (↑n) = 0 := by
  let k : ℤ := (n : ℤ) + 1
  let f (j : ℤ) (t : ℝ) : ℂ := wave j t * (speed q t : ℂ)
  have hc (j : ℤ) : Continuous (f j) :=
    (wave_cont j).mul (Complex.continuous_ofReal.comp (speed_cont q))
  let a := I * (2 * (k : ℂ) * (1+(q : ℂ)^2))
  let b := -(I * (q : ℂ) * (2 * (k : ℂ) + 3))
  let c := -(I * (q : ℂ) * (2 * (k : ℂ) - 3))
  have ha : Continuous (fun t => a * f k t) := continuous_const.mul (hc k)
  have hb : Continuous (fun t => b * f (k+1) t) := continuous_const.mul (hc (k+1))
  have hc' : Continuous (fun t => c * f (k-1) t) := continuous_const.mul (hc (k-1))
  have hab : Continuous (fun t => a * f k t + b * f (k+1) t) := ha.add hb
  have habc : Continuous (fun t => (a * f k t + b * f (k+1) t) + c * f (k-1) t) := hab.add hc'
  have hi : (∫ t in (0 : ℝ)..period, (a*f k t + b*f (k+1) t) + c*f (k-1) t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => integrand_deriv hq k t)
      (habc.intervalIntegrable _ _)]
    rw [wave_end, ← sub_zero period, speed_reflect, sub_self]
  rw [intervalIntegral.integral_add (hab.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  change a * moment q k + b * moment q (k+1) + c * moment q (k-1) = 0 at hi
  have hh : k - 1 = (n : ℤ) := by dsimp [k]; omega
  have hh' : k + 1 = (↑(n+2) : ℤ) := by dsimp [k]; omega
  have hk : k = (↑(n+1) : ℤ) := by simp [k]
  dsimp only [a,b,c] at hi
  rw [hh, hh', hk] at hi
  push_cast at hi ⊢
  apply (mul_left_cancel₀ I_ne_zero)
  rw [mul_zero]
  linear_combination -hi


-- Applying the shift minus a base twice eliminates the term at that base.
private lemma exp_affine_unique {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (base : ι → ℂ) {b : ℂ} (hb : b ≠ 0) (hd : ∀ i ∈ s, base i ≠ b)
    (a c : ι → ℂ) (A B : ℂ)
    (he : ∀ n : ℕ, (A * n + B) * b^n =
      ∑ i ∈ s, (a i * n + c i) * (base i)^n) :
    A = 0 ∧ B = 0 := by
  induction s using Finset.induction_on generalizing a c A B with
  | empty =>
    have h0 := he 0
    have h1 := he 1
    simp at h0 h1
    exact ⟨by simpa [h0, hb] using h1, h0⟩
  | @insert x s hx ih =>
    let d := base x
    have hd' : b - d ≠ 0 := sub_ne_zero.mpr (Ne.symm (hd x (Finset.mem_insert_self _ _)))
    have shift (U V y : ℂ) (n : ℕ) :
        (U * (↑(n+2) : ℂ) + V) * y^(n+2) -
            2*d*((U * (↑(n+1) : ℂ) + V) * y^(n+1)) +
            d^2*((U * (n : ℂ) + V) * y^n) =
        (U*(y-d)^2*n + (V*(y-d)^2 + 2*y*(y-d)*U))*y^n := by
      push_cast
      simp only [pow_succ]
      ring
    have hnew (n : ℕ) :
        (A*(b-d)^2*n + (B*(b-d)^2 + 2*b*(b-d)*A))*b^n =
          ∑ i ∈ s, (a i*(base i-d)^2*n +
            (c i*(base i-d)^2 + 2*base i*(base i-d)*a i))*(base i)^n := by
      rw [← shift A B b]
      simp_rw [← shift]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hstep (j : ℕ) :
          (A * j + B) * b^j =
            (a x * j + c x) * d^j + ∑ i ∈ s, (a i*j+c i)*(base i)^j := by
        simpa only [Finset.sum_insert hx, d] using he j
      rw [hstep (n+2), hstep (n+1), hstep n]
      have hz := shift (a x) (c x) d n
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
        add_zero] at hz
      linear_combination hz
    obtain ⟨hA, hB⟩ := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      _ _ _ _ hnew
    have hAz : A = 0 := (mul_eq_zero.mp hA).resolve_right (pow_ne_zero _ hd')
    refine ⟨hAz, ?_⟩
    rw [hAz, mul_zero, add_zero] at hB
    exact (mul_eq_zero.mp hB).resolve_right (pow_ne_zero _ hd')

private lemma exp_group {ι : Type*} [Fintype ι] (base weight : ι → ℂ)
    (hne : ∀ i, base i ≠ 0) :
    ∃ (s : Finset ℂ) (w : ℂ → ℂ), (∀ x ∈ s, x ≠ 0 ∧ w x ≠ 0) ∧
      ∀ n : ℕ, (∑ i, weight i * (base i)^n) = ∑ x ∈ s, w x * x^n := by
  classical
  let t := Finset.univ.image base
  let w (x : ℂ) := ∑ i ∈ Finset.univ.filter (fun i => base i = x), weight i
  let s := t.filter (fun x => w x ≠ 0)
  refine ⟨s,w,?_,?_⟩
  · intro x hx
    have hh := Finset.mem_filter.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh.1
    exact ⟨hne i, hh.2⟩
  · intro n
    rw [Finset.sum_subset (Finset.filter_subset _ _)
      (fun x hx hxs => mul_eq_zero_of_left (by
        by_contra hn
        exact hxs (Finset.mem_filter.mpr ⟨hx, hn⟩)) _)]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := t) (g := base)
      (fun i hi => Finset.mem_image_of_mem base hi) (fun i => weight i * (base i)^n)]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold w
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]

set_option maxHeartbeats 800000 in
private lemma exp_recurrence_impossible (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (m : ℕ → ℂ) (hm : m 0 ≠ 0)
    (recur : ∀ n : ℕ, q * (2*(n : ℂ)+5)*m (n+2) -
      (2*(n : ℂ)+2)*(1+q^2)*m (n+1) + q*(2*(n : ℂ)-1)*m n = 0)
    (s : Finset ℂ) (w : ℂ → ℂ) (hs : ∀ x ∈ s, x ≠ 0 ∧ w x ≠ 0)
    (he : ∀ n : ℕ, (1+(q^2)^n)*m n = ∑ x ∈ s, w x * x^n) : False := by
  classical
  let r := q^2
  have hr : ‖r‖ < 1 := by rw [show r = q^2 by rfl, norm_pow]; nlinarith [norm_nonneg q]
  have hns : s.Nonempty := by
    by_contra hh
    have hh' := he 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hh] at hh'
    norm_num at hh'
    exact hm hh'
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun z => ‖z‖) hns
  obtain ⟨hx0, hw0⟩ := hs x hx
  let S := s ×ˢ (Finset.univ : Finset (Fin 3))
  let base (i : ℂ × Fin 3) : ℂ := r^(i.2 : ℕ) * i.1
  let idx : ℂ × Fin 3 := (x, 0)
  have hi : idx ∈ S := Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
  have hbase : base idx = x := by simp [base, idx]
  have hsep : ∀ i ∈ S.erase idx, base i ≠ x := by
    rintro ⟨y,j⟩ hi' hh
    have hy := (Finset.mem_product.mp (Finset.mem_erase.mp hi').2).1
    by_cases hj : j = 0
    · subst j
      simp [base] at hh
      subst y
      exact (Finset.mem_erase.mp hi').1 rfl
    · have hje : 0 < (j : ℕ) := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hj (Fin.ext hz)
      have hn : ‖r‖^(j : ℕ) < 1 :=
        pow_lt_one₀ (norm_nonneg r) hr (Nat.ne_of_gt hje)
      have hypos := norm_pos_iff.mpr (hs y hy).1
      have hh' := congrArg norm hh
      simp only [base, norm_mul, norm_pow] at hh'
      exact (not_lt_of_ge (hmax y hy)) (by nlinarith)
  -- Clearing the three moment factors introduces the bases y, r*y, and r^2*y.
  let u (j : Fin 3) : ℂ := ![1, 1+r, r] j
  let v (j : Fin 3) : ℂ := ![1, 1+r^2, r^2] j
  let z (j : Fin 3) : ℂ := ![1, r+r^2, r^3] j
  let a (i : ℂ × Fin 3) : ℂ :=
    w i.1 * (2*q*i.1^2*u i.2 - 2*(1+r)*i.1*v i.2 + 2*q*z i.2)
  let c (i : ℂ × Fin 3) : ℂ :=
    w i.1 * (5*q*i.1^2*u i.2 - 2*(1+r)*i.1*v i.2 - q*z i.2)
  have hsum (n : ℕ) : ∑ i ∈ S, (a i*n+c i)*(base i)^n = 0 := by
    calc
      _ = ∑ y ∈ s, (
          q*(2*(n : ℂ)+5)*(1+r^n)*(1+r^(n+1))*(w y*y^(n+2)) -
          (2*(n : ℂ)+2)*(1+r)*(1+r^n)*(1+r^(n+2))*(w y*y^(n+1)) +
          q*(2*(n : ℂ)-1)*(1+r^(n+1))*(1+r^(n+2))*(w y*y^n)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Fin.sum_univ_three]
        simp [a, c, base, u, v, z, mul_pow, pow_succ]
        ring
      _ = (1+r^n)*(1+r^(n+1))*(1+r^(n+2)) *
          (q*(2*(n : ℂ)+5)*m (n+2) -
            (2*(n : ℂ)+2)*(1+r)*m (n+1) + q*(2*(n : ℂ)-1)*m n) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [← he (n+2), ← he (n+1), ← he n]
        ring
      _ = 0 := by rw [recur n, mul_zero]
  have htest (n : ℕ) : ((-a idx)*n+(-c idx))*x^n =
      ∑ i ∈ S.erase idx, (a i*n+c i)*(base i)^n := by
    have hh := Finset.sum_erase_add S (fun i => (a i*n+c i)*(base i)^n) hi
    rw [hsum n, hbase] at hh
    linear_combination -hh
  obtain ⟨ha,hc⟩ := exp_affine_unique (S.erase idx) base hx0 hsep a c _ _ htest
  have ha' : 2*q*x^2 - 2*(1+r)*x + 2*q = 0 := by
    have hh : a idx = 0 := neg_eq_zero.mp ha
    simpa [a,idx,u,v,z,hw0] using hh
  have hc' : 5*q*x^2 - 2*(1+r)*x - q = 0 := by
    have hh : c idx = 0 := neg_eq_zero.mp hc
    simpa [c,idx,u,v,z,hw0] using hh
  have hx2 : x^2 = 1 := by
    have hh : (3*q)*(x^2-1) = 0 := by linear_combination hc' - ha'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by simp [hq0]))
  have hf : (x-1)*(x+1) = 0 := by linear_combination hx2
  rcases mul_eq_zero.mp hf with h | h
  · have hh := sub_eq_zero.mp h
    rw [hh] at ha'
    have hqq : (q-1)^2 = 0 := by dsimp [r] at ha'; linear_combination -(1/2 : ℂ) * ha'
    have heq : q = 1 := sub_eq_zero.mp ((mul_self_eq_zero.mp (by simpa only [pow_two] using hqq)))
    simp [heq] at hq
  · have hh : x = -1 := eq_neg_of_add_eq_zero_left h
    rw [hh] at ha'
    have hqq : (q+1)^2 = 0 := by dsimp [r] at ha'; linear_combination (1/2 : ℂ) * ha'
    have heq : q = -1 := eq_neg_of_add_eq_zero_left ((mul_self_eq_zero.mp (by simpa only [pow_two] using hqq)))
    simp [heq] at hq


private lemma ellipse_deriv (z₀ u : ℂ) (a b t : ℝ) :
    HasDerivAt (ellipsePath z₀ u a b)
      (u * (((-(a * Real.sin t)) : ℝ) + ((b * Real.cos t : ℝ) : ℂ) * I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((a * Real.cos s : ℝ) : ℂ)) ((-(a * Real.sin t) : ℝ) : ℂ) t := by
    have := ((Real.hasDerivAt_cos t).const_mul a).ofReal_comp
    simpa [mul_neg] using this
  have h2 : HasDerivAt (fun s : ℝ => ((b * Real.sin s : ℝ) : ℂ)) ((b * Real.cos t : ℝ) : ℂ) t :=
    ((Real.hasDerivAt_sin t).const_mul b).ofReal_comp
  exact ((h1.add (h2.mul_const I)).const_mul u).const_add z₀

private lemma ellipse_norm_deriv (z₀ u : ℂ) (a b t : ℝ) (hu : ‖u‖ = 1) :
    ‖deriv (ellipsePath z₀ u a b) t‖ =
      Real.sqrt ((a * Real.sin t)^2 + (b * Real.cos t)^2) := by
  rw [(ellipse_deriv z₀ u a b t).deriv, norm_mul, hu, one_mul, Complex.norm_add_mul_I, neg_sq]

private lemma normalized_speed (z₀ u : ℂ) (hu : ‖u‖ = 1)
    (A q t : ℝ) (hA : 0 < A) :
    ‖deriv (ellipsePath z₀ u (A*(1+q)) (A*(1-q))) t‖ = A * speed q t := by
  rw [ellipse_norm_deriv _ _ _ _ _ hu, speed]
  have hid : (A*(1+q)*Real.sin t)^2 + (A*(1-q)*Real.cos t)^2 = A^2 * radicand q t := by
    simp only [mul_pow]
    rw [radicand, Real.cos_two_mul, show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by
      linarith [Real.sin_sq_add_cos_sq t]]
    ring
  rw [hid, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]

private lemma rot_trig (t : ℝ) :
    rot t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
  rw [rot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma normalized_path (z₀ u : ℂ) (A q t : ℝ) :
    ellipsePath z₀ u (A*(1+q)) (A*(1-q)) t =
      z₀ + (u * (A : ℂ)) * (rot t + (q : ℂ)*rot (-t)) := by
  rw [ellipsePath, rot_trig, rot_trig, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma wave_nat (n : ℕ) (t : ℝ) : wave (n : ℤ) t = (wave 1 t)^n := by
  induction n with
  | zero => simp [wave_zero]
  | succ n ih => rw [Nat.cast_succ, wave_add, ih, pow_succ]

private lemma wave_neg_nat (n : ℕ) (t : ℝ) : wave (-(n : ℤ)) t = (wave (-1) t)^n := by
  induction n with
  | zero => simp [wave_zero]
  | succ n ih => rw [Nat.cast_succ, neg_add, wave_add, ih, pow_succ]

private def pairPoly (p : Polynomial ℂ) (r : ℂ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.C 2
  | 1 => p
  | n+2 => p * pairPoly p r (n+1) - Polynomial.C r * pairPoly p r n

private lemma pairPoly_eval (p : Polynomial ℂ) (r x b c : ℂ)
    (hs : p.eval x = b+c) (hp : b*c = r) (n : ℕ) :
    (pairPoly p r n).eval x = b^n + c^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [pairPoly]
  | one => simpa [pairPoly] using hs
  | more n h0 h1 =>
    simp only [pairPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hs, h0, h1]
    rw [← hp]
    simp only [pow_succ]
    ring

private lemma product_sum_exists (x r : ℂ) :
    ∃ b c : ℂ, b+c = x ∧ b*c = r := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (x^2-4*r) (n := 2) (by decide)
  refine ⟨(x+d)/2,(x-d)/2,by ring,?_⟩
  linear_combination -(1/4 : ℂ) * hd

private lemma integral_wave_pair (A q : ℝ) (r : ℂ) (n : ℕ) :
    (∫ t in (0 : ℝ)..period, (wave (n : ℤ) t + r^n * wave (-(n : ℤ)) t) *
      ((A : ℂ) * (speed q t : ℂ))) = (A : ℂ) * ((1+r^n)*moment q (n : ℤ)) := by
  let f (k : ℤ) (t : ℝ) := wave k t * (speed q t : ℂ)
  have hf (k : ℤ) : Continuous (f k) :=
    (wave_cont k).mul (Complex.continuous_ofReal.comp (speed_cont q))
  have hg : Continuous (fun t => r^n * f (-(n : ℤ)) t) := continuous_const.mul (hf _)
  calc
    _ = ∫ t in (0 : ℝ)..period, (A : ℂ) * (f (n : ℤ) t + r^n*f (-(n : ℤ)) t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [f]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hf _).intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      change (A : ℂ) * (moment q (n : ℤ) + r^n*moment q (-(n : ℤ))) = _
      rw [moment_neg]
      ring

set_option maxHeartbeats 800000 in
private lemma normalized_not_quadrature (z₀ u : ℂ) (hu : ‖u‖ = 1)
    {A q : ℝ} (hA : 0 < A) (hq : |q| < 1) (hq0 : q ≠ 0) :
    ¬ IsArcLengthQuadratureDomain z₀ u (A*(1+q)) (A*(1-q)) := by
  classical
  rintro ⟨N, points, c, _, _, hquad⟩
  let r : ℂ := (q : ℂ)^2
  have hqC : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0
  have hr0 : r ≠ 0 := pow_ne_zero _ hqC
  have hAC : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  -- The normalized path is a sum of two rotations with constant product q.
  let L : Polynomial ℂ := (Polynomial.X - Polynomial.C z₀) * Polynomial.C (u * (A : ℂ))⁻¹
  let p := L^2 - Polynomial.C (2*(q : ℂ))
  let γ := ellipsePath z₀ u (A*(1+q)) (A*(1-q))
  have hcurve (t : ℝ) : p.eval (γ t) = wave 1 t + r*wave (-1) t := by
    have hL : L.eval (γ t) = rot t + (q : ℂ)*rot (-t) := by
      simp only [L, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [show γ t = _ from normalized_path z₀ u A q t, add_sub_cancel_left]
      field_simp [hu0,hAC]
    have hp : rot t * rot (-t) = 1 := by rw [← rot_add, add_neg_cancel]; simp [rot]
    have w1 : wave 1 t = rot t^2 := by rw [wave, Int.cast_one, mul_one, two_mul, rot_add, pow_two]
    have w2 : wave (-1) t = rot (-t)^2 := by
      rw [wave, show 2*((-1 : ℤ) : ℝ)*t = -t + -t by push_cast; ring, rot_add, pow_two]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, hL, w1, w2, r]
    linear_combination (2*(q : ℂ))*hp
  have hcurveP (n : ℕ) (t : ℝ) :
      (pairPoly p r n).eval (γ t) = wave (n : ℤ) t + r^n * wave (-(n : ℤ)) t := by
    have hp : wave 1 t * (r*wave (-1) t) = r := by
      rw [mul_left_comm, ← wave_add]
      norm_num [wave_zero]
    rw [pairPoly_eval p r _ _ _ (hcurve t) hp, wave_nat, wave_neg_nat, mul_pow]
  have hroots (i : Fin N) : ∃ b c' : ℂ, b+c' = p.eval (points i) ∧ b*c' = r :=
    product_sum_exists _ _
  choose α β hsum hprod using hroots
  let base : Fin N ⊕ Fin N → ℂ := Sum.elim α β
  let wt : Fin N ⊕ Fin N → ℂ := Sum.elim
    (fun i => (A : ℂ)⁻¹ * c i) (fun i => (A : ℂ)⁻¹ * c i)
  have hb (i : Fin N ⊕ Fin N) : base i ≠ 0 := by
    cases i with
    | inl i =>
      change α i ≠ 0
      intro h
      exact hr0 (by simpa [h] using (hprod i).symm)
    | inr i =>
      change β i ≠ 0
      intro h
      exact hr0 (by simpa [h] using (hprod i).symm)
  obtain ⟨s,w,hs,hew⟩ := exp_group base wt hb
  have he (n : ℕ) : (1+r^n)*moment q (n : ℤ) = ∑ x ∈ s, w x*x^n := by
    have hi := hquad (pairPoly p r n)
    unfold arcLengthIntegral at hi
    change (∫ t in (0 : ℝ)..period, (pairPoly p r n).eval (γ t) *
      (‖deriv (ellipsePath z₀ u (A*(1+q)) (A*(1-q))) t‖ : ℂ)) = _ at hi
    simp_rw [hcurveP, normalized_speed z₀ u hu A q _ hA, ofReal_mul] at hi
    rw [integral_wave_pair] at hi
    rw [← hew, Fintype.sum_sum_type]
    apply (mul_left_cancel₀ hAC)
    rw [hi, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pairPoly_eval p r _ _ _ (hsum i).symm (hprod i)]
    simp only [base, wt, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, mul_inv_cancel₀ hAC, one_mul,
      mul_add]
  exact exp_recurrence_impossible (q : ℂ) (by rwa [Complex.norm_real, Real.norm_eq_abs]) hqC
    (fun n => moment q (n : ℤ)) (moment_zero_ne hq) (moment_recurrence hq) s w hs he

-- The circle argument follows @TannerHurst's notes for mo-200408.
private lemma ellipse_circle_path (z₀ u : ℂ) (a t : ℝ) (hu : ‖u‖ = 1) :
    ellipsePath z₀ u a a t = circleMap z₀ a (t + arg u) := by
  have hu' : u = exp (arg u * I) := by
    have := norm_mul_exp_arg_mul_I u
    rw [hu] at this
    simpa using this.symm
  rw [ellipsePath, circleMap]
  conv_lhs => rw [hu']
  push_cast
  rw [show ((t : ℂ) + (arg u : ℂ)) * I = (arg u : ℂ) * I + (t : ℂ) * I by ring,
    Complex.exp_add, Complex.exp_mul_I (t : ℂ)]
  ring

private lemma circle_quad (z₀ u : ℂ) (a : ℝ) (hu : ‖u‖ = 1) (ha : 0 < a) :
    IsArcLengthQuadratureDomain z₀ u a a := by
  refine ⟨1, fun _ => z₀, fun _ => ((2 * Real.pi * a : ℝ) : ℂ), ?_, ?_, ?_⟩
  · intro _
    exact ⟨0, 0, by simp, by simp⟩
  · intro _
    exact ofReal_ne_zero.mpr (by positivity)
  · intro p
    have hw : ∀ t : ℝ, ‖deriv (ellipsePath z₀ u a a) t‖ = a := by
      intro t
      rw [ellipse_norm_deriv z₀ u a a t hu, mul_pow, mul_pow, ← mul_add,
        Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq ha.le]
    have hmean : Real.circleAverage (fun w => p.eval w) z₀ a = p.eval z₀ :=
      (p.differentiable.diffContOnCl).circleAverage
    have hshift := Real.circleAverage_eq_integral_add (f := fun w => p.eval w) (c := z₀) (R := a)
      (arg u)
    simp only [arcLengthIntegral, hw, ellipse_circle_path z₀ u a _ hu, Fin.sum_univ_one]
    rw [intervalIntegral.integral_mul_const]
    rw [hmean] at hshift
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : (∫ θ in (0 : ℝ)..2 * Real.pi, p.eval (circleMap z₀ a (θ + arg u))) =
        ((2 * Real.pi : ℝ) : ℂ) * p.eval z₀ := by
      rw [hshift, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h2pi,
        Complex.ofReal_one, one_mul]
    rw [this]
    push_cast
    ring

end

end OMA.Mo200408

theorem OMA.solution : type_of% @OMA.S_mo_200408.main := by
  intro z₀ u a b hu ha hb
  constructor
  · intro h
    by_contra hne
    let A := (a+b)/2
    let q := (a-b)/(a+b)
    have hsum : 0 < a+b := add_pos ha hb
    have hA : 0 < A := by dsimp [A]; positivity
    have hq0 : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hsum.ne'
    have hq : |q| < 1 := by
      dsimp [q]
      rw [abs_div, abs_of_pos hsum, div_lt_iff₀ hsum, one_mul]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have haa : A*(1+q) = a := by dsimp [A,q]; field_simp; ring
    have hbb : A*(1-q) = b := by dsimp [A,q]; field_simp; ring
    exact OMA.Mo200408.normalized_not_quadrature z₀ u hu hA hq hq0 (by rwa [haa,hbb])
  · rintro rfl
    exact OMA.Mo200408.circle_quad z₀ u a hu ha
