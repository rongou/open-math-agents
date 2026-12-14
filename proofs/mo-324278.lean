import OMAStatements.S_mo_324278
import Mathlib

-- Problem: mo-324278
-- Upstream: https://mathoverflow.net/questions/324278
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_324278

open OMA.S_mo_324278
open MeasureTheory intervalIntegral

private theorem cont_of_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt

private theorem int_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : Continuous d) (a b : ℝ) :
    (∫ x in a..b, d x) = f b - f a :=
  integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hd.intervalIntegrable a b)

private theorem weight_deriv (h x : ℝ) :
    HasDerivAt (slWeight h) (-h * Real.sin x * slWeight h x) x := by
  unfold slWeight
  convert ((Real.hasDerivAt_cos x).const_mul h).exp using 1
  ring

private theorem weight_cont (h : ℝ) : Continuous (slWeight h) :=
  cont_of_deriv (weight_deriv h)

private theorem op_eq (h : ℝ) (f d e : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x) (x : ℝ) :
    slOp h f x = -e x + h * Real.sin x * d x := by
  have heq : deriv f = d := funext fun t => (hf t).deriv
  simp [slOp, heq, (hd x).deriv]

private theorem energy (h : ℝ) (f d e g k : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (he : Continuous e) (hk : Continuous k)
    (hl : d (-Real.pi) = 0) (hr : d Real.pi = 0) :
    (∫ x in (-Real.pi)..Real.pi, slOp h f x * g x * slWeight h x) =
    ∫ x in (-Real.pi)..Real.pi, d x * k x * slWeight h x := by
  have cd := cont_of_deriv hd
  have cg := cont_of_deriv hg
  have cw := weight_cont h
  have deriv_prod (x : ℝ) :
      HasDerivAt (fun t => d t * g t * slWeight h t)
        (d x * k x * slWeight h x -
          (-e x + h * Real.sin x * d x) * g x * slWeight h x) x := by
    rw [show d x * k x * slWeight h x -
        (-e x + h * Real.sin x * d x) * g x * slWeight h x =
        (e x * g x + d x * k x) * slWeight h x +
          (d x * g x) * (-h * Real.sin x * slWeight h x) by ring]
    exact ((hd x).mul (hg x)).mul (weight_deriv h x)
  have cv : Continuous (fun x => d x * k x * slWeight h x) := by fun_prop
  have cu : Continuous (fun x => (-e x + h * Real.sin x * d x) * g x * slWeight h x) := by
    fun_prop
  have H := int_deriv deriv_prod (cv.sub cu) (-Real.pi) Real.pi
  rw [integral_sub (cv.intervalIntegrable _ _) (cu.intervalIntegrable _ _), hl, hr] at H
  simp only [zero_mul, sub_zero] at H
  rw [show (fun x => slOp h f x * g x * slWeight h x) =
      (fun x => (-e x + h * Real.sin x * d x) * g x * slWeight h x) from
    funext fun x => by rw [op_eq h f d e hf hd]]
  linarith

private theorem factor_deriv (h x : ℝ) :
    HasDerivAt (fun t => Real.exp ((h / 2) * Real.cos t))
      ((-h / 2 * Real.sin x) * Real.exp ((h / 2) * Real.cos x)) x := by
  convert ((Real.hasDerivAt_cos x).const_mul (h / 2)).exp using 1
  ring

private theorem intertwine (h : ℝ) (f d e : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x) (x : ℝ) :
    schrodingerOp h (liouvilleMap h f) x =
      Real.exp ((h / 2) * Real.cos x) * slOp h f x := by
  let A : ℝ → ℝ := fun t => Real.exp ((h / 2) * Real.cos t)
  let B : ℝ → ℝ := fun t => -h / 2 * Real.sin t
  have ha (t : ℝ) : HasDerivAt A (B t * A t) t := factor_deriv h t
  have hb (t : ℝ) : HasDerivAt B (-h / 2 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul (-h / 2)
  have hfirst (t : ℝ) :
      HasDerivAt (liouvilleMap h f) (A t * (B t * f t + d t)) t := by
    rw [show A t * (B t * f t + d t) = B t * A t * f t + A t * d t by ring]
    exact (ha t).mul (hf t)
  have hfirsteq : deriv (liouvilleMap h f) = fun t => A t * (B t * f t + d t) :=
    funext fun t => (hfirst t).deriv
  have hsecond := (ha x).mul (((hb x).mul (hf x)).add (hd x))
  have hs : deriv (fun t => A t * (B t * f t + d t)) x =
      B x * A x * (B x * f x + d x) +
      A x * ((-h / 2 * Real.cos x * f x + B x * d x) + e x) := hsecond.deriv
  unfold schrodingerOp
  rw [hfirsteq, hs, op_eq h f d e hf hd]
  unfold liouvilleMap
  dsimp [A, B]
  ring

private theorem norm_eq (h : ℝ) (f : ℝ → ℝ) :
    (∫ x in (-Real.pi)..Real.pi, (liouvilleMap h f x) ^ 2) =
    ∫ x in (-Real.pi)..Real.pi, (f x) ^ 2 * slWeight h x := by
  apply integral_congr
  intro x _
  change (Real.exp (h / 2 * Real.cos x) * f x) ^ 2 = f x ^ 2 * Real.exp (h * Real.cos x)
  have heq : Real.exp (h / 2 * Real.cos x) ^ 2 = Real.exp (h * Real.cos x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, heq, mul_comm]

private theorem rescale (h : ℝ) (g d e : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (d x) x) (hd : ∀ x, HasDerivAt d (e x) x) (y : ℝ) :
    4 * schrodingerOp h g (2 * y) - (h ^ 2 / 2) * g (2 * y) =
      whittakerHillOp h (fun t => g (2 * t)) y := by
  have hi (t : ℝ) : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h1 (t : ℝ) :
      deriv (fun s => g (2 * s)) t = d (2 * t) * 2 :=
    ((hg (2 * t)).comp t (hi t)).deriv
  have h2 := (((hd (2 * y)).comp y (hi y)).mul_const (2 : ℝ)).deriv
  have H : deriv (fun s => d (2 * s) * 2) y = e (2 * y) * 2 * 2 := h2
  have dg : deriv g = d := funext fun x => (hg x).deriv
  unfold schrodingerOp whittakerHillOp
  rw [dg, (hd (2 * y)).deriv, funext h1, H,
    show 4 * y = 2 * (2 * y) by ring, Real.cos_two_mul_eq_one_sub (2 * y)]
  ring

private theorem ground_sl (h x : ℝ) : slOp h (fun _ => 1) x = 0 := by
  simp [slOp]

private theorem ground_sch (h x : ℝ) :
    schrodingerOp h (fun t => Real.exp ((h / 2) * Real.cos t)) x = 0 := by
  have H := intertwine h (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun t => hasDerivAt_const t (1 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ)) x
  rw [show liouvilleMap h (fun _ => 1) = (fun t => Real.exp ((h / 2) * Real.cos t)) from
    funext fun t => by simp [liouvilleMap], ground_sl, mul_zero] at H
  exact H

private theorem ground_wh (h y : ℝ) :
    whittakerHillOp h (fun t => Real.exp ((h / 2) * Real.cos (2 * t))) y =
      -(h ^ 2 / 2) * Real.exp ((h / 2) * Real.cos (2 * y)) := by
  let A : ℝ → ℝ := fun t => Real.exp ((h / 2) * Real.cos t)
  let B : ℝ → ℝ := fun t => -h / 2 * Real.sin t
  have ha (t : ℝ) : HasDerivAt A (B t * A t) t := factor_deriv h t
  have hb (t : ℝ) : HasDerivAt B (-h / 2 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul (-h / 2)
  have H := rescale h A (fun t => B t * A t)
    (fun t => -h / 2 * Real.cos t * A t + B t * (B t * A t))
    ha (fun t => (hb t).mul (ha t)) y
  change 4 * schrodingerOp h (fun t => Real.exp ((h / 2) * Real.cos t)) (2 * y) -
      h ^ 2 / 2 * A (2 * y) = _ at H
  rw [ground_sch] at H
  dsimp [A] at H
  rw [← H]
  ring

private theorem partition (h : ℝ) :
    0 < (∫ x in (-Real.pi)..Real.pi, slWeight h x) ∧
      (∫ x in (-Real.pi)..Real.pi, Real.cos x * slWeight h x) =
      h * (∫ x in (-Real.pi)..Real.pi, (Real.sin x) ^ 2 * slWeight h x) := by
  have cw := weight_cont h
  refine ⟨?_, ?_⟩
  · apply integral_pos (by linarith [Real.pi_pos]) cw.continuousOn
    · intro x _
      exact (Real.exp_pos _).le
    · exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, Real.exp_pos _⟩
  · have hder (x : ℝ) :
        HasDerivAt (fun t => Real.sin t * slWeight h t)
          (Real.cos x * slWeight h x - h * (Real.sin x ^ 2 * slWeight h x)) x := by
      rw [show Real.cos x * slWeight h x - h * (Real.sin x ^ 2 * slWeight h x) =
        Real.cos x * slWeight h x + Real.sin x * (-h * Real.sin x * slWeight h x) by ring]
      exact (Real.hasDerivAt_sin x).mul (weight_deriv h x)
    have c1 : Continuous (fun x => Real.cos x * slWeight h x) := by fun_prop
    have c2 : Continuous (fun x => h * (Real.sin x ^ 2 * slWeight h x)) := by fun_prop
    have H := int_deriv hder (c1.sub c2) (-Real.pi) Real.pi
    rw [integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, Real.sin_neg, Real.sin_pi] at H
    simp only [neg_zero, zero_mul, sub_zero] at H
    linarith


private theorem diff_sq_le (f d : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (cd : Continuous d)
    {a b L : ℝ} (hab : a ≤ b) (hlen : b - a ≤ L) (hL : 0 < L) :
    (f b - f a) ^ 2 ≤ L * (∫ x in a..b, d x ^ 2) := by
  let D := f b - f a
  have hD : (∫ x in a..b, d x) = D := int_deriv hf cd a b
  have csq : Continuous (fun x => L ^ 2 * d x ^ 2) := by fun_prop
  have clin : Continuous (fun x => (2 * L * D) * d x) := by fun_prop
  have csub : Continuous (fun x => L ^ 2 * d x ^ 2 - (2 * L * D) * d x) := csq.sub clin
  have hnon : 0 ≤ (∫ x in a..b, (L * d x - D) ^ 2) :=
    integral_nonneg_of_forall hab (fun x => sq_nonneg _)
  rw [show (fun x => (L * d x - D) ^ 2) =
      (fun x => L ^ 2 * d x ^ 2 - (2 * L * D) * d x + D ^ 2) from
      funext fun x => by ring,
    integral_add (csub.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_sub (csq.intervalIntegrable _ _) (clin.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hD] at hnon
  have hmul := mul_nonneg (sub_nonneg.mpr hlen) (sq_nonneg D)
  have hs : 0 ≤ L * (L * (∫ x in a..b, d x ^ 2) - D ^ 2) := by
    nlinarith only [hnon, hmul]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs hL)

private theorem centered_bound (f d : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (cd : Continuous d) :
    (∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2) ≤
      Real.pi ^ 2 * (∫ x in (-Real.pi)..Real.pi, d x ^ 2) := by
  have cf := cont_of_deriv hf
  have cf0 : Continuous (fun x => (f x - f 0) ^ 2) := by fun_prop
  have cd2 : Continuous (fun x => d x ^ 2) := cd.pow 2
  have hneg : -Real.pi ≤ 0 := by linarith [Real.pi_pos]
  have hpos : 0 ≤ Real.pi := Real.pi_pos.le
  have hleft :
      (∫ x in (-Real.pi)..0, (f x - f 0) ^ 2) ≤
        Real.pi ^ 2 * (∫ x in (-Real.pi)..0, d x ^ 2) := by
    calc
      _ ≤ ∫ x in (-Real.pi)..0, Real.pi * (∫ t in (-Real.pi)..0, d t ^ 2) := by
        apply integral_mono_on hneg (cf0.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro x hx
        have hdif := diff_sq_le f d hf cd hx.2 (show 0 - x ≤ Real.pi by linarith [hx.1])
          Real.pi_pos
        have hmon : (∫ t in x..0, d t ^ 2) ≤ ∫ t in (-Real.pi)..0, d t ^ 2 :=
          integral_mono_interval hx.1 hx.2 le_rfl
            (Filter.Eventually.of_forall (fun t => sq_nonneg (d t))) (cd2.intervalIntegrable _ _)
        rw [show (f x - f 0) ^ 2 = (f 0 - f x) ^ 2 by ring]
        exact hdif.trans (mul_le_mul_of_nonneg_left hmon hpos)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hright :
      (∫ x in 0..Real.pi, (f x - f 0) ^ 2) ≤
        Real.pi ^ 2 * (∫ x in 0..Real.pi, d x ^ 2) := by
    calc
      _ ≤ ∫ x in 0..Real.pi, Real.pi * (∫ t in 0..Real.pi, d t ^ 2) := by
        apply integral_mono_on hpos (cf0.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro x hx
        have hdif := diff_sq_le f d hf cd hx.1 (show x - 0 ≤ Real.pi by linarith [hx.2])
          Real.pi_pos
        have hmon : (∫ t in 0..x, d t ^ 2) ≤ ∫ t in 0..Real.pi, d t ^ 2 :=
          integral_mono_interval le_rfl hx.1 hx.2
            (Filter.Eventually.of_forall (fun t => sq_nonneg (d t))) (cd2.intervalIntegrable _ _)
        exact hdif.trans (mul_le_mul_of_nonneg_left hmon hpos)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← integral_add_adjacent_intervals (cf0.intervalIntegrable (-Real.pi) 0)
      (cf0.intervalIntegrable 0 Real.pi),
    ← integral_add_adjacent_intervals (cd2.intervalIntegrable (-Real.pi) 0)
      (cd2.intervalIntegrable 0 Real.pi), mul_add]
  exact add_le_add hleft hright

private theorem weight_bounds (h x : ℝ) (hh : 0 ≤ h) :
    Real.exp (-h) ≤ slWeight h x ∧ slWeight h x ≤ Real.exp h := by
  unfold slWeight
  constructor
  · apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hh
    linarith
  · apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left (Real.cos_le_one x) hh
    linarith

private theorem weighted_bound (h : ℝ) (hh : 0 ≤ h) (f d : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (cd : Continuous d)
    (hm : (∫ x in (-Real.pi)..Real.pi, f x * slWeight h x) = 0) :
    (Real.exp (-2 * h) / Real.pi ^ 2) *
      (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) ≤
        ∫ x in (-Real.pi)..Real.pi, d x ^ 2 * slWeight h x := by
  have cf := cont_of_deriv hf
  have cw := weight_cont h
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have cW : Continuous (fun x => f x ^ 2 * slWeight h x) := by fun_prop
  have cS : Continuous (fun x => (f x - f 0) ^ 2 * slWeight h x) := by fun_prop
  have cV : Continuous (fun x => (2 * f 0) * (f x * slWeight h x)) := by fun_prop
  have cR : Continuous (fun x => Real.exp h * (f x - f 0) ^ 2) := by fun_prop
  have cE : Continuous (fun x => d x ^ 2 * slWeight h x) := by fun_prop
  have cL : Continuous (fun x => Real.exp (-h) * d x ^ 2) := by fun_prop
  have hWS : (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) ≤
      ∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2 * slWeight h x := by
    have csum : Continuous (fun x => (f x - f 0) ^ 2 * slWeight h x +
        (2 * f 0) * (f x * slWeight h x)) := cS.add cV
    have H : (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) ≤
        ∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2 * slWeight h x +
          (2 * f 0) * (f x * slWeight h x) :=
      integral_mono_on hab (cW.intervalIntegrable _ _)
        (csum.intervalIntegrable _ _) (fun x _ => show
        f x ^ 2 * slWeight h x ≤
        (f x - f 0) ^ 2 * slWeight h x + (2 * f 0) * (f x * slWeight h x) from by
          have H := mul_nonneg (sq_nonneg (f 0)) (Real.exp_pos (h * Real.cos x)).le
          change 0 ≤ f 0 ^ 2 * slWeight h x at H
          nlinarith only [H])
    rw [integral_add (cS.intervalIntegrable _ _) (cV.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hm, mul_zero, add_zero] at H
    exact H
  have hSU : (∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2 * slWeight h x) ≤
      Real.exp h * (∫ x in (-Real.pi)..Real.pi, (f x - f 0) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab (cS.intervalIntegrable _ _) (cR.intervalIntegrable _ _)
    intro x _
    rw [mul_comm (Real.exp h)]
    exact mul_le_mul_of_nonneg_left (weight_bounds h x hh).2 (sq_nonneg _)
  have hDE : Real.exp (-h) * (∫ x in (-Real.pi)..Real.pi, d x ^ 2) ≤
      ∫ x in (-Real.pi)..Real.pi, d x ^ 2 * slWeight h x := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab (cL.intervalIntegrable _ _) (cE.intervalIntegrable _ _)
    intro x _
    rw [mul_comm (Real.exp (-h))]
    exact mul_le_mul_of_nonneg_left (weight_bounds h x hh).1 (sq_nonneg _)
  have hUD := centered_bound f d hf cd
  have hWD := hWS.trans (hSU.trans (mul_le_mul_of_nonneg_left hUD (Real.exp_pos h).le))
  calc
    _ ≤ (Real.exp (-2 * h) / Real.pi ^ 2) *
        (Real.exp h * (Real.pi ^ 2 * (∫ x in (-Real.pi)..Real.pi, d x ^ 2))) :=
      mul_le_mul_of_nonneg_left hWD (by positivity)
    _ = Real.exp (-h) * (∫ x in (-Real.pi)..Real.pi, d x ^ 2) := by
      have heq : Real.exp (-2 * h) * Real.exp h = Real.exp (-h) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← heq]
      field_simp [Real.pi_ne_zero]
    _ ≤ _ := hDE

private theorem spectral (h : ℝ) (hh : 0 ≤ h) :
    0 < Real.exp (-2 * h) / Real.pi ^ 2 ∧
      ∀ (f d e : ℝ → ℝ),
        (∀ x, HasDerivAt f (d x) x) →
        (∀ x, HasDerivAt d (e x) x) →
        Continuous e →
        d (-Real.pi) = 0 → d Real.pi = 0 →
        (∫ x in (-Real.pi)..Real.pi, f x * slWeight h x) = 0 →
        ((Real.exp (-2 * h) / Real.pi ^ 2) *
          (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) ≤
            ∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x) ∧
        (∀ lam : ℝ, (∀ x, slOp h f x = lam * f x) →
          0 < (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) →
          Real.exp (-2 * h) / Real.pi ^ 2 ≤ lam) := by
  refine ⟨by positivity, ?_⟩
  intro f d e hf hd ce hl hr hm
  have cd := cont_of_deriv hd
  have H := weighted_bound h hh f d hf cd hm
  have Hgap : (Real.exp (-2 * h) / Real.pi ^ 2) *
      (∫ x in (-Real.pi)..Real.pi, f x ^ 2 * slWeight h x) ≤
        ∫ x in (-Real.pi)..Real.pi, slOp h f x * f x * slWeight h x := by
    rw [energy h f d e f d hf hd hf ce cd hl hr]
    simpa only [pow_two] using H
  refine ⟨Hgap, ?_⟩
  intro lam hlam hn
  rw [show (fun x => slOp h f x * f x * slWeight h x) =
      (fun x => lam * (f x ^ 2 * slWeight h x)) from
      funext fun x => by rw [hlam]; ring, intervalIntegral.integral_const_mul] at Hgap
  exact le_of_mul_le_mul_right Hgap hn

end OMA.Aux_mo_324278

open OMA.Aux_mo_324278

theorem OMA.solution : type_of% @OMA.S_mo_324278.main := by
  intro h
  refine ⟨energy h, ?_, rescale h, ⟨ground_sl h, ground_sch h, ground_wh h⟩,
    spectral h, partition h⟩
  intro f d e hf hd
  exact ⟨intertwine h f d e hf hd, fun _ => norm_eq h f⟩
