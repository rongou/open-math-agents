import OMAStatements.S_mo_499720
import Mathlib

/-!
# A convex polyhedron with no twisted Rupert passage

Attribution: the non-Rupert polytope construction (support function a large constant plus an
odd polynomial, approximated by finitely many supporting points, and the `no_containment`
argument) is adapted from the disproof of Rupert's property by Michael Siebert
(open-math-agents commit `2e6c3c822402`), licensed under the Apache License 2.0.

Changes here: the radius is taken large enough that the support function lies in `[ρ, R_out]`
on the unit sphere with `4 R_out ≤ 5 ρ`. Given a twisted passage, the intermediate value theorem
yields a time at which the moving copy's height range ends inside the stationary range on one
side. Fatness forces every supporting point of a horizontal direction to stay inside the height
range at that time, so the passage condition places its shadow inside the stationary shadow.
This is the strict containment ruled out by `no_containment`.
-/

open scoped InnerProductSpace Polynomial BigOperators
open Polynomial

namespace OMA.TwistedRupertCounterexample

noncomputable section

private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev Frame := V × V

private def q : ℝ[X] := 1 + X ^ 2
private def lin (a b : ℝ) : ℝ[X] := C a + C b * X
private def rootEval : ℝ[X] →+* ℂ := eval₂RingHom (algebraMap ℝ ℂ) Complex.I
private def zpair (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

private theorem rootEval_q : rootEval q = 0 := by
  change q.eval₂ (algebraMap ℝ ℂ) Complex.I = 0
  simp [q, Complex.I_sq]

private theorem q_ne : q ≠ 0 := by
  intro h
  have := congrArg (eval (0 : ℝ)) h
  simp [q] at this

private theorem rootEval_C (a : ℝ) : rootEval (C a) = (a : ℂ) := by
  simp [rootEval]

private theorem rootEval_lin (a b : ℝ) : rootEval (lin a b) = zpair a b := by
  change (lin a b).eval₂ (algebraMap ℝ ℂ) Complex.I = _
  simp [lin, zpair]

private theorem zpair_inj {a b c d : ℝ} (h : zpair a b = zpair c d) : a = c ∧ b = d := by
  constructor
  · simpa [zpair, Complex.add_re, Complex.mul_re] using congrArg Complex.re h
  · simpa [zpair, Complex.add_im, Complex.mul_im] using congrArg Complex.im h

private theorem rootEval_of_dvd {p : ℝ[X]} (h : q ^ 2 ∣ p) : rootEval p = 0 := by
  obtain ⟨r, rfl⟩ := h
  simp [rootEval_q]

private theorem rootEval_derivative_of_dvd {p : ℝ[X]} (h : q ^ 2 ∣ p) :
    rootEval p.derivative = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [pow_two, derivative_mul, derivative_mul]
  simp [rootEval_q]

private theorem rootEval_sub_pow (a b c d : ℝ) (m : ℕ) :
    rootEval (lin a b ^ m - lin c d ^ m) = zpair a b ^ m - zpair c d ^ m := by
  simp only [map_sub, map_pow, rootEval_lin]

private theorem rootEval_derivative_lin_pow (a b : ℝ) (m : ℕ) :
    rootEval ((lin a b ^ m).derivative) = m * zpair a b ^ (m - 1) * (b : ℂ) := by
  have hlin : (lin a b).derivative = C b := by simp [lin]
  rw [derivative_pow, hlin]
  simp only [map_mul, map_pow, map_natCast, rootEval_lin, rootEval_C]

/-- At the complex root `i`, the value and derivative of an odd power recover
both real coefficients of the linear form. -/
private theorem odd_pow_coords {a b c d : ℝ} {m : ℕ} (hm : Odd m)
    (h : q ^ 2 ∣ lin a b ^ m - lin c d ^ m) : a = c ∧ b = d := by
  have hp := sub_eq_zero.mp (rootEval_sub_pow a b c d m ▸ rootEval_of_dvd h)
  have hd := rootEval_derivative_of_dvd h
  rw [derivative_sub] at hd
  rw [map_sub, rootEval_derivative_lin_pow, rootEval_derivative_lin_pow, sub_eq_zero] at hd
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, hk⟩; omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let z := zpair a b
  let w := zpair c d
  change z ^ m = w ^ m at hp
  change (m : ℂ) * z ^ (m - 1) * b = (m : ℂ) * w ^ (m - 1) * d at hd
  by_cases hz : z = 0
  · have hw : w = 0 := by
      rw [hz, zero_pow hm0] at hp
      exact eq_zero_of_pow_eq_zero hp.symm
    exact zpair_inj (hz.trans hw.symm)
  have hw : w ≠ 0 := by
    intro hw
    rw [hw, zero_pow hm0] at hp
    exact hz (eq_zero_of_pow_eq_zero hp)
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
  have hzpow : z ^ (m - 1) ≠ 0 := pow_ne_zero _ hz
  have hcross : (b : ℂ) * w = (d : ℂ) * z := by
    apply mul_left_cancel₀ (mul_ne_zero hmC hzpow)
    calc
      (m : ℂ) * z ^ (m - 1) * ((b : ℂ) * w) = ((m : ℂ) * z ^ (m - 1) * b) * w := by ring
      _ = ((m : ℂ) * w ^ (m - 1) * d) * w := by rw [hd]
      _ = (m : ℂ) * w ^ m * d := by rw [show w ^ m = w ^ (m - 1) * w by conv_lhs => rw [← hm', pow_succ]]; ring
      _ = (m : ℂ) * z ^ m * d := by rw [hp]
      _ = (m : ℂ) * z ^ (m - 1) * ((d : ℂ) * z) := by rw [show z ^ m = z ^ (m - 1) * z by conv_lhs => rw [← hm', pow_succ]]; ring
  have hreal : b * c = d * a := by
    simpa [z, w, zpair, Complex.mul_re, Complex.add_re] using congrArg Complex.re hcross
  by_cases hb : b = 0
  · have hd0 : d = 0 := by
      rw [hb, Complex.ofReal_zero, zero_mul] at hcross
      exact_mod_cast (mul_eq_zero.mp hcross.symm).resolve_right hz
    have hp' : a ^ m = c ^ m := by
      simpa [z, w, zpair, hb, hd0, ← Complex.ofReal_pow] using hp
    exact ⟨hm.pow_injective hp', hb.trans hd0.symm⟩
  · have hd0 : d ≠ 0 := by
      intro hd0
      rw [hd0, Complex.ofReal_zero, zero_mul] at hcross
      exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) hw) hcross
    have hscale : w = (d / b : ℝ) * z := by
      have hc : c = d / b * a := by
        field_simp
        linarith
      calc
        w = zpair (d / b * a) (d / b * b) :=
          congrArg₂ zpair hc (div_mul_cancel₀ d hb).symm
        _ = _ := by unfold z zpair; push_cast; ring
    have hpow : (d / b) ^ m = 1 := by
      have hc : ((d / b : ℝ) : ℂ) ^ m = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero m hz)
        rw [← mul_pow, ← hscale, ← hp, one_mul]
      exact_mod_cast hc
    have hr : d / b = 1 := hm.pow_injective (by simpa using hpow)
    apply zpair_inj
    change z = w
    rw [hscale, hr, Complex.ofReal_one, one_mul]

private theorem variation_coords {a b c d : ℝ} {m : ℕ} (hm : 0 < m)
    (h : q ^ 2 ∣ C (m : ℝ) * lin a b ^ (m - 1) * lin c d) :
    lin a b = 0 ∨ (c = 0 ∧ d = 0) := by
  have he := rootEval_of_dvd h
  simp only [map_mul, map_pow, rootEval_lin, rootEval_C] at he
  change (m : ℂ) * zpair a b ^ (m - 1) * zpair c d = 0 at he
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  by_cases hz : zpair a b = 0
  · left
    have ⟨ha, hb⟩ := zpair_inj (a := a) (b := b) (c := 0) (d := 0) (by simpa [zpair] using hz)
    simp [lin, ha, hb]
  · right
    have hc := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hm0 (pow_ne_zero _ hz))
    apply zpair_inj (c := 0) (d := 0)
    simpa [zpair] using hc

/-- The divided difference of a power, including its value on the diagonal. -/
private def sec {R : Type*} [CommRing R] : ℕ → R → R → R
  | 0, _, _ => 0
  | n + 1, x, y => x ^ n + y * sec n x y

private theorem sec_eq {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    (x - y) * sec n x y = x ^ n - y ^ n := by
  induction n with
  | zero => simp [sec]
  | succ n ih =>
    rw [sec, mul_add, ← mul_left_comm y, ih, pow_succ, pow_succ]
    ring

private theorem sec_diag {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    sec n x x = n * x ^ (n - 1) := by
  cases n with
  | zero => simp [sec]
  | succ n =>
    induction n with
    | zero => simp [sec]
    | succ n ih =>
      simp only [sec, Nat.add_one_sub_one, Nat.cast_succ, pow_succ] at ih ⊢
      change _ + x * sec (n + 1) x x = _
      rw [show sec (n + 1) x x = (n + 1 : R) * x ^ n by simpa [sec] using ih]
      ring

private theorem sec_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (x y : R) : f (sec n x y) = sec n (f x) (f y) := by
  induction n with
  | zero => simp [sec]
  | succ n ih => simp only [sec, map_add, map_mul, map_pow, ih]

private theorem sec_scale (n : ℕ) (k x y : ℝ) :
    k * sec n (k * x) (k * y) = k ^ n * sec n x y := by
  induction n with
  | zero => simp [sec]
  | succ n ih =>
    rw [sec, sec, mul_pow, pow_succ k, mul_add, mul_add,
      show k * (k * y * sec n (k * x) (k * y)) = k * y * (k * sec n (k * x) (k * y)) by ring,
      ih]
    ring

private theorem continuous_sec (n : ℕ) : Continuous (fun p : ℝ × ℝ => sec n p.1 p.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_fst.pow n).add (continuous_snd.mul ih)

private def plane (f : Frame) (w : ℝ × ℝ) : V := w.1 • f.1 + w.2 • f.2

private def directions (i : Fin 4) : V :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1,
    ∑ j : Fin 3, EuclideanSpace.single j 1] i

private def degree (i : Fin 4) : ℕ := ![17, 13, 9, 5] i

private theorem degree_gt_one (i : Fin 4) : 1 < degree i := by
  fin_cases i <;> decide

private theorem degree_odd (i : Fin 4) : Odd (degree i) := by
  fin_cases i <;> norm_num [degree]

private def perturbation (v : V) : ℝ := ∑ i : Fin 4, ⟪directions i, v⟫_ℝ ^ degree i

private theorem perturbation_odd (v : V) : perturbation (-v) = -perturbation v := by
  simp [perturbation, (degree_odd _).neg_pow, Finset.sum_neg_distrib]

private def readout (i : Fin 4) (f : Frame) (w : ℝ × ℝ) : ℝ :=
  ⟪directions i, plane f w⟫_ℝ

private def axisPoly (i : Fin 4) (f : Frame) : ℝ[X] :=
  lin ⟪directions i, f.1⟫_ℝ ⟪directions i, f.2⟫_ℝ

private theorem readout_eq (i : Fin 4) (f : Frame) (w : ℝ × ℝ) :
    readout i f w = w.1 * ⟪directions i, f.1⟫_ℝ + w.2 * ⟪directions i, f.2⟫_ℝ := by
  simp [readout, plane, inner_add_right, real_inner_smul_right]

private def momentPoly (a b u : Frame) (i : Fin 4) : ℝ[X] :=
  axisPoly i u * sec (degree i) (axisPoly i a) (axisPoly i b)

private def moment (a b u : Frame) (i : Fin 4) (w : ℝ × ℝ) : ℝ :=
  readout i u w * sec (degree i) (readout i a w) (readout i b w)

private def rawSignal (a b u : Frame) (w : ℝ × ℝ) : ℝ := ∑ i : Fin 4, moment a b u i w

private def signal (a b u : Frame) (w : ℝ × ℝ) : ℝ :=
  rawSignal a b u w - w.1 * rawSignal a b u (1, 0) - w.2 * rawSignal a b u (0, 1)

private def stack (f : Fin 4 → ℝ[X]) (l : ℝ[X]) : ℝ[X] :=
  f 0 + q ^ 2 * (f 1 + q ^ 2 * (f 2 + q ^ 2 * (f 3 + q ^ 2 * l)))

private theorem stack_zero {f : Fin 4 → ℝ[X]} {l : ℝ[X]} (h : stack f l = 0)
    (test : ∀ i, q ^ 2 ∣ f i → f i = 0) : ∀ i, f i = 0 := by
  have step (p r : ℝ[X]) (h : p + q ^ 2 * r = 0) : q ^ 2 ∣ p :=
    ⟨-r, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h⟩
  have next (p r : ℝ[X]) (h : p + q ^ 2 * r = 0) (hp : p = 0) : r = 0 := by
    rw [hp, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ q_ne)
  unfold stack at h
  have h0 := test 0 (step _ _ h)
  have h' := next _ _ h h0
  have h1 := test 1 (step _ _ h')
  have h'' := next _ _ h' h1
  have h2 := test 2 (step _ _ h'')
  have h''' := next _ _ h'' h2
  have h3 := test 3 (step _ _ h''')
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private def unitCircle (w : ℝ × ℝ) : Prop := w.1 ^ 2 + w.2 ^ 2 = 1

private theorem axisPoly_eval (i : Fin 4) (f : Frame) (x k : ℝ) (w : ℝ × ℝ)
    (h₁ : k * w.1 = 1) (h₂ : k * w.2 = x) :
    eval x (axisPoly i f) = k * readout i f w := by
  simp only [axisPoly, lin, eval_add, eval_C, eval_mul, eval_X, readout_eq]
  rw [mul_add, ← mul_assoc, ← mul_assoc, h₁, h₂, one_mul, mul_comm x]

private theorem momentPoly_eval (a b u : Frame) (i : Fin 4) (x k : ℝ) (w : ℝ × ℝ)
    (h₁ : k * w.1 = 1) (h₂ : k * w.2 = x) :
    eval x (momentPoly a b u i) = k ^ degree i * moment a b u i w := by
  change (evalRingHom x) (momentPoly a b u i) = _
  rw [momentPoly, map_mul, sec_map]
  change eval x (axisPoly i u) * sec (degree i) (eval x (axisPoly i a)) (eval x (axisPoly i b)) = _
  simp only [axisPoly_eval i _ x k w h₁ h₂, moment]
  rw [mul_assoc, mul_comm (readout i u w), ← mul_assoc, sec_scale]
  ring

private theorem signal_zero_poly (a b u : Frame)
    (h : ∀ w, unitCircle w → signal a b u w = 0) :
    stack (momentPoly a b u) (-lin (rawSignal a b u (1, 0)) (rawSignal a b u (0, 1))) = 0 := by
  apply eq_of_infinite_eval_eq
  convert Set.infinite_univ (α := ℝ) using 1
  apply Set.eq_univ_of_forall
  intro x
  let r := Real.sqrt (1 + x ^ 2)
  have hr : r ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  let w : ℝ × ℝ := (1 / r, x / r)
  have hw₁ : r * w.1 = 1 := by dsimp [w]; field_simp
  have hw₂ : r * w.2 = x := by dsimp [w]; field_simp
  have hw : unitCircle w := by
    change (1 / r) ^ 2 + (x / r) ^ 2 = 1
    field_simp
    linarith
  have hh := h w hw
  rw [signal, rawSignal, Fin.sum_univ_four] at hh
  change eval x (stack (momentPoly a b u) (-lin _ _)) = eval x 0
  have hl (c d : ℝ) : eval x (lin c d) = r * (w.1 * c + w.2 * d) := by
    simp only [lin, eval_add, eval_C, eval_mul, eval_X]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hw₁, hw₂, one_mul, mul_comm x]
  simp only [stack, eval_add, eval_mul, eval_pow, eval_neg, eval_zero, hl,
    momentPoly_eval a b u _ x r w hw₁ hw₂]
  have hqx : eval x q = r ^ 2 := by simp [q, hr]
  rw [hqx, show degree 0 = 17 from rfl, show degree 1 = 13 from rfl,
    show degree 2 = 9 from rfl, show degree 3 = 5 from rfl]
  linear_combination r ^ 17 * hh

private def orthonormalPair (a : Frame) : Prop :=
  ‖a.1‖ = 1 ∧ ‖a.2‖ = 1 ∧ ⟪a.1, a.2⟫_ℝ = 0

private theorem lin_eq_zero {a b : ℝ} (h : lin a b = 0) : a = 0 ∧ b = 0 := by
  have ha := congrArg (eval (0 : ℝ)) h
  have hb := congrArg (eval (1 : ℝ)) h
  simp [lin] at ha hb
  exact ⟨ha, by linarith⟩

private theorem axis_zero_iff (i : Fin 4) (a : Frame) : axisPoly i a = 0 ↔
    ⟪directions i, a.1⟫_ℝ = 0 ∧ ⟪directions i, a.2⟫_ℝ = 0 := by
  refine ⟨lin_eq_zero, ?_⟩
  rintro ⟨h₁, h₂⟩
  simp [axisPoly, lin, h₁, h₂]

private theorem axis0 (v : V) : ⟪directions 0, v⟫_ℝ = v 0 := by
  change ⟪EuclideanSpace.single 0 (1 : ℝ), v⟫_ℝ = _
  simp [EuclideanSpace.inner_single_left]

private theorem axis1 (v : V) : ⟪directions 1, v⟫_ℝ = v 1 := by
  change ⟪EuclideanSpace.single 1 (1 : ℝ), v⟫_ℝ = _
  simp [EuclideanSpace.inner_single_left]

private theorem axis2 (v : V) : ⟪directions 2, v⟫_ℝ = v 2 := by
  change ⟪EuclideanSpace.single 2 (1 : ℝ), v⟫_ℝ = _
  simp [EuclideanSpace.inner_single_left]

private theorem axis3 (v : V) : ⟪directions 3, v⟫_ℝ = v 0 + v 1 + v 2 := by
  change ⟪∑ j : Fin 3, EuclideanSpace.single j (1 : ℝ), v⟫_ℝ = _
  rw [sum_inner]
  simp [EuclideanSpace.inner_single_left, Fin.sum_univ_three]

private theorem zero_of_coord_zero (v : V) (h₀ : v 0 = 0) (h₁ : v 1 = 0) (h₂ : v 2 = 0) :
    v = 0 := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private theorem axis_ext (a : Frame) (h₀ : axisPoly 0 a = 0) (h₁ : axisPoly 1 a = 0)
    (h₂ : axisPoly 2 a = 0) : a = 0 := by
  simp only [axis_zero_iff, axis0, axis1, axis2] at h₀ h₁ h₂
  exact Prod.ext (zero_of_coord_zero _ h₀.1 h₁.1 h₂.1) (zero_of_coord_zero _ h₀.2 h₁.2 h₂.2)

private theorem frame_minors (a : Frame) (ha : orthonormalPair a) :
    (a.1 0 * a.2 1 - a.1 1 * a.2 0) ^ 2 + (a.1 0 * a.2 2 - a.1 2 * a.2 0) ^ 2 +
      (a.1 1 * a.2 2 - a.1 2 * a.2 1) ^ 2 = 1 := by
  obtain ⟨hr, hs, hrs⟩ := ha
  have h₁ := EuclideanSpace.real_norm_sq_eq a.1
  have h₂ := EuclideanSpace.real_norm_sq_eq a.2
  rw [hr] at h₁
  rw [hs] at h₂
  simp only [Fin.sum_univ_three, one_pow] at h₁ h₂
  simp [PiLp.inner_apply, Fin.sum_univ_three] at hrs
  calc
    _ = (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2) * (a.2 0 ^ 2 + a.2 1 ^ 2 + a.2 2 ^ 2) -
          (a.1 0 * a.2 0 + a.1 1 * a.2 1 + a.1 2 * a.2 2) ^ 2 := by ring
    _ = 1 := by rw [← h₁, ← h₂]; rw [show a.1 0 * a.2 0 + a.1 1 * a.2 1 + a.1 2 * a.2 2 = 0 by linarith]; norm_num

private theorem invisible_unique (a : Frame) (ha : orthonormalPair a) {i j : Fin 4}
    (hi : axisPoly i a = 0) (hj : axisPoly j a = 0) : i = j := by
  by_contra hn
  have hm := frame_minors a ha
  have excl (i j : Fin 4) (hij : i < j)
      (hi : axisPoly i a = 0) (hj : axisPoly j a = 0) : False := by
    obtain ⟨hi₁, hi₂⟩ := (axis_zero_iff i a).mp hi
    obtain ⟨hj₁, hj₂⟩ := (axis_zero_iff j a).mp hj
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals
      first
      | change ⟪directions 0, a.1⟫_ℝ = 0 at hi₁; change ⟪directions 0, a.2⟫_ℝ = 0 at hi₂
      | change ⟪directions 1, a.1⟫_ℝ = 0 at hi₁; change ⟪directions 1, a.2⟫_ℝ = 0 at hi₂
      | change ⟪directions 2, a.1⟫_ℝ = 0 at hi₁; change ⟪directions 2, a.2⟫_ℝ = 0 at hi₂
    all_goals
      first
      | change ⟪directions 1, a.1⟫_ℝ = 0 at hj₁; change ⟪directions 1, a.2⟫_ℝ = 0 at hj₂
      | change ⟪directions 2, a.1⟫_ℝ = 0 at hj₁; change ⟪directions 2, a.2⟫_ℝ = 0 at hj₂
      | change ⟪directions 3, a.1⟫_ℝ = 0 at hj₁; change ⟪directions 3, a.2⟫_ℝ = 0 at hj₂
    all_goals
      simp only [axis0, axis1, axis2, axis3] at hi₁ hi₂ hj₁ hj₂
    · norm_num [hi₁, hi₂, hj₁, hj₂] at hm
    · norm_num [hi₁, hi₂, hj₁, hj₂] at hm
    · have h₁ : a.1 2 = -a.1 1 := by linarith
      have h₂ : a.2 2 = -a.2 1 := by linarith
      simp [hi₁, hi₂, h₁, h₂] at hm
    · norm_num [hi₁, hi₂, hj₁, hj₂] at hm
    · have h₁ : a.1 2 = -a.1 0 := by linarith
      have h₂ : a.2 2 = -a.2 0 := by linarith
      simp [hi₁, hi₂, h₁, h₂] at hm
    · have h₁ : a.1 1 = -a.1 0 := by linarith
      have h₂ : a.2 1 = -a.2 0 := by linarith
      simp [hi₁, hi₂, h₁, h₂] at hm
  rcases lt_or_gt_of_ne hn with h | h
  · exact excl i j h hi hj
  · exact excl j i h hj hi

private theorem variation_ext {a u : Frame} (ha : orthonormalPair a)
    (h : ∀ i, axisPoly i a = 0 ∨ axisPoly i u = 0) : u = 0 := by
  by_cases hx : ∃ i, axisPoly i a = 0
  · obtain ⟨i, hi⟩ := hx
    have H (j : Fin 4) (hj : i ≠ j) : axisPoly j u = 0 :=
      (h j).resolve_left (fun hj' => hj (invisible_unique a ha hi hj'))
    fin_cases i
    · have ha₁ := H 1 (by decide)
      have ha₂ := H 2 (by decide)
      have ha₃ := H 3 (by decide)
      apply axis_ext u _ ha₁ ha₂
      simp only [axis_zero_iff, axis0, axis1, axis2, axis3] at ha₁ ha₂ ha₃ ⊢
      exact ⟨by linarith [ha₁.1, ha₂.1, ha₃.1], by linarith [ha₁.2, ha₂.2, ha₃.2]⟩
    · have ha₀ := H 0 (by decide)
      have ha₂ := H 2 (by decide)
      have ha₃ := H 3 (by decide)
      apply axis_ext u ha₀ _ ha₂
      simp only [axis_zero_iff, axis0, axis1, axis2, axis3] at ha₀ ha₂ ha₃ ⊢
      exact ⟨by linarith [ha₀.1, ha₂.1, ha₃.1], by linarith [ha₀.2, ha₂.2, ha₃.2]⟩
    · have ha₀ := H 0 (by decide)
      have ha₁ := H 1 (by decide)
      have ha₃ := H 3 (by decide)
      apply axis_ext u ha₀ ha₁
      simp only [axis_zero_iff, axis0, axis1, axis2, axis3] at ha₀ ha₁ ha₃ ⊢
      exact ⟨by linarith [ha₀.1, ha₁.1, ha₃.1], by linarith [ha₀.2, ha₁.2, ha₃.2]⟩
    · exact axis_ext u (H 0 (by decide)) (H 1 (by decide)) (H 2 (by decide))
  · push Not at hx
    exact axis_ext u ((h 0).resolve_left (hx 0)) ((h 1).resolve_left (hx 1)) ((h 2).resolve_left (hx 2))

private theorem axisPoly_sub {a b u : Frame} {d : ℝ} (hd : a - b = d • u) (i : Fin 4) :
    axisPoly i a - axisPoly i b = C d * axisPoly i u := by
  have h₁ : ⟪directions i, a.1⟫_ℝ - ⟪directions i, b.1⟫_ℝ = d * ⟪directions i, u.1⟫_ℝ := by
    simpa [inner_sub_right, real_inner_smul_right] using congrArg (fun f : Frame => ⟪directions i, f.1⟫_ℝ) hd
  have h₂ : ⟪directions i, a.2⟫_ℝ - ⟪directions i, b.2⟫_ℝ = d * ⟪directions i, u.2⟫_ℝ := by
    simpa [inner_sub_right, real_inner_smul_right] using congrArg (fun f : Frame => ⟪directions i, f.2⟫_ℝ) hd
  simp only [axisPoly, lin, mul_add, ← mul_assoc, ← map_mul, ← h₁, ← h₂, map_sub]
  ring

/-- Descending through the four degrees recovers the frame difference. At coincident
frames, at most one probe vanishes on the plane, and the other probes detect the variation. -/
private theorem signal_nonzero {a b u : Frame} {d : ℝ} (ha : orthonormalPair a)
    (hu : u ≠ 0) (hd : a - b = d • u) : ∃ w, unitCircle w ∧ signal a b u w ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hpoly := signal_zero_poly a b u h
  have recover (i : Fin 4) (hi : q ^ 2 ∣ momentPoly a b u i) :
      momentPoly a b u i = 0 ∧ (axisPoly i a = 0 ∨ axisPoly i u = 0) := by
    by_cases hz : d = 0
    · have hab : a = b := sub_eq_zero.mp (by simpa [hz] using hd)
      have hdiag : momentPoly a b u i = C (degree i : ℝ) * axisPoly i a ^ (degree i - 1) * axisPoly i u := by
        rw [← hab, momentPoly, sec_diag, map_natCast, mul_comm]
      rw [hdiag] at hi
      have hh := variation_coords (Nat.zero_lt_of_lt (degree_gt_one i)) hi
      rcases hh with hh | hh
      · change axisPoly i a = 0 at hh
        refine ⟨?_, Or.inl hh⟩
        rw [hdiag, hh, zero_pow (by have := degree_gt_one i; omega), mul_zero, zero_mul]
      · have hh' := (axis_zero_iff i u).mpr hh
        exact ⟨by simp [momentPoly, hh'], Or.inr hh'⟩
    · have hmul : C d * momentPoly a b u i = axisPoly i a ^ degree i - axisPoly i b ^ degree i := by
        rw [momentPoly, ← mul_assoc, ← axisPoly_sub hd, sec_eq]
      have hh := dvd_mul_of_dvd_right hi (C d)
      rw [hmul] at hh
      have heq := odd_pow_coords (degree_odd i) hh
      have hEq : axisPoly i a = axisPoly i b := by simp only [axisPoly, heq.1, heq.2]
      have hzero := axisPoly_sub hd i
      rw [hEq, sub_self] at hzero
      have hh' := (mul_eq_zero.mp hzero.symm).resolve_left (by simpa using hz)
      exact ⟨by simp [momentPoly, hh'], Or.inr hh'⟩
  have allZero := stack_zero hpoly (fun i hi => (recover i hi).1)
  exact hu (variation_ext ha (fun i => (recover i (by rw [allZero i]; exact dvd_zero _)).2))

private abbrev PoseData := Frame × Frame × Frame × ℝ

private def poseSet : Set PoseData := { z |
  orthonormalPair z.1 ∧ orthonormalPair z.2.1 ∧ ‖z.2.2.1‖ = 1 ∧ |z.2.2.2| ≤ 2 ∧
  z.1 - z.2.1 = z.2.2.2 • z.2.2.1 }

private theorem poseSet_compact : IsCompact poseSet := by
  have closed (f : PoseData → Frame) (hf : Continuous f) : IsClosed {z | orthonormalPair (f z)} := by
    change IsClosed ({z | ‖(f z).1‖ = 1} ∩ ({z | ‖(f z).2‖ = 1} ∩ {z | ⟪(f z).1, (f z).2⟫_ℝ = 0}))
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))
  have hc : IsClosed poseSet := by
    unfold poseSet
    refine (closed Prod.fst continuous_fst).inter ((closed (fun z => z.2.1) (by fun_prop)).inter (?_))
    have hnorm : Continuous (fun z : PoseData => ‖z.2.2.1‖) := by fun_prop
    have habs : Continuous (fun z : PoseData => |z.2.2.2|) := by fun_prop
    have hsub : Continuous (fun z : PoseData => z.1 - z.2.1) := by fun_prop
    have hsmul : Continuous (fun z : PoseData => z.2.2.2 • z.2.2.1) := by fun_prop
    exact (isClosed_eq hnorm continuous_const).inter
      ((isClosed_le habs continuous_const).inter (isClosed_eq hsub hsmul))
  apply (isCompact_closedBall (0 : PoseData) 2).of_isClosed_subset hc
  rintro ⟨a, b, u, d⟩ ⟨⟨ha₁, ha₂, _⟩, ⟨hb₁, hb₂, _⟩, hu, hd, _⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def (b, u, d),
    Prod.norm_def (u, d), Prod.norm_def a, Prod.norm_def b, Real.norm_eq_abs, ha₁, ha₂, hb₁, hb₂, hu]
  simp [hd]

private theorem continuous_signal (w : ℝ × ℝ) :
    Continuous (fun z : PoseData => signal z.1 z.2.1 z.2.2.1 w) := by
  have h (w : ℝ × ℝ) : Continuous (fun z : PoseData => rawSignal z.1 z.2.1 z.2.2.1 w) := by
    unfold rawSignal
    apply continuous_finsetSum
    intro i _
    unfold moment
    have hread : Continuous (fun f : Frame => readout i f w) := by unfold readout plane; fun_prop
    have ha : Continuous (fun z : PoseData => readout i z.1 w) := hread.comp continuous_fst
    have hb : Continuous (fun z : PoseData => readout i z.2.1 w) :=
      hread.comp (continuous_fst.comp continuous_snd)
    have hu : Continuous (fun z : PoseData => readout i z.2.2.1 w) :=
      hread.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    exact hu.mul ((continuous_sec (degree i)).comp (ha.prodMk hb))
  unfold signal
  exact ((h w).sub (continuous_const.mul (h (1, 0)))).sub (continuous_const.mul (h (0, 1)))

private theorem uniform_signal : ∃ ε > 0, ∀ z ∈ poseSet,
    ∃ w, unitCircle w ∧ ε < |signal z.1 z.2.1 z.2.2.1 w| := by
  classical
  let I := {e : ℝ // 0 < e}
  let W := {w : ℝ × ℝ // unitCircle w}
  let O (e : I) := ⋃ w : W, { z : PoseData | (e : ℝ) < |signal z.1 z.2.1 z.2.2.1 w| }
  let : Nonempty I := ⟨⟨1, by norm_num⟩⟩
  have hopen (e : I) : IsOpen (O e) :=
    isOpen_iUnion (fun (w : W) => isOpen_lt continuous_const (continuous_signal (w : ℝ × ℝ)).abs)
  have hcover : poseSet ⊆ ⋃ e, O e := by
    intro z hz
    have hu : z.2.2.1 ≠ 0 := by
      intro he
      have := hz.2.2.1
      simp [he] at this
    obtain ⟨w, hw, hsig⟩ := signal_nonzero hz.1 hu hz.2.2.2.2
    have hp := abs_pos.mpr hsig
    exact Set.mem_iUnion.mpr ⟨⟨_, half_pos hp⟩,
      Set.mem_iUnion.mpr ⟨⟨w, hw⟩, half_lt_self hp⟩⟩
  have hmono (e f : I) (h : (e : ℝ) ≤ f) : O f ⊆ O e := by
    intro z hz
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨w, lt_of_le_of_lt h hw⟩
  have hd : Directed (· ⊆ ·) O := by
    intro e f
    let g : I := ⟨min e.val f.val, lt_min e.property f.property⟩
    exact ⟨g, hmono g e (min_le_left _ _), hmono g f (min_le_right _ _)⟩
  obtain ⟨e, he⟩ := poseSet_compact.elim_directed_cover O hopen hcover hd
  refine ⟨e, e.property, ?_⟩
  intro z hz
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (he hz)
  exact ⟨w, w.property, hw⟩

private theorem plane_unit {f : Frame} (hf : orthonormalPair f) {w : ℝ × ℝ} (hw : unitCircle w) :
    ‖plane f w‖ = 1 := by
  obtain ⟨hr, hs, hrs⟩ := hf
  have h : ‖plane f w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    have hw' : w.1 ^ 2 + w.2 ^ 2 = 1 := hw
    have hsr : ⟪f.2, f.1⟫_ℝ = 0 := (real_inner_comm _ _).trans hrs
    simp only [plane, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hrs, hsr, real_inner_self_eq_norm_sq, norm_smul, hr, hs, Real.norm_eq_abs, mul_one, sq_abs]
    linear_combination hw'
  nlinarith [norm_nonneg (plane f w)]

private theorem plane_neg (f : Frame) (w : ℝ × ℝ) : plane f (-w.1, -w.2) = -plane f w := by
  simp [plane, neg_smul, add_comm]

private theorem abs_unit_le {w : ℝ × ℝ} (hw : unitCircle w) : |w.1| ≤ 1 ∧ |w.2| ≤ 1 := by
  unfold unitCircle at hw
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]

private theorem plane_dist_le (a b : Frame) {w : ℝ × ℝ} (hw : unitCircle w) :
    ‖plane a w - plane b w‖ ≤ 2 * ‖a - b‖ := by
  have hh : plane a w - plane b w =
      w.1 • (a.1 - b.1) + w.2 • (a.2 - b.2) := by simp only [plane, smul_sub]; abel
  rw [hh]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Prod.norm_def]
  obtain ⟨h₁, h₂⟩ := abs_unit_le hw
  have hv₁ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (a.1 - b.1))
  have hv₂ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (a.2 - b.2))
  have h₃ : ‖a.1 - b.1‖ ≤ max ‖(a - b).1‖ ‖(a - b).2‖ := le_max_left _ _
  have h₄ : ‖a.2 - b.2‖ ≤ max ‖(a - b).1‖ ‖(a - b).2‖ := le_max_right _ _
  linarith

private theorem rawSignal_eq {a b u : Frame} {d : ℝ} (h : a - b = d • u) (w : ℝ × ℝ) :
    d * rawSignal a b u w = perturbation (plane a w) - perturbation (plane b w) := by
  unfold rawSignal perturbation
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hread : readout i a w - readout i b w = d * readout i u w := by
    have hl : plane a w - plane b w = d • plane u w := by
      have h₁ : a.1 - b.1 = d • u.1 := congrArg Prod.fst h
      have h₂ : a.2 - b.2 = d • u.2 := congrArg Prod.snd h
      rw [show plane a w - plane b w = w.1 • (a.1 - b.1) + w.2 • (a.2 - b.2) by
        simp only [plane, smul_sub]; abel, h₁, h₂]
      simp only [plane, smul_add, smul_smul, mul_comm]
    simpa [readout, inner_sub_right, real_inner_smul_right] using congrArg (inner ℝ (directions i)) hl
  rw [moment, ← mul_assoc, ← hread, sec_eq]
  rfl

private def remainder : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, x, y => sec n x y + y * remainder n x y

private theorem remainder_eq (n : ℕ) (x y : ℝ) :
    sec n x y - (n : ℝ) * y ^ (n - 1) = (x - y) * remainder n x y := by
  induction n with
  | zero => simp [sec, remainder]
  | succ n ih =>
    cases n with
    | zero => simp [sec, remainder]
    | succ n =>
      have hn := sec_eq (n + 1) x y
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one] at ih ⊢
      rw [sec, remainder]
      rw [pow_succ y n]
      linear_combination -hn + y * ih

private theorem continuous_remainder (n : ℕ) : Continuous (fun p : ℝ × ℝ => remainder n p.1 p.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_sec n).add (continuous_snd.mul ih)

private def gradient (v : V) : V :=
  ∑ i : Fin 4, ((degree i : ℝ) * ⟪directions i, v⟫_ℝ ^ (degree i - 1)) • directions i

private def trace (R : ℝ) (v : V) : ℝ := R + perturbation v

private def contact (R : ℝ) (v : V) : V :=
  (trace R v - ⟪gradient v, v⟫_ℝ) • v + gradient v

private def curvatureBound (u v : V) : ℝ := ∑ i : Fin 4,
  |remainder (degree i) ⟪directions i, v⟫_ℝ ⟪directions i, u⟫_ℝ| * ‖directions i‖ ^ 2

private theorem continuous_perturbation : Continuous perturbation := by
  unfold perturbation
  fun_prop

private theorem continuous_gradient : Continuous gradient := by
  unfold gradient
  fun_prop

private theorem continuous_contact (R : ℝ) : Continuous (contact R) := by
  have hp := continuous_perturbation
  have hg := continuous_gradient
  unfold contact trace
  fun_prop

private theorem continuous_curvatureBound : Continuous (fun p : V × V => curvatureBound p.1 p.2) := by
  unfold curvatureBound
  apply continuous_finsetSum
  intro i _
  have hh : Continuous (fun p : V × V => (⟪directions i, p.2⟫_ℝ, ⟪directions i, p.1⟫_ℝ)) := by
    fun_prop
  exact (((continuous_remainder (degree i)).comp hh).abs).mul continuous_const

private theorem curvature_nonneg (u v : V) : 0 ≤ curvatureBound u v := by
  unfold curvatureBound
  positivity

private theorem curvature_bound (u v : V) :
    -curvatureBound u v * ‖v - u‖ ^ 2 ≤ perturbation v - perturbation u - ⟪gradient u, v - u⟫_ℝ := by
  unfold curvatureBound perturbation gradient
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, sum_inner,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  let a := directions i
  let n := degree i
  let x := ⟪a, v⟫_ℝ
  let y := ⟪a, u⟫_ℝ
  have hsub : ⟪a, v - u⟫_ℝ = x - y := by rw [inner_sub_right]
  change -(|remainder n x y| * ‖a‖ ^ 2) * ‖v - u‖ ^ 2 ≤
    x ^ n - y ^ n - ⟪((n : ℝ) * y ^ (n - 1)) • a, v - u⟫_ℝ
  rw [real_inner_smul_left, hsub]
  have heq : x ^ n - y ^ n - (n : ℝ) * y ^ (n - 1) * (x - y) =
      (x - y) ^ 2 * remainder n x y := by
    linear_combination (x - y) * remainder_eq n x y - sec_eq n x y
  rw [heq]
  have hinner : |x - y| ≤ ‖a‖ * ‖v - u‖ := by rw [← hsub]; exact abs_real_inner_le_norm _ _
  have hsq : (x - y) ^ 2 ≤ ‖a‖ ^ 2 * ‖v - u‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs (x - y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hinner _
  calc
    -(|remainder n x y| * ‖a‖ ^ 2) * ‖v - u‖ ^ 2 =
        -(‖a‖ ^ 2 * ‖v - u‖ ^ 2 * |remainder n x y|) := by ring
    _ ≤ -((x - y) ^ 2 * |remainder n x y|) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))
    _ ≤ (x - y) ^ 2 * remainder n x y := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (sq_nonneg _)

private theorem contact_eq (R : ℝ) {v : V} (hv : ‖v‖ = 1) : ⟪contact R v, v⟫_ℝ = trace R v := by
  simp [contact, inner_add_left, real_inner_smul_left, hv]

/-- The radius term dominates the quadratic remainder on the sphere, giving a
support point in every direction and a uniform quadratic gap away from it. -/
private theorem exists_radius : ∃ R : ℝ, (∀ v : V, ‖v‖ = 1 → 2 ≤ trace R v) ∧
    (∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ ^ 2 ≤ trace R v - ⟪contact R u, v⟫_ℝ) ∧
    (∀ v : V, ‖v‖ = 1 → 9 * |perturbation v| + 3 ≤ R) := by
  let K := Metric.sphere (0 : V) 1
  have hK : IsCompact K := isCompact_sphere _ _
  let f (z : V × V) :=
    2 * curvatureBound z.1 z.2 + |perturbation z.1 - ⟪gradient z.1, z.1⟫_ℝ| +
      9 * |perturbation z.1| + 3
  have hf : Continuous f := by
    have hb := continuous_curvatureBound
    have hp := continuous_perturbation
    have hg := continuous_gradient
    change Continuous (fun z : V × V =>
      2 * (fun t : V × V => curvatureBound t.1 t.2) z + |perturbation z.1 - ⟪gradient z.1, z.1⟫_ℝ| +
        9 * |perturbation z.1| + 3)
    fun_prop
  obtain ⟨R, hR⟩ := (hK.prod hK).bddAbove_image hf.continuousOn
  have hbound (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : f (u, v) ≤ R :=
    hR (Set.mem_image_of_mem f (by simpa [K, Metric.mem_sphere, dist_zero_right] using And.intro hu hv))
  refine ⟨R, ?_, ?_, ?_⟩
  · intro v hv
    have h := hbound v v hv hv
    dsimp [f] at h
    unfold trace
    linarith [curvature_nonneg v v, abs_nonneg (perturbation v - ⟪gradient v, v⟫_ℝ),
      neg_abs_le (perturbation v), abs_nonneg (perturbation v)]
  · intro u v hu hv
    have h := hbound u v hu hv
    dsimp [f] at h
    have hc : curvatureBound u v + 1 ≤ (trace R u - ⟪gradient u, u⟫_ℝ) / 2 := by
      unfold trace
      linarith [neg_abs_le (perturbation u - ⟪gradient u, u⟫_ℝ), abs_nonneg (perturbation u)]
    have he : 1 - ⟪u, v⟫_ℝ = ‖v - u‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real, hu, hv, real_inner_comm v u]
      ring
    have hgap : trace R v - ⟪contact R u, v⟫_ℝ =
        (trace R u - ⟪gradient u, u⟫_ℝ) * (1 - ⟪u, v⟫_ℝ) +
          (perturbation v - perturbation u - ⟪gradient u, v - u⟫_ℝ) := by
      simp only [contact, trace, inner_add_left, real_inner_smul_left, inner_sub_right]
      ring
    rw [hgap, he]
    nlinarith [curvature_bound u v, mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v - u‖)]
  · intro v hv
    have h := hbound v v hv hv
    dsimp [f] at h
    linarith [curvature_nonneg v v, abs_nonneg (perturbation v - ⟪gradient v, v⟫_ℝ)]

private theorem small_simplex : ∃ T : Finset V,
    (interior (convexHull ℝ (T : Set V))).Nonempty ∧ ∀ x ∈ T, ‖x‖ ≤ 1 := by
  classical
  let B := Metric.ball (0 : V) 1
  have hB : B.Nonempty := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hs : affineSpan ℝ B = ⊤ := Metric.isOpen_ball.affineSpan_eq_top hB
  obtain ⟨t, hsub, b, hb⟩ := AffineBasis.exists_affine_subbasis hs
  have hfinite : t.Finite := b.finite_set
  let : Fintype t := hfinite.fintype
  refine ⟨hfinite.toFinset, ?_, ?_⟩
  · have hr : Set.range b = t := by
      rw [hb]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [Set.Finite.coe_toFinset, ← hr]
    exact ⟨_, b.centroid_mem_interior_convexHull⟩
  · intro x hx
    have hh := hsub (hfinite.mem_toFinset.mp hx)
    exact le_of_lt (by simpa [B, Metric.mem_ball, dist_zero_right] using hh)

private def vertexSupport {S : Finset V} (hS : S.Nonempty) (u : V) : ℝ :=
  S.sup' hS fun x => ⟪x, u⟫_ℝ

private theorem le_vertexSupport {S : Finset V} (hS : S.Nonempty) {x : V} (hx : x ∈ S) (u : V) :
    ⟪x, u⟫_ℝ ≤ vertexSupport hS u := Finset.le_sup' (fun y => ⟪y, u⟫_ℝ) hx

private theorem vertexSupport_attained {S : Finset V} (hS : S.Nonempty) (u : V) :
    ∃ x ∈ S, vertexSupport hS u = ⟪x, u⟫_ℝ := Finset.exists_mem_eq_sup' hS _

/-- The support error on the unit sphere has arbitrarily small Lipschitz constant. -/
private theorem polytope_approx {R : ℝ} (hR : ∀ v : V, ‖v‖ = 1 → 2 ≤ trace R v)
    (hgap : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ ^ 2 ≤ trace R v - ⟪contact R u, v⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset V) (hne : S.Nonempty), (interior (convexHull ℝ (S : Set V))).Nonempty ∧
      (∀ v : V, ‖v‖ = 1 → trace R v - 1 / 2 ≤ vertexSupport hne v ∧ vertexSupport hne v ≤ trace R v) ∧
      ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 →
        (vertexSupport hne v - trace R v) - (vertexSupport hne u - trace R u) ≤ ε * ‖v - u‖ := by
  classical
  let K := Metric.sphere (0 : V) 1
  have memK (v : V) : v ∈ K ↔ ‖v‖ = 1 := by simp [K]
  have hK : IsCompact K := isCompact_sphere _ _
  have hcon := hK.uniformContinuousOn_of_continuous (continuous_contact R).continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.mp hcon (ε / 2) (by linarith)
  let η := min (1 / 2 : ℝ) (min (δ ^ 2 / 2) (ε * δ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 / 2 := min_le_left _ _
  have hη₂ : η ≤ δ ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ ε * δ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨F, hFsub, hFfin, hFcover⟩ := (hK.image (continuous_contact R)).finite_cover_balls hη
  obtain ⟨T, hT, hTnorm⟩ := small_simplex
  let S := hFfin.toFinset ∪ T
  have hneT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hT.mono interior_subset
    obtain ⟨y, hy⟩ := (convexHull_nonempty_iff.mp ⟨x, hx⟩)
    exact ⟨y, hy⟩
  have hne : S.Nonempty := hneT.mono Finset.subset_union_right
  have hInt : (interior (convexHull ℝ (S : Set V))).Nonempty :=
    hT.mono (interior_mono (convexHull_mono (by intro x hx; exact Finset.mem_union_right _ hx)))
  let H := vertexSupport hne
  have hbounds (v : V) (hv : ‖v‖ = 1) : trace R v - η ≤ H v ∧ H v ≤ trace R v := by
    constructor
    · have hcov := hFcover (Set.mem_image_of_mem (contact R) ((memK v).2 hv))
      obtain ⟨x, hxF, hxball⟩ := Set.mem_iUnion₂.mp hcov
      have hxS : x ∈ S := Finset.mem_union_left _ (hFfin.mem_toFinset.mpr hxF)
      have hi := le_vertexSupport hne hxS v
      have hball : ‖contact R v - x‖ < η := by simpa [dist_eq_norm] using hxball
      have hn := real_inner_le_norm (contact R v - x) v
      rw [inner_sub_left, contact_eq R hv, hv, mul_one] at hn
      linarith
    · refine Finset.sup'_le _ _ (fun x hx => ?_)
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨u, hu, rfl⟩ := hFsub (hFfin.mem_toFinset.mp hx)
        linarith [hgap u v ((memK u).1 hu) hv, sq_nonneg ‖v - u‖]
      · have hh := real_inner_le_norm x v
        rw [hv, mul_one] at hh
        linarith [hTnorm x hx, hR v hv]
  have hclose (v : V) (hv : ‖v‖ = 1) :
      ∃ x ∈ S, H v = ⟪x, v⟫_ℝ ∧ ‖x - contact R v‖ < ε / 2 := by
    obtain ⟨x, hx, hxH⟩ := vertexSupport_attained hne v
    refine ⟨x, hx, hxH, ?_⟩
    have hxF : x ∈ F := by
      rcases Finset.mem_union.mp hx with hxF | hxT
      · exact hFfin.mem_toFinset.mp hxF
      · exfalso
        have hh := real_inner_le_norm x v
        rw [hv, mul_one] at hh
        linarith [(hbounds v hv).1, hTnorm x hxT, hR v hv]
    obtain ⟨u, hu, rfl⟩ := hFsub hxF
    have hquad := hgap u v ((memK u).1 hu) hv
    have hz : dist u v < δ := by
      rw [dist_comm, dist_eq_norm]
      by_contra! hδ'
      have hm := pow_le_pow_left₀ hδ.le hδ' 2
      linarith [(hbounds v hv).1, sq_pos_of_pos hδ]
    simpa [dist_eq_norm] using hδc u hu v ((memK v).2 hv) hz
  refine ⟨S, hne, hInt, fun v hv => ⟨by linarith [(hbounds v hv).1], (hbounds v hv).2⟩, ?_⟩
  intro u v hu hv
  by_cases hd : ‖v - u‖ < δ
  · obtain ⟨x, hx, hxH, hxc⟩ := hclose v hv
    have hcv : ‖contact R v - contact R u‖ < ε / 2 := by
      exact (by simpa [dist_eq_norm] using hδc v ((memK v).2 hv) u ((memK u).2 hu) (by simpa [dist_eq_norm] using hd))
    have hnorm : ‖x - contact R u‖ ≤ ε := by
      have ht := norm_add_le (x - contact R v) (contact R v - contact R u)
      have he : x - contact R v + (contact R v - contact R u) = x - contact R u := by abel
      rw [he] at ht
      linarith
    have huv := hgap u v hu hv
    have huSup := le_vertexSupport hne hx u
    have hlin := real_inner_le_norm (x - contact R u) (v - u)
    have hmul := mul_le_mul_of_nonneg_right hnorm (norm_nonneg (v - u))
    simp only [inner_sub_left, inner_sub_right, contact_eq R hu] at hlin
    change H v - trace R v - (H u - trace R u) ≤ _
    linarith [sq_nonneg ‖v - u‖]
  · have hd' := le_of_not_gt hd
    have hmul := mul_le_mul_of_nonneg_left hd' hε.le
    change H v - trace R v - (H u - trace R u) ≤ _
    linarith [(hbounds v hv).2, (hbounds u hu).1]


open Matrix OMA.S_mo_499720

private abbrev coords : V ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def rotationFrame (M : Mat) : Frame :=
  (coords.symm (M 0), coords.symm (M 1))

private theorem mulVec_coords (M : Mat) (v : V) (i : Fin 3) :
    (M *ᵥ coords v) i = ⟪v, coords.symm (M i)⟫_ℝ := by
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply]

private theorem rows_inner {M : Mat} (hM : Mᵀ * M = 1) (i j : Fin 3) :
    ⟪coords.symm (M i), coords.symm (M j)⟫_ℝ = (1 : Mat) i j := by
  have h : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  have hij := congrArg (fun N : Mat => N i j) h
  simpa [PiLp.inner_apply, Matrix.mul_apply, mul_comm] using hij

private theorem row_norm {M : Mat} (hM : Mᵀ * M = 1) (i : Fin 3) : ‖coords.symm (M i)‖ = 1 := by
  have h : ‖coords.symm (M i)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, rows_inner hM]
    simp
  nlinarith [norm_nonneg (coords.symm (M i))]

private theorem rotation_orthonormal {M : Mat} (hM : Mᵀ * M = 1) :
    orthonormalPair (rotationFrame M) :=
  ⟨row_norm hM 0, row_norm hM 1, by
    change ⟪coords.symm (M 0), coords.symm (M 1)⟫_ℝ = 0
    rw [rows_inner hM]
    simp⟩

private theorem plane_perp {M : Mat} (hM : Mᵀ * M = 1) (w : ℝ × ℝ) :
    ⟪plane (rotationFrame M) w, coords.symm (M 2)⟫_ℝ = 0 := by
  simp only [plane, rotationFrame, inner_add_left, real_inner_smul_left, rows_inner hM]
  simp

private def planarFunctional (w : ℝ × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun y => w.1 * y 0 + w.2 * y 1
  map_add' := by intro x y; simp only [Pi.add_apply]; ring
  map_smul' := by intro c x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem planarFunctional_surj {w : ℝ × ℝ} (hw : unitCircle w) :
    Function.Surjective (planarFunctional w) := by
  intro z
  refine ⟨![z * w.1, z * w.2], ?_⟩
  change w.1 * (z * w.1) + w.2 * (z * w.2) = z
  have hw' : w.1 ^ 2 + w.2 ^ 2 = 1 := hw
  linear_combination z * hw'

private theorem planarFunctional_shadow (M : Mat) (w : ℝ × ℝ) (v : V) :
    planarFunctional w (shadowPoint (M *ᵥ coords v)) = ⟪v, plane (rotationFrame M) w⟫_ℝ := by
  change w.1 * (M *ᵥ coords v) 0 + w.2 * (M *ᵥ coords v) 1 = _
  rw [mulVec_coords, mulVec_coords]
  simp [plane, rotationFrame, inner_add_right, real_inner_smul_right]

/-- The planar readout of a moved point splits into the rotated part and the translation. -/
private theorem shadow_move (M N : Mat) (c : Space) (w : ℝ × ℝ) (v : V) :
    planarFunctional w (shadowPoint (M *ᵥ (N *ᵥ coords v) + c)) =
      ⟪v, plane (rotationFrame (M * N)) w⟫_ℝ + planarFunctional w (shadowPoint c) := by
  rw [Matrix.mulVec_mulVec, ← planarFunctional_shadow, ← map_add]
  rfl

private theorem height_move (M N : Mat) (c : Space) (v : V) :
    height (M *ᵥ (N *ᵥ coords v) + c) = ⟪v, coords.symm ((M * N) 2)⟫_ℝ + c 2 := by
  change (M *ᵥ (N *ᵥ coords v) + c) 2 = _
  rw [Pi.add_apply, Matrix.mulVec_mulVec, mulVec_coords]

private theorem support_hull_le {S : Finset V} (hne : S.Nonempty) (u : V) {x : V}
    (hx : x ∈ convexHull ℝ (S : Set V)) : ⟪x, u⟫_ℝ ≤ vertexSupport hne u := by
  have hc : Convex ℝ {y : V | ⟪y, u⟫_ℝ ≤ vertexSupport hne u} := by
    intro x hx y hy a b ha hb hab
    change ⟪x, u⟫_ℝ ≤ vertexSupport hne u at hx
    change ⟪y, u⟫_ℝ ≤ vertexSupport hne u at hy
    change ⟪a • x + b • y, u⟫_ℝ ≤ vertexSupport hne u
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      _ ≤ a * vertexSupport hne u + b * vertexSupport hne u :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  exact (convexHull_min (fun y hy => le_vertexSupport hne hy u) hc) hx

private theorem neg_support_le {S : Finset V} (hne : S.Nonempty) {x : V} (hx : x ∈ S) (u : V) :
    -vertexSupport hne (-u) ≤ ⟪x, u⟫_ℝ := by
  have h := le_vertexSupport hne hx (-u)
  rw [inner_neg_right] at h
  linarith

private theorem continuous_vertexSupport {S : Finset V} (hne : S.Nonempty) :
    Continuous (vertexSupport hne) := by
  unfold vertexSupport
  exact Continuous.finset_sup'_apply hne (fun x _ => continuous_const.inner continuous_id)

private theorem norm_le_of_support {S : Finset V} (hne : S.Nonempty) {Rout : ℝ}
    (hR : ∀ v : V, ‖v‖ = 1 → vertexSupport hne v ≤ Rout) (h0 : 0 ≤ Rout) {x : V}
    (hx : x ∈ S) : ‖x‖ ≤ Rout := by
  by_cases hx0 : x = 0
  · simpa [hx0] using h0
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hi := le_vertexSupport hne hx (‖x‖⁻¹ • x)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hi
  have he : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
  linarith [hR _ hu]

/-- Bessel's inequality for an orthonormal pair. -/
private theorem bessel {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (y : V) :
    ⟪y, u⟫_ℝ ^ 2 + ⟪y, v⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := real_inner_self_nonneg (x := y - ⟪y, u⟫_ℝ • u - ⟪y, v⟫_ℝ • v)
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hyu : ⟪u, y⟫_ℝ = ⟪y, u⟫_ℝ := real_inner_comm y u
  have hyv : ⟪v, y⟫_ℝ = ⟪y, v⟫_ℝ := real_inner_comm y v
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    huu, hvv, huv, hvu, hyu, hyv] at h
  nlinarith [h]

/-- A twisted passage of a fat polytope yields a pose whose shadow is strictly inside the
stationary shadow in every planar direction. -/
private theorem no_passage {S : Finset V} (hne : S.Nonempty) {ρ Rout : ℝ} (hρ : 0 < ρ)
    (hfat : 4 * Rout ≤ 5 * ρ)
    (hH : ∀ v : V, ‖v‖ = 1 → ρ ≤ vertexSupport hne v ∧ vertexSupport hne v ≤ Rout)
    {A : Mat} (hA : Aᵀ * A = 1)
    (hpass : HasTwistedPassage (A.mulVec '' (coords '' convexHull ℝ (S : Set V)))) :
    ∃ Q : Mat, Qᵀ * Q = 1 ∧ ∃ t : Fin 2 → ℝ, ∀ w, unitCircle w →
      vertexSupport hne (plane (rotationFrame Q) w) + planarFunctional w t <
        vertexSupport hne (plane (rotationFrame A) w) := by
  classical
  obtain ⟨hole, low, high, Rp, b, -, -, -, hlow, hhigh, hRp, hmove⟩ := hpass
  obtain ⟨h01, hmid, -⟩ := hmove
  have memP (y : V) (hy : y ∈ S) :
      A *ᵥ coords y ∈ A.mulVec '' (coords '' convexHull ℝ (S : Set V)) :=
    ⟨coords y, ⟨y, subset_convexHull ℝ _ hy, rfl⟩, rfl⟩
  have hRout : 0 ≤ Rout := by
    have h := hH (coords.symm (A 2)) (row_norm hA 2)
    linarith
  -- The moving rotation.
  let Q : unitInterval → Mat := fun t => Rp t * A
  have hQ (t : unitInterval) : (Q t)ᵀ * Q t = 1 := by
    change (Rp t * A)ᵀ * (Rp t * A) = 1
    rw [Matrix.transpose_mul]
    calc Aᵀ * (Rp t)ᵀ * (Rp t * A) = Aᵀ * ((Rp t)ᵀ * Rp t) * A := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(hRp t).1, Matrix.mul_one, hA]
  let vQ : unitInterval → V := fun t => coords.symm (Q t 2)
  have hvQ (t : unitInterval) : ‖vQ t‖ = 1 := row_norm (hQ t) 2
  have hvQc : Continuous vQ := by
    have hR : Continuous fun t : unitInterval => Rp t * A := Rp.continuous.matrix_mul continuous_const
    exact coords.symm.continuous.comp ((continuous_apply 2).comp hR)
  have hbc : Continuous fun t : unitInterval => b t 2 := (continuous_apply 2).comp b.continuous
  have hHc := continuous_vertexSupport hne
  -- Heights of moved vertices.
  have hheight (t : unitInterval) (y : V) :
      height ((Rp t) *ᵥ (A *ᵥ coords y) + b t) = ⟪y, vQ t⟫_ℝ + b t 2 :=
    height_move _ _ _ _
  let lowFn : unitInterval → ℝ := fun t => -vertexSupport hne (-vQ t) + b t 2
  let highFn : unitInterval → ℝ := fun t => vertexSupport hne (vQ t) + b t 2
  let φ : unitInterval → ℝ := fun t => min (low - lowFn t) (high - highFn t)
  have hφc : Continuous φ := by
    have h1 : Continuous lowFn := ((hHc.comp hvQc.neg).neg).add hbc
    have h2 : Continuous highFn := (hHc.comp hvQc).add hbc
    exact (continuous_const.sub h1).min (continuous_const.sub h2)
  have hlh : low ≤ high := hhigh.2 hlow.1
  -- Fatness of the stationary copy.
  have hhighρ : ρ ≤ high := by
    obtain ⟨y, hy, hyH⟩ := vertexSupport_attained hne (coords.symm (A 2))
    have h := hhigh.2 ⟨_, memP y hy, rfl⟩
    change (A *ᵥ coords y) 2 ≤ high at h
    rw [mulVec_coords, ← hyH] at h
    linarith [(hH _ (row_norm hA 2)).1]
  have hlowρ : low ≤ -ρ := by
    obtain ⟨y, hy, hyH⟩ := vertexSupport_attained hne (-coords.symm (A 2))
    have h := hlow.2 ⟨_, memP y hy, rfl⟩
    change low ≤ (A *ᵥ coords y) 2 at h
    rw [mulVec_coords] at h
    rw [inner_neg_right] at hyH
    have hn : ‖-coords.symm (A 2)‖ = 1 := by rw [norm_neg]; exact row_norm hA 2
    linarith [(hH _ hn).1]
  -- Endpoints of the passage.
  have hφ0 : 0 < φ 0 := by
    obtain ⟨y₁, hy₁, hy₁H⟩ := vertexSupport_attained hne (-vQ 0)
    obtain ⟨y₂, hy₂, hy₂H⟩ := vertexSupport_attained hne (vQ 0)
    have h₁ := (h01 _ (memP y₁ hy₁)).1
    have h₂ := (h01 _ (memP y₂ hy₂)).1
    change height ((Rp 0) *ᵥ (A *ᵥ coords y₁) + b 0) < low at h₁
    change height ((Rp 0) *ᵥ (A *ᵥ coords y₂) + b 0) < low at h₂
    rw [hheight] at h₁ h₂
    rw [inner_neg_right] at hy₁H
    refine lt_min ?_ ?_
    · change 0 < low - (-vertexSupport hne (-vQ 0) + b 0 2)
      linarith
    · change 0 < high - (vertexSupport hne (vQ 0) + b 0 2)
      linarith
  have hφ1 : φ 1 < 0 := by
    obtain ⟨y₁, hy₁, hy₁H⟩ := vertexSupport_attained hne (-vQ 1)
    have h₁ := (h01 _ (memP y₁ hy₁)).2
    change high < height ((Rp 1) *ᵥ (A *ᵥ coords y₁) + b 1) at h₁
    rw [hheight] at h₁
    rw [inner_neg_right] at hy₁H
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    change low - (-vertexSupport hne (-vQ 1) + b 1 2) < 0
    linarith
  obtain ⟨τ, hτ⟩ := intermediate_value_univ 1 0 hφc ⟨hφ1.le, hφ0.le⟩
  have hτ₁ : 0 ≤ low - lowFn τ := hτ ▸ min_le_left _ _
  have hτ₂ : 0 ≤ high - highFn τ := hτ ▸ min_le_right _ _
  have hτ₃ : low - lowFn τ = 0 ∨ high - highFn τ = 0 := by
    rcases min_choice (low - lowFn τ) (high - highFn τ) with h | h
    · left; rw [← h]; exact hτ
    · right; rw [← h]; exact hτ
  change 0 ≤ low - (-vertexSupport hne (-vQ τ) + b τ 2) at hτ₁
  change 0 ≤ high - (vertexSupport hne (vQ τ) + b τ 2) at hτ₂
  change low - (-vertexSupport hne (-vQ τ) + b τ 2) = 0 ∨
    high - (vertexSupport hne (vQ τ) + b τ 2) = 0 at hτ₃
  refine ⟨Q τ, hQ τ, shadowPoint (b τ), fun w hw => ?_⟩
  -- A supporting vertex in a horizontal direction.
  let u' := plane (rotationFrame (Q τ)) w
  have hu' : ‖u'‖ = 1 := plane_unit (rotation_orthonormal (hQ τ)) hw
  have hperp : ⟪u', vQ τ⟫_ℝ = 0 := plane_perp (hQ τ) w
  obtain ⟨y, hy, hyH⟩ := vertexSupport_attained hne u'
  have hyv := le_vertexSupport hne hy (vQ τ)
  have hyv' := neg_support_le hne hy (vQ τ)
  have hin : height ((Rp τ) *ᵥ (A *ᵥ coords y) + b τ) ∈ Set.Icc low high := by
    rw [hheight]
    refine ⟨?_, by linarith⟩
    rcases hτ₃ with h | h
    · linarith
    · have hny := norm_le_of_support hne (fun v hv => (hH v hv).2) hRout hy
      have hb := bessel hu' (hvQ τ) hperp y
      have hρu := (hH u' hu').1
      have hvR := (hH (vQ τ) (hvQ τ)).2
      have hc : 0 ≤ 2 * ρ - Rout := by linarith
      have hsq : ⟪y, vQ τ⟫_ℝ ^ 2 ≤ (2 * ρ - Rout) ^ 2 := by
        nlinarith [norm_nonneg y, mul_le_mul hny hny (norm_nonneg y) hRout]
      have hlo := (abs_le_of_sq_le_sq' hsq hc).1
      linarith
  have hint := hmid τ _ (memP y hy) hin
  change shadowPoint ((Rp τ) *ᵥ (A *ᵥ coords y) + b τ) ∈ interior (shadowPoint ''
    (A.mulVec '' (coords '' convexHull ℝ (S : Set V)))) at hint
  have hLe : planarFunctional w '' (shadowPoint '' (A.mulVec '' (coords '' convexHull ℝ (S : Set V))))
      ⊆ Set.Iic (vertexSupport hne (plane (rotationFrame A) w)) := by
    rintro _ ⟨_, ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    change planarFunctional w (shadowPoint (A *ᵥ coords z)) ≤ _
    rw [planarFunctional_shadow]
    exact support_hull_le hne _ hz
  have hOpen : IsOpenMap (planarFunctional w) :=
    IsModuleTopology.isOpenMap_of_surjective (planarFunctional_surj hw)
  have hm := (isOpenMap_iff_image_interior.mp hOpen _) (Set.mem_image_of_mem _ hint)
  have hn := interior_mono hLe hm
  rw [interior_Iic, Set.mem_Iio, shadow_move] at hn
  change ⟪y, u'⟫_ℝ + _ < _ at hn
  rw [← hyH] at hn
  exact hn

private theorem coords_hull {S : Finset V} [DecidableEq (Fin 3 → ℝ)] :
    coords '' convexHull ℝ (S : Set V) =
      convexHull ℝ ((S.image coords : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
  change (coords : V →L[ℝ] (Fin 3 → ℝ)).toLinearMap '' convexHull ℝ (S : Set V) = _
  rw [LinearMap.image_convexHull, Finset.coe_image]
  rfl

/-- Opposite planar directions bound the absolute support difference, and subtracting
the linear part removes the translation. The uniform separation then rules out containment. -/
private theorem no_containment {R k : ℝ} (hk : 0 < k)
    (hSignal : ∀ z ∈ poseSet, ∃ w, unitCircle w ∧ k < |signal z.1 z.2.1 z.2.2.1 w|)
    (H : V → ℝ)
    (hApprox : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 →
        (H v - trace R v) - (H u - trace R u) ≤ (k / 8) * ‖v - u‖)
    {a b : Frame} (ha : orthonormalPair a) (hb : orthonormalPair b) (t : Fin 2 → ℝ)
    (h : ∀ w, unitCircle w → H (plane a w) + planarFunctional w t < H (plane b w)) : False := by
  have he₀ : unitCircle (1, 0) := by norm_num [unitCircle]
  have he₁ : unitCircle (0, 1) := by norm_num [unitCircle]
  have hneg (w : ℝ × ℝ) (hw : unitCircle w) : unitCircle (-w.1, -w.2) := by
    simpa [unitCircle] using hw
  by_cases hab : a = b
  · have h₁ := h (1, 0) he₀
    have h₂ := h (-1, 0) (by norm_num [unitCircle])
    rw [hab] at h₁ h₂
    change H (plane b (1, 0)) + (1 * t 0 + 0 * t 1) < H (plane b (1, 0)) at h₁
    change H (plane b (-1, 0)) + (-1 * t 0 + 0 * t 1) < H (plane b (-1, 0)) at h₂
    linarith
  let d := ‖a - b‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  let u := d⁻¹ • (a - b)
  have hdu : a - b = d • u := by
    rw [show d • u = (d * d⁻¹) • (a - b) by simp only [u, smul_smul], mul_inv_cancel₀ hd.ne', one_smul]
  have hun : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖d⁻¹‖ * d by exact norm_smul _ _, norm_inv, Real.norm_eq_abs,
      abs_of_pos hd, inv_mul_cancel₀ hd.ne']
  have hdn : |d| ≤ 2 := by
    have hna : ‖a‖ = 1 := by rw [Prod.norm_def, ha.1, ha.2.1, max_self]
    have hnb : ‖b‖ = 1 := by rw [Prod.norm_def, hb.1, hb.2.1, max_self]
    rw [abs_of_pos hd]
    exact (norm_sub_le a b).trans (by rw [hna, hnb]; norm_num)
  obtain ⟨w, hw, hsig⟩ := hSignal (a, b, u, d) ⟨ha, hb, hun, hdn, hdu⟩
  let g (v : ℝ × ℝ) := perturbation (plane a v) - perturbation (plane b v) + planarFunctional v t
  have hg (v : ℝ × ℝ) (hv : unitCircle v) : g v ≤ (k / 4) * d := by
    have hs := h v hv
    have hA := hApprox (plane a v) (plane b v) (plane_unit ha hv) (plane_unit hb hv)
    have hd' := plane_dist_le a b hv
    rw [norm_sub_rev] at hd'
    have hm := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ k / 8)
    unfold g trace at *
    linarith
  have hgneg (v : ℝ × ℝ) : g (-v.1, -v.2) = -g v := by
    unfold g
    rw [plane_neg, plane_neg, perturbation_odd, perturbation_odd]
    change -perturbation (plane a v) - -perturbation (plane b v) + (-v.1 * t 0 + -v.2 * t 1) =
      -(perturbation (plane a v) - perturbation (plane b v) + (v.1 * t 0 + v.2 * t 1))
    ring
  have hAbs (v : ℝ × ℝ) (hv : unitCircle v) : |g v| ≤ (k / 4) * d := by
    have hp := hg v hv
    have hm := hg (-v.1, -v.2) (hneg v hv)
    rw [hgneg] at hm
    exact abs_le.mpr ⟨by linarith, hp⟩
  have hmul : d * signal a b u w = g w - w.1 * g (1, 0) - w.2 * g (0, 1) := by
    unfold signal
    rw [mul_sub, mul_sub, mul_left_comm d w.1, mul_left_comm d w.2,
      rawSignal_eq hdu, rawSignal_eq hdu, rawSignal_eq hdu]
    unfold g
    simp only [planarFunctional, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  obtain ⟨hw₁, hw₂⟩ := abs_unit_le hw
  have h₁ : |w.1 * g (1, 0)| ≤ (k / 4) * d := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |g (1, 0)| := mul_le_mul_of_nonneg_right hw₁ (abs_nonneg _)
      _ ≤ _ := by simpa using hAbs (1, 0) he₀
  have h₂ : |w.2 * g (0, 1)| ≤ (k / 4) * d := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |g (0, 1)| := mul_le_mul_of_nonneg_right hw₂ (abs_nonneg _)
      _ ≤ _ := by simpa using hAbs (0, 1) he₁
  have hUpper : d * |signal a b u w| ≤ 3 * ((k / 4) * d) := by
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, hmul]
    have ht₁ := abs_sub (g w) (w.1 * g (1, 0))
    have ht₂ := abs_sub (g w - w.1 * g (1, 0)) (w.2 * g (0, 1))
    linarith [hAbs w hw]
  have hs : k < |signal a b u w| := hsig
  linarith [mul_lt_mul_of_pos_left hs hd, mul_pos hk hd]

private theorem counterexample : ¬ (type_of% @OMA.S_mo_499720.main) := by
  classical
  intro hAll
  obtain ⟨k, hk, hSgn⟩ := uniform_signal
  obtain ⟨R, hR, hgap, hRbig⟩ := exists_radius
  obtain ⟨S, hne, hInt, hBounds, hApprox⟩ := polytope_approx hR hgap (by positivity : 0 < k / 8)
  let T := S.image coords
  have hHull : coords '' convexHull ℝ (S : Set V) = convexHull ℝ (T : Set (Fin 3 → ℝ)) :=
    coords_hull
  have hT : (interior (convexHull ℝ (T : Set (Fin 3 → ℝ)))).Nonempty := by
    rw [← hHull]
    change (interior (coords.toHomeomorph '' convexHull ℝ (S : Set V))).Nonempty
    rw [← coords.toHomeomorph.image_interior]
    exact hInt.image coords.toHomeomorph
  obtain ⟨A, hA, -, hpass⟩ := hAll T hT
  rw [← hHull] at hpass
  have hR3 : 3 ≤ R := by
    have h := hRbig (EuclideanSpace.single 0 1) (by simp)
    linarith [abs_nonneg (perturbation (EuclideanSpace.single 0 1 : V))]
  have hH (v : V) (hv : ‖v‖ = 1) : R - (R - 3) / 9 - 1 / 2 ≤ vertexSupport hne v ∧
      vertexSupport hne v ≤ R + (R - 3) / 9 := by
    have hb := hBounds v hv
    have hp := hRbig v hv
    unfold trace at hb
    constructor
    · linarith [neg_abs_le (perturbation v)]
    · linarith [le_abs_self (perturbation v)]
  obtain ⟨Q, hQ, t, h⟩ := no_passage hne (by linarith) (by linarith) hH hA hpass
  exact no_containment hk hSgn (vertexSupport hne) hApprox
    (rotation_orthonormal hQ) (rotation_orthonormal hA) t h

end

end OMA.TwistedRupertCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499720.main) :=
  OMA.TwistedRupertCounterexample.counterexample
