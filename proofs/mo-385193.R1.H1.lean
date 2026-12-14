import OMAReductions.R_mo_385193_R1

namespace MO385193H1
noncomputable section

private abbrev c (p : ℝ) := (1 / 2 : ℝ) ^ p
private abbrev J := Set.Icc (1 / 2 : ℝ) 1

private lemma jp {x : ℝ} (h : x ∈ J) : 0 < x := by linarith [h.1]

private lemma mo {f g : ℝ → ℝ} {a b : ℝ}
    (C : ContinuousOn f (Set.Icc a b))
    (D : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x)
    (P : ∀ x ∈ Set.Ioo a b, 0 ≤ g x) : MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) C
  · intro x hx
    rw [interior_Icc] at hx
    exact (D x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(D x hx).deriv]
    exact P x hx

private lemma ct {f g : ℝ → ℝ} {a b : ℝ}
    (D : ∀ {x}, 0 < x → HasDerivAt f (g x) x) (ha : 0 < a) :
    ContinuousOn f (Set.Icc a b) :=
  fun x hx => (D (ha.trans_le hx.1)).continuousAt.continuousWithinAt

private lemma mp' {f g : ℝ → ℝ} {a b : ℝ}
    (D : ∀ {x}, 0 < x → HasDerivAt f (g x) x) (ha : 0 < a)
    (P : ∀ x ∈ Set.Ioo a b, 0 ≤ g x) : MonotoneOn f (Set.Icc a b) :=
  mo (ct D ha) (fun _ hx => D (ha.trans hx.1)) P

private lemma mv {f g : ℝ → ℝ} {a b : ℝ}
    (D : ∀ {x}, 0 < x → HasDerivAt f (g x) x) (ha : 0 < a) (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, g x = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f g hab (ct D ha) (fun _ hx => D (ha.trans hx.1))

private lemma dv (a : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => a / y ^ k) (-(k : ℝ) * a / x ^ (k + 1)) x := by
  refine ((hasDerivAt_const x a).div (hasDerivAt_pow k x)
    (pow_ne_zero k hx)).congr_deriv ?_
  have h := pow_ne_zero k hx
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    field_simp [hx, h]
    ring

private lemma rp (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

private lemma rd (p a : ℝ) {x : ℝ} (h : 0 < x - a) :
    HasDerivAt (fun y : ℝ => (y - a) ^ p) (p * (x - a) ^ (p - 1)) x := by
  refine ((rp p h).comp x ((hasDerivAt_id x).sub (hasDerivAt_const x a))).congr_deriv ?_
  ring

private lemma dr (p a : ℝ) {x : ℝ} (h : 0 < a - x) :
    HasDerivAt (fun y : ℝ => (a - y) ^ p) (-p * (a - x) ^ (p - 1)) x := by
  refine ((rp p h).comp x ((hasDerivAt_const x a).sub (hasDerivAt_id x))).congr_deriv ?_
  ring

private lemma r1 {x p : ℝ} (h : 0 < x) : x * x ^ (p - 1) = x ^ p := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add h]
  ring_nf

private lemma rk {x p : ℝ} (k : ℕ) (h : 0 < x) :
    x ^ k * x ^ (p - (k : ℝ)) = x ^ p := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_add h]
  ring_nf

private lemma sq (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rat (p : ℝ) : (3 / 4 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * c p := by
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma cp (p : ℝ) : 0 < c p := Real.rpow_pos_of_pos (by norm_num) p

private lemma ep {p : ℝ}
    (h : 2 * ((1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) * (3 / 4 : ℝ) ^ p ≤ c p) :
    p < 23 / 10 := by
  rw [rat, show 2 * ((1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) = 2 / 5 by norm_num] at h
  have A : (3 / 2 : ℝ) ^ p ≤ 5 / 2 := by nlinarith [cp p]
  by_contra H
  push Not at H
  have B := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) H).trans A
  have C := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) B 10
  have E : ((3 / 2 : ℝ) ^ (23 / 10 : ℝ)) ^ (10 : ℕ) = (3 / 2 : ℝ) ^ (23 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [show (23 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((23 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [E] at C
  norm_num at C

private lemma tangent {x : ℝ} (h : 0 < x) (q : ℝ) :
    1 + q * Real.log x ≤ x ^ q := by
  rw [Real.rpow_def_of_pos h]
  nlinarith [Real.add_one_le_exp (Real.log x * q)]

private lemma cl {p : ℝ} (hp : 2 < p) :
    (1 - (7 / 10 : ℝ) * (p - 2)) / 4 ≤ c p := by
  have A := tangent (by norm_num : (0 : ℝ) < 1 / 2) (p - 2)
  rw [one_div, Real.log_inv] at A
  have B := rk (p := p) 2 (by norm_num : (0 : ℝ) < 1 / 2)
  norm_num at B
  have L : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  change _ ≤ (1 / 2 : ℝ) ^ p
  nlinarith

private lemma cg {p : ℝ} (hp : 2 < p) (hq : p < 23 / 10) : 79 / 400 < c p := by
  linarith [cl hp]

private lemma lg : (2 / 5 : ℝ) < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  by_contra H
  push Not at H
  have A := pow_le_pow_left₀ (by norm_num) H 5
  have B : Real.exp (2 / 5) ^ (5 : ℕ) = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [B, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add] at A
  have C : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos 1, show (3 / 2 : ℝ) ^ (5 : ℕ) = 243 / 32 by norm_num]

private def U (p x : ℝ) := c p / x - c p / 2 - x ^ (p - 1) + x ^ p
private def V (p x : ℝ) := -c p / x ^ 2 - (p - 1) * x ^ (p - 2) + p * x ^ (p - 1)
private def W (p x : ℝ) :=
  2 * c p / x ^ 3 - (p - 1) * (p - 2) * x ^ (p - 3) + p * (p - 1) * x ^ (p - 2)
private def X (p x : ℝ) :=
  -6 * c p / x ^ 4 - (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4) +
    p * (p - 1) * (p - 2) * x ^ (p - 3)
private def Y (p x : ℝ) :=
  24 * c p / x ^ 5 - (p - 1) * (p - 2) * (p - 3) * (p - 4) * x ^ (p - 5) +
    p * (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4)
private def phi (p x : ℝ) := if 1 / 2 ≤ x then U p x else (1 - x) ^ p - c p / 2

private lemma shift (p : ℝ) (n : ℕ) : p - (n : ℝ) - 1 = p - ((n + 1 : ℕ) : ℝ) := by
  push_cast
  ring

private lemma dU (p : ℝ) {x : ℝ} (h : 0 < x) : HasDerivAt (U p) (V p x) x := by
  have A : HasDerivAt (fun y : ℝ => c p / y) (-c p / x ^ 2) x := by
    simpa [pow_one] using dv (c p) 1 h.ne'
  refine ((((A.sub (hasDerivAt_const x (c p / 2))).sub (rp (p - 1) h)).add
    (rp p h)).congr_deriv ?_)
  unfold V
  rw [show p - 1 - 1 = p - 2 by ring, sub_zero]

private lemma dV (p : ℝ) {x : ℝ} (h : 0 < x) : HasDerivAt (V p) (W p x) x := by
  refine (((dv (-c p) 2 h.ne').sub ((rp (p - 2) h).const_mul (p - 1))).add
    ((rp (p - 1) h).const_mul p)).congr_deriv ?_
  unfold W
  rw [show p - 2 - 1 = p - 3 by ring, show p - 1 - 1 = p - 2 by ring]
  norm_num <;> ring

private lemma dW (p : ℝ) {x : ℝ} (h : 0 < x) : HasDerivAt (W p) (X p x) x := by
  refine (((dv (2 * c p) 3 h.ne').sub
    ((rp (p - 3) h).const_mul ((p - 1) * (p - 2)))).add
    ((rp (p - 2) h).const_mul (p * (p - 1)))).congr_deriv ?_
  unfold X
  rw [show p - 3 - 1 = p - 4 by ring, show p - 2 - 1 = p - 3 by ring]
  norm_num <;> ring

private lemma dX (p : ℝ) {x : ℝ} (h : 0 < x) : HasDerivAt (X p) (Y p x) x := by
  refine (((dv (-6 * c p) 4 h.ne').sub
    ((rp (p - 4) h).const_mul ((p - 1) * (p - 2) * (p - 3)))).add
    ((rp (p - 3) h).const_mul (p * (p - 1) * (p - 2)))).congr_deriv ?_
  unfold Y
  rw [show p - 4 - 1 = p - 5 by ring, show p - 3 - 1 = p - 4 by ring]
  norm_num <;> ring

private lemma h1 (p : ℝ) : (1 / 2 : ℝ) ^ (p - 1) = 2 * c p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  ring

private lemma uh (p : ℝ) : U p (1 / 2) = c p / 2 := by
  unfold U
  rw [h1]
  ring

private lemma uo (p : ℝ) : U p 1 = c p / 2 := by
  unfold U
  rw [Real.one_rpow, Real.one_rpow]
  ring

private lemma vh (p : ℝ) : V p (1 / 2) = -2 * p * c p := by
  unfold V
  rw [h1, Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), sq]
  ring

private lemma xu {p x : ℝ} (h : 0 < x) :
    x * U p x = c p - x * (c p / 2) - (1 - x) * x ^ p := by
  calc
    _ = c p - x * (c p / 2) - (x * x ^ (p - 1)) + x * x ^ p := by
      unfold U
      field_simp [h.ne'] <;> ring
    _ = _ := by rw [r1 h]; ring

private lemma budget (p t : ℝ) :
    2 * (t * phi p t + (1 - t) * phi p (1 - t)) = c p := by
  have A (x : ℝ) (h : 1 / 2 < x) :
      2 * (x * phi p x + (1 - x) * phi p (1 - x)) = c p := by
    unfold phi
    rw [if_pos h.le, if_neg (by linarith : ¬ 1 / 2 ≤ 1 - x),
      show 1 - (1 - x) = x by ring, xu (by linarith : 0 < x)]
    ring
  rcases lt_trichotomy (1 / 2 : ℝ) t with h | h | h
  · exact A t h
  · rw [← h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    unfold phi
    rw [if_pos le_rfl, uh]
    ring
  · have B := A (1 - t) (by linarith)
    rw [show 1 - (1 - t) = t by ring, add_comm] at B
    exact B

private lemma up {p x : ℝ} (h : x ∈ J)
    (A : 2 * ((1 - x) / (2 - x)) * x ^ p ≤ c p) : 0 ≤ U p x := by
  have B : 0 < 2 - x := by linarith [h.2]
  have C := mul_le_mul_of_nonneg_right A B.le
  have E : 2 * ((1 - x) / (2 - x)) * x ^ p * (2 - x) = 2 * (1 - x) * x ^ p := by
    field_simp [B.ne']
  rw [E] at C
  nlinarith [xu (p := p) (jp h), jp h]

private lemma wp {p x : ℝ} (hp : 2 < p) (hq : p < 23 / 10) (h : x ∈ J) :
    0 < W p x := by
  have hx := jp h
  have A : x ^ (p - 2) = x * x ^ (p - 3) := by
    rw [← r1 hx]
    congr 2 <;> ring
  have B : W p x = 2 * c p / x ^ 3 + (p - 1) * x ^ (p - 3) * (p * x - (p - 2)) := by
    unfold W
    rw [A]
    ring
  rw [B]
  have : 0 < p - 1 := by linarith
  have : 0 < p * x - (p - 2) := by nlinarith [h.1]
  have := Real.rpow_pos_of_pos hx (p - 3)
  have := cp p
  positivity

private lemma pack {z : ℝ} (hz : z ≠ 0) (a b d r s : ℝ) :
    z * (a / z - b * r + d * s) = a - b * (z * r) + d * (z * s) := by
  field_simp [hz] <;> ring

private lemma rk' {p x : ℝ} (k : ℕ) (h : 0 < x)
    (E : x ^ (k + 1) = x * x ^ k) :
    x ^ (k + 1) * x ^ (p - (k : ℝ)) = x * x ^ p := by
  rw [E]
  calc
    _ = x * (x ^ k * x ^ (p - (k : ℝ))) := by ring
    _ = _ := by rw [rk k h]

private lemma prod {p x : ℝ} (hp : 2 < p) (hq : p < 23 / 10) (h : x ∈ J) :
    0 ≤ (p - 1) * (p - 2) * x ^ p ∧ (p - 1) * (p - 2) * x ^ p ≤ 39 / 100 := by
  have A := Real.rpow_nonneg (jp h).le p
  have B := Real.rpow_le_one (jp h).le h.2 (by linarith : 0 ≤ p)
  have C : 0 ≤ (p - 1) * (p - 2) := by nlinarith
  have D : (p - 1) * (p - 2) ≤ 39 / 100 := by nlinarith
  constructor <;> nlinarith

private lemma xn {p x : ℝ} (hp : 2 < p) (hq : p < 23 / 10) (h : x ∈ J) :
    X p x < 0 := by
  have hx := jp h
  have A := rk (p := p) 4 hx
  have B := rk' (p := p) 3 hx (by ring)
  norm_num at A B
  have E : x ^ 4 * X p x =
      -6 * c p + (p - 1) * (p - 2) * x ^ p * (p * x + 3 - p) := by
    unfold X
    rw [pack (pow_ne_zero 4 hx.ne'), A, B]
    ring
  obtain ⟨a, b⟩ := prod hp hq h
  have C : p * x + 3 - p ≤ 3 := by nlinarith [h.2]
  have D : 0 ≤ p * x + 3 - p := by nlinarith [h.1]
  have L : (p - 1) * (p - 2) * x ^ p * (p * x + 3 - p) ≤ 39 / 100 * 3 := by
    nlinarith
  have N : x ^ 4 * X p x < 0 := by linarith [cg hp hq]
  have : 0 < x ^ 4 := by positivity
  nlinarith

private lemma yp {p x : ℝ} (hp : 2 < p) (hq : p < 23 / 10) (h : x ∈ J) :
    0 < Y p x := by
  have hx := jp h
  have A := rk (p := p) 5 hx
  have B := rk' (p := p) 4 hx (by ring)
  norm_num at A B
  have E : x ^ 5 * Y p x =
      24 * c p - (p - 1) * (p - 2) * x ^ p * (3 - p) * (p * x + 4 - p) := by
    unfold Y
    rw [pack (pow_ne_zero 5 hx.ne'), A, B]
    ring
  obtain ⟨a, b⟩ := prod hp hq h
  have C : p * x + 4 - p ≤ 4 := by nlinarith [h.2]
  have D : 0 ≤ p * x + 4 - p := by nlinarith [h.1]
  have L : (p - 1) * (p - 2) * x ^ p * (3 - p) ≤ 39 / 100 := by nlinarith
  have M : 0 ≤ (p - 1) * (p - 2) * x ^ p * (3 - p) := by nlinarith
  have N : (p - 1) * (p - 2) * x ^ p * (3 - p) * (p * x + 4 - p) ≤ 39 / 100 * 4 := by
    nlinarith
  have P : 0 < x ^ 5 * Y p x := by linarith [cg hp hq]
  have : 0 < x ^ 5 := by positivity
  nlinarith

private lemma vq {p : ℝ} (hp : 2 < p) (hq : p < 23 / 10) : 0 < V p (3 / 4) := by
  have A : V p (3 / 4) = (16 / 9 : ℝ) * c p * ((3 / 2 : ℝ) ^ p * (1 - p / 4) - 1) := by
    unfold V
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3 / 4), sq,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_one, rat]
    ring
  have B := tangent (by norm_num : (0 : ℝ) < 3 / 2) (p - 2)
  have C := rk (p := p) 2 (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at C
  have D : (9 / 4 : ℝ) * (1 + 2 / 5 * (p - 2)) ≤ (3 / 2 : ℝ) ^ p := by
    nlinarith [lg]
  have E : 1 < (9 / 4 : ℝ) * (1 + 2 / 5 * (p - 2)) * (1 - p / 4) := by nlinarith
  have : 0 < (3 / 2 : ℝ) ^ p * (1 - p / 4) - 1 := by nlinarith
  have := cp p
  rw [A]
  positivity

private lemma crit {p : ℝ} (hp : 2 < p) (hq : p < 23 / 10) :
    ∃ m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4), V p m = 0 := by
  have N : V p (1 / 2) < 0 := by rw [vh]; nlinarith [cp p]
  exact intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    (ct (dV p) (by norm_num)) (show (0 : ℝ) ∈ Set.Ioo (V p (1 / 2)) (V p (3 / 4)) from
      ⟨N, vq hp hq⟩)

private def Q (p m x : ℝ) := p * U p x - (x - m) * V p x
private def R (p m x : ℝ) := (p - 1) * V p x - (x - m) * W p x
private def S (p m x : ℝ) := (p - 2) * W p x - (x - m) * X p x

private lemma dq {f g j : ℝ → ℝ} {x : ℝ} (a m : ℝ)
    (D : HasDerivAt f (g x) x) (E : HasDerivAt g (j x) x) :
    HasDerivAt (fun y => a * f y - (y - m) * g y)
      ((a - 1) * g x - (x - m) * j x) x := by
  refine ((D.const_mul a).sub
    (((hasDerivAt_id x).sub (hasDerivAt_const x m)).mul E)).congr_deriv ?_
  simp only [Pi.sub_apply, id_eq]
  ring

private lemma dQ (p m : ℝ) {x : ℝ} (h : 0 < x) : HasDerivAt (Q p m) (R p m x) x :=
  dq p m (dU p h) (dV p h)

private lemma dR (p m : ℝ) {x : ℝ} (h : 0 < x) : HasDerivAt (R p m) (S p m x) x := by
  refine (dq (p - 1) m (dV p h) (dW p h)).congr_deriv ?_
  unfold S
  ring

private lemma dS (p m : ℝ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (S p m) ((p - 2 - 1) * X p x - (x - m) * Y p x) x :=
  dq (p - 2) m (dW p h) (dX p h)

private lemma qp {p m x : ℝ} (hp : 2 < p) (hq : p < 23 / 10)
    (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) (hz : V p m = 0) (hu : 0 ≤ U p m)
    (hx : x ∈ J) : 0 ≤ Q p m x := by
  have hm0 : 0 < m := by linarith [hm.1]
  have hm1 : m ≤ 1 := by linarith [hm.2]
  have E : 0 ≤ Q p m m := by unfold Q; nlinarith
  have Z : R p m m = 0 := by unfold R; rw [hz]; ring
  by_cases H : m ≤ x
  · have A : MonotoneOn (R p m) (Set.Icc m 1) := by
      refine mp' (dR p m) hm0 (fun y hy => ?_)
      have j : y ∈ J := ⟨hm.1.le.trans hy.1.le, hy.2.le⟩
      unfold S
      nlinarith [wp hp hq j, xn hp hq j, hy.1]
    have B : MonotoneOn (Q p m) (Set.Icc m 1) := by
      refine mp' (dQ p m) hm0 (fun y hy => ?_)
      have C := A ⟨le_rfl, hm1⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le
      linarith
    exact E.trans (B ⟨le_rfl, hm1⟩ ⟨H, hx.2⟩ H)
  · obtain ⟨a, ha, amin⟩ := isCompact_Icc.exists_isMinOn
      (show (Set.Icc (1 / 2 : ℝ) m).Nonempty from ⟨m, hm.1.le, le_rfl⟩)
      (ct (dQ p m) (by norm_num))
    refine le_trans ?_ (amin ⟨hx.1, (lt_of_not_ge H).le⟩)
    by_cases L : a = 1 / 2
    · rw [L]
      have B : Q p m (1 / 2) = p * c p / 2 * (3 - 4 * m) := by
        unfold Q
        rw [uh, vh]
        ring
      rw [B]
      have : 0 < p := by linarith
      have : 0 < 3 - 4 * m := by linarith [hm.2]
      have := cp p
      positivity
    by_cases M : a = m
    · rw [M]
      exact E
    exfalso
    have al := lt_of_le_of_ne ha.1 (Ne.symm L)
    have ar := lt_of_le_of_ne ha.2 M
    have a0 : 0 < a := by linarith
    have za : R p m a = 0 :=
      (amin.isLocalMin (Icc_mem_nhds al ar)).hasDerivAt_eq_zero (dQ p m a0)
    obtain ⟨b, hb, zb⟩ := mv (dR p m) a0 ar
    rw [Z, za, sub_self, zero_div] at zb
    have B : StrictMonoOn (S p m) (Set.Icc (1 / 2) m) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (ct (dS p m) (by norm_num))
      intro y hy
      rw [interior_Icc] at hy
      have j : y ∈ J := ⟨hy.1.le, hy.2.le.trans hm1⟩
      rw [(dS p m (jp j)).deriv]
      nlinarith [xn hp hq j, yp hp hq j, hy.2]
    obtain ⟨e, he, se⟩ := mv (dQ p m) a0 hb.1
    obtain ⟨k, hk, sk⟩ := mv (dR p m) a0 he.1
    have N := B ⟨ha.1.trans hk.1.le, hk.2.le.trans (he.2.le.trans hb.2.le)⟩
      ⟨ha.1.trans hb.1.le, hb.2.le⟩ (hk.2.trans he.2)
    rw [zb] at N
    have d : 0 < e - a := by linarith [he.1]
    have C := div_mul_cancel₀ (R p m e - R p m a) d.ne'
    rw [← sk, za] at C
    have ne : R p m e < 0 := by nlinarith
    have d' : 0 < b - a := by linarith [hb.1]
    have D := div_mul_cancel₀ (Q p m b - Q p m a) d'.ne'
    rw [← se] at D
    have A : Q p m a ≤ Q p m b := amin ⟨ha.1.trans hb.1.le, hb.2.le⟩
    have P : R p m e * (b - a) < 0 := mul_neg_of_neg_of_pos ne d'
    linarith

private def F (p x : ℝ) := x * (x - 1 / 2) ^ p + (1 - x) * x ^ p - c p
private def F' (p x : ℝ) :=
  (x - 1 / 2) ^ p + p * x * (x - 1 / 2) ^ (p - 1) - x ^ p + p * (1 - x) * x ^ (p - 1)
private def G (p u : ℝ) := p * u ^ (p - 1) + u ^ p + (p - 1) - 2 * p * u
private def G' (p u : ℝ) := p * ((p - 1) * u ^ (p - 2) + u ^ (p - 1) - 2)

private lemma df (p : ℝ) {x : ℝ} (h : 1 / 2 < x) : HasDerivAt (F p) (F' p x) x := by
  have A := (hasDerivAt_id x).mul (rd p (1 / 2) (x := x) (by linarith))
  have B := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul
    (rp p (by linarith : 0 < x))
  refine ((A.add B).sub (hasDerivAt_const x (c p))).congr_deriv ?_
  dsimp [F']
  ring

private lemma dg (p : ℝ) {x : ℝ} (h : 0 < x) : HasDerivAt (G p) (G' p x) x := by
  refine (((((rp (p - 1) h).const_mul p).add (rp p h)).add
    (hasDerivAt_const x (p - 1))).sub ((hasDerivAt_id x).const_mul (2 * p))).congr_deriv ?_
  unfold G'
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

private lemma gp {p u : ℝ} (hp : 2 < p) (hq : p < 23 / 10)
    (h : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < G p u := by
  have A : MonotoneOn (fun y => -G p y) (Set.Icc u (1 / 2)) := by
    refine mp' (fun {_} hy => (dg p hy).neg) h.1 (fun y hy => ?_)
    have y0 := h.1.trans hy.1
    have y1 : y ≤ 1 := by linarith [hy.2]
    have B : y ^ (p - 2) ≤ 1 := Real.rpow_le_one y0.le y1 (by linarith)
    have C : y ^ (p - 1) ≤ y := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge y0 y1 (by linarith : (1 : ℝ) ≤ p - 1)
    have D : (p - 1) * y ^ (p - 2) + y ^ (p - 1) - 2 ≤ 0 := by nlinarith [hy.2]
    unfold G'
    nlinarith
  have B := A ⟨le_rfl, h.2.le⟩ ⟨h.2.le, le_rfl⟩ h.2.le
  have C : G p (1 / 2) = (2 * p + 1) * c p - 1 := by
    unfold G
    rw [h1]
    ring
  have D : 0 < G p (1 / 2) := by rw [C]; nlinarith [cl hp]
  linarith

private lemma rc (p a x : ℝ) (hp : 2 < p) :
    ContinuousAt (fun y : ℝ => (y - a) ^ p) x :=
  (continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by linarith))

private lemma fn {p x : ℝ} (hp : 2 < p) (hq : p < 23 / 10) (h : x ∈ J) :
    F p x ≤ 0 := by
  have C : ContinuousOn (F p) J := by
    intro y _
    have A := continuousAt_id.mul (rc p (1 / 2) y hp)
    have B : ContinuousAt (fun z : ℝ => (1 - z) * z ^ p) y :=
      ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) y).sub continuousAt_id).mul
        (Real.continuousAt_rpow_const y p (Or.inr (by linarith : 0 ≤ p)))
    exact ((A.add B).sub continuousAt_const).continuousWithinAt
  have M : MonotoneOn (F p) J := by
    refine mo C (fun y hy => df p hy.1) (fun y hy => ?_)
    have y0 : 0 < y := by linarith [hy.1]
    set u : ℝ := 1 - 1 / (2 * y)
    have hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      constructor
      · have A : 1 / (2 * y) < 1 := (div_lt_one (by linarith)).mpr (by linarith [hy.1])
        linarith
      · have A : 1 / 2 < 1 / (2 * y) := by
          rw [one_div_lt_one_div (by norm_num) (by linarith)]
          linarith [hy.2]
        linarith
    have A : y - 1 / 2 = u * y := by dsimp [u]; field_simp [y0.ne']
    have B : 1 - y = (1 - 2 * u) * y := by dsimp [u]; field_simp [y0.ne'] <;> ring
    have E : F' p y = y ^ p * G p u := by
      unfold F' G
      rw [A, B, Real.mul_rpow hu.1.le y0.le, Real.mul_rpow hu.1.le y0.le]
      calc
        _ = u ^ p * y ^ p + p * u ^ (p - 1) * (y * y ^ (p - 1)) - y ^ p +
              p * (1 - 2 * u) * (y * y ^ (p - 1)) := by ring
        _ = _ := by rw [r1 y0]; ring
    rw [E]
    have := gp hp hq hu
    have := Real.rpow_pos_of_pos y0 p
    positivity
  have A := M h ⟨by norm_num, le_rfl⟩ h.2
  have B : F p 1 = 0 := by unfold F; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring
  linarith

private lemma edge {p x : ℝ} (hp : 2 < p) (hq : p < 23 / 10) (h : x ∈ J) :
    (x - 1 / 2) ^ p - c p / 2 - U p x ≤ 0 := by
  have E : (x - 1 / 2) ^ p - c p / 2 - U p x = F p x / x := by
    rw [eq_div_iff (jp h).ne']
    calc
      _ = x * (x - 1 / 2) ^ p - x * (c p / 2) - x * U p x := by ring
      _ = _ := by rw [xu (jp h)]; unfold F; ring
  rw [E]
  exact div_nonpos_of_nonpos_of_nonneg (fn hp hq h) (jp h).le

private lemma rl {p s v : ℝ} (hp : 2 < p) (hq : p < 23 / 10)
    (hs : s ∈ J) (v0 : 0 ≤ v) (hv : v < 1 / 2) : |s - v| ^ p ≤ phi p s + phi p v := by
  set t : ℝ := 1 - v
  have ht : t ∈ J := ⟨by linarith, by linarith⟩
  let f : ℝ → ℝ := fun r => r ^ p - (r - (1 - s)) ^ p
  have C : ContinuousOn f J := fun r _ =>
    ((Real.continuousAt_rpow_const r p (Or.inr (by linarith))).sub
      (rc p (1 - s) r hp)).continuousWithinAt
  have M : MonotoneOn f J := by
    refine mo C (fun r hr => (rp p (by linarith [hr.1] : 0 < r)).sub
      (rd p (1 - s) (by linarith [hr.1, hs.1]))) (fun r hr => ?_)
    have A := Real.rpow_le_rpow (by linarith [hr.1, hs.1] : 0 ≤ r - (1 - s))
      (by linarith [hs.2] : r - (1 - s) ≤ r) (by linarith : 0 ≤ p - 1)
    nlinarith
  have A := M ⟨le_rfl, by norm_num⟩ ht ht.1
  dsimp [f] at A
  rw [show (1 / 2 : ℝ) - (1 - s) = s - 1 / 2 by ring,
    show t - (1 - s) = s - v by dsimp [t]; ring] at A
  unfold phi
  rw [if_pos hs.1, if_neg (by linarith : ¬ 1 / 2 ≤ v),
    abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - v)]
  change (s - v) ^ p ≤ U p s + (t ^ p - c p / 2)
  linarith [edge hp hq hs]

private abbrev C₂ (p : ℝ) := ∀ x ∈ J, 2 * ((1 - x) / (2 - x)) * x ^ p ≤ c p
private abbrev C₃ (p : ℝ) := ∀ x ∈ J, (1 - x) * x ^ p + x * (1 - x) ^ p ≤ c p

private lemma rr {p m s t : ℝ} (hp : 2 < p) (hq : p < 23 / 10)
    (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) (hz : V p m = 0)
    (c2 : C₂ p) (c3 : C₃ p) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    (t - s) ^ p ≤ U p s + U p t := by
  let T : Set (ℝ × ℝ) := {q | 1 / 2 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}
  let H : ℝ × ℝ → ℝ := fun q => (q.2 - q.1) ^ p - U p q.1 - U p q.2
  have sub : T ⊆ J ×ˢ J := by
    rintro ⟨a, b⟩ ⟨ha, hab, hb⟩
    exact ⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩⟩
  have closed : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed sub
  have C : ContinuousOn H T := by
    intro q h
    have A : ContinuousAt (fun r : ℝ × ℝ => (r.2 - r.1) ^ p) q :=
      (continuousAt_snd.sub continuousAt_fst).rpow_const (Or.inr (by linarith))
    have B := (dU p (jp (sub h).1)).continuousAt.comp continuousAt_fst
    have D := (dU p (jp (sub h).2)).continuousAt.comp continuousAt_snd
    exact ((A.sub B).sub D).continuousWithinAt
  obtain ⟨⟨a, b⟩, hab, top⟩ := K.exists_isMaxOn ⟨(s, t), hs.1, hst, ht.2⟩ C
  have ha : a ∈ J := (sub hab).1
  have hb : b ∈ J := (sub hab).2
  have A : H (a, b) ≤ 0 := by
    by_cases E : a = b
    · dsimp [H]
      rw [E, sub_self, Real.zero_rpow (by linarith)]
      linarith [up hb (c2 b hb)]
    by_cases L : a = 1 / 2
    · dsimp [H]
      rw [L, uh]
      exact edge hp hq hb
    by_cases R : b = 1
    · dsimp [H]
      rw [R, uo]
      have D : a * ((1 - a) ^ p - U p a - c p / 2) =
          (1 - a) * a ^ p + a * (1 - a) ^ p - c p := by
        calc
          _ = a * (1 - a) ^ p - a * U p a - a * (c p / 2) := by ring
          _ = _ := by rw [xu (jp ha)]; ring
      nlinarith [jp ha, c3 a ha]
    have al := lt_of_le_of_ne ha.1 (Ne.symm L)
    have ab := lt_of_le_of_ne hab.2.1 E
    have br := lt_of_le_of_ne hb.2 R
    have d : 0 < b - a := by linarith
    have La : IsLocalMax (fun r => H (r, b)) a := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds al ab) (fun r hr => ?_)
      exact top ⟨hr.1.le, hr.2.le, hb.2⟩
    have Lb : IsLocalMax (fun r => H (a, r)) b := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds ab br) (fun r hr => ?_)
      exact top ⟨ha.1, hr.1.le, hr.2.le⟩
    have Va : V p a = -p * (b - a) ^ (p - 1) := by
      have D := ((dr p b d).sub (dU p (jp ha))).sub (hasDerivAt_const a (U p b))
      have Z := La.hasDerivAt_eq_zero D
      linarith
    have Vb : V p b = p * (b - a) ^ (p - 1) := by
      have D := ((rd p a d).sub (hasDerivAt_const b (U p a))).sub (dU p (jp hb))
      have Z := Lb.hasDerivAt_eq_zero D
      linarith
    have jm : m ∈ J := ⟨hm.1.le, by linarith [hm.2]⟩
    have P := qp hp hq hm hz (up jm (c2 m jm)) ha
    have B := qp hp hq hm hz (up jm (c2 m jm)) hb
    have D : Q p m a + Q p m b = p * (-H (a, b)) := by
      unfold Q
      dsimp [H]
      rw [Va, Vb]
      calc
        _ = p * (U p a + U p b) - p * ((b - a) * (b - a) ^ (p - 1)) := by ring
        _ = _ := by rw [r1 d]; ring
    nlinarith
  have B : H (s, t) ≤ H (a, b) := top ⟨hs.1, hst, ht.2⟩
  dsimp [H] at B
  linarith

private lemma solve : OMA.R_mo_385193_R1.H1 := by
  intro p hp0 h
  have hp : 2 < p := by linarith
  have c2 : C₂ p := fun x hx => (le_max_right _ _).trans ((le_max_left _ _).trans (h x hx))
  have c3 : C₃ p := fun x hx => (le_max_right _ _).trans (h x hx)
  have hq := ep (c2 (3 / 4) (by norm_num [J]))
  obtain ⟨m, hm, hz⟩ := crit hp hq
  refine ⟨phi p, ?_, fun t _ => (budget p t).le⟩
  intro s hs t ht
  by_cases a : 1 / 2 ≤ s <;> by_cases b : 1 / 2 ≤ t
  · unfold phi
    rw [if_pos a, if_pos b]
    rcases le_total s t with l | l
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr l)]
      exact rr hp hq hm hz c2 c3 ⟨a, hs.2⟩ ⟨b, ht.2⟩ l
    · rw [abs_of_nonneg (sub_nonneg.mpr l), add_comm]
      exact rr hp hq hm hz c2 c3 ⟨b, ht.2⟩ ⟨a, hs.2⟩ l
  · exact rl hp hq ⟨a, hs.2⟩ ht.1 (lt_of_not_ge b)
  · rw [abs_sub_comm, add_comm]
    exact rl hp hq ⟨b, ht.2⟩ hs.1 (lt_of_not_ge a)
  · have al := lt_of_not_ge a
    have bl := lt_of_not_ge b
    have d : |s - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [ht.1]⟩
    have p0 : 0 ≤ p := by linarith
    have A := Real.rpow_le_rpow (abs_nonneg _) d p0
    have B := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (show 1 / 2 ≤ 1 - s by linarith) p0
    have D := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (show 1 / 2 ≤ 1 - t by linarith) p0
    unfold phi
    rw [if_neg a, if_neg b]
    linarith

end
end MO385193H1

theorem OMA.solution : OMA.R_mo_385193_R1.H1 := MO385193H1.solve
