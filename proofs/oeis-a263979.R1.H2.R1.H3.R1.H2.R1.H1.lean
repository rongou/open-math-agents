import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1
import Mathlib
-- Adapted from the merged proof proofs/oeis-a263979.R2.H3.R1.H2.R1.H1.lean; see that file for its original credits.

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Each of the three Gaussian Hecke harmonics has its own Mellin integral and
its own ten isolating intervals. This separates the degree 4, 8 and 12
certificates while retaining the exact square-lattice theta normalization.
-/

namespace OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1

open scoped BigOperators Classical

/-- Ten sign changes for the harmonic theta series of degree 4. -/
def H1 : Prop :=
  let j : ℕ := 1
  let B : Fin 10 → ℕ := ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Ten sign changes for the harmonic theta series of degree 8. -/
def H2 : Prop :=
  let j : ℕ := 2
  let B : Fin 10 → ℕ := ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Ten sign changes for the harmonic theta series of degree 12. -/
def H3 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro hfour height htwelve m
  fin_cases m
  · exact hfour
  · exact height
  · exact htwelve

end OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1


namespace OMACombCase1


/-!
Ten sign changes for the degree 4 harmonic of the Gaussian lattice.
The incomplete gamma integrals are evaluated by the Lanczos tau method: an approximate polynomial solution in the
shifted Chebyshev basis is computed by the kernel with a backward recurrence, and its residual is bounded exactly
in the basis of Chebyshev polynomials of the second kind (identities from Mathlib).
Everything before the last section is stated for the degrees 4j, 1 ≤ j ≤ 3.
The method and the generic part are our own, reused from our proof of the sibling H3 (degree 12 harmonic,
pull request 124413); only the coefficient table and the twenty certificates at the end are new.
-/


namespace HM1
def addL : List ℤ → List ℤ → List ℤ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addL a b
def smulL (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: a => c * x :: smulL c a
def wL (l : List ℤ) : List ℤ := addL (addL (smulL 2 l) (0 :: l)) l.tail
def hL : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, x :: l => 2 * ((k : ℤ) + 1) * x :: hL (k + 1) l
def gL (h : ℤ) (l : List ℤ) : List ℤ := addL (2 * h :: l) (smulL (-1) l.tail)
def wsum : ℕ → List ℤ → ℕ
  | _, [] => 0
  | k, x :: l => (k + 1) * x.natAbs + wsum (k + 1) l
def asum : List ℤ → ℕ
  | [] => 0
  | x :: l => x.natAbs + asum l
def isum : List ℤ → ℤ
  | [] => 0
  | x :: l => x + isum l

def piN : ℤ := 314159265358979323846
def ten20 : ℤ := 100000000000000000000
def Dn : ℤ := 100000000000000000000000000

/-- real part of the residual vector, `8000 * 10^20 * D` times -/
def resRe (A β m h h' : ℤ) (l l' : List ℤ) : List ℤ :=
  addL [-(8000 * ten20 * Dn)] (addL (smulL ten20 (wL (addL (addL (smulL A (gL h l)) (smulL (-β) (gL h' l')))
    (smulL (-500) (wL (hL 0 l)))))) (smulL (-(4000 * m * piN)) (gL h l)))
def resIm (A β m h h' : ℤ) (l l' : List ℤ) : List ℤ :=
  (addL (smulL ten20 (wL (addL (addL (smulL A (gL h' l')) (smulL β (gL h l)))
    (smulL (-500) (wL (hL 0 l')))))) (smulL (-(4000 * m * piN)) (gL h' l')))

def errN (A β : ℤ) (m : ℕ) (h h' : ℤ) (l l' : List ℤ) : ℕ :=
  wsum 0 (resRe A β m h h' l l') + wsum 0 (resIm A β m h h' l l')
    + 8000 * m * (h.natAbs + asum l + (h'.natAbs + asum l'))

/-- Miller recurrence, highest coefficients first; only a guess, nothing about it is proved. -/
def mil (A β m : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → List ℤ → List ℤ →
    (ℤ × ℤ × List ℤ × List ℤ)
  | 0, a, a', _, _, _, _, _, _, _, _, l, l' => (a, a', l, l')
  | r + 1, a, a', b, b', c, c', z, z', y, y', l, l' =>
    let x := 4000 * m * piN * (a - c) / ten20 - 2 * z - y
    let x' := 4000 * m * piN * (a' - c') / ten20 - 2 * z' - y'
    let k := 1000 * ((r : ℤ) + 2) + A
    let n := x + 2000 * ((r : ℤ) + 1) * a + k * b - β * b'
    let n' := x' + 2000 * ((r : ℤ) + 1) * a' + k * b' + β * b
    let f : ℤ := match r with | 0 => 2 | _ => 1
    let d := f * (A - 1000 * (r : ℤ))
    let d' := f * β
    let N := d * d + d' * d'
    let q := (n * d + n' * d') / N
    let q' := (n' * d - n * d') / N
    mil A β m r q q' a a' b b' x x' z z' (a :: l) (a' :: l')
def cdiv (c c' N : ℤ) (x x' : ℤ) : ℤ × ℤ := (8000 * Dn * (x * c + x' * c') / N, 8000 * Dn * (x' * c - x * c') / N)
def guess (A β m : ℤ) (n : ℕ) : ℤ × ℤ × List ℤ × List ℤ :=
  let X : ℤ := 1000000000000
  match mil A β m n X 0 0 0 0 0 ((A - 1000 * n) * X) (β * X) 0 0 [] [] with
  | (h, h', l, l') =>
    let g := 2 * h - l.tail.headD 0
    let g' := 2 * h' - l'.tail.headD 0
    let b1 := l.headD 0
    let b1' := l'.headD 0
    let b2 := l.tail.headD 0
    let b2' := l'.tail.headD 0
    let b3 := l.tail.tail.headD 0
    let b3' := l'.tail.tail.headD 0
    let z0 := A * g - β * g' - 2000 * (b1 + b2)
    let z0' := A * g' + β * g - 2000 * (b1' + b2')
    let z1 := (A - 1000) * b1 - β * b1' - 4000 * b2 - (A + 3000) * b3 + β * b3'
    let z1' := (A - 1000) * b1' + β * b1 - 4000 * b2' - (A + 3000) * b3' - β * b3
    let c := 2 * z0 + z1 - 4000 * m * piN * g / ten20
    let c' := 2 * z0' + z1' - 4000 * m * piN * g' / ten20
    let N := c * c + c' * c'
    ((h * c + h' * c') * (8000 * Dn) / N, (h' * c - h * c') * (8000 * Dn) / N,
      List.zipWith (fun x x' => (x * c + x' * c') * (8000 * Dn) / N) l l',
      List.zipWith (fun x x' => (x' * c - x * c') * (8000 * Dn) / N) l l')

def termN (A β : ℤ) (m n : ℕ) : ℤ × ℕ :=
  match guess A β m n with
  | (h, h', l, l') => (h + isum l, errN A β m h h' l l')

open Polynomial Polynomial.Chebyshev MeasureTheory Set Filter Topology

noncomputable def evT (y : ℝ) : List ℤ → ℤ → ℝ
  | [], _ => 0
  | x :: l, k => x * (T ℝ k).eval y + evT y l (k + 1)

noncomputable def evU (y : ℝ) : List ℤ → ℤ → ℝ
  | [], _ => 0
  | x :: l, k => x * (U ℝ k).eval y + evU y l (k + 1)

lemma evU_addL (y : ℝ) (a b : List ℤ) (k : ℤ) :
    evU y (addL a b) k = evU y a k + evU y b k := by
  induction a generalizing b k with
  | nil => simp [addL, evU]
  | cons x a ih =>
    cases b with
    | nil => simp [addL, evU]
    | cons z b => simp only [addL, evU, ih]; push_cast; ring

lemma evU_smulL (y : ℝ) (c : ℤ) (a : List ℤ) (k : ℤ) :
    evU y (smulL c a) k = c * evU y a k := by
  induction a generalizing k with
  | nil => simp [smulL, evU]
  | cons x a ih => simp only [smulL, evU, ih]; push_cast; ring

lemma evU_shift (y : ℝ) (l : List ℤ) (k : ℤ) :
    2 * (y + 1) * evU y l k = 2 * evU y l k + evU y l (k + 1) + evU y l (k - 1) := by
  induction l generalizing k with
  | nil => simp [evU]
  | cons x l ih =>
    have h : (U ℝ (k + 1)).eval y = 2 * y * (U ℝ k).eval y - (U ℝ (k - 1)).eval y := by
      rw [U_add_one]; simp
    have e := ih (k + 1)
    simp only [evU]
    rw [show k + 1 - 1 = k by ring] at e
    rw [show k - 1 + 1 = k by ring, h]
    linear_combination e

lemma evU_neg_one (y : ℝ) (l : List ℤ) : evU y l (-1) = evU y l.tail 0 := by
  cases l <;> simp [evU]

lemma evU_wL (y : ℝ) (l : List ℤ) : evU y (wL l) 0 = 2 * (y + 1) * evU y l 0 := by
  rw [evU_shift, wL, evU_addL, evU_addL, evU_smulL, zero_sub, evU_neg_one]
  simp [evU]

lemma two_evT (y : ℝ) (l : List ℤ) (k : ℤ) :
    2 * evT y l k = evU y l k - evU y l (k - 2) := by
  induction l generalizing k with
  | nil => simp [evT, evU]
  | cons x l ih =>
    have h : 2 * (T ℝ k).eval y = (U ℝ k).eval y - (U ℝ (k - 2)).eval y := by
      have := congrArg (Polynomial.eval y) (two_mul_T_eq_U_sub_U ℝ (k - 2))
      simpa using this
    have e := ih (k + 1)
    rw [show k + 1 - 2 = k - 2 + 1 by ring] at e
    simp only [evU, evT]
    linear_combination e + x * h

lemma evU_gL (y : ℝ) (h : ℤ) (l : List ℤ) : evU y (gL h l) 0 = 2 * (h + evT y l 1) := by
  have e := two_evT y l 1
  rw [show (1 : ℤ) - 2 = -1 by norm_num, evU_neg_one] at e
  rw [gL, evU_addL, evU_smulL]
  simp only [evU, U_zero, eval_one, zero_add]
  push_cast
  linear_combination -e

lemma hasDerivAt_evT (l : List ℤ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => evT y l ((k : ℤ) + 1)) (evU y (hL k l) k / 2) y := by
  induction l generalizing k with
  | nil => simpa [evT, evU, hL] using hasDerivAt_const y (0 : ℝ)
  | cons x l ih =>
    have h1 : HasDerivAt (fun y => (x : ℝ) * (T ℝ ((k : ℤ) + 1)).eval y)
        (x * (((k : ℝ) + 1) * (U ℝ k).eval y)) y := by
      have := ((T ℝ ((k : ℤ) + 1)).hasDerivAt y).const_mul (x : ℝ)
      rw [T_derivative_eq_U] at this
      simpa using this
    have h2 := ih (k + 1)
    push_cast at h2
    have h3 := h1.add h2
    simp only [evT, evU, hL]
    refine h3.congr_deriv ?_
    push_cast
    ring

lemma abs_U_le (y : ℝ) (hy : |y| ≤ 1) : ∀ k : ℕ, |(U ℝ k).eval y| ≤ k + 1
  | 0 => by simp
  | 1 => by
    simp only [Nat.cast_one, U_one]
    simp only [eval_mul, eval_ofNat, eval_X, abs_mul]
    norm_num; linarith
  | k + 2 => by
    have e := congrArg (Polynomial.eval y) (U_eq_two_mul_T_add_U ℝ k)
    simp only [eval_add, eval_mul, eval_ofNat] at e
    push_cast
    rw [e]
    have h1 := abs_eval_T_real_le_one ((k : ℤ) + 2) hy
    have h2 := abs_U_le y hy k
    calc _ ≤ |2 * (T ℝ ((k : ℤ) + 2)).eval y| + |(U ℝ k).eval y| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_two]; linarith

lemma abs_evU_le (y : ℝ) (hy : |y| ≤ 1) (l : List ℤ) (k : ℕ) : |evU y l k| ≤ wsum k l := by
  induction l generalizing k with
  | nil => simp [evU, wsum]
  | cons x l ih =>
    have h := ih (k + 1)
    have h2 := abs_U_le y hy k
    push_cast at h
    simp only [evU, wsum]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs, mul_comm]
    gcongr

lemma abs_evT_le (y : ℝ) (hy : |y| ≤ 1) (l : List ℤ) (k : ℤ) : |evT y l k| ≤ asum l := by
  induction l generalizing k with
  | nil => simp [evT, asum]
  | cons x l ih =>
    have h := ih (k + 1)
    have h2 := abs_eval_T_real_le_one k hy
    simp only [evT, asum]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h2

lemma evT_one (l : List ℤ) (k : ℤ) : evT 1 l k = isum l := by
  induction l generalizing k with
  | nil => simp [evT, isum]
  | cons x l ih => simp [evT, isum, ih]

/-- the polynomial `h + Σ l_i T_{i+1}(2u-1)` -/
noncomputable def qf (h : ℤ) (l : List ℤ) (u : ℝ) : ℝ := h + evT (2 * u - 1) l 1
noncomputable def qd (l : List ℤ) (u : ℝ) : ℝ := evU (2 * u - 1) (hL 0 l) 0

lemma hasDerivAt_qf (h : ℤ) (l : List ℤ) (u : ℝ) : HasDerivAt (qf h l) (qd l u) u := by
  have h1 := hasDerivAt_evT l 0 (2 * u - 1)
  simp only [Nat.cast_zero, zero_add] at h1
  have h2 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have h3 := (HasDerivAt.comp u h1 h2).const_add (h : ℝ)
  refine h3.congr_deriv ?_
  simp [qd]

lemma continuous_evU (l : List ℤ) (k : ℤ) : Continuous fun y => evU y l k := by
  induction l generalizing k with
  | nil => simpa [evU] using continuous_const
  | cons x l ih =>
    simp only [evU]
    exact (continuous_const.mul (Polynomial.continuous _)).add (ih _)

lemma continuous_qd (l : List ℤ) : Continuous (qd l) :=
  (continuous_evU (hL 0 l) 0).comp (f := fun u : ℝ => 2 * u - 1) (by fun_prop)

lemma abs_qf_le (h : ℤ) (l : List ℤ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    |qf h l u| ≤ (h.natAbs + asum l : ℕ) := by
  push_cast
  exact (abs_add_le _ _).trans (add_le_add (by rw [Nat.cast_natAbs, Int.cast_abs])
    (abs_evT_le _ (abs_le.2 ⟨by linarith, by linarith⟩) _ _))

lemma qf_one (h : ℤ) (l : List ℤ) : qf h l 1 = (h + isum l : ℤ) := by
  rw [qf, show (2 : ℝ) * 1 - 1 = 1 by norm_num, evT_one]; push_cast; ring

/-- The exact residual in the basis `U_k`. -/
lemma resid_re (A β m h h' : ℤ) (l l' : List ℤ) (u : ℝ) :
    evU (2 * u - 1) (resRe A β m h h' l l') 0 = -(8000 * ten20 * Dn : ℤ)
      + 8000 * ten20 * ((A / 1000 * u) * qf h l u - (β / 1000 * u) * qf h' l' u - u ^ 2 * qd l u)
      - 8000 * m * piN * qf h l u := by
  simp only [resRe, evU_addL, evU_smulL, evU_wL, evU_gL, qf, qd]
  simp only [evU, U_zero, eval_one]
  push_cast
  ring

lemma resid_im (A β m h h' : ℤ) (l l' : List ℤ) (u : ℝ) :
    evU (2 * u - 1) (resIm A β m h h' l l') 0 =
      8000 * ten20 * ((A / 1000 * u) * qf h' l' u + (β / 1000 * u) * qf h l u - u ^ 2 * qd l' u)
      - 8000 * m * piN * qf h' l' u := by
  simp only [resIm, evU_addL, evU_smulL, evU_wL, evU_gL, qf, qd]
  push_cast
  ring

/-! ### Incomplete gamma integrals -/

lemma maj (p : ℝ) (hp : p ≤ 6) (x : ℝ) (hx : 1 ≤ x) :
    x ^ p ≤ 25 * Real.exp (2 * (x - 1)) := by
  have h1 : x ^ p ≤ x ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by simpa using hp)
  have h2 : x ≤ 17 / 10 * Real.exp ((x - 1) / 3) := by
    have := Real.quadratic_le_exp_of_nonneg (x := (x - 1) / 3) (by linarith)
    nlinarith [sq_nonneg ((x - 1) / 3 - 13 / 17)]
  have h3 : x ^ 6 ≤ (17 / 10 * Real.exp ((x - 1) / 3)) ^ 6 := pow_le_pow_left₀ (by linarith) h2 6
  have h4 : (17 / 10 * Real.exp ((x - 1) / 3)) ^ 6 = (17 / 10) ^ 6 * Real.exp (2 * (x - 1)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [h4] at h3
  have := Real.exp_pos (2 * (x - 1))
  refine h1.trans (h3.trans ?_)
  gcongr
  norm_num

noncomputable def g (lam : ℝ) (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (s - 1) * Complex.exp (-(lam : ℂ) * x)
noncomputable def bd (lam : ℝ) (x : ℝ) : ℝ := 25 * Real.exp (-2) * Real.exp ((2 - lam) * x)

lemma norm_g_le (lam : ℝ) (s : ℂ) (hs : s.re - 1 ≤ 6) (x : ℝ) (hx : 1 ≤ x) :
    ‖g lam s x‖ ≤ bd lam x := by
  rw [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
  have e : (-(lam : ℂ) * x).re = -lam * x := by simp
  rw [e, Complex.sub_re, Complex.one_re, bd]
  have h := maj _ hs x hx
  calc _ ≤ 25 * Real.exp (2 * (x - 1)) * Real.exp (-lam * x) := by gcongr
    _ = _ := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

lemma bd_int (lam : ℝ) (h : 3 ≤ lam) : IntegrableOn (bd lam) (Ioi 1) :=
  (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul _

lemma int_bd_le (lam : ℝ) (h : 3 ≤ lam) : ∫ x in Ioi 1, bd lam x ≤ 25 * Real.exp (-lam) := by
  simp only [bd]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 1]
  have e : 25 * Real.exp (-2) * (-Real.exp ((2 - lam) * 1) / (2 - lam)) = 25 * Real.exp (-lam) / (lam - 2) := by
    have : Real.exp (-lam) = Real.exp (-2) * Real.exp ((2 - lam) * 1) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have h2 : lam - 2 ≠ 0 := by intro h; linarith
    have h3 : 2 - lam ≠ 0 := by intro h; linarith
    field_simp
    ring
  rw [e]
  apply div_le_self (by positivity) (by linarith)

lemma bd_tendsto (lam : ℝ) (h : 3 ≤ lam) : Tendsto (bd lam) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (2 - lam) * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have := (Real.tendsto_exp_atBot.comp h1).const_mul (25 * Real.exp (-2))
  rw [mul_zero] at this
  exact this

lemma hasDerivAt_g (lam : ℝ) (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (g lam s) (g lam s x * ((s - 1) * ((x⁻¹ : ℝ) : ℂ) - lam)) x := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : HasDerivAt (fun z : ℂ => z ^ (s - 1)) ((s - 1) * (x : ℂ) ^ (s - 1 - 1)) (x : ℂ) := by
    have := (hasDerivAt_id (x : ℂ)).cpow_const (c := s - 1) (Or.inl (by simpa using hx))
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-(lam : ℂ) * z))
      (Complex.exp (-(lam : ℂ) * x) * (-(lam : ℂ))) (x : ℂ) := by
    have := ((hasDerivAt_id (x : ℂ)).const_mul (-(lam : ℂ))).cexp
    simpa using this
  have h3 := (h1.mul h2).comp_ofReal
  refine h3.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hx', Complex.cpow_one, g]
  push_cast
  field_simp
  ring

lemma continuousOn_g (lam : ℝ) (s : ℂ) : ContinuousOn (g lam s) (Ioi 0) := fun x hx =>
  (hasDerivAt_g lam s x hx).continuousAt.continuousWithinAt

lemma g_int (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) : IntegrableOn (g lam s) (Ioi 1) := by
  refine (bd_int lam h).mono' ?_ ?_
  · exact ((continuousOn_g lam s).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_g_le lam s hs x (le_of_lt hx)

lemma int_norm_g_le (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) :
    ∫ x in Ioi 1, ‖g lam s x‖ ≤ 25 * Real.exp (-lam) := by
  refine le_trans ?_ (int_bd_le lam h)
  refine setIntegral_mono_on (g_int lam h s hs).norm (bd_int lam h) measurableSet_Ioi ?_
  intro x hx
  exact norm_g_le lam s hs x (le_of_lt hx)

/-- The tau method: an approximate solution `Q` of the Lanczos equation gives the integral. -/
lemma tau (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) (Q Qd : ℝ → ℂ)
    (hQ : ∀ u, HasDerivAt Q (Qd u) u) (hQd : Continuous Qd) (ε : ℝ)
    (hε : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ‖1 - (-(lam : ℂ) * Q u + (s - 1) * u * Q u - u ^ 2 * Qd u)‖ ≤ ε) :
    ‖(∫ x in Ioi 1, g lam s x) + Complex.exp (-(lam : ℂ)) * Q 1‖ ≤ ε * (25 * Real.exp (-lam)) := by
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun u => (hQ u).continuousAt
  set R : ℝ → ℂ := fun u => -(lam : ℂ) * Q u + (s - 1) * u * Q u - u ^ 2 * Qd u with hR
  have hRc : Continuous R := by
    have : Continuous fun u : ℝ => (u : ℂ) := Complex.continuous_ofReal
    simp only [hR]; fun_prop
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 le_rfl zero_le_one)
  have hinv : ∀ x : ℝ, 1 < x → 0 ≤ x⁻¹ ∧ x⁻¹ ≤ 1 := fun x hx =>
    ⟨by positivity, inv_le_one_of_one_le₀ hx.le⟩
  have hRb : ∀ x : ℝ, 1 < x → ‖R x⁻¹‖ ≤ 1 + ε := by
    intro x hx
    have h1 := hε _ (hinv x hx).1 (hinv x hx).2
    calc ‖R x⁻¹‖ = ‖1 - (1 - R x⁻¹)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖1 - R x⁻¹‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; gcongr
  have hinvc : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 1) :=
    continuousOn_inv₀.mono fun x hx => (lt_trans zero_lt_one hx).ne'
  have hgc : ContinuousOn (g lam s) (Ioi 1) := (continuousOn_g lam s).mono (Ioi_subset_Ioi zero_le_one)
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => g lam s x * Q x⁻¹) (g lam s x * R x⁻¹) x := by
    intro x hx
    have h1 := hasDerivAt_g lam s x hx
    have h2 : HasDerivAt (fun x : ℝ => Q x⁻¹) ((-(x ^ 2)⁻¹ : ℝ) • Qd x⁻¹) x :=
      (hQ x⁻¹).scomp x (hasDerivAt_inv hx.ne')
    refine (h1.mul h2).congr_deriv ?_
    simp only [hR, Complex.real_smul]
    push_cast
    ring
  have hFint : IntegrableOn (fun x => g lam s x * R x⁻¹) (Ioi 1) := by
    refine ((bd_int lam h).const_mul (1 + ε)).mono' ?_ ?_
    · exact (hgc.mul (hRc.comp_continuousOn hinvc)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hRb x hx) (norm_g_le lam s hs x (le_of_lt hx)) (norm_nonneg _) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hQc.continuousOn
  have hlim : Tendsto (fun x : ℝ => g lam s x * Q x⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (bd_tendsto lam h).mul_const M)
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [norm_mul]
    have h0 : 0 ≤ bd lam x := (norm_nonneg _).trans (norm_g_le lam s hs x hx.le)
    exact mul_le_mul (norm_g_le lam s hs x hx.le) (hM _ (hinv x hx)) (norm_nonneg _) h0
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd 1 one_pos).continuousAt.continuousWithinAt (fun x hx => hd x (lt_trans zero_lt_one hx)) hFint hlim
  have hg1 : g lam s 1 = Complex.exp (-(lam : ℂ)) := by simp [g]
  simp only [hg1, inv_one] at hI
  have e : (∫ x in Ioi 1, g lam s x) + Complex.exp (-(lam : ℂ)) * Q 1
      = ∫ x in Ioi 1, g lam s x * (1 - R x⁻¹) := by
    have : (fun x => g lam s x * (1 - R x⁻¹)) = fun x => g lam s x - g lam s x * R x⁻¹ := by
      funext x; ring
    rw [this, integral_sub (g_int lam h s hs) hFint, hI]; ring
  rw [e]
  have hb : ‖∫ x in Ioi 1, g lam s x * (1 - R x⁻¹)‖ ≤ ∫ x in Ioi 1, ε * bd lam x := by
    refine norm_integral_le_of_norm_le ((bd_int lam h).const_mul ε) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hε _ (hinv x hx).1 (hinv x hx).2) (norm_g_le lam s hs x (le_of_lt hx))
      (norm_nonneg _) hε0
  refine hb.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (int_bd_le lam h) hε0

lemma pi20 : |(ten20 : ℝ) * Real.pi - piN| ≤ 1 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  norm_num [ten20, piN, abs_le] at *
  constructor <;> linarith

lemma cert (j : ℕ) (hj : j ≤ 3) (β : ℤ) (m : ℕ) (hm : 1 ≤ m) (h h' : ℤ) (l l' : List ℤ) :
    ‖(∫ x in Ioi 1, g (Real.pi * m) ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) x)
      + Complex.exp (-((Real.pi * m : ℝ) : ℂ)) *
        (((((h + isum l : ℤ) : ℝ) / Dn : ℝ) : ℂ) + (((h' + isum l' : ℤ) : ℝ) / Dn : ℝ) * Complex.I)‖
      ≤ (errN (500 * (4 * j - 1)) β m h h' l l' : ℝ) / (8000 * ten20 * Dn) *
        (25 * Real.exp (-(Real.pi * m))) := by
  have hD : (0 : ℝ) < Dn := by norm_num [Dn]
  have hT : (0 : ℝ) < ten20 := by norm_num [ten20]
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam : 3 ≤ Real.pi * m := by nlinarith [Real.pi_gt_three]
  have key := tau (Real.pi * m) hlam
    ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) (by simp; linarith)
    (fun u => ((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
    (fun u => ((qd l u / Dn : ℝ) : ℂ) + ((qd l' u / Dn : ℝ) : ℂ) * Complex.I)
    (fun u => (((hasDerivAt_qf h l u).div_const _).ofReal_comp).add
      ((((hasDerivAt_qf h' l' u).div_const _).ofReal_comp).mul_const _))
    (by
      have h1 : Continuous fun u : ℝ => qd l u / Dn := (continuous_qd l).div_const _
      have h2 : Continuous fun u : ℝ => qd l' u / Dn := (continuous_qd l').div_const _
      exact (Complex.continuous_ofReal.comp h1).add
        ((Complex.continuous_ofReal.comp h2).mul continuous_const))
    ((errN (500 * (4 * j - 1)) β m h h' l l' : ℝ) / (8000 * ten20 * Dn)) ?_
  · simpa only [qf_one] using key
  intro u h0 h1
  set A : ℤ := 500 * (4 * j - 1) with hA
  have hAr : (A : ℝ) = 500 * (4 * j - 1) := by rw [hA]; push_cast; ring
  set y := 2 * u - 1 with hy
  have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have r1 := resid_re A β m h h' l l' u
  have r2 := resid_im A β m h h' l l' u
  rw [← hy] at r1 r2
  have b1 := abs_evU_le y hy1 (resRe A β m h h' l l') 0
  have b2 := abs_evU_le y hy1 (resIm A β m h h' l l') 0
  have b3 := abs_qf_le h l u h0 h1
  have b4 := abs_qf_le h' l' u h0 h1
  simp only [Nat.cast_zero] at b1 b2
  set a : ℝ := -(evU y (resRe A β m h h' l l') 0
    - 8000 * m * (ten20 * Real.pi - piN) * qf h l u) / (8000 * ten20 * Dn) with ha
  set b : ℝ := -(evU y (resIm A β m h h' l l') 0
    - 8000 * m * (ten20 * Real.pi - piN) * qf h' l' u) / (8000 * ten20 * Dn) with hb
  have ea : a = 1 - (-(Real.pi * m) * (qf h l u / Dn) + (A / 1000 * u) * (qf h l u / Dn)
      - (β / 1000 * u) * (qf h' l' u / Dn) - u ^ 2 * (qd l u / Dn)) := by
    rw [ha, r1]; push_cast; field_simp; ring
  have eb : b = -(-(Real.pi * m) * (qf h' l' u / Dn) + (A / 1000 * u) * (qf h' l' u / Dn)
      + (β / 1000 * u) * (qf h l u / Dn) - u ^ 2 * (qd l' u / Dn)) := by
    rw [hb, r2]; push_cast; field_simp; ring
  have e : 1 - (-((Real.pi * m : ℝ) : ℂ) * (((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
      + ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ) - 1) * u
        * (((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
      - u ^ 2 * (((qd l u / Dn : ℝ) : ℂ) + ((qd l' u / Dn : ℝ) : ℂ) * Complex.I))
      = (a : ℂ) + (b : ℂ) * Complex.I := by
    rw [ea, eb, hAr]
    push_cast
    linear_combination (-((β : ℂ) / 1000 * u * ((qf h' l' u : ℂ) / Dn))) * Complex.I_sq
  rw [e]
  have hn : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |a| + |b| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  refine hn.trans ?_
  have hS : (0 : ℝ) < 8000 * ten20 * Dn := by positivity
  have aux : ∀ E q : ℝ, ∀ w k : ℕ, |E| ≤ w → |q| ≤ k →
      |E - 8000 * m * (ten20 * Real.pi - piN) * q| ≤ w + 8000 * m * k := by
    intro E q w k hE hq
    refine (abs_sub _ _).trans (add_le_add hE ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8000 * m)]
    have := mul_le_mul pi20 hq (abs_nonneg _) zero_le_one
    calc _ = 8000 * m * (|(ten20 : ℝ) * Real.pi - piN| * |q|) := by ring
      _ ≤ 8000 * m * (1 * k) := by gcongr
      _ = _ := by ring
  rw [ha, hb, abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hS, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hS.le
  refine (add_le_add (aux _ _ _ _ b1 b3) (aux _ _ _ _ b2 b4)).trans (le_of_eq ?_)
  rw [errN]; push_cast; ring

lemma re_cert (j : ℕ) (hj : j ≤ 3) (β : ℤ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    |(∫ x in Ioi 1, g (Real.pi * m) ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) x).re
      + Real.exp (-(Real.pi * m)) * ((termN (500 * (4 * j - 1)) β m n).1 / Dn)|
      ≤ ((termN (500 * (4 * j - 1)) β m n).2 : ℝ) / (8000 * ten20 * Dn) *
        (25 * Real.exp (-(Real.pi * m))) := by
  rcases hg : guess (500 * (4 * j - 1)) β m n with ⟨h, h', l, l'⟩
  have key := cert j hj β m hm h h' l l'
  have := (Complex.abs_re_le_norm _).trans key
  simp only [termN, hg]
  refine le_trans (le_of_eq ?_) this
  congr 1
  rw [Complex.add_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  simp

/-! ### The lattice sum -/

def Nz (z : ℤ × ℤ) : ℕ := (z.1 ^ 2 + z.2 ^ 2).toNat

lemma Nz_int (z : ℤ × ℤ) : (Nz z : ℤ) = z.1 ^ 2 + z.2 ^ 2 := Int.toNat_of_nonneg (by positivity)

lemma Nz_real (z : ℤ × ℤ) : (Nz z : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
  exact_mod_cast congrArg (fun k : ℤ => (k : ℝ)) (Nz_int z)

noncomputable def cz (j : ℕ) (z : ℤ × ℤ) : ℂ := ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ (4 * j)

lemma norm_cz (j : ℕ) (z : ℤ × ℤ) : ‖cz j z‖ = (Nz z : ℝ) ^ (2 * j) := by
  have h : ‖(z.1 : ℂ) + Complex.I * (z.2 : ℂ)‖ ^ 2 = (Nz z : ℝ) := by
    rw [Nz_real, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [cz, norm_pow, show 4 * j = 2 * (2 * j) by ring, pow_mul, h]

lemma pow_step (n : ℕ) (hn : 4 ≤ n) : ∀ N : ℕ, n ≤ N →
    (N : ℝ) ^ 6 / 20 ^ N ≤ (n : ℝ) ^ 6 / 20 ^ n := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih =>
    refine le_trans ?_ ih
    have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hn.trans hN
    rw [pow_succ (20 : ℝ) N, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h5 : ((N : ℝ) + 1) ^ 6 ≤ (5 / 4 * N) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h6 : ((N : ℝ) + 1) ^ 6 ≤ N ^ 6 * 20 := by
      refine h5.trans ?_
      rw [mul_pow, mul_comm]
      gcongr
      norm_num
    calc ((N : ℝ) + 1) ^ 6 * 20 ^ N ≤ N ^ 6 * 20 * 20 ^ N := by gcongr
      _ = _ := by ring

lemma pow_le_one' (N : ℕ) : (N : ℝ) ^ 6 / 20 ^ N ≤ 1 := by
  rcases lt_or_ge N 4 with h | h
  · interval_cases N <;> norm_num
  · refine (pow_step 4 le_rfl N h).trans ?_
    norm_num

lemma exp_small : Real.exp (-Real.pi) ≤ 1 / 20 * (9 / 10) := by
  have h1 : Real.exp (-Real.pi) ≤ Real.exp (-(3 : ℝ)) * Real.exp (-(14 / 100 : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := Real.pi_gt_d2
    linarith
  have h2 : Real.exp (-(3 : ℝ)) ≤ 1 / 20 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (20 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h.le 3
  have h3 : Real.exp (-(14 / 100 : ℝ)) ≤ 9 / 10 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (14 / 100 : ℝ)
    refine le_trans ?_ this
    norm_num
  refine h1.trans ?_
  exact mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)

lemma exp_pi_mul (N : ℕ) : Real.exp (-(Real.pi * N)) = Real.exp (-Real.pi) ^ N := by
  rw [← Real.exp_nat_mul]; ring_nf

noncomputable def wt (z : ℤ × ℤ) : ℝ := (9 / 10 : ℝ) ^ z.1.natAbs * (9 / 10 : ℝ) ^ z.2.natAbs

lemma natAbs_le_Nz (z : ℤ × ℤ) : z.1.natAbs + z.2.natAbs ≤ Nz z := by
  have h1 : ∀ a : ℤ, (a.natAbs : ℤ) ≤ a ^ 2 := fun a => by
    rw [Int.natCast_natAbs, ← sq_abs]
    rcases (abs_nonneg a).lt_or_eq with h | h
    · nlinarith
    · rw [← h]; norm_num
  have := Nz_int z
  have a1 := h1 z.1
  have a2 := h1 z.2
  omega

lemma weight (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (z : ℤ × ℤ) :
    ‖cz j z‖ * Real.exp (-(Real.pi * Nz z)) ≤ (Nz z : ℝ) ^ 6 / 20 ^ (Nz z) * wt z := by
  rw [norm_cz, exp_pi_mul]
  have h1 : (Nz z : ℝ) ^ (2 * j) ≤ (Nz z : ℝ) ^ 6 := by
    rcases Nat.eq_zero_or_pos (Nz z) with h | h
    · rw [h, Nat.cast_zero, zero_pow (by omega), zero_pow (by omega)]
    · exact pow_le_pow_right₀ (by exact_mod_cast h) (by omega)
  have h2 : Real.exp (-Real.pi) ^ Nz z ≤ (1 / 20 * (9 / 10)) ^ Nz z :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_small _
  have h3 : (9 / 10 : ℝ) ^ Nz z ≤ wt z := by
    rw [wt, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (natAbs_le_Nz z)
  calc _ ≤ (Nz z : ℝ) ^ 6 * (1 / 20 * (9 / 10)) ^ Nz z := by gcongr
    _ = (Nz z : ℝ) ^ 6 / 20 ^ Nz z * (9 / 10) ^ Nz z := by rw [mul_pow, one_div, inv_pow]; ring
    _ ≤ _ := by gcongr

lemma hasSum_geo : HasSum (fun n : ℤ => (9 / 10 : ℝ) ^ n.natAbs) 19 := by
  have h := hasSum_geometric_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
  have h1 : HasSum (fun n : ℕ => (9 / 10 : ℝ) ^ ((n : ℤ)).natAbs) (1 - 9 / 10)⁻¹ := by simpa using h
  have h2 : HasSum (fun n : ℕ => (9 / 10 : ℝ) ^ ((-((n : ℤ) + 1))).natAbs) (9 / 10 * (1 - 9 / 10)⁻¹) := by
    have e : (fun n : ℕ => (9 / 10 : ℝ) ^ ((-((n : ℤ) + 1))).natAbs) = fun n : ℕ => 9 / 10 * (9 / 10 : ℝ) ^ n := by
      funext n
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ, mul_comm]
    rw [e]
    exact h.mul_left (9 / 10)
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (9 / 10 : ℝ) ^ n.natAbs) h1 h2
  have e : (1 - 9 / 10 : ℝ)⁻¹ + 9 / 10 * (1 - 9 / 10)⁻¹ = 19 := by norm_num
  rw [e] at h3
  exact h3

lemma hasSum_wt : HasSum wt 361 := by
  have hs : Summable fun z : ℤ × ℤ => (9 / 10 : ℝ) ^ z.1.natAbs * (9 / 10 : ℝ) ^ z.2.natAbs :=
    hasSum_geo.summable.mul_of_nonneg hasSum_geo.summable (fun _ => by positivity) (fun _ => by positivity)
  have := hasSum_geo.mul hasSum_geo hs
  rw [show (361 : ℝ) = 19 * 19 by norm_num]
  exact this

noncomputable def sp (j : ℕ) (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I + (2 * j : ℕ)

lemma sp_re (j : ℕ) (hj : j ≤ 3) (t : ℝ) : (sp j t).re - 1 ≤ 6 := by
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  simp [sp]; linarith

lemma cz_zero (j : ℕ) (hj1 : 1 ≤ j) (z : ℤ × ℤ) (h : Nz z = 0) : cz j z = 0 := by
  rw [← norm_eq_zero, norm_cz, h, Nat.cast_zero, zero_pow (by omega)]

lemma lam_ge (N : ℕ) (h : N ≠ 0) : 3 ≤ Real.pi * N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  nlinarith [Real.pi_gt_three]

/-- integrated norm bound for one lattice term -/
lemma term_bound (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) (z : ℤ × ℤ) :
    ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ ≤
      25 * ((Nz z : ℝ) ^ 6 / 20 ^ (Nz z) * wt z) := by
  by_cases h : Nz z = 0
  · simp [cz_zero j hj1 z h, h]
  · simp only [norm_mul]
    rw [integral_const_mul]
    have h1 := int_norm_g_le _ (lam_ge _ h) (sp j t) (sp_re j hj t)
    have h2 := weight j hj hj1 z
    calc _ ≤ ‖cz j z‖ * (25 * Real.exp (-(Real.pi * Nz z))) := by gcongr
      _ = 25 * (‖cz j z‖ * Real.exp (-(Real.pi * Nz z))) := by ring
      _ ≤ _ := by gcongr

lemma term_int (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) (z : ℤ × ℤ) :
    IntegrableOn (fun x => cz j z * g (Real.pi * Nz z) (sp j t) x) (Ioi 1) := by
  by_cases h : Nz z = 0
  · simp [cz_zero j hj1 z h]
  · exact (g_int _ (lam_ge _ h) (sp j t) (sp_re j hj t)).const_mul _

noncomputable def Gm (j : ℕ) (t : ℝ) (m : ℕ) : ℂ := ∫ x in Ioi 1, g (Real.pi * m) (sp j t) x

noncomputable def Th (j : ℕ) : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator fun x : ℝ => ∑' z : ℤ × ℤ,
    ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ (4 * j) *
      Complex.exp (-(Real.pi : ℂ) * x * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))

lemma hasSum_mellin (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) :
    HasSum (fun z : ℤ × ℤ => cz j z * Gm j t (Nz z)) (mellin (Th j) (sp j t)) := by
  have hb : ∀ z, ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ ≤ 25 * wt z := fun z => by
    refine (term_bound j hj hj1 t z).trans ?_
    have h0 : 0 ≤ wt z := by unfold wt; positivity
    have := mul_le_mul_of_nonneg_right (pow_le_one' (Nz z)) h0
    linarith
  have hs : Summable fun z : ℤ × ℤ => ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ :=
    Summable.of_nonneg_of_le (fun z => integral_nonneg fun x => norm_nonneg _) hb
      (hasSum_wt.summable.mul_left 25)
  have key := hasSum_integral_of_summable_integral_norm (fun z => term_int j hj hj1 t z) hs
  have e1 : ∀ z : ℤ × ℤ, ∫ x in Ioi 1, cz j z * g (Real.pi * Nz z) (sp j t) x = cz j z * Gm j t (Nz z) :=
    fun z => integral_const_mul _ _
  simp only [e1] at key
  have e3 : mellin (Th j) (sp j t) = ∫ x in Ioi 1, ∑' z, cz j z * g (Real.pi * Nz z) (sp j t) x := by
    change ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (sp j t - 1) • Th j x = _
    have e2 : (fun x : ℝ => (x : ℂ) ^ (sp j t - 1) • Th j x)
        = (Set.Ioi (1 : ℝ)).indicator fun x => ∑' z, cz j z * g (Real.pi * Nz z) (sp j t) x := by
      funext x
      by_cases hx : x ∈ Set.Ioi (1 : ℝ)
      · rw [Th, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, ← tsum_mul_left]
        congr 1
        funext z
        have : (Nz z : ℂ) = (z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2 := by
          exact_mod_cast congrArg (fun k : ℝ => (k : ℂ)) (Nz_real z)
        rw [cz, g, Complex.ofReal_mul, Complex.ofReal_natCast, this,
          show -((Real.pi : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2)) * x
            = -(Real.pi : ℂ) * x * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) by ring]
        ring
      · rw [Th, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
    rw [e2, setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by linarith, h⟩
  rw [e3]
  exact key

noncomputable def box : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-4 : ℤ) 4) ×ˢ (Finset.Icc (-4 : ℤ) 4)).filter fun z => Nz z < 25

lemma not_box (z : ℤ × ℤ) (hz : z ∉ box) : 25 ≤ Nz z := by
  by_contra hlt
  apply hz
  have h := Nz_int z
  have h1 : z.1 ^ 2 + z.2 ^ 2 < 25 := by omega
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by omega⟩ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

lemma mellin_box (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) :
    ‖mellin (Th j) (sp j t) - ∑ z ∈ box, cz j z * Gm j t (Nz z)‖ ≤ 1 / 10 ^ 20 := by
  have h1 := hasSum_mellin j hj hj1 t
  have h2 : HasSum (fun z : ℤ × ℤ => if z ∈ box then cz j z * Gm j t (Nz z) else 0)
      (∑ z ∈ box, cz j z * Gm j t (Nz z)) := by
    have : HasSum (fun z : ℤ × ℤ => if z ∈ box then cz j z * Gm j t (Nz z) else 0)
        (∑ z ∈ box, if z ∈ box then cz j z * Gm j t (Nz z) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun z hz => if_neg hz)
    convert this using 1
    exact Finset.sum_congr rfl fun z hz => (if_pos hz).symm
  have h3 := h1.sub h2
  have h4 := hasSum_wt.mul_left (25 * ((25 : ℝ) ^ 6 / 20 ^ 25))
  refine (h3.norm_le_of_bounded h4 ?_).trans (by norm_num)
  intro z
  have h0 : 0 ≤ wt z := by unfold wt; positivity
  by_cases hz : z ∈ box
  · simp only [hz, if_true, sub_self, norm_zero]; positivity
  · simp only [hz, if_false, sub_zero]
    have e1 : cz j z * Gm j t (Nz z) = ∫ x in Ioi 1, cz j z * g (Real.pi * Nz z) (sp j t) x :=
      (integral_const_mul _ _).symm
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans ((term_bound j hj hj1 t z).trans ?_)
    have := pow_step 25 (by norm_num) _ (not_box z hz)
    have h5 := mul_le_mul_of_nonneg_right this h0
    push_cast at h5
    linarith

/-! Coefficients -/

def cp : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, _ => (1, 0)
  | j + 1, z =>
    let p := cp j z
    let a := z.1 ^ 4 - 6 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4
    let b := 4 * z.1 ^ 3 * z.2 - 4 * z.1 * z.2 ^ 3
    (p.1 * a - p.2 * b, p.1 * b + p.2 * a)

lemma cz_eq (j : ℕ) (z : ℤ × ℤ) : cz j z = ((cp j z).1 : ℂ) + ((cp j z).2 : ℂ) * Complex.I := by
  induction j with
  | zero => simp [cz, cp]
  | succ j ih =>
    have : cz (j + 1) z = cz j z * ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ 4 := by
      rw [cz, cz, ← pow_add]; ring_nf
    rw [this, ih]
    simp only [cp]
    push_cast
    have h2 := Complex.I_sq
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
    have h4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; norm_num
    ring_nf
    simp only [h2, h3, h4, show Complex.I ^ 5 = Complex.I by rw [pow_succ, h4, one_mul]]
    ring

def coefOK (j : ℕ) (a : ℕ → ℤ) : Prop := ∀ m ∈ Finset.range 25,
  ∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).1 = a m ∧
  ∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).2 = 0

lemma box_sum (j : ℕ) (a : ℕ → ℤ) (ha : coefOK j a) (t : ℝ) :
    ∑ z ∈ box, cz j z * Gm j t (Nz z) = ∑ m ∈ Finset.range 25, ((a m : ℝ) : ℂ) * Gm j t m := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nz) (t := Finset.range 25)
    (fun z hz => by
      simp only [box, Finset.mem_filter] at hz
      exact Finset.mem_range.2 hz.2)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : ∑ z ∈ box.filter (fun z => Nz z = m), cz j z * Gm j t (Nz z)
      = (∑ z ∈ box.filter (fun z => Nz z = m), cz j z) * Gm j t m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(Finset.mem_filter.1 hz).2]
  rw [e]
  congr 1
  obtain ⟨h1, h2⟩ := ha m hm
  have : ∑ z ∈ box.filter (fun z => Nz z = m), cz j z
      = ((∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).1 : ℤ) : ℂ)
      + ((∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).2 : ℤ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => cz_eq j z
  rw [this, h1, h2]
  simp

/-! ### Powers of `exp (-π)` -/

lemma exp_quarter : (2.193280050738015456558320239325 : ℝ) ≤ Real.exp (3.14159265358979323846 / 4) ∧
    Real.exp (3.14159265358979323846 / 4) ≤ 2.193280050738015456558320239326 := by
  constructor
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 32)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 26) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_pi_enc : |Real.exp (-Real.pi) - 432139182637722497745319681207082711488 / 10 ^ 40| ≤ 5 / 10 ^ 22 := by
  obtain ⟨hL, hH⟩ := exp_quarter
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  set Y := Real.exp (3.14159265358979323846 / 4) with hY
  have hYpos : 0 < Y := Real.exp_pos _
  have hp : Real.exp (-(3.14159265358979323846 : ℝ)) = 1 / Y ^ 4 := by
    rw [hY, ← Real.exp_nat_mul, Real.exp_neg, one_div]; norm_num
  have up : Real.exp (-Real.pi) ≤ 1 / Y ^ 4 := by
    rw [← hp]; exact Real.exp_le_exp.2 (by linarith)
  have lo : 1 / Y ^ 4 * (1 - 1 / 10 ^ 20) ≤ Real.exp (-Real.pi) := by
    have : Real.exp (-(3.14159265358979323846 : ℝ)) * Real.exp (-(1 / 10 ^ 20 : ℝ)) ≤ Real.exp (-Real.pi) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      norm_num at h2 ⊢
      linarith
    refine le_trans ?_ this
    rw [hp]
    have h3 := Real.add_one_le_exp (-(1 / 10 ^ 20 : ℝ))
    gcongr
    linarith
  have u2 : 1 / Y ^ 4 ≤ 1 / (2.193280050738015456558320239325 : ℝ) ^ 4 := by gcongr
  have l2 : 1 / (2.193280050738015456558320239326 : ℝ) ^ 4 ≤ 1 / Y ^ 4 := by gcongr
  have l3 : 1 / (2.193280050738015456558320239326 : ℝ) ^ 4 * (1 - 1 / 10 ^ 20) ≤ 1 / Y ^ 4 * (1 - 1 / 10 ^ 20) :=
    mul_le_mul_of_nonneg_right l2 (by norm_num)
  have u3 := up.trans u2
  have l4 := l3.trans lo
  rw [abs_le]
  constructor
  · refine le_trans ?_ (sub_le_sub_right l4 _)
    norm_num
  · refine le_trans (sub_le_sub_right u3 _) ?_
    norm_num

def el (m : ℕ) : ℕ := [0, 432139182637722497745319681207082711488, 18674427317079888144400856686118825698,
  806995175703045992398449931905745011, 34873423562089954918121397951053480, 1507017275390064610768034740816299,
  65124121360799007283154521248155, 2814268457485552721143250740304, 121615567094093083976627317205,
  5255485176006448555347558714, 227110106832409383873930914, 9814317593532322682877500, 424115118301607754415200,
  18327676056715775685269, 792010695079811226388, 34225885441212408679, 1479034615961785653, 63914881003462384,
  2762012443522353, 119357379977897, 5157900062543, 222893071715, 9632082983, 416240047, 17987363].getD m 0
def eta (m : ℕ) : ℕ := [0, 5000000000000000001, 434782608695652175, 28355387523629491, 1643790581079971,
  89336444623912, 4661031893422, 236429154015, 11748032498, 574632025, 27760002, 1327653, 62973, 2967, 140, 7,
  1, 1, 1, 1, 1, 1, 1, 1, 1].getD m 0

lemma el_ok (m : ℕ) (h1 : 1 ≤ m) (h2 : m < 25) :
    |Real.exp (-(Real.pi * m)) - (el m : ℝ) / 10 ^ 40| ≤ (eta m : ℝ) / 10 ^ 40 := by
  rw [exp_pi_mul]
  set E := Real.exp (-Real.pi) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have he := exp_pi_enc
  rw [← hE] at he
  set e : ℝ := 432139182637722497745319681207082711488 / 10 ^ 40 with hedef
  have hE1 : E ≤ 1 / 23 := by
    have := (abs_le.1 he).2
    have h3 : e + 5 / 10 ^ 22 ≤ 1 / 23 := by rw [hedef]; norm_num
    linarith
  have h3 : |E ^ m - e ^ m| ≤ 5 / 10 ^ 22 * m * (1 / 23) ^ (m - 1) := by
    refine (abs_pow_sub_pow_le E e m).trans ?_
    have hm : max |E| |e| ≤ 1 / 23 := by
      refine max_le ?_ ?_
      · rw [abs_of_pos hE0]; exact hE1
      · rw [hedef]; norm_num [abs_le]
    gcongr
  have h4 : |e ^ m - (el m : ℝ) / 10 ^ 40| + 5 / 10 ^ 22 * m * (1 / 23) ^ (m - 1) ≤ (eta m : ℝ) / 10 ^ 40 := by
    rw [hedef, ← le_sub_iff_add_le, abs_le]
    clear h3 he hE1 hedef
    interval_cases m <;> norm_num [el, eta]
  calc _ = |(E ^ m - e ^ m) + (e ^ m - (el m : ℝ) / 10 ^ 40)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-! ### The certificate -/

def nl (m : ℕ) : ℕ := if m = 1 then 85 else if m = 2 then 55 else if m ≤ 5 then 36 else 26

def acc (A β : ℤ) (a : ℕ → ℤ) : ℕ → ℤ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    match a k, acc A β a k with
    | Int.ofNat 0, p => p
    | c, p =>
      match termN A β k (nl k) with
      | (v, w) => (p.1 + c * (el k) * v * (8000 * ten20),
          p.2 + c.natAbs * (v.natAbs * 8000 * 100000000000000000000 * eta k + (el k + eta k) * 25 * w))

lemma acc_zero (A β : ℤ) (a : ℕ → ℤ) (k : ℕ) (h : a k = 0) : acc A β a (k + 1) = acc A β a k := by
  rw [acc, h]; rfl

lemma acc_succ (A β : ℤ) (a : ℕ → ℤ) (k : ℕ) (h : a k ≠ 0) :
    acc A β a (k + 1) = ((acc A β a k).1 + a k * (el k) * (termN A β k (nl k)).1 * (8000 * ten20),
      (acc A β a k).2 + (a k).natAbs * ((termN A β k (nl k)).1.natAbs * 8000 * 100000000000000000000 * eta k
        + (el k + eta k) * 25 * (termN A β k (nl k)).2)) := by
  rw [acc]
  split
  · next h0 => exact absurd h0 h
  · rfl

lemma acc_ok (j : ℕ) (hj : j ≤ 3) (β : ℤ) (a : ℕ → ℤ) (h0 : a 0 = 0) : ∀ k ≤ 25,
    |(∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re)
      + ((acc (500 * (4 * j - 1)) β a k).1 : ℝ) / (10 ^ 40 * (8000 * ten20 * Dn))|
      ≤ ((acc (500 * (4 * j - 1)) β a k).2 : ℝ) / (10 ^ 40 * (8000 * ten20 * Dn)) := by
  intro k
  induction k with
  | zero => intro _; simp [acc]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [Finset.sum_range_succ]
    by_cases hz : a k = 0
    · rw [acc_zero _ _ _ _ hz, hz]; simpa using ih
    rw [acc_succ _ _ _ _ hz]
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hz; exact absurd h0 hz
      · exact h
    have r := re_cert j hj β k hk1 (nl k)
    have e := el_ok k hk1 (by omega)
    set A : ℤ := 500 * (4 * j - 1) with hA
    set v := (termN A β k (nl k)).1 with hv
    set w := (termN A β k (nl k)).2 with hw
    set p := acc A β a k with hp
    set E := Real.exp (-(Real.pi * k)) with hE
    set x := (Gm j ((β : ℝ) / 1000) k).re with hx
    have hD : (0 : ℝ) < Dn := by norm_num [Dn]
    have hT : (0 : ℝ) < ten20 := by norm_num [ten20]
    have hTe : (ten20 : ℝ) = 100000000000000000000 := by norm_num [ten20]
    set S : ℝ := 8000 * ten20 * Dn with hS
    have hSpos : 0 < S := by positivity
    have r' : |x + E * (v / Dn)| ≤ (w : ℝ) / S * (25 * E) := r
    have hE2 : E ≤ ((el k : ℝ) + eta k) / 10 ^ 40 := by
      have := (abs_le.1 e).2
      rw [add_div]; linarith
    have key : |x + (el k : ℝ) / 10 ^ 40 * (v / Dn)| ≤
        (|(v : ℝ)| * 8000 * ten20 * eta k + ((el k : ℝ) + eta k) * 25 * w) / (10 ^ 40 * S) := by
      have e1 : x + (el k : ℝ) / 10 ^ 40 * (v / Dn)
          = (x + E * (v / Dn)) - (E - (el k : ℝ) / 10 ^ 40) * (v / Dn) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      have t1 : (w : ℝ) / S * (25 * E) ≤ (w : ℝ) / S * (25 * (((el k : ℝ) + eta k) / 10 ^ 40)) := by gcongr
      have t2 : |(E - (el k : ℝ) / 10 ^ 40) * (v / Dn)| ≤ (eta k : ℝ) / 10 ^ 40 * (|(v : ℝ)| / Dn) := by
        rw [abs_mul, abs_div, abs_of_pos hD]
        gcongr
      refine (add_le_add (r'.trans t1) t2).trans (le_of_eq ?_)
      rw [hS]
      field_simp
      ring
    have e2 : (∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re) + (a k : ℝ) * x
        + ((p.1 + a k * (el k) * v * (8000 * ten20) : ℤ) : ℝ) / (10 ^ 40 * S)
        = ((∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re) + (p.1 : ℝ) / (10 ^ 40 * S))
        + (a k : ℝ) * (x + (el k : ℝ) / 10 ^ 40 * (v / Dn)) := by
      rw [hS]; push_cast; field_simp; ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left key (abs_nonneg _))).trans (le_of_eq ?_)
    rw [hTe]
    push_cast [Nat.cast_natAbs]
    ring

/-- `c = ±1` is the certified sign of the value at `β / 1000`. -/
def chk (j : ℕ) (a : ℕ → ℤ) (β c : ℤ) : Bool :=
  match acc (500 * (4 * j - 1)) β a 25 with
  | (p, w) => decide ((w : ℤ) + 100000000000000000000 * (8000 * ten20 * Dn) < c * (-p))

theorem sign_ok (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (a : ℕ → ℤ) (h0 : a 0 = 0) (ha : coefOK j a) (β c : ℤ)
    (hc : c = 1 ∨ c = -1) (h : chk j a β c = true) :
    0 < (c : ℝ) * (mellin (Th j) (sp j ((β : ℝ) / 1000))).re := by
  have h' : ((acc (500 * (4 * j - 1)) β a 25).2 : ℤ) + 100000000000000000000 * (8000 * ten20 * Dn)
      < c * (-(acc (500 * (4 * j - 1)) β a 25).1) := by
    have := h
    unfold chk at this
    exact of_decide_eq_true this
  have h1 := acc_ok j hj β a h0 25 le_rfl
  have h2 := mellin_box j hj hj1 ((β : ℝ) / 1000)
  rw [box_sum j a ha] at h2
  have h3 := (Complex.abs_re_le_norm _).trans h2
  have e : (∑ m ∈ Finset.range 25, ((a m : ℝ) : ℂ) * Gm j ((β : ℝ) / 1000) m).re
      = ∑ m ∈ Finset.range 25, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ => Complex.re_ofReal_mul _ _
  rw [Complex.sub_re, e] at h3
  set V := (mellin (Th j) (sp j ((β : ℝ) / 1000))).re
  set s := ∑ m ∈ Finset.range 25, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re
  set q := acc (500 * (4 * j - 1)) β a 25
  set S : ℝ := 8000 * ten20 * Dn with hS
  have hSpos : 0 < S := by norm_num [hS, ten20, Dn]
  have h4 : (q.2 : ℝ) + 10 ^ 20 * S < c * (-(q.1 : ℝ)) := by
    have : ((q.2 : ℤ) : ℝ) + 100000000000000000000 * (8000 * ten20 * Dn) < c * (-(q.1 : ℝ)) := by
      exact_mod_cast h'
    rw [hS]
    norm_num at this ⊢
    exact this
  have h5 : (q.2 : ℝ) / (10 ^ 40 * S) + 1 / 10 ^ 20 < c * (-((q.1 : ℝ) / (10 ^ 40 * S))) := by
    have : (q.2 : ℝ) / (10 ^ 40 * S) + 1 / 10 ^ 20 = ((q.2 : ℝ) + 10 ^ 20 * S) / (10 ^ 40 * S) := by
      field_simp
    rw [this, show (c : ℝ) * (-((q.1 : ℝ) / (10 ^ 40 * S))) = (c * (-(q.1 : ℝ))) / (10 ^ 40 * S) by ring]
    exact div_lt_div_of_pos_right h4 (by positivity)
  rw [abs_le] at h1 h3
  rcases hc with rfl | rfl
  · push_cast at h5 ⊢; linarith [h1.1, h1.2, h3.1, h3.2]
  · push_cast at h5 ⊢; linarith [h1.1, h1.2, h3.1, h3.2]

theorem sign_change (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (a : ℕ → ℤ) (h0 : a 0 = 0) (ha : coefOK j a) (B c : ℤ)
    (hc : c = 1 ∨ c = -1) (h : chk j a (B - 1) c = true) (h' : chk j a B (-c) = true) :
    (mellin (Th j) (sp j (((B : ℝ) - 1) / 1000))).re * (mellin (Th j) (sp j ((B : ℝ) / 1000))).re < 0 := by
  have h1 := sign_ok j hj hj1 a h0 ha (B - 1) c hc h
  have h2 := sign_ok j hj hj1 a h0 ha B (-c) (by rcases hc with rfl | rfl <;> simp) h'
  push_cast at h1 h2
  rcases hc with rfl | rfl
  · push_cast at h1 h2; nlinarith
  · push_cast at h1 h2; nlinarith

def a1 (m : ℕ) : ℤ := [0, 4, -16, 0, 64, -56, 0, 0, -256, 324, 224, 0, 0, -952, 0, 0, 1024, 1288, -1296, 0, -896,
  0, 0, 0, 0].getD m 0

set_option maxRecDepth 100000 in
lemma a1_ok : coefOK 1 a1 := by
  unfold coefOK
  decide +kernel

set_option maxRecDepth 100000 in
lemma c0 : chk 1 a1 (7536 - 1) (1) = true ∧ chk 1 a1 7536 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c1 : chk 1 a1 (9949 - 1) (-1) = true ∧ chk 1 a1 9949 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c2 : chk 1 a1 (12103 - 1) (1) = true ∧ chk 1 a1 12103 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c3 : chk 1 a1 (15195 - 1) (-1) = true ∧ chk 1 a1 15195 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c4 : chk 1 a1 (16763 - 1) (1) = true ∧ chk 1 a1 16763 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c5 : chk 1 a1 (18555 - 1) (-1) = true ∧ chk 1 a1 18555 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c6 : chk 1 a1 (19806 - 1) (1) = true ∧ chk 1 a1 19806 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c7 : chk 1 a1 (21524 - 1) (-1) = true ∧ chk 1 a1 21524 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c8 : chk 1 a1 (23796 - 1) (1) = true ∧ chk 1 a1 23796 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c9 : chk 1 a1 (25106 - 1) (-1) = true ∧ chk 1 a1 25106 (-(-1)) = true := by decide +kernel
end HM1

theorem oeis_a263979_R2_H3_R1_H2_R1_H1_case1Proof : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro i
  have key : ∀ (n : ℕ) (b c : ℤ), (n : ℤ) = b → (c = 1 ∨ c = -1) →
      (HM1.chk 1 HM1.a1 (b - 1) c = true ∧ HM1.chk 1 HM1.a1 b (-c) = true) →
      (mellin (HM1.Th 1) (HM1.sp 1 (((n : ℝ) - 1) / 1000))).re * (mellin (HM1.Th 1) (HM1.sp 1 ((n : ℝ) / 1000))).re < 0 := by
    intro n b c hb hc h
    have := HM1.sign_change 1 (by norm_num) le_rfl HM1.a1 rfl HM1.a1_ok b c hc h.1 h.2
    rw [← hb, Int.cast_natCast] at this
    exact this
  fin_cases i
  · exact key 7536 7536 (1) (by norm_num) (by norm_num) HM1.c0
  · exact key 9949 9949 (-1) (by norm_num) (by norm_num) HM1.c1
  · exact key 12103 12103 (1) (by norm_num) (by norm_num) HM1.c2
  · exact key 15195 15195 (-1) (by norm_num) (by norm_num) HM1.c3
  · exact key 16763 16763 (1) (by norm_num) (by norm_num) HM1.c4
  · exact key 18555 18555 (-1) (by norm_num) (by norm_num) HM1.c5
  · exact key 19806 19806 (1) (by norm_num) (by norm_num) HM1.c6
  · exact key 21524 21524 (-1) (by norm_num) (by norm_num) HM1.c7
  · exact key 23796 23796 (1) (by norm_num) (by norm_num) HM1.c8
  · exact key 25106 25106 (-1) (by norm_num) (by norm_num) HM1.c9

end OMACombCase1


namespace OMACombCase2


/-!
Ten sign changes for the degree 8 harmonic of the Gaussian lattice.
The incomplete gamma integrals are evaluated by the Lanczos tau method: an approximate polynomial solution in the
shifted Chebyshev basis is computed by the kernel with a backward recurrence, and its residual is bounded exactly
in the basis of Chebyshev polynomials of the second kind (identities from Mathlib).
Everything before the last section is stated for the degrees 4j, 1 ≤ j ≤ 3.
The method and the generic part are our own, reused from our proof of the sibling H3 (degree 12 harmonic,
pull request 124413); only the coefficient table and the twenty certificates at the end are new.
-/


namespace HM2
def addL : List ℤ → List ℤ → List ℤ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addL a b
def smulL (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: a => c * x :: smulL c a
def wL (l : List ℤ) : List ℤ := addL (addL (smulL 2 l) (0 :: l)) l.tail
def hL : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, x :: l => 2 * ((k : ℤ) + 1) * x :: hL (k + 1) l
def gL (h : ℤ) (l : List ℤ) : List ℤ := addL (2 * h :: l) (smulL (-1) l.tail)
def wsum : ℕ → List ℤ → ℕ
  | _, [] => 0
  | k, x :: l => (k + 1) * x.natAbs + wsum (k + 1) l
def asum : List ℤ → ℕ
  | [] => 0
  | x :: l => x.natAbs + asum l
def isum : List ℤ → ℤ
  | [] => 0
  | x :: l => x + isum l

def piN : ℤ := 314159265358979323846
def ten20 : ℤ := 100000000000000000000
def Dn : ℤ := 100000000000000000000000000

/-- real part of the residual vector, `8000 * 10^20 * D` times -/
def resRe (A β m h h' : ℤ) (l l' : List ℤ) : List ℤ :=
  addL [-(8000 * ten20 * Dn)] (addL (smulL ten20 (wL (addL (addL (smulL A (gL h l)) (smulL (-β) (gL h' l')))
    (smulL (-500) (wL (hL 0 l)))))) (smulL (-(4000 * m * piN)) (gL h l)))
def resIm (A β m h h' : ℤ) (l l' : List ℤ) : List ℤ :=
  (addL (smulL ten20 (wL (addL (addL (smulL A (gL h' l')) (smulL β (gL h l)))
    (smulL (-500) (wL (hL 0 l')))))) (smulL (-(4000 * m * piN)) (gL h' l')))

def errN (A β : ℤ) (m : ℕ) (h h' : ℤ) (l l' : List ℤ) : ℕ :=
  wsum 0 (resRe A β m h h' l l') + wsum 0 (resIm A β m h h' l l')
    + 8000 * m * (h.natAbs + asum l + (h'.natAbs + asum l'))

/-- Miller recurrence, highest coefficients first; only a guess, nothing about it is proved. -/
def mil (A β m : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → List ℤ → List ℤ →
    (ℤ × ℤ × List ℤ × List ℤ)
  | 0, a, a', _, _, _, _, _, _, _, _, l, l' => (a, a', l, l')
  | r + 1, a, a', b, b', c, c', z, z', y, y', l, l' =>
    let x := 4000 * m * piN * (a - c) / ten20 - 2 * z - y
    let x' := 4000 * m * piN * (a' - c') / ten20 - 2 * z' - y'
    let k := 1000 * ((r : ℤ) + 2) + A
    let n := x + 2000 * ((r : ℤ) + 1) * a + k * b - β * b'
    let n' := x' + 2000 * ((r : ℤ) + 1) * a' + k * b' + β * b
    let f : ℤ := match r with | 0 => 2 | _ => 1
    let d := f * (A - 1000 * (r : ℤ))
    let d' := f * β
    let N := d * d + d' * d'
    let q := (n * d + n' * d') / N
    let q' := (n' * d - n * d') / N
    mil A β m r q q' a a' b b' x x' z z' (a :: l) (a' :: l')
def cdiv (c c' N : ℤ) (x x' : ℤ) : ℤ × ℤ := (8000 * Dn * (x * c + x' * c') / N, 8000 * Dn * (x' * c - x * c') / N)
def guess (A β m : ℤ) (n : ℕ) : ℤ × ℤ × List ℤ × List ℤ :=
  let X : ℤ := 1000000000000
  match mil A β m n X 0 0 0 0 0 ((A - 1000 * n) * X) (β * X) 0 0 [] [] with
  | (h, h', l, l') =>
    let g := 2 * h - l.tail.headD 0
    let g' := 2 * h' - l'.tail.headD 0
    let b1 := l.headD 0
    let b1' := l'.headD 0
    let b2 := l.tail.headD 0
    let b2' := l'.tail.headD 0
    let b3 := l.tail.tail.headD 0
    let b3' := l'.tail.tail.headD 0
    let z0 := A * g - β * g' - 2000 * (b1 + b2)
    let z0' := A * g' + β * g - 2000 * (b1' + b2')
    let z1 := (A - 1000) * b1 - β * b1' - 4000 * b2 - (A + 3000) * b3 + β * b3'
    let z1' := (A - 1000) * b1' + β * b1 - 4000 * b2' - (A + 3000) * b3' - β * b3
    let c := 2 * z0 + z1 - 4000 * m * piN * g / ten20
    let c' := 2 * z0' + z1' - 4000 * m * piN * g' / ten20
    let N := c * c + c' * c'
    ((h * c + h' * c') * (8000 * Dn) / N, (h' * c - h * c') * (8000 * Dn) / N,
      List.zipWith (fun x x' => (x * c + x' * c') * (8000 * Dn) / N) l l',
      List.zipWith (fun x x' => (x' * c - x * c') * (8000 * Dn) / N) l l')

def termN (A β : ℤ) (m n : ℕ) : ℤ × ℕ :=
  match guess A β m n with
  | (h, h', l, l') => (h + isum l, errN A β m h h' l l')

open Polynomial Polynomial.Chebyshev MeasureTheory Set Filter Topology

noncomputable def evT (y : ℝ) : List ℤ → ℤ → ℝ
  | [], _ => 0
  | x :: l, k => x * (T ℝ k).eval y + evT y l (k + 1)

noncomputable def evU (y : ℝ) : List ℤ → ℤ → ℝ
  | [], _ => 0
  | x :: l, k => x * (U ℝ k).eval y + evU y l (k + 1)

lemma evU_addL (y : ℝ) (a b : List ℤ) (k : ℤ) :
    evU y (addL a b) k = evU y a k + evU y b k := by
  induction a generalizing b k with
  | nil => simp [addL, evU]
  | cons x a ih =>
    cases b with
    | nil => simp [addL, evU]
    | cons z b => simp only [addL, evU, ih]; push_cast; ring

lemma evU_smulL (y : ℝ) (c : ℤ) (a : List ℤ) (k : ℤ) :
    evU y (smulL c a) k = c * evU y a k := by
  induction a generalizing k with
  | nil => simp [smulL, evU]
  | cons x a ih => simp only [smulL, evU, ih]; push_cast; ring

lemma evU_shift (y : ℝ) (l : List ℤ) (k : ℤ) :
    2 * (y + 1) * evU y l k = 2 * evU y l k + evU y l (k + 1) + evU y l (k - 1) := by
  induction l generalizing k with
  | nil => simp [evU]
  | cons x l ih =>
    have h : (U ℝ (k + 1)).eval y = 2 * y * (U ℝ k).eval y - (U ℝ (k - 1)).eval y := by
      rw [U_add_one]; simp
    have e := ih (k + 1)
    simp only [evU]
    rw [show k + 1 - 1 = k by ring] at e
    rw [show k - 1 + 1 = k by ring, h]
    linear_combination e

lemma evU_neg_one (y : ℝ) (l : List ℤ) : evU y l (-1) = evU y l.tail 0 := by
  cases l <;> simp [evU]

lemma evU_wL (y : ℝ) (l : List ℤ) : evU y (wL l) 0 = 2 * (y + 1) * evU y l 0 := by
  rw [evU_shift, wL, evU_addL, evU_addL, evU_smulL, zero_sub, evU_neg_one]
  simp [evU]

lemma two_evT (y : ℝ) (l : List ℤ) (k : ℤ) :
    2 * evT y l k = evU y l k - evU y l (k - 2) := by
  induction l generalizing k with
  | nil => simp [evT, evU]
  | cons x l ih =>
    have h : 2 * (T ℝ k).eval y = (U ℝ k).eval y - (U ℝ (k - 2)).eval y := by
      have := congrArg (Polynomial.eval y) (two_mul_T_eq_U_sub_U ℝ (k - 2))
      simpa using this
    have e := ih (k + 1)
    rw [show k + 1 - 2 = k - 2 + 1 by ring] at e
    simp only [evU, evT]
    linear_combination e + x * h

lemma evU_gL (y : ℝ) (h : ℤ) (l : List ℤ) : evU y (gL h l) 0 = 2 * (h + evT y l 1) := by
  have e := two_evT y l 1
  rw [show (1 : ℤ) - 2 = -1 by norm_num, evU_neg_one] at e
  rw [gL, evU_addL, evU_smulL]
  simp only [evU, U_zero, eval_one, zero_add]
  push_cast
  linear_combination -e

lemma hasDerivAt_evT (l : List ℤ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => evT y l ((k : ℤ) + 1)) (evU y (hL k l) k / 2) y := by
  induction l generalizing k with
  | nil => simpa [evT, evU, hL] using hasDerivAt_const y (0 : ℝ)
  | cons x l ih =>
    have h1 : HasDerivAt (fun y => (x : ℝ) * (T ℝ ((k : ℤ) + 1)).eval y)
        (x * (((k : ℝ) + 1) * (U ℝ k).eval y)) y := by
      have := ((T ℝ ((k : ℤ) + 1)).hasDerivAt y).const_mul (x : ℝ)
      rw [T_derivative_eq_U] at this
      simpa using this
    have h2 := ih (k + 1)
    push_cast at h2
    have h3 := h1.add h2
    simp only [evT, evU, hL]
    refine h3.congr_deriv ?_
    push_cast
    ring

lemma abs_U_le (y : ℝ) (hy : |y| ≤ 1) : ∀ k : ℕ, |(U ℝ k).eval y| ≤ k + 1
  | 0 => by simp
  | 1 => by
    simp only [Nat.cast_one, U_one]
    simp only [eval_mul, eval_ofNat, eval_X, abs_mul]
    norm_num; linarith
  | k + 2 => by
    have e := congrArg (Polynomial.eval y) (U_eq_two_mul_T_add_U ℝ k)
    simp only [eval_add, eval_mul, eval_ofNat] at e
    push_cast
    rw [e]
    have h1 := abs_eval_T_real_le_one ((k : ℤ) + 2) hy
    have h2 := abs_U_le y hy k
    calc _ ≤ |2 * (T ℝ ((k : ℤ) + 2)).eval y| + |(U ℝ k).eval y| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_two]; linarith

lemma abs_evU_le (y : ℝ) (hy : |y| ≤ 1) (l : List ℤ) (k : ℕ) : |evU y l k| ≤ wsum k l := by
  induction l generalizing k with
  | nil => simp [evU, wsum]
  | cons x l ih =>
    have h := ih (k + 1)
    have h2 := abs_U_le y hy k
    push_cast at h
    simp only [evU, wsum]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs, mul_comm]
    gcongr

lemma abs_evT_le (y : ℝ) (hy : |y| ≤ 1) (l : List ℤ) (k : ℤ) : |evT y l k| ≤ asum l := by
  induction l generalizing k with
  | nil => simp [evT, asum]
  | cons x l ih =>
    have h := ih (k + 1)
    have h2 := abs_eval_T_real_le_one k hy
    simp only [evT, asum]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h2

lemma evT_one (l : List ℤ) (k : ℤ) : evT 1 l k = isum l := by
  induction l generalizing k with
  | nil => simp [evT, isum]
  | cons x l ih => simp [evT, isum, ih]

/-- the polynomial `h + Σ l_i T_{i+1}(2u-1)` -/
noncomputable def qf (h : ℤ) (l : List ℤ) (u : ℝ) : ℝ := h + evT (2 * u - 1) l 1
noncomputable def qd (l : List ℤ) (u : ℝ) : ℝ := evU (2 * u - 1) (hL 0 l) 0

lemma hasDerivAt_qf (h : ℤ) (l : List ℤ) (u : ℝ) : HasDerivAt (qf h l) (qd l u) u := by
  have h1 := hasDerivAt_evT l 0 (2 * u - 1)
  simp only [Nat.cast_zero, zero_add] at h1
  have h2 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have h3 := (HasDerivAt.comp u h1 h2).const_add (h : ℝ)
  refine h3.congr_deriv ?_
  simp [qd]

lemma continuous_evU (l : List ℤ) (k : ℤ) : Continuous fun y => evU y l k := by
  induction l generalizing k with
  | nil => simpa [evU] using continuous_const
  | cons x l ih =>
    simp only [evU]
    exact (continuous_const.mul (Polynomial.continuous _)).add (ih _)

lemma continuous_qd (l : List ℤ) : Continuous (qd l) :=
  (continuous_evU (hL 0 l) 0).comp (f := fun u : ℝ => 2 * u - 1) (by fun_prop)

lemma abs_qf_le (h : ℤ) (l : List ℤ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    |qf h l u| ≤ (h.natAbs + asum l : ℕ) := by
  push_cast
  exact (abs_add_le _ _).trans (add_le_add (by rw [Nat.cast_natAbs, Int.cast_abs])
    (abs_evT_le _ (abs_le.2 ⟨by linarith, by linarith⟩) _ _))

lemma qf_one (h : ℤ) (l : List ℤ) : qf h l 1 = (h + isum l : ℤ) := by
  rw [qf, show (2 : ℝ) * 1 - 1 = 1 by norm_num, evT_one]; push_cast; ring

/-- The exact residual in the basis `U_k`. -/
lemma resid_re (A β m h h' : ℤ) (l l' : List ℤ) (u : ℝ) :
    evU (2 * u - 1) (resRe A β m h h' l l') 0 = -(8000 * ten20 * Dn : ℤ)
      + 8000 * ten20 * ((A / 1000 * u) * qf h l u - (β / 1000 * u) * qf h' l' u - u ^ 2 * qd l u)
      - 8000 * m * piN * qf h l u := by
  simp only [resRe, evU_addL, evU_smulL, evU_wL, evU_gL, qf, qd]
  simp only [evU, U_zero, eval_one]
  push_cast
  ring

lemma resid_im (A β m h h' : ℤ) (l l' : List ℤ) (u : ℝ) :
    evU (2 * u - 1) (resIm A β m h h' l l') 0 =
      8000 * ten20 * ((A / 1000 * u) * qf h' l' u + (β / 1000 * u) * qf h l u - u ^ 2 * qd l' u)
      - 8000 * m * piN * qf h' l' u := by
  simp only [resIm, evU_addL, evU_smulL, evU_wL, evU_gL, qf, qd]
  push_cast
  ring

/-! ### Incomplete gamma integrals -/

lemma maj (p : ℝ) (hp : p ≤ 6) (x : ℝ) (hx : 1 ≤ x) :
    x ^ p ≤ 25 * Real.exp (2 * (x - 1)) := by
  have h1 : x ^ p ≤ x ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by simpa using hp)
  have h2 : x ≤ 17 / 10 * Real.exp ((x - 1) / 3) := by
    have := Real.quadratic_le_exp_of_nonneg (x := (x - 1) / 3) (by linarith)
    nlinarith [sq_nonneg ((x - 1) / 3 - 13 / 17)]
  have h3 : x ^ 6 ≤ (17 / 10 * Real.exp ((x - 1) / 3)) ^ 6 := pow_le_pow_left₀ (by linarith) h2 6
  have h4 : (17 / 10 * Real.exp ((x - 1) / 3)) ^ 6 = (17 / 10) ^ 6 * Real.exp (2 * (x - 1)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [h4] at h3
  have := Real.exp_pos (2 * (x - 1))
  refine h1.trans (h3.trans ?_)
  gcongr
  norm_num

noncomputable def g (lam : ℝ) (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (s - 1) * Complex.exp (-(lam : ℂ) * x)
noncomputable def bd (lam : ℝ) (x : ℝ) : ℝ := 25 * Real.exp (-2) * Real.exp ((2 - lam) * x)

lemma norm_g_le (lam : ℝ) (s : ℂ) (hs : s.re - 1 ≤ 6) (x : ℝ) (hx : 1 ≤ x) :
    ‖g lam s x‖ ≤ bd lam x := by
  rw [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
  have e : (-(lam : ℂ) * x).re = -lam * x := by simp
  rw [e, Complex.sub_re, Complex.one_re, bd]
  have h := maj _ hs x hx
  calc _ ≤ 25 * Real.exp (2 * (x - 1)) * Real.exp (-lam * x) := by gcongr
    _ = _ := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

lemma bd_int (lam : ℝ) (h : 3 ≤ lam) : IntegrableOn (bd lam) (Ioi 1) :=
  (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul _

lemma int_bd_le (lam : ℝ) (h : 3 ≤ lam) : ∫ x in Ioi 1, bd lam x ≤ 25 * Real.exp (-lam) := by
  simp only [bd]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 1]
  have e : 25 * Real.exp (-2) * (-Real.exp ((2 - lam) * 1) / (2 - lam)) = 25 * Real.exp (-lam) / (lam - 2) := by
    have : Real.exp (-lam) = Real.exp (-2) * Real.exp ((2 - lam) * 1) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have h2 : lam - 2 ≠ 0 := by intro h; linarith
    have h3 : 2 - lam ≠ 0 := by intro h; linarith
    field_simp
    ring
  rw [e]
  apply div_le_self (by positivity) (by linarith)

lemma bd_tendsto (lam : ℝ) (h : 3 ≤ lam) : Tendsto (bd lam) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (2 - lam) * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have := (Real.tendsto_exp_atBot.comp h1).const_mul (25 * Real.exp (-2))
  rw [mul_zero] at this
  exact this

lemma hasDerivAt_g (lam : ℝ) (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (g lam s) (g lam s x * ((s - 1) * ((x⁻¹ : ℝ) : ℂ) - lam)) x := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : HasDerivAt (fun z : ℂ => z ^ (s - 1)) ((s - 1) * (x : ℂ) ^ (s - 1 - 1)) (x : ℂ) := by
    have := (hasDerivAt_id (x : ℂ)).cpow_const (c := s - 1) (Or.inl (by simpa using hx))
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-(lam : ℂ) * z))
      (Complex.exp (-(lam : ℂ) * x) * (-(lam : ℂ))) (x : ℂ) := by
    have := ((hasDerivAt_id (x : ℂ)).const_mul (-(lam : ℂ))).cexp
    simpa using this
  have h3 := (h1.mul h2).comp_ofReal
  refine h3.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hx', Complex.cpow_one, g]
  push_cast
  field_simp
  ring

lemma continuousOn_g (lam : ℝ) (s : ℂ) : ContinuousOn (g lam s) (Ioi 0) := fun x hx =>
  (hasDerivAt_g lam s x hx).continuousAt.continuousWithinAt

lemma g_int (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) : IntegrableOn (g lam s) (Ioi 1) := by
  refine (bd_int lam h).mono' ?_ ?_
  · exact ((continuousOn_g lam s).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_g_le lam s hs x (le_of_lt hx)

lemma int_norm_g_le (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) :
    ∫ x in Ioi 1, ‖g lam s x‖ ≤ 25 * Real.exp (-lam) := by
  refine le_trans ?_ (int_bd_le lam h)
  refine setIntegral_mono_on (g_int lam h s hs).norm (bd_int lam h) measurableSet_Ioi ?_
  intro x hx
  exact norm_g_le lam s hs x (le_of_lt hx)

/-- The tau method: an approximate solution `Q` of the Lanczos equation gives the integral. -/
lemma tau (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) (Q Qd : ℝ → ℂ)
    (hQ : ∀ u, HasDerivAt Q (Qd u) u) (hQd : Continuous Qd) (ε : ℝ)
    (hε : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ‖1 - (-(lam : ℂ) * Q u + (s - 1) * u * Q u - u ^ 2 * Qd u)‖ ≤ ε) :
    ‖(∫ x in Ioi 1, g lam s x) + Complex.exp (-(lam : ℂ)) * Q 1‖ ≤ ε * (25 * Real.exp (-lam)) := by
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun u => (hQ u).continuousAt
  set R : ℝ → ℂ := fun u => -(lam : ℂ) * Q u + (s - 1) * u * Q u - u ^ 2 * Qd u with hR
  have hRc : Continuous R := by
    have : Continuous fun u : ℝ => (u : ℂ) := Complex.continuous_ofReal
    simp only [hR]; fun_prop
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 le_rfl zero_le_one)
  have hinv : ∀ x : ℝ, 1 < x → 0 ≤ x⁻¹ ∧ x⁻¹ ≤ 1 := fun x hx =>
    ⟨by positivity, inv_le_one_of_one_le₀ hx.le⟩
  have hRb : ∀ x : ℝ, 1 < x → ‖R x⁻¹‖ ≤ 1 + ε := by
    intro x hx
    have h1 := hε _ (hinv x hx).1 (hinv x hx).2
    calc ‖R x⁻¹‖ = ‖1 - (1 - R x⁻¹)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖1 - R x⁻¹‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; gcongr
  have hinvc : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 1) :=
    continuousOn_inv₀.mono fun x hx => (lt_trans zero_lt_one hx).ne'
  have hgc : ContinuousOn (g lam s) (Ioi 1) := (continuousOn_g lam s).mono (Ioi_subset_Ioi zero_le_one)
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => g lam s x * Q x⁻¹) (g lam s x * R x⁻¹) x := by
    intro x hx
    have h1 := hasDerivAt_g lam s x hx
    have h2 : HasDerivAt (fun x : ℝ => Q x⁻¹) ((-(x ^ 2)⁻¹ : ℝ) • Qd x⁻¹) x :=
      (hQ x⁻¹).scomp x (hasDerivAt_inv hx.ne')
    refine (h1.mul h2).congr_deriv ?_
    simp only [hR, Complex.real_smul]
    push_cast
    ring
  have hFint : IntegrableOn (fun x => g lam s x * R x⁻¹) (Ioi 1) := by
    refine ((bd_int lam h).const_mul (1 + ε)).mono' ?_ ?_
    · exact (hgc.mul (hRc.comp_continuousOn hinvc)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hRb x hx) (norm_g_le lam s hs x (le_of_lt hx)) (norm_nonneg _) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hQc.continuousOn
  have hlim : Tendsto (fun x : ℝ => g lam s x * Q x⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (bd_tendsto lam h).mul_const M)
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [norm_mul]
    have h0 : 0 ≤ bd lam x := (norm_nonneg _).trans (norm_g_le lam s hs x hx.le)
    exact mul_le_mul (norm_g_le lam s hs x hx.le) (hM _ (hinv x hx)) (norm_nonneg _) h0
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd 1 one_pos).continuousAt.continuousWithinAt (fun x hx => hd x (lt_trans zero_lt_one hx)) hFint hlim
  have hg1 : g lam s 1 = Complex.exp (-(lam : ℂ)) := by simp [g]
  simp only [hg1, inv_one] at hI
  have e : (∫ x in Ioi 1, g lam s x) + Complex.exp (-(lam : ℂ)) * Q 1
      = ∫ x in Ioi 1, g lam s x * (1 - R x⁻¹) := by
    have : (fun x => g lam s x * (1 - R x⁻¹)) = fun x => g lam s x - g lam s x * R x⁻¹ := by
      funext x; ring
    rw [this, integral_sub (g_int lam h s hs) hFint, hI]; ring
  rw [e]
  have hb : ‖∫ x in Ioi 1, g lam s x * (1 - R x⁻¹)‖ ≤ ∫ x in Ioi 1, ε * bd lam x := by
    refine norm_integral_le_of_norm_le ((bd_int lam h).const_mul ε) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hε _ (hinv x hx).1 (hinv x hx).2) (norm_g_le lam s hs x (le_of_lt hx))
      (norm_nonneg _) hε0
  refine hb.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (int_bd_le lam h) hε0

lemma pi20 : |(ten20 : ℝ) * Real.pi - piN| ≤ 1 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  norm_num [ten20, piN, abs_le] at *
  constructor <;> linarith

lemma cert (j : ℕ) (hj : j ≤ 3) (β : ℤ) (m : ℕ) (hm : 1 ≤ m) (h h' : ℤ) (l l' : List ℤ) :
    ‖(∫ x in Ioi 1, g (Real.pi * m) ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) x)
      + Complex.exp (-((Real.pi * m : ℝ) : ℂ)) *
        (((((h + isum l : ℤ) : ℝ) / Dn : ℝ) : ℂ) + (((h' + isum l' : ℤ) : ℝ) / Dn : ℝ) * Complex.I)‖
      ≤ (errN (500 * (4 * j - 1)) β m h h' l l' : ℝ) / (8000 * ten20 * Dn) *
        (25 * Real.exp (-(Real.pi * m))) := by
  have hD : (0 : ℝ) < Dn := by norm_num [Dn]
  have hT : (0 : ℝ) < ten20 := by norm_num [ten20]
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam : 3 ≤ Real.pi * m := by nlinarith [Real.pi_gt_three]
  have key := tau (Real.pi * m) hlam
    ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) (by simp; linarith)
    (fun u => ((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
    (fun u => ((qd l u / Dn : ℝ) : ℂ) + ((qd l' u / Dn : ℝ) : ℂ) * Complex.I)
    (fun u => (((hasDerivAt_qf h l u).div_const _).ofReal_comp).add
      ((((hasDerivAt_qf h' l' u).div_const _).ofReal_comp).mul_const _))
    (by
      have h1 : Continuous fun u : ℝ => qd l u / Dn := (continuous_qd l).div_const _
      have h2 : Continuous fun u : ℝ => qd l' u / Dn := (continuous_qd l').div_const _
      exact (Complex.continuous_ofReal.comp h1).add
        ((Complex.continuous_ofReal.comp h2).mul continuous_const))
    ((errN (500 * (4 * j - 1)) β m h h' l l' : ℝ) / (8000 * ten20 * Dn)) ?_
  · simpa only [qf_one] using key
  intro u h0 h1
  set A : ℤ := 500 * (4 * j - 1) with hA
  have hAr : (A : ℝ) = 500 * (4 * j - 1) := by rw [hA]; push_cast; ring
  set y := 2 * u - 1 with hy
  have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have r1 := resid_re A β m h h' l l' u
  have r2 := resid_im A β m h h' l l' u
  rw [← hy] at r1 r2
  have b1 := abs_evU_le y hy1 (resRe A β m h h' l l') 0
  have b2 := abs_evU_le y hy1 (resIm A β m h h' l l') 0
  have b3 := abs_qf_le h l u h0 h1
  have b4 := abs_qf_le h' l' u h0 h1
  simp only [Nat.cast_zero] at b1 b2
  set a : ℝ := -(evU y (resRe A β m h h' l l') 0
    - 8000 * m * (ten20 * Real.pi - piN) * qf h l u) / (8000 * ten20 * Dn) with ha
  set b : ℝ := -(evU y (resIm A β m h h' l l') 0
    - 8000 * m * (ten20 * Real.pi - piN) * qf h' l' u) / (8000 * ten20 * Dn) with hb
  have ea : a = 1 - (-(Real.pi * m) * (qf h l u / Dn) + (A / 1000 * u) * (qf h l u / Dn)
      - (β / 1000 * u) * (qf h' l' u / Dn) - u ^ 2 * (qd l u / Dn)) := by
    rw [ha, r1]; push_cast; field_simp; ring
  have eb : b = -(-(Real.pi * m) * (qf h' l' u / Dn) + (A / 1000 * u) * (qf h' l' u / Dn)
      + (β / 1000 * u) * (qf h l u / Dn) - u ^ 2 * (qd l' u / Dn)) := by
    rw [hb, r2]; push_cast; field_simp; ring
  have e : 1 - (-((Real.pi * m : ℝ) : ℂ) * (((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
      + ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ) - 1) * u
        * (((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
      - u ^ 2 * (((qd l u / Dn : ℝ) : ℂ) + ((qd l' u / Dn : ℝ) : ℂ) * Complex.I))
      = (a : ℂ) + (b : ℂ) * Complex.I := by
    rw [ea, eb, hAr]
    push_cast
    linear_combination (-((β : ℂ) / 1000 * u * ((qf h' l' u : ℂ) / Dn))) * Complex.I_sq
  rw [e]
  have hn : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |a| + |b| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  refine hn.trans ?_
  have hS : (0 : ℝ) < 8000 * ten20 * Dn := by positivity
  have aux : ∀ E q : ℝ, ∀ w k : ℕ, |E| ≤ w → |q| ≤ k →
      |E - 8000 * m * (ten20 * Real.pi - piN) * q| ≤ w + 8000 * m * k := by
    intro E q w k hE hq
    refine (abs_sub _ _).trans (add_le_add hE ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8000 * m)]
    have := mul_le_mul pi20 hq (abs_nonneg _) zero_le_one
    calc _ = 8000 * m * (|(ten20 : ℝ) * Real.pi - piN| * |q|) := by ring
      _ ≤ 8000 * m * (1 * k) := by gcongr
      _ = _ := by ring
  rw [ha, hb, abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hS, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hS.le
  refine (add_le_add (aux _ _ _ _ b1 b3) (aux _ _ _ _ b2 b4)).trans (le_of_eq ?_)
  rw [errN]; push_cast; ring

lemma re_cert (j : ℕ) (hj : j ≤ 3) (β : ℤ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    |(∫ x in Ioi 1, g (Real.pi * m) ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) x).re
      + Real.exp (-(Real.pi * m)) * ((termN (500 * (4 * j - 1)) β m n).1 / Dn)|
      ≤ ((termN (500 * (4 * j - 1)) β m n).2 : ℝ) / (8000 * ten20 * Dn) *
        (25 * Real.exp (-(Real.pi * m))) := by
  rcases hg : guess (500 * (4 * j - 1)) β m n with ⟨h, h', l, l'⟩
  have key := cert j hj β m hm h h' l l'
  have := (Complex.abs_re_le_norm _).trans key
  simp only [termN, hg]
  refine le_trans (le_of_eq ?_) this
  congr 1
  rw [Complex.add_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  simp

/-! ### The lattice sum -/

def Nz (z : ℤ × ℤ) : ℕ := (z.1 ^ 2 + z.2 ^ 2).toNat

lemma Nz_int (z : ℤ × ℤ) : (Nz z : ℤ) = z.1 ^ 2 + z.2 ^ 2 := Int.toNat_of_nonneg (by positivity)

lemma Nz_real (z : ℤ × ℤ) : (Nz z : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
  exact_mod_cast congrArg (fun k : ℤ => (k : ℝ)) (Nz_int z)

noncomputable def cz (j : ℕ) (z : ℤ × ℤ) : ℂ := ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ (4 * j)

lemma norm_cz (j : ℕ) (z : ℤ × ℤ) : ‖cz j z‖ = (Nz z : ℝ) ^ (2 * j) := by
  have h : ‖(z.1 : ℂ) + Complex.I * (z.2 : ℂ)‖ ^ 2 = (Nz z : ℝ) := by
    rw [Nz_real, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [cz, norm_pow, show 4 * j = 2 * (2 * j) by ring, pow_mul, h]

lemma pow_step (n : ℕ) (hn : 4 ≤ n) : ∀ N : ℕ, n ≤ N →
    (N : ℝ) ^ 6 / 20 ^ N ≤ (n : ℝ) ^ 6 / 20 ^ n := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih =>
    refine le_trans ?_ ih
    have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hn.trans hN
    rw [pow_succ (20 : ℝ) N, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h5 : ((N : ℝ) + 1) ^ 6 ≤ (5 / 4 * N) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h6 : ((N : ℝ) + 1) ^ 6 ≤ N ^ 6 * 20 := by
      refine h5.trans ?_
      rw [mul_pow, mul_comm]
      gcongr
      norm_num
    calc ((N : ℝ) + 1) ^ 6 * 20 ^ N ≤ N ^ 6 * 20 * 20 ^ N := by gcongr
      _ = _ := by ring

lemma pow_le_one' (N : ℕ) : (N : ℝ) ^ 6 / 20 ^ N ≤ 1 := by
  rcases lt_or_ge N 4 with h | h
  · interval_cases N <;> norm_num
  · refine (pow_step 4 le_rfl N h).trans ?_
    norm_num

lemma exp_small : Real.exp (-Real.pi) ≤ 1 / 20 * (9 / 10) := by
  have h1 : Real.exp (-Real.pi) ≤ Real.exp (-(3 : ℝ)) * Real.exp (-(14 / 100 : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := Real.pi_gt_d2
    linarith
  have h2 : Real.exp (-(3 : ℝ)) ≤ 1 / 20 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (20 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h.le 3
  have h3 : Real.exp (-(14 / 100 : ℝ)) ≤ 9 / 10 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (14 / 100 : ℝ)
    refine le_trans ?_ this
    norm_num
  refine h1.trans ?_
  exact mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)

lemma exp_pi_mul (N : ℕ) : Real.exp (-(Real.pi * N)) = Real.exp (-Real.pi) ^ N := by
  rw [← Real.exp_nat_mul]; ring_nf

noncomputable def wt (z : ℤ × ℤ) : ℝ := (9 / 10 : ℝ) ^ z.1.natAbs * (9 / 10 : ℝ) ^ z.2.natAbs

lemma natAbs_le_Nz (z : ℤ × ℤ) : z.1.natAbs + z.2.natAbs ≤ Nz z := by
  have h1 : ∀ a : ℤ, (a.natAbs : ℤ) ≤ a ^ 2 := fun a => by
    rw [Int.natCast_natAbs, ← sq_abs]
    rcases (abs_nonneg a).lt_or_eq with h | h
    · nlinarith
    · rw [← h]; norm_num
  have := Nz_int z
  have a1 := h1 z.1
  have a2 := h1 z.2
  omega

lemma weight (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (z : ℤ × ℤ) :
    ‖cz j z‖ * Real.exp (-(Real.pi * Nz z)) ≤ (Nz z : ℝ) ^ 6 / 20 ^ (Nz z) * wt z := by
  rw [norm_cz, exp_pi_mul]
  have h1 : (Nz z : ℝ) ^ (2 * j) ≤ (Nz z : ℝ) ^ 6 := by
    rcases Nat.eq_zero_or_pos (Nz z) with h | h
    · rw [h, Nat.cast_zero, zero_pow (by omega), zero_pow (by omega)]
    · exact pow_le_pow_right₀ (by exact_mod_cast h) (by omega)
  have h2 : Real.exp (-Real.pi) ^ Nz z ≤ (1 / 20 * (9 / 10)) ^ Nz z :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_small _
  have h3 : (9 / 10 : ℝ) ^ Nz z ≤ wt z := by
    rw [wt, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (natAbs_le_Nz z)
  calc _ ≤ (Nz z : ℝ) ^ 6 * (1 / 20 * (9 / 10)) ^ Nz z := by gcongr
    _ = (Nz z : ℝ) ^ 6 / 20 ^ Nz z * (9 / 10) ^ Nz z := by rw [mul_pow, one_div, inv_pow]; ring
    _ ≤ _ := by gcongr

lemma hasSum_geo : HasSum (fun n : ℤ => (9 / 10 : ℝ) ^ n.natAbs) 19 := by
  have h := hasSum_geometric_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
  have h1 : HasSum (fun n : ℕ => (9 / 10 : ℝ) ^ ((n : ℤ)).natAbs) (1 - 9 / 10)⁻¹ := by simpa using h
  have h2 : HasSum (fun n : ℕ => (9 / 10 : ℝ) ^ ((-((n : ℤ) + 1))).natAbs) (9 / 10 * (1 - 9 / 10)⁻¹) := by
    have e : (fun n : ℕ => (9 / 10 : ℝ) ^ ((-((n : ℤ) + 1))).natAbs) = fun n : ℕ => 9 / 10 * (9 / 10 : ℝ) ^ n := by
      funext n
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ, mul_comm]
    rw [e]
    exact h.mul_left (9 / 10)
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (9 / 10 : ℝ) ^ n.natAbs) h1 h2
  have e : (1 - 9 / 10 : ℝ)⁻¹ + 9 / 10 * (1 - 9 / 10)⁻¹ = 19 := by norm_num
  rw [e] at h3
  exact h3

lemma hasSum_wt : HasSum wt 361 := by
  have hs : Summable fun z : ℤ × ℤ => (9 / 10 : ℝ) ^ z.1.natAbs * (9 / 10 : ℝ) ^ z.2.natAbs :=
    hasSum_geo.summable.mul_of_nonneg hasSum_geo.summable (fun _ => by positivity) (fun _ => by positivity)
  have := hasSum_geo.mul hasSum_geo hs
  rw [show (361 : ℝ) = 19 * 19 by norm_num]
  exact this

noncomputable def sp (j : ℕ) (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I + (2 * j : ℕ)

lemma sp_re (j : ℕ) (hj : j ≤ 3) (t : ℝ) : (sp j t).re - 1 ≤ 6 := by
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  simp [sp]; linarith

lemma cz_zero (j : ℕ) (hj1 : 1 ≤ j) (z : ℤ × ℤ) (h : Nz z = 0) : cz j z = 0 := by
  rw [← norm_eq_zero, norm_cz, h, Nat.cast_zero, zero_pow (by omega)]

lemma lam_ge (N : ℕ) (h : N ≠ 0) : 3 ≤ Real.pi * N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  nlinarith [Real.pi_gt_three]

/-- integrated norm bound for one lattice term -/
lemma term_bound (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) (z : ℤ × ℤ) :
    ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ ≤
      25 * ((Nz z : ℝ) ^ 6 / 20 ^ (Nz z) * wt z) := by
  by_cases h : Nz z = 0
  · simp [cz_zero j hj1 z h, h]
  · simp only [norm_mul]
    rw [integral_const_mul]
    have h1 := int_norm_g_le _ (lam_ge _ h) (sp j t) (sp_re j hj t)
    have h2 := weight j hj hj1 z
    calc _ ≤ ‖cz j z‖ * (25 * Real.exp (-(Real.pi * Nz z))) := by gcongr
      _ = 25 * (‖cz j z‖ * Real.exp (-(Real.pi * Nz z))) := by ring
      _ ≤ _ := by gcongr

lemma term_int (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) (z : ℤ × ℤ) :
    IntegrableOn (fun x => cz j z * g (Real.pi * Nz z) (sp j t) x) (Ioi 1) := by
  by_cases h : Nz z = 0
  · simp [cz_zero j hj1 z h]
  · exact (g_int _ (lam_ge _ h) (sp j t) (sp_re j hj t)).const_mul _

noncomputable def Gm (j : ℕ) (t : ℝ) (m : ℕ) : ℂ := ∫ x in Ioi 1, g (Real.pi * m) (sp j t) x

noncomputable def Th (j : ℕ) : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator fun x : ℝ => ∑' z : ℤ × ℤ,
    ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ (4 * j) *
      Complex.exp (-(Real.pi : ℂ) * x * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))

lemma hasSum_mellin (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) :
    HasSum (fun z : ℤ × ℤ => cz j z * Gm j t (Nz z)) (mellin (Th j) (sp j t)) := by
  have hb : ∀ z, ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ ≤ 25 * wt z := fun z => by
    refine (term_bound j hj hj1 t z).trans ?_
    have h0 : 0 ≤ wt z := by unfold wt; positivity
    have := mul_le_mul_of_nonneg_right (pow_le_one' (Nz z)) h0
    linarith
  have hs : Summable fun z : ℤ × ℤ => ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ :=
    Summable.of_nonneg_of_le (fun z => integral_nonneg fun x => norm_nonneg _) hb
      (hasSum_wt.summable.mul_left 25)
  have key := hasSum_integral_of_summable_integral_norm (fun z => term_int j hj hj1 t z) hs
  have e1 : ∀ z : ℤ × ℤ, ∫ x in Ioi 1, cz j z * g (Real.pi * Nz z) (sp j t) x = cz j z * Gm j t (Nz z) :=
    fun z => integral_const_mul _ _
  simp only [e1] at key
  have e3 : mellin (Th j) (sp j t) = ∫ x in Ioi 1, ∑' z, cz j z * g (Real.pi * Nz z) (sp j t) x := by
    change ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (sp j t - 1) • Th j x = _
    have e2 : (fun x : ℝ => (x : ℂ) ^ (sp j t - 1) • Th j x)
        = (Set.Ioi (1 : ℝ)).indicator fun x => ∑' z, cz j z * g (Real.pi * Nz z) (sp j t) x := by
      funext x
      by_cases hx : x ∈ Set.Ioi (1 : ℝ)
      · rw [Th, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, ← tsum_mul_left]
        congr 1
        funext z
        have : (Nz z : ℂ) = (z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2 := by
          exact_mod_cast congrArg (fun k : ℝ => (k : ℂ)) (Nz_real z)
        rw [cz, g, Complex.ofReal_mul, Complex.ofReal_natCast, this,
          show -((Real.pi : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2)) * x
            = -(Real.pi : ℂ) * x * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) by ring]
        ring
      · rw [Th, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
    rw [e2, setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by linarith, h⟩
  rw [e3]
  exact key

noncomputable def box : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-4 : ℤ) 4) ×ˢ (Finset.Icc (-4 : ℤ) 4)).filter fun z => Nz z < 25

lemma not_box (z : ℤ × ℤ) (hz : z ∉ box) : 25 ≤ Nz z := by
  by_contra hlt
  apply hz
  have h := Nz_int z
  have h1 : z.1 ^ 2 + z.2 ^ 2 < 25 := by omega
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by omega⟩ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

lemma mellin_box (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) :
    ‖mellin (Th j) (sp j t) - ∑ z ∈ box, cz j z * Gm j t (Nz z)‖ ≤ 1 / 10 ^ 20 := by
  have h1 := hasSum_mellin j hj hj1 t
  have h2 : HasSum (fun z : ℤ × ℤ => if z ∈ box then cz j z * Gm j t (Nz z) else 0)
      (∑ z ∈ box, cz j z * Gm j t (Nz z)) := by
    have : HasSum (fun z : ℤ × ℤ => if z ∈ box then cz j z * Gm j t (Nz z) else 0)
        (∑ z ∈ box, if z ∈ box then cz j z * Gm j t (Nz z) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun z hz => if_neg hz)
    convert this using 1
    exact Finset.sum_congr rfl fun z hz => (if_pos hz).symm
  have h3 := h1.sub h2
  have h4 := hasSum_wt.mul_left (25 * ((25 : ℝ) ^ 6 / 20 ^ 25))
  refine (h3.norm_le_of_bounded h4 ?_).trans (by norm_num)
  intro z
  have h0 : 0 ≤ wt z := by unfold wt; positivity
  by_cases hz : z ∈ box
  · simp only [hz, if_true, sub_self, norm_zero]; positivity
  · simp only [hz, if_false, sub_zero]
    have e1 : cz j z * Gm j t (Nz z) = ∫ x in Ioi 1, cz j z * g (Real.pi * Nz z) (sp j t) x :=
      (integral_const_mul _ _).symm
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans ((term_bound j hj hj1 t z).trans ?_)
    have := pow_step 25 (by norm_num) _ (not_box z hz)
    have h5 := mul_le_mul_of_nonneg_right this h0
    push_cast at h5
    linarith

/-! Coefficients -/

def cp : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, _ => (1, 0)
  | j + 1, z =>
    let p := cp j z
    let a := z.1 ^ 4 - 6 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4
    let b := 4 * z.1 ^ 3 * z.2 - 4 * z.1 * z.2 ^ 3
    (p.1 * a - p.2 * b, p.1 * b + p.2 * a)

lemma cz_eq (j : ℕ) (z : ℤ × ℤ) : cz j z = ((cp j z).1 : ℂ) + ((cp j z).2 : ℂ) * Complex.I := by
  induction j with
  | zero => simp [cz, cp]
  | succ j ih =>
    have : cz (j + 1) z = cz j z * ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ 4 := by
      rw [cz, cz, ← pow_add]; ring_nf
    rw [this, ih]
    simp only [cp]
    push_cast
    have h2 := Complex.I_sq
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
    have h4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; norm_num
    ring_nf
    simp only [h2, h3, h4, show Complex.I ^ 5 = Complex.I by rw [pow_succ, h4, one_mul]]
    ring

def coefOK (j : ℕ) (a : ℕ → ℤ) : Prop := ∀ m ∈ Finset.range 25,
  ∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).1 = a m ∧
  ∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).2 = 0

lemma box_sum (j : ℕ) (a : ℕ → ℤ) (ha : coefOK j a) (t : ℝ) :
    ∑ z ∈ box, cz j z * Gm j t (Nz z) = ∑ m ∈ Finset.range 25, ((a m : ℝ) : ℂ) * Gm j t m := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nz) (t := Finset.range 25)
    (fun z hz => by
      simp only [box, Finset.mem_filter] at hz
      exact Finset.mem_range.2 hz.2)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : ∑ z ∈ box.filter (fun z => Nz z = m), cz j z * Gm j t (Nz z)
      = (∑ z ∈ box.filter (fun z => Nz z = m), cz j z) * Gm j t m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(Finset.mem_filter.1 hz).2]
  rw [e]
  congr 1
  obtain ⟨h1, h2⟩ := ha m hm
  have : ∑ z ∈ box.filter (fun z => Nz z = m), cz j z
      = ((∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).1 : ℤ) : ℂ)
      + ((∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).2 : ℤ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => cz_eq j z
  rw [this, h1, h2]
  simp

/-! ### Powers of `exp (-π)` -/

lemma exp_quarter : (2.193280050738015456558320239325 : ℝ) ≤ Real.exp (3.14159265358979323846 / 4) ∧
    Real.exp (3.14159265358979323846 / 4) ≤ 2.193280050738015456558320239326 := by
  constructor
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 32)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 26) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_pi_enc : |Real.exp (-Real.pi) - 432139182637722497745319681207082711488 / 10 ^ 40| ≤ 5 / 10 ^ 22 := by
  obtain ⟨hL, hH⟩ := exp_quarter
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  set Y := Real.exp (3.14159265358979323846 / 4) with hY
  have hYpos : 0 < Y := Real.exp_pos _
  have hp : Real.exp (-(3.14159265358979323846 : ℝ)) = 1 / Y ^ 4 := by
    rw [hY, ← Real.exp_nat_mul, Real.exp_neg, one_div]; norm_num
  have up : Real.exp (-Real.pi) ≤ 1 / Y ^ 4 := by
    rw [← hp]; exact Real.exp_le_exp.2 (by linarith)
  have lo : 1 / Y ^ 4 * (1 - 1 / 10 ^ 20) ≤ Real.exp (-Real.pi) := by
    have : Real.exp (-(3.14159265358979323846 : ℝ)) * Real.exp (-(1 / 10 ^ 20 : ℝ)) ≤ Real.exp (-Real.pi) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      norm_num at h2 ⊢
      linarith
    refine le_trans ?_ this
    rw [hp]
    have h3 := Real.add_one_le_exp (-(1 / 10 ^ 20 : ℝ))
    gcongr
    linarith
  have u2 : 1 / Y ^ 4 ≤ 1 / (2.193280050738015456558320239325 : ℝ) ^ 4 := by gcongr
  have l2 : 1 / (2.193280050738015456558320239326 : ℝ) ^ 4 ≤ 1 / Y ^ 4 := by gcongr
  have l3 : 1 / (2.193280050738015456558320239326 : ℝ) ^ 4 * (1 - 1 / 10 ^ 20) ≤ 1 / Y ^ 4 * (1 - 1 / 10 ^ 20) :=
    mul_le_mul_of_nonneg_right l2 (by norm_num)
  have u3 := up.trans u2
  have l4 := l3.trans lo
  rw [abs_le]
  constructor
  · refine le_trans ?_ (sub_le_sub_right l4 _)
    norm_num
  · refine le_trans (sub_le_sub_right u3 _) ?_
    norm_num

def el (m : ℕ) : ℕ := [0, 432139182637722497745319681207082711488, 18674427317079888144400856686118825698,
  806995175703045992398449931905745011, 34873423562089954918121397951053480, 1507017275390064610768034740816299,
  65124121360799007283154521248155, 2814268457485552721143250740304, 121615567094093083976627317205,
  5255485176006448555347558714, 227110106832409383873930914, 9814317593532322682877500, 424115118301607754415200,
  18327676056715775685269, 792010695079811226388, 34225885441212408679, 1479034615961785653, 63914881003462384,
  2762012443522353, 119357379977897, 5157900062543, 222893071715, 9632082983, 416240047, 17987363].getD m 0
def eta (m : ℕ) : ℕ := [0, 5000000000000000001, 434782608695652175, 28355387523629491, 1643790581079971,
  89336444623912, 4661031893422, 236429154015, 11748032498, 574632025, 27760002, 1327653, 62973, 2967, 140, 7,
  1, 1, 1, 1, 1, 1, 1, 1, 1].getD m 0

lemma el_ok (m : ℕ) (h1 : 1 ≤ m) (h2 : m < 25) :
    |Real.exp (-(Real.pi * m)) - (el m : ℝ) / 10 ^ 40| ≤ (eta m : ℝ) / 10 ^ 40 := by
  rw [exp_pi_mul]
  set E := Real.exp (-Real.pi) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have he := exp_pi_enc
  rw [← hE] at he
  set e : ℝ := 432139182637722497745319681207082711488 / 10 ^ 40 with hedef
  have hE1 : E ≤ 1 / 23 := by
    have := (abs_le.1 he).2
    have h3 : e + 5 / 10 ^ 22 ≤ 1 / 23 := by rw [hedef]; norm_num
    linarith
  have h3 : |E ^ m - e ^ m| ≤ 5 / 10 ^ 22 * m * (1 / 23) ^ (m - 1) := by
    refine (abs_pow_sub_pow_le E e m).trans ?_
    have hm : max |E| |e| ≤ 1 / 23 := by
      refine max_le ?_ ?_
      · rw [abs_of_pos hE0]; exact hE1
      · rw [hedef]; norm_num [abs_le]
    gcongr
  have h4 : |e ^ m - (el m : ℝ) / 10 ^ 40| + 5 / 10 ^ 22 * m * (1 / 23) ^ (m - 1) ≤ (eta m : ℝ) / 10 ^ 40 := by
    rw [hedef, ← le_sub_iff_add_le, abs_le]
    clear h3 he hE1 hedef
    interval_cases m <;> norm_num [el, eta]
  calc _ = |(E ^ m - e ^ m) + (e ^ m - (el m : ℝ) / 10 ^ 40)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-! ### The certificate -/

def nl (m : ℕ) : ℕ := if m = 1 then 85 else if m = 2 then 55 else if m ≤ 5 then 36 else 26

def acc (A β : ℤ) (a : ℕ → ℤ) : ℕ → ℤ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    match a k, acc A β a k with
    | Int.ofNat 0, p => p
    | c, p =>
      match termN A β k (nl k) with
      | (v, w) => (p.1 + c * (el k) * v * (8000 * ten20),
          p.2 + c.natAbs * (v.natAbs * 8000 * 100000000000000000000 * eta k + (el k + eta k) * 25 * w))

lemma acc_zero (A β : ℤ) (a : ℕ → ℤ) (k : ℕ) (h : a k = 0) : acc A β a (k + 1) = acc A β a k := by
  rw [acc, h]; rfl

lemma acc_succ (A β : ℤ) (a : ℕ → ℤ) (k : ℕ) (h : a k ≠ 0) :
    acc A β a (k + 1) = ((acc A β a k).1 + a k * (el k) * (termN A β k (nl k)).1 * (8000 * ten20),
      (acc A β a k).2 + (a k).natAbs * ((termN A β k (nl k)).1.natAbs * 8000 * 100000000000000000000 * eta k
        + (el k + eta k) * 25 * (termN A β k (nl k)).2)) := by
  rw [acc]
  split
  · next h0 => exact absurd h0 h
  · rfl

lemma acc_ok (j : ℕ) (hj : j ≤ 3) (β : ℤ) (a : ℕ → ℤ) (h0 : a 0 = 0) : ∀ k ≤ 25,
    |(∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re)
      + ((acc (500 * (4 * j - 1)) β a k).1 : ℝ) / (10 ^ 40 * (8000 * ten20 * Dn))|
      ≤ ((acc (500 * (4 * j - 1)) β a k).2 : ℝ) / (10 ^ 40 * (8000 * ten20 * Dn)) := by
  intro k
  induction k with
  | zero => intro _; simp [acc]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [Finset.sum_range_succ]
    by_cases hz : a k = 0
    · rw [acc_zero _ _ _ _ hz, hz]; simpa using ih
    rw [acc_succ _ _ _ _ hz]
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hz; exact absurd h0 hz
      · exact h
    have r := re_cert j hj β k hk1 (nl k)
    have e := el_ok k hk1 (by omega)
    set A : ℤ := 500 * (4 * j - 1) with hA
    set v := (termN A β k (nl k)).1 with hv
    set w := (termN A β k (nl k)).2 with hw
    set p := acc A β a k with hp
    set E := Real.exp (-(Real.pi * k)) with hE
    set x := (Gm j ((β : ℝ) / 1000) k).re with hx
    have hD : (0 : ℝ) < Dn := by norm_num [Dn]
    have hT : (0 : ℝ) < ten20 := by norm_num [ten20]
    have hTe : (ten20 : ℝ) = 100000000000000000000 := by norm_num [ten20]
    set S : ℝ := 8000 * ten20 * Dn with hS
    have hSpos : 0 < S := by positivity
    have r' : |x + E * (v / Dn)| ≤ (w : ℝ) / S * (25 * E) := r
    have hE2 : E ≤ ((el k : ℝ) + eta k) / 10 ^ 40 := by
      have := (abs_le.1 e).2
      rw [add_div]; linarith
    have key : |x + (el k : ℝ) / 10 ^ 40 * (v / Dn)| ≤
        (|(v : ℝ)| * 8000 * ten20 * eta k + ((el k : ℝ) + eta k) * 25 * w) / (10 ^ 40 * S) := by
      have e1 : x + (el k : ℝ) / 10 ^ 40 * (v / Dn)
          = (x + E * (v / Dn)) - (E - (el k : ℝ) / 10 ^ 40) * (v / Dn) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      have t1 : (w : ℝ) / S * (25 * E) ≤ (w : ℝ) / S * (25 * (((el k : ℝ) + eta k) / 10 ^ 40)) := by gcongr
      have t2 : |(E - (el k : ℝ) / 10 ^ 40) * (v / Dn)| ≤ (eta k : ℝ) / 10 ^ 40 * (|(v : ℝ)| / Dn) := by
        rw [abs_mul, abs_div, abs_of_pos hD]
        gcongr
      refine (add_le_add (r'.trans t1) t2).trans (le_of_eq ?_)
      rw [hS]
      field_simp
      ring
    have e2 : (∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re) + (a k : ℝ) * x
        + ((p.1 + a k * (el k) * v * (8000 * ten20) : ℤ) : ℝ) / (10 ^ 40 * S)
        = ((∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re) + (p.1 : ℝ) / (10 ^ 40 * S))
        + (a k : ℝ) * (x + (el k : ℝ) / 10 ^ 40 * (v / Dn)) := by
      rw [hS]; push_cast; field_simp; ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left key (abs_nonneg _))).trans (le_of_eq ?_)
    rw [hTe]
    push_cast [Nat.cast_natAbs]
    ring

/-- `c = ±1` is the certified sign of the value at `β / 1000`. -/
def chk (j : ℕ) (a : ℕ → ℤ) (β c : ℤ) : Bool :=
  match acc (500 * (4 * j - 1)) β a 25 with
  | (p, w) => decide ((w : ℤ) + 100000000000000000000 * (8000 * ten20 * Dn) < c * (-p))

theorem sign_ok (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (a : ℕ → ℤ) (h0 : a 0 = 0) (ha : coefOK j a) (β c : ℤ)
    (hc : c = 1 ∨ c = -1) (h : chk j a β c = true) :
    0 < (c : ℝ) * (mellin (Th j) (sp j ((β : ℝ) / 1000))).re := by
  have h' : ((acc (500 * (4 * j - 1)) β a 25).2 : ℤ) + 100000000000000000000 * (8000 * ten20 * Dn)
      < c * (-(acc (500 * (4 * j - 1)) β a 25).1) := by
    have := h
    unfold chk at this
    exact of_decide_eq_true this
  have h1 := acc_ok j hj β a h0 25 le_rfl
  have h2 := mellin_box j hj hj1 ((β : ℝ) / 1000)
  rw [box_sum j a ha] at h2
  have h3 := (Complex.abs_re_le_norm _).trans h2
  have e : (∑ m ∈ Finset.range 25, ((a m : ℝ) : ℂ) * Gm j ((β : ℝ) / 1000) m).re
      = ∑ m ∈ Finset.range 25, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ => Complex.re_ofReal_mul _ _
  rw [Complex.sub_re, e] at h3
  set V := (mellin (Th j) (sp j ((β : ℝ) / 1000))).re
  set s := ∑ m ∈ Finset.range 25, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re
  set q := acc (500 * (4 * j - 1)) β a 25
  set S : ℝ := 8000 * ten20 * Dn with hS
  have hSpos : 0 < S := by norm_num [hS, ten20, Dn]
  have h4 : (q.2 : ℝ) + 10 ^ 20 * S < c * (-(q.1 : ℝ)) := by
    have : ((q.2 : ℤ) : ℝ) + 100000000000000000000 * (8000 * ten20 * Dn) < c * (-(q.1 : ℝ)) := by
      exact_mod_cast h'
    rw [hS]
    norm_num at this ⊢
    exact this
  have h5 : (q.2 : ℝ) / (10 ^ 40 * S) + 1 / 10 ^ 20 < c * (-((q.1 : ℝ) / (10 ^ 40 * S))) := by
    have : (q.2 : ℝ) / (10 ^ 40 * S) + 1 / 10 ^ 20 = ((q.2 : ℝ) + 10 ^ 20 * S) / (10 ^ 40 * S) := by
      field_simp
    rw [this, show (c : ℝ) * (-((q.1 : ℝ) / (10 ^ 40 * S))) = (c * (-(q.1 : ℝ))) / (10 ^ 40 * S) by ring]
    exact div_lt_div_of_pos_right h4 (by positivity)
  rw [abs_le] at h1 h3
  rcases hc with rfl | rfl
  · push_cast at h5 ⊢; linarith [h1.1, h1.2, h3.1, h3.2]
  · push_cast at h5 ⊢; linarith [h1.1, h1.2, h3.1, h3.2]

theorem sign_change (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (a : ℕ → ℤ) (h0 : a 0 = 0) (ha : coefOK j a) (B c : ℤ)
    (hc : c = 1 ∨ c = -1) (h : chk j a (B - 1) c = true) (h' : chk j a B (-c) = true) :
    (mellin (Th j) (sp j (((B : ℝ) - 1) / 1000))).re * (mellin (Th j) (sp j ((B : ℝ) / 1000))).re < 0 := by
  have h1 := sign_ok j hj hj1 a h0 ha (B - 1) c hc h
  have h2 := sign_ok j hj hj1 a h0 ha B (-c) (by rcases hc with rfl | rfl <;> simp) h'
  push_cast at h1 h2
  rcases hc with rfl | rfl
  · push_cast at h1 h2; nlinarith
  · push_cast at h1 h2; nlinarith

def a2 (m : ℕ) : ℤ := [0, 4, 64, 0, 1024, -4216, 0, 0, 16384, 26244, -67456, 0, 0, -1912, 0, 0,
  262144, -253432, 419904, 0, -1079296, 0, 0, 0, 0].getD m 0

set_option maxRecDepth 100000 in
lemma a2_ok : coefOK 2 a2 := by
  unfold coefOK
  decide +kernel

set_option maxRecDepth 100000 in
lemma c0 : chk 2 a2 (4118 - 1) (1) = true ∧ chk 2 a2 4118 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c1 : chk 2 a2 (7400 - 1) (-1) = true ∧ chk 2 a2 7400 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c2 : chk 2 a2 (11249 - 1) (1) = true ∧ chk 2 a2 11249 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c3 : chk 2 a2 (12785 - 1) (-1) = true ∧ chk 2 a2 12785 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c4 : chk 2 a2 (15075 - 1) (1) = true ∧ chk 2 a2 15075 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c5 : chk 2 a2 (16129 - 1) (-1) = true ∧ chk 2 a2 16129 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c6 : chk 2 a2 (19092 - 1) (1) = true ∧ chk 2 a2 19092 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c7 : chk 2 a2 (20439 - 1) (-1) = true ∧ chk 2 a2 20439 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c8 : chk 2 a2 (22219 - 1) (1) = true ∧ chk 2 a2 22219 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c9 : chk 2 a2 (23550 - 1) (-1) = true ∧ chk 2 a2 23550 (-(-1)) = true := by decide +kernel
end HM2

theorem oeis_a263979_R2_H3_R1_H2_R1_H1_case2Proof : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro i
  have key : ∀ (n : ℕ) (b c : ℤ), (n : ℤ) = b → (c = 1 ∨ c = -1) →
      (HM2.chk 2 HM2.a2 (b - 1) c = true ∧ HM2.chk 2 HM2.a2 b (-c) = true) →
      (mellin (HM2.Th 2) (HM2.sp 2 (((n : ℝ) - 1) / 1000))).re * (mellin (HM2.Th 2) (HM2.sp 2 ((n : ℝ) / 1000))).re < 0 := by
    intro n b c hb hc h
    have := HM2.sign_change 2 (by norm_num) (by norm_num) HM2.a2 rfl HM2.a2_ok b c hc h.1 h.2
    rw [← hb, Int.cast_natCast] at this
    exact this
  fin_cases i
  · exact key 4118 4118 (1) (by norm_num) (by norm_num) HM2.c0
  · exact key 7400 7400 (-1) (by norm_num) (by norm_num) HM2.c1
  · exact key 11249 11249 (1) (by norm_num) (by norm_num) HM2.c2
  · exact key 12785 12785 (-1) (by norm_num) (by norm_num) HM2.c3
  · exact key 15075 15075 (1) (by norm_num) (by norm_num) HM2.c4
  · exact key 16129 16129 (-1) (by norm_num) (by norm_num) HM2.c5
  · exact key 19092 19092 (1) (by norm_num) (by norm_num) HM2.c6
  · exact key 20439 20439 (-1) (by norm_num) (by norm_num) HM2.c7
  · exact key 22219 22219 (1) (by norm_num) (by norm_num) HM2.c8
  · exact key 23550 23550 (-1) (by norm_num) (by norm_num) HM2.c9

end OMACombCase2


namespace OMACombCase3


/-!
Ten sign changes for the degree 12 harmonic of the Gaussian lattice.
The incomplete gamma integrals are evaluated by the Lanczos tau method: an approximate polynomial solution in the
shifted Chebyshev basis is computed by the kernel with a backward recurrence, and its residual is bounded exactly
in the basis of Chebyshev polynomials of the second kind (identities from Mathlib).
Everything before the last section is stated for the degrees 4j, 1 ≤ j ≤ 3.
-/


namespace HM
def addL : List ℤ → List ℤ → List ℤ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addL a b
def smulL (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: a => c * x :: smulL c a
def wL (l : List ℤ) : List ℤ := addL (addL (smulL 2 l) (0 :: l)) l.tail
def hL : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, x :: l => 2 * ((k : ℤ) + 1) * x :: hL (k + 1) l
def gL (h : ℤ) (l : List ℤ) : List ℤ := addL (2 * h :: l) (smulL (-1) l.tail)
def wsum : ℕ → List ℤ → ℕ
  | _, [] => 0
  | k, x :: l => (k + 1) * x.natAbs + wsum (k + 1) l
def asum : List ℤ → ℕ
  | [] => 0
  | x :: l => x.natAbs + asum l
def isum : List ℤ → ℤ
  | [] => 0
  | x :: l => x + isum l

def piN : ℤ := 314159265358979323846
def ten20 : ℤ := 100000000000000000000
def Dn : ℤ := 100000000000000000000000000

/-- real part of the residual vector, `8000 * 10^20 * D` times -/
def resRe (A β m h h' : ℤ) (l l' : List ℤ) : List ℤ :=
  addL [-(8000 * ten20 * Dn)] (addL (smulL ten20 (wL (addL (addL (smulL A (gL h l)) (smulL (-β) (gL h' l')))
    (smulL (-500) (wL (hL 0 l)))))) (smulL (-(4000 * m * piN)) (gL h l)))
def resIm (A β m h h' : ℤ) (l l' : List ℤ) : List ℤ :=
  (addL (smulL ten20 (wL (addL (addL (smulL A (gL h' l')) (smulL β (gL h l)))
    (smulL (-500) (wL (hL 0 l')))))) (smulL (-(4000 * m * piN)) (gL h' l')))

def errN (A β : ℤ) (m : ℕ) (h h' : ℤ) (l l' : List ℤ) : ℕ :=
  wsum 0 (resRe A β m h h' l l') + wsum 0 (resIm A β m h h' l l')
    + 8000 * m * (h.natAbs + asum l + (h'.natAbs + asum l'))

/-- Miller recurrence, highest coefficients first; only a guess, nothing about it is proved. -/
def mil (A β m : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → List ℤ → List ℤ →
    (ℤ × ℤ × List ℤ × List ℤ)
  | 0, a, a', _, _, _, _, _, _, _, _, l, l' => (a, a', l, l')
  | r + 1, a, a', b, b', c, c', z, z', y, y', l, l' =>
    let x := 4000 * m * piN * (a - c) / ten20 - 2 * z - y
    let x' := 4000 * m * piN * (a' - c') / ten20 - 2 * z' - y'
    let k := 1000 * ((r : ℤ) + 2) + A
    let n := x + 2000 * ((r : ℤ) + 1) * a + k * b - β * b'
    let n' := x' + 2000 * ((r : ℤ) + 1) * a' + k * b' + β * b
    let f : ℤ := match r with | 0 => 2 | _ => 1
    let d := f * (A - 1000 * (r : ℤ))
    let d' := f * β
    let N := d * d + d' * d'
    let q := (n * d + n' * d') / N
    let q' := (n' * d - n * d') / N
    mil A β m r q q' a a' b b' x x' z z' (a :: l) (a' :: l')
def cdiv (c c' N : ℤ) (x x' : ℤ) : ℤ × ℤ := (8000 * Dn * (x * c + x' * c') / N, 8000 * Dn * (x' * c - x * c') / N)
def guess (A β m : ℤ) (n : ℕ) : ℤ × ℤ × List ℤ × List ℤ :=
  let X : ℤ := 1000000000000
  match mil A β m n X 0 0 0 0 0 ((A - 1000 * n) * X) (β * X) 0 0 [] [] with
  | (h, h', l, l') =>
    let g := 2 * h - l.tail.headD 0
    let g' := 2 * h' - l'.tail.headD 0
    let b1 := l.headD 0
    let b1' := l'.headD 0
    let b2 := l.tail.headD 0
    let b2' := l'.tail.headD 0
    let b3 := l.tail.tail.headD 0
    let b3' := l'.tail.tail.headD 0
    let z0 := A * g - β * g' - 2000 * (b1 + b2)
    let z0' := A * g' + β * g - 2000 * (b1' + b2')
    let z1 := (A - 1000) * b1 - β * b1' - 4000 * b2 - (A + 3000) * b3 + β * b3'
    let z1' := (A - 1000) * b1' + β * b1 - 4000 * b2' - (A + 3000) * b3' - β * b3
    let c := 2 * z0 + z1 - 4000 * m * piN * g / ten20
    let c' := 2 * z0' + z1' - 4000 * m * piN * g' / ten20
    let N := c * c + c' * c'
    ((h * c + h' * c') * (8000 * Dn) / N, (h' * c - h * c') * (8000 * Dn) / N,
      List.zipWith (fun x x' => (x * c + x' * c') * (8000 * Dn) / N) l l',
      List.zipWith (fun x x' => (x' * c - x * c') * (8000 * Dn) / N) l l')

def termN (A β : ℤ) (m n : ℕ) : ℤ × ℕ :=
  match guess A β m n with
  | (h, h', l, l') => (h + isum l, errN A β m h h' l l')

open Polynomial Polynomial.Chebyshev MeasureTheory Set Filter Topology

noncomputable def evT (y : ℝ) : List ℤ → ℤ → ℝ
  | [], _ => 0
  | x :: l, k => x * (T ℝ k).eval y + evT y l (k + 1)

noncomputable def evU (y : ℝ) : List ℤ → ℤ → ℝ
  | [], _ => 0
  | x :: l, k => x * (U ℝ k).eval y + evU y l (k + 1)

lemma evU_addL (y : ℝ) (a b : List ℤ) (k : ℤ) :
    evU y (addL a b) k = evU y a k + evU y b k := by
  induction a generalizing b k with
  | nil => simp [addL, evU]
  | cons x a ih =>
    cases b with
    | nil => simp [addL, evU]
    | cons z b => simp only [addL, evU, ih]; push_cast; ring

lemma evU_smulL (y : ℝ) (c : ℤ) (a : List ℤ) (k : ℤ) :
    evU y (smulL c a) k = c * evU y a k := by
  induction a generalizing k with
  | nil => simp [smulL, evU]
  | cons x a ih => simp only [smulL, evU, ih]; push_cast; ring

lemma evU_shift (y : ℝ) (l : List ℤ) (k : ℤ) :
    2 * (y + 1) * evU y l k = 2 * evU y l k + evU y l (k + 1) + evU y l (k - 1) := by
  induction l generalizing k with
  | nil => simp [evU]
  | cons x l ih =>
    have h : (U ℝ (k + 1)).eval y = 2 * y * (U ℝ k).eval y - (U ℝ (k - 1)).eval y := by
      rw [U_add_one]; simp
    have e := ih (k + 1)
    simp only [evU]
    rw [show k + 1 - 1 = k by ring] at e
    rw [show k - 1 + 1 = k by ring, h]
    linear_combination e

lemma evU_neg_one (y : ℝ) (l : List ℤ) : evU y l (-1) = evU y l.tail 0 := by
  cases l <;> simp [evU]

lemma evU_wL (y : ℝ) (l : List ℤ) : evU y (wL l) 0 = 2 * (y + 1) * evU y l 0 := by
  rw [evU_shift, wL, evU_addL, evU_addL, evU_smulL, zero_sub, evU_neg_one]
  simp [evU]

lemma two_evT (y : ℝ) (l : List ℤ) (k : ℤ) :
    2 * evT y l k = evU y l k - evU y l (k - 2) := by
  induction l generalizing k with
  | nil => simp [evT, evU]
  | cons x l ih =>
    have h : 2 * (T ℝ k).eval y = (U ℝ k).eval y - (U ℝ (k - 2)).eval y := by
      have := congrArg (Polynomial.eval y) (two_mul_T_eq_U_sub_U ℝ (k - 2))
      simpa using this
    have e := ih (k + 1)
    rw [show k + 1 - 2 = k - 2 + 1 by ring] at e
    simp only [evU, evT]
    linear_combination e + x * h

lemma evU_gL (y : ℝ) (h : ℤ) (l : List ℤ) : evU y (gL h l) 0 = 2 * (h + evT y l 1) := by
  have e := two_evT y l 1
  rw [show (1 : ℤ) - 2 = -1 by norm_num, evU_neg_one] at e
  rw [gL, evU_addL, evU_smulL]
  simp only [evU, U_zero, eval_one, zero_add]
  push_cast
  linear_combination -e

lemma hasDerivAt_evT (l : List ℤ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => evT y l ((k : ℤ) + 1)) (evU y (hL k l) k / 2) y := by
  induction l generalizing k with
  | nil => simpa [evT, evU, hL] using hasDerivAt_const y (0 : ℝ)
  | cons x l ih =>
    have h1 : HasDerivAt (fun y => (x : ℝ) * (T ℝ ((k : ℤ) + 1)).eval y)
        (x * (((k : ℝ) + 1) * (U ℝ k).eval y)) y := by
      have := ((T ℝ ((k : ℤ) + 1)).hasDerivAt y).const_mul (x : ℝ)
      rw [T_derivative_eq_U] at this
      simpa using this
    have h2 := ih (k + 1)
    push_cast at h2
    have h3 := h1.add h2
    simp only [evT, evU, hL]
    refine h3.congr_deriv ?_
    push_cast
    ring

lemma abs_U_le (y : ℝ) (hy : |y| ≤ 1) : ∀ k : ℕ, |(U ℝ k).eval y| ≤ k + 1
  | 0 => by simp
  | 1 => by
    simp only [Nat.cast_one, U_one]
    simp only [eval_mul, eval_ofNat, eval_X, abs_mul]
    norm_num; linarith
  | k + 2 => by
    have e := congrArg (Polynomial.eval y) (U_eq_two_mul_T_add_U ℝ k)
    simp only [eval_add, eval_mul, eval_ofNat] at e
    push_cast
    rw [e]
    have h1 := abs_eval_T_real_le_one ((k : ℤ) + 2) hy
    have h2 := abs_U_le y hy k
    calc _ ≤ |2 * (T ℝ ((k : ℤ) + 2)).eval y| + |(U ℝ k).eval y| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_two]; linarith

lemma abs_evU_le (y : ℝ) (hy : |y| ≤ 1) (l : List ℤ) (k : ℕ) : |evU y l k| ≤ wsum k l := by
  induction l generalizing k with
  | nil => simp [evU, wsum]
  | cons x l ih =>
    have h := ih (k + 1)
    have h2 := abs_U_le y hy k
    push_cast at h
    simp only [evU, wsum]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs, mul_comm]
    gcongr

lemma abs_evT_le (y : ℝ) (hy : |y| ≤ 1) (l : List ℤ) (k : ℤ) : |evT y l k| ≤ asum l := by
  induction l generalizing k with
  | nil => simp [evT, asum]
  | cons x l ih =>
    have h := ih (k + 1)
    have h2 := abs_eval_T_real_le_one k hy
    simp only [evT, asum]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h2

lemma evT_one (l : List ℤ) (k : ℤ) : evT 1 l k = isum l := by
  induction l generalizing k with
  | nil => simp [evT, isum]
  | cons x l ih => simp [evT, isum, ih]

/-- the polynomial `h + Σ l_i T_{i+1}(2u-1)` -/
noncomputable def qf (h : ℤ) (l : List ℤ) (u : ℝ) : ℝ := h + evT (2 * u - 1) l 1
noncomputable def qd (l : List ℤ) (u : ℝ) : ℝ := evU (2 * u - 1) (hL 0 l) 0

lemma hasDerivAt_qf (h : ℤ) (l : List ℤ) (u : ℝ) : HasDerivAt (qf h l) (qd l u) u := by
  have h1 := hasDerivAt_evT l 0 (2 * u - 1)
  simp only [Nat.cast_zero, zero_add] at h1
  have h2 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have h3 := (HasDerivAt.comp u h1 h2).const_add (h : ℝ)
  refine h3.congr_deriv ?_
  simp [qd]

lemma continuous_evU (l : List ℤ) (k : ℤ) : Continuous fun y => evU y l k := by
  induction l generalizing k with
  | nil => simpa [evU] using continuous_const
  | cons x l ih =>
    simp only [evU]
    exact (continuous_const.mul (Polynomial.continuous _)).add (ih _)

lemma continuous_qd (l : List ℤ) : Continuous (qd l) :=
  (continuous_evU (hL 0 l) 0).comp (f := fun u : ℝ => 2 * u - 1) (by fun_prop)

lemma abs_qf_le (h : ℤ) (l : List ℤ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    |qf h l u| ≤ (h.natAbs + asum l : ℕ) := by
  push_cast
  exact (abs_add_le _ _).trans (add_le_add (by rw [Nat.cast_natAbs, Int.cast_abs])
    (abs_evT_le _ (abs_le.2 ⟨by linarith, by linarith⟩) _ _))

lemma qf_one (h : ℤ) (l : List ℤ) : qf h l 1 = (h + isum l : ℤ) := by
  rw [qf, show (2 : ℝ) * 1 - 1 = 1 by norm_num, evT_one]; push_cast; ring

/-- The exact residual in the basis `U_k`. -/
lemma resid_re (A β m h h' : ℤ) (l l' : List ℤ) (u : ℝ) :
    evU (2 * u - 1) (resRe A β m h h' l l') 0 = -(8000 * ten20 * Dn : ℤ)
      + 8000 * ten20 * ((A / 1000 * u) * qf h l u - (β / 1000 * u) * qf h' l' u - u ^ 2 * qd l u)
      - 8000 * m * piN * qf h l u := by
  simp only [resRe, evU_addL, evU_smulL, evU_wL, evU_gL, qf, qd]
  simp only [evU, U_zero, eval_one]
  push_cast
  ring

lemma resid_im (A β m h h' : ℤ) (l l' : List ℤ) (u : ℝ) :
    evU (2 * u - 1) (resIm A β m h h' l l') 0 =
      8000 * ten20 * ((A / 1000 * u) * qf h' l' u + (β / 1000 * u) * qf h l u - u ^ 2 * qd l' u)
      - 8000 * m * piN * qf h' l' u := by
  simp only [resIm, evU_addL, evU_smulL, evU_wL, evU_gL, qf, qd]
  push_cast
  ring

/-! ### Incomplete gamma integrals -/

lemma maj (p : ℝ) (hp : p ≤ 6) (x : ℝ) (hx : 1 ≤ x) :
    x ^ p ≤ 25 * Real.exp (2 * (x - 1)) := by
  have h1 : x ^ p ≤ x ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by simpa using hp)
  have h2 : x ≤ 17 / 10 * Real.exp ((x - 1) / 3) := by
    have := Real.quadratic_le_exp_of_nonneg (x := (x - 1) / 3) (by linarith)
    nlinarith [sq_nonneg ((x - 1) / 3 - 13 / 17)]
  have h3 : x ^ 6 ≤ (17 / 10 * Real.exp ((x - 1) / 3)) ^ 6 := pow_le_pow_left₀ (by linarith) h2 6
  have h4 : (17 / 10 * Real.exp ((x - 1) / 3)) ^ 6 = (17 / 10) ^ 6 * Real.exp (2 * (x - 1)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [h4] at h3
  have := Real.exp_pos (2 * (x - 1))
  refine h1.trans (h3.trans ?_)
  gcongr
  norm_num

noncomputable def g (lam : ℝ) (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (s - 1) * Complex.exp (-(lam : ℂ) * x)
noncomputable def bd (lam : ℝ) (x : ℝ) : ℝ := 25 * Real.exp (-2) * Real.exp ((2 - lam) * x)

lemma norm_g_le (lam : ℝ) (s : ℂ) (hs : s.re - 1 ≤ 6) (x : ℝ) (hx : 1 ≤ x) :
    ‖g lam s x‖ ≤ bd lam x := by
  rw [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
  have e : (-(lam : ℂ) * x).re = -lam * x := by simp
  rw [e, Complex.sub_re, Complex.one_re, bd]
  have h := maj _ hs x hx
  calc _ ≤ 25 * Real.exp (2 * (x - 1)) * Real.exp (-lam * x) := by gcongr
    _ = _ := by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

lemma bd_int (lam : ℝ) (h : 3 ≤ lam) : IntegrableOn (bd lam) (Ioi 1) :=
  (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul _

lemma int_bd_le (lam : ℝ) (h : 3 ≤ lam) : ∫ x in Ioi 1, bd lam x ≤ 25 * Real.exp (-lam) := by
  simp only [bd]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 1]
  have e : 25 * Real.exp (-2) * (-Real.exp ((2 - lam) * 1) / (2 - lam)) = 25 * Real.exp (-lam) / (lam - 2) := by
    have : Real.exp (-lam) = Real.exp (-2) * Real.exp ((2 - lam) * 1) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have h2 : lam - 2 ≠ 0 := by intro h; linarith
    have h3 : 2 - lam ≠ 0 := by intro h; linarith
    field_simp
    ring
  rw [e]
  apply div_le_self (by positivity) (by linarith)

lemma bd_tendsto (lam : ℝ) (h : 3 ≤ lam) : Tendsto (bd lam) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (2 - lam) * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have := (Real.tendsto_exp_atBot.comp h1).const_mul (25 * Real.exp (-2))
  rw [mul_zero] at this
  exact this

lemma hasDerivAt_g (lam : ℝ) (s : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (g lam s) (g lam s x * ((s - 1) * ((x⁻¹ : ℝ) : ℂ) - lam)) x := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : HasDerivAt (fun z : ℂ => z ^ (s - 1)) ((s - 1) * (x : ℂ) ^ (s - 1 - 1)) (x : ℂ) := by
    have := (hasDerivAt_id (x : ℂ)).cpow_const (c := s - 1) (Or.inl (by simpa using hx))
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-(lam : ℂ) * z))
      (Complex.exp (-(lam : ℂ) * x) * (-(lam : ℂ))) (x : ℂ) := by
    have := ((hasDerivAt_id (x : ℂ)).const_mul (-(lam : ℂ))).cexp
    simpa using this
  have h3 := (h1.mul h2).comp_ofReal
  refine h3.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hx', Complex.cpow_one, g]
  push_cast
  field_simp
  ring

lemma continuousOn_g (lam : ℝ) (s : ℂ) : ContinuousOn (g lam s) (Ioi 0) := fun x hx =>
  (hasDerivAt_g lam s x hx).continuousAt.continuousWithinAt

lemma g_int (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) : IntegrableOn (g lam s) (Ioi 1) := by
  refine (bd_int lam h).mono' ?_ ?_
  · exact ((continuousOn_g lam s).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_g_le lam s hs x (le_of_lt hx)

lemma int_norm_g_le (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) :
    ∫ x in Ioi 1, ‖g lam s x‖ ≤ 25 * Real.exp (-lam) := by
  refine le_trans ?_ (int_bd_le lam h)
  refine setIntegral_mono_on (g_int lam h s hs).norm (bd_int lam h) measurableSet_Ioi ?_
  intro x hx
  exact norm_g_le lam s hs x (le_of_lt hx)

/-- The tau method: an approximate solution `Q` of the Lanczos equation gives the integral. -/
lemma tau (lam : ℝ) (h : 3 ≤ lam) (s : ℂ) (hs : s.re - 1 ≤ 6) (Q Qd : ℝ → ℂ)
    (hQ : ∀ u, HasDerivAt Q (Qd u) u) (hQd : Continuous Qd) (ε : ℝ)
    (hε : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ‖1 - (-(lam : ℂ) * Q u + (s - 1) * u * Q u - u ^ 2 * Qd u)‖ ≤ ε) :
    ‖(∫ x in Ioi 1, g lam s x) + Complex.exp (-(lam : ℂ)) * Q 1‖ ≤ ε * (25 * Real.exp (-lam)) := by
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun u => (hQ u).continuousAt
  set R : ℝ → ℂ := fun u => -(lam : ℂ) * Q u + (s - 1) * u * Q u - u ^ 2 * Qd u with hR
  have hRc : Continuous R := by
    have : Continuous fun u : ℝ => (u : ℂ) := Complex.continuous_ofReal
    simp only [hR]; fun_prop
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 le_rfl zero_le_one)
  have hinv : ∀ x : ℝ, 1 < x → 0 ≤ x⁻¹ ∧ x⁻¹ ≤ 1 := fun x hx =>
    ⟨by positivity, inv_le_one_of_one_le₀ hx.le⟩
  have hRb : ∀ x : ℝ, 1 < x → ‖R x⁻¹‖ ≤ 1 + ε := by
    intro x hx
    have h1 := hε _ (hinv x hx).1 (hinv x hx).2
    calc ‖R x⁻¹‖ = ‖1 - (1 - R x⁻¹)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖1 - R x⁻¹‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; gcongr
  have hinvc : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 1) :=
    continuousOn_inv₀.mono fun x hx => (lt_trans zero_lt_one hx).ne'
  have hgc : ContinuousOn (g lam s) (Ioi 1) := (continuousOn_g lam s).mono (Ioi_subset_Ioi zero_le_one)
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => g lam s x * Q x⁻¹) (g lam s x * R x⁻¹) x := by
    intro x hx
    have h1 := hasDerivAt_g lam s x hx
    have h2 : HasDerivAt (fun x : ℝ => Q x⁻¹) ((-(x ^ 2)⁻¹ : ℝ) • Qd x⁻¹) x :=
      (hQ x⁻¹).scomp x (hasDerivAt_inv hx.ne')
    refine (h1.mul h2).congr_deriv ?_
    simp only [hR, Complex.real_smul]
    push_cast
    ring
  have hFint : IntegrableOn (fun x => g lam s x * R x⁻¹) (Ioi 1) := by
    refine ((bd_int lam h).const_mul (1 + ε)).mono' ?_ ?_
    · exact (hgc.mul (hRc.comp_continuousOn hinvc)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hRb x hx) (norm_g_le lam s hs x (le_of_lt hx)) (norm_nonneg _) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hQc.continuousOn
  have hlim : Tendsto (fun x : ℝ => g lam s x * Q x⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (bd_tendsto lam h).mul_const M)
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [norm_mul]
    have h0 : 0 ≤ bd lam x := (norm_nonneg _).trans (norm_g_le lam s hs x hx.le)
    exact mul_le_mul (norm_g_le lam s hs x hx.le) (hM _ (hinv x hx)) (norm_nonneg _) h0
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd 1 one_pos).continuousAt.continuousWithinAt (fun x hx => hd x (lt_trans zero_lt_one hx)) hFint hlim
  have hg1 : g lam s 1 = Complex.exp (-(lam : ℂ)) := by simp [g]
  simp only [hg1, inv_one] at hI
  have e : (∫ x in Ioi 1, g lam s x) + Complex.exp (-(lam : ℂ)) * Q 1
      = ∫ x in Ioi 1, g lam s x * (1 - R x⁻¹) := by
    have : (fun x => g lam s x * (1 - R x⁻¹)) = fun x => g lam s x - g lam s x * R x⁻¹ := by
      funext x; ring
    rw [this, integral_sub (g_int lam h s hs) hFint, hI]; ring
  rw [e]
  have hb : ‖∫ x in Ioi 1, g lam s x * (1 - R x⁻¹)‖ ≤ ∫ x in Ioi 1, ε * bd lam x := by
    refine norm_integral_le_of_norm_le ((bd_int lam h).const_mul ε) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hε _ (hinv x hx).1 (hinv x hx).2) (norm_g_le lam s hs x (le_of_lt hx))
      (norm_nonneg _) hε0
  refine hb.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (int_bd_le lam h) hε0

lemma pi20 : |(ten20 : ℝ) * Real.pi - piN| ≤ 1 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  norm_num [ten20, piN, abs_le] at *
  constructor <;> linarith

lemma cert (j : ℕ) (hj : j ≤ 3) (β : ℤ) (m : ℕ) (hm : 1 ≤ m) (h h' : ℤ) (l l' : List ℤ) :
    ‖(∫ x in Ioi 1, g (Real.pi * m) ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) x)
      + Complex.exp (-((Real.pi * m : ℝ) : ℂ)) *
        (((((h + isum l : ℤ) : ℝ) / Dn : ℝ) : ℂ) + (((h' + isum l' : ℤ) : ℝ) / Dn : ℝ) * Complex.I)‖
      ≤ (errN (500 * (4 * j - 1)) β m h h' l l' : ℝ) / (8000 * ten20 * Dn) *
        (25 * Real.exp (-(Real.pi * m))) := by
  have hD : (0 : ℝ) < Dn := by norm_num [Dn]
  have hT : (0 : ℝ) < ten20 := by norm_num [ten20]
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam : 3 ≤ Real.pi * m := by nlinarith [Real.pi_gt_three]
  have key := tau (Real.pi * m) hlam
    ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) (by simp; linarith)
    (fun u => ((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
    (fun u => ((qd l u / Dn : ℝ) : ℂ) + ((qd l' u / Dn : ℝ) : ℂ) * Complex.I)
    (fun u => (((hasDerivAt_qf h l u).div_const _).ofReal_comp).add
      ((((hasDerivAt_qf h' l' u).div_const _).ofReal_comp).mul_const _))
    (by
      have h1 : Continuous fun u : ℝ => qd l u / Dn := (continuous_qd l).div_const _
      have h2 : Continuous fun u : ℝ => qd l' u / Dn := (continuous_qd l').div_const _
      exact (Complex.continuous_ofReal.comp h1).add
        ((Complex.continuous_ofReal.comp h2).mul continuous_const))
    ((errN (500 * (4 * j - 1)) β m h h' l l' : ℝ) / (8000 * ten20 * Dn)) ?_
  · simpa only [qf_one] using key
  intro u h0 h1
  set A : ℤ := 500 * (4 * j - 1) with hA
  have hAr : (A : ℝ) = 500 * (4 * j - 1) := by rw [hA]; push_cast; ring
  set y := 2 * u - 1 with hy
  have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have r1 := resid_re A β m h h' l l' u
  have r2 := resid_im A β m h h' l l' u
  rw [← hy] at r1 r2
  have b1 := abs_evU_le y hy1 (resRe A β m h h' l l') 0
  have b2 := abs_evU_le y hy1 (resIm A β m h h' l l') 0
  have b3 := abs_qf_le h l u h0 h1
  have b4 := abs_qf_le h' l' u h0 h1
  simp only [Nat.cast_zero] at b1 b2
  set a : ℝ := -(evU y (resRe A β m h h' l l') 0
    - 8000 * m * (ten20 * Real.pi - piN) * qf h l u) / (8000 * ten20 * Dn) with ha
  set b : ℝ := -(evU y (resIm A β m h h' l l') 0
    - 8000 * m * (ten20 * Real.pi - piN) * qf h' l' u) / (8000 * ten20 * Dn) with hb
  have ea : a = 1 - (-(Real.pi * m) * (qf h l u / Dn) + (A / 1000 * u) * (qf h l u / Dn)
      - (β / 1000 * u) * (qf h' l' u / Dn) - u ^ 2 * (qd l u / Dn)) := by
    rw [ha, r1]; push_cast; field_simp; ring
  have eb : b = -(-(Real.pi * m) * (qf h' l' u / Dn) + (A / 1000 * u) * (qf h' l' u / Dn)
      + (β / 1000 * u) * (qf h l u / Dn) - u ^ 2 * (qd l' u / Dn)) := by
    rw [hb, r2]; push_cast; field_simp; ring
  have e : 1 - (-((Real.pi * m : ℝ) : ℂ) * (((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
      + ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ) - 1) * u
        * (((qf h l u / Dn : ℝ) : ℂ) + ((qf h' l' u / Dn : ℝ) : ℂ) * Complex.I)
      - u ^ 2 * (((qd l u / Dn : ℝ) : ℂ) + ((qd l' u / Dn : ℝ) : ℂ) * Complex.I))
      = (a : ℂ) + (b : ℂ) * Complex.I := by
    rw [ea, eb, hAr]
    push_cast
    linear_combination (-((β : ℂ) / 1000 * u * ((qf h' l' u : ℂ) / Dn))) * Complex.I_sq
  rw [e]
  have hn : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |a| + |b| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  refine hn.trans ?_
  have hS : (0 : ℝ) < 8000 * ten20 * Dn := by positivity
  have aux : ∀ E q : ℝ, ∀ w k : ℕ, |E| ≤ w → |q| ≤ k →
      |E - 8000 * m * (ten20 * Real.pi - piN) * q| ≤ w + 8000 * m * k := by
    intro E q w k hE hq
    refine (abs_sub _ _).trans (add_le_add hE ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8000 * m)]
    have := mul_le_mul pi20 hq (abs_nonneg _) zero_le_one
    calc _ = 8000 * m * (|(ten20 : ℝ) * Real.pi - piN| * |q|) := by ring
      _ ≤ 8000 * m * (1 * k) := by gcongr
      _ = _ := by ring
  rw [ha, hb, abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hS, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hS.le
  refine (add_le_add (aux _ _ _ _ b1 b3) (aux _ _ _ _ b2 b4)).trans (le_of_eq ?_)
  rw [errN]; push_cast; ring

lemma re_cert (j : ℕ) (hj : j ≤ 3) (β : ℤ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    |(∫ x in Ioi 1, g (Real.pi * m) ((1 / 2 : ℂ) + (((β : ℝ) / 1000 : ℝ) : ℂ) * Complex.I + (2 * j : ℕ)) x).re
      + Real.exp (-(Real.pi * m)) * ((termN (500 * (4 * j - 1)) β m n).1 / Dn)|
      ≤ ((termN (500 * (4 * j - 1)) β m n).2 : ℝ) / (8000 * ten20 * Dn) *
        (25 * Real.exp (-(Real.pi * m))) := by
  rcases hg : guess (500 * (4 * j - 1)) β m n with ⟨h, h', l, l'⟩
  have key := cert j hj β m hm h h' l l'
  have := (Complex.abs_re_le_norm _).trans key
  simp only [termN, hg]
  refine le_trans (le_of_eq ?_) this
  congr 1
  rw [Complex.add_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  simp

/-! ### The lattice sum -/

def Nz (z : ℤ × ℤ) : ℕ := (z.1 ^ 2 + z.2 ^ 2).toNat

lemma Nz_int (z : ℤ × ℤ) : (Nz z : ℤ) = z.1 ^ 2 + z.2 ^ 2 := Int.toNat_of_nonneg (by positivity)

lemma Nz_real (z : ℤ × ℤ) : (Nz z : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
  exact_mod_cast congrArg (fun k : ℤ => (k : ℝ)) (Nz_int z)

noncomputable def cz (j : ℕ) (z : ℤ × ℤ) : ℂ := ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ (4 * j)

lemma norm_cz (j : ℕ) (z : ℤ × ℤ) : ‖cz j z‖ = (Nz z : ℝ) ^ (2 * j) := by
  have h : ‖(z.1 : ℂ) + Complex.I * (z.2 : ℂ)‖ ^ 2 = (Nz z : ℝ) := by
    rw [Nz_real, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [cz, norm_pow, show 4 * j = 2 * (2 * j) by ring, pow_mul, h]

lemma pow_step (n : ℕ) (hn : 4 ≤ n) : ∀ N : ℕ, n ≤ N →
    (N : ℝ) ^ 6 / 20 ^ N ≤ (n : ℝ) ^ 6 / 20 ^ n := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih =>
    refine le_trans ?_ ih
    have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hn.trans hN
    rw [pow_succ (20 : ℝ) N, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h5 : ((N : ℝ) + 1) ^ 6 ≤ (5 / 4 * N) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h6 : ((N : ℝ) + 1) ^ 6 ≤ N ^ 6 * 20 := by
      refine h5.trans ?_
      rw [mul_pow, mul_comm]
      gcongr
      norm_num
    calc ((N : ℝ) + 1) ^ 6 * 20 ^ N ≤ N ^ 6 * 20 * 20 ^ N := by gcongr
      _ = _ := by ring

lemma pow_le_one' (N : ℕ) : (N : ℝ) ^ 6 / 20 ^ N ≤ 1 := by
  rcases lt_or_ge N 4 with h | h
  · interval_cases N <;> norm_num
  · refine (pow_step 4 le_rfl N h).trans ?_
    norm_num

lemma exp_small : Real.exp (-Real.pi) ≤ 1 / 20 * (9 / 10) := by
  have h1 : Real.exp (-Real.pi) ≤ Real.exp (-(3 : ℝ)) * Real.exp (-(14 / 100 : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := Real.pi_gt_d2
    linarith
  have h2 : Real.exp (-(3 : ℝ)) ≤ 1 / 20 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (20 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h.le 3
  have h3 : Real.exp (-(14 / 100 : ℝ)) ≤ 9 / 10 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (14 / 100 : ℝ)
    refine le_trans ?_ this
    norm_num
  refine h1.trans ?_
  exact mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)

lemma exp_pi_mul (N : ℕ) : Real.exp (-(Real.pi * N)) = Real.exp (-Real.pi) ^ N := by
  rw [← Real.exp_nat_mul]; ring_nf

noncomputable def wt (z : ℤ × ℤ) : ℝ := (9 / 10 : ℝ) ^ z.1.natAbs * (9 / 10 : ℝ) ^ z.2.natAbs

lemma natAbs_le_Nz (z : ℤ × ℤ) : z.1.natAbs + z.2.natAbs ≤ Nz z := by
  have h1 : ∀ a : ℤ, (a.natAbs : ℤ) ≤ a ^ 2 := fun a => by
    rw [Int.natCast_natAbs, ← sq_abs]
    rcases (abs_nonneg a).lt_or_eq with h | h
    · nlinarith
    · rw [← h]; norm_num
  have := Nz_int z
  have a1 := h1 z.1
  have a2 := h1 z.2
  omega

lemma weight (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (z : ℤ × ℤ) :
    ‖cz j z‖ * Real.exp (-(Real.pi * Nz z)) ≤ (Nz z : ℝ) ^ 6 / 20 ^ (Nz z) * wt z := by
  rw [norm_cz, exp_pi_mul]
  have h1 : (Nz z : ℝ) ^ (2 * j) ≤ (Nz z : ℝ) ^ 6 := by
    rcases Nat.eq_zero_or_pos (Nz z) with h | h
    · rw [h, Nat.cast_zero, zero_pow (by omega), zero_pow (by omega)]
    · exact pow_le_pow_right₀ (by exact_mod_cast h) (by omega)
  have h2 : Real.exp (-Real.pi) ^ Nz z ≤ (1 / 20 * (9 / 10)) ^ Nz z :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_small _
  have h3 : (9 / 10 : ℝ) ^ Nz z ≤ wt z := by
    rw [wt, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (natAbs_le_Nz z)
  calc _ ≤ (Nz z : ℝ) ^ 6 * (1 / 20 * (9 / 10)) ^ Nz z := by gcongr
    _ = (Nz z : ℝ) ^ 6 / 20 ^ Nz z * (9 / 10) ^ Nz z := by rw [mul_pow, one_div, inv_pow]; ring
    _ ≤ _ := by gcongr

lemma hasSum_geo : HasSum (fun n : ℤ => (9 / 10 : ℝ) ^ n.natAbs) 19 := by
  have h := hasSum_geometric_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
  have h1 : HasSum (fun n : ℕ => (9 / 10 : ℝ) ^ ((n : ℤ)).natAbs) (1 - 9 / 10)⁻¹ := by simpa using h
  have h2 : HasSum (fun n : ℕ => (9 / 10 : ℝ) ^ ((-((n : ℤ) + 1))).natAbs) (9 / 10 * (1 - 9 / 10)⁻¹) := by
    have e : (fun n : ℕ => (9 / 10 : ℝ) ^ ((-((n : ℤ) + 1))).natAbs) = fun n : ℕ => 9 / 10 * (9 / 10 : ℝ) ^ n := by
      funext n
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ, mul_comm]
    rw [e]
    exact h.mul_left (9 / 10)
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (9 / 10 : ℝ) ^ n.natAbs) h1 h2
  have e : (1 - 9 / 10 : ℝ)⁻¹ + 9 / 10 * (1 - 9 / 10)⁻¹ = 19 := by norm_num
  rw [e] at h3
  exact h3

lemma hasSum_wt : HasSum wt 361 := by
  have hs : Summable fun z : ℤ × ℤ => (9 / 10 : ℝ) ^ z.1.natAbs * (9 / 10 : ℝ) ^ z.2.natAbs :=
    hasSum_geo.summable.mul_of_nonneg hasSum_geo.summable (fun _ => by positivity) (fun _ => by positivity)
  have := hasSum_geo.mul hasSum_geo hs
  rw [show (361 : ℝ) = 19 * 19 by norm_num]
  exact this

noncomputable def sp (j : ℕ) (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I + (2 * j : ℕ)

lemma sp_re (j : ℕ) (hj : j ≤ 3) (t : ℝ) : (sp j t).re - 1 ≤ 6 := by
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  simp [sp]; linarith

lemma cz_zero (j : ℕ) (hj1 : 1 ≤ j) (z : ℤ × ℤ) (h : Nz z = 0) : cz j z = 0 := by
  rw [← norm_eq_zero, norm_cz, h, Nat.cast_zero, zero_pow (by omega)]

lemma lam_ge (N : ℕ) (h : N ≠ 0) : 3 ≤ Real.pi * N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  nlinarith [Real.pi_gt_three]

/-- integrated norm bound for one lattice term -/
lemma term_bound (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) (z : ℤ × ℤ) :
    ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ ≤
      25 * ((Nz z : ℝ) ^ 6 / 20 ^ (Nz z) * wt z) := by
  by_cases h : Nz z = 0
  · simp [cz_zero j hj1 z h, h]
  · simp only [norm_mul]
    rw [integral_const_mul]
    have h1 := int_norm_g_le _ (lam_ge _ h) (sp j t) (sp_re j hj t)
    have h2 := weight j hj hj1 z
    calc _ ≤ ‖cz j z‖ * (25 * Real.exp (-(Real.pi * Nz z))) := by gcongr
      _ = 25 * (‖cz j z‖ * Real.exp (-(Real.pi * Nz z))) := by ring
      _ ≤ _ := by gcongr

lemma term_int (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) (z : ℤ × ℤ) :
    IntegrableOn (fun x => cz j z * g (Real.pi * Nz z) (sp j t) x) (Ioi 1) := by
  by_cases h : Nz z = 0
  · simp [cz_zero j hj1 z h]
  · exact (g_int _ (lam_ge _ h) (sp j t) (sp_re j hj t)).const_mul _

noncomputable def Gm (j : ℕ) (t : ℝ) (m : ℕ) : ℂ := ∫ x in Ioi 1, g (Real.pi * m) (sp j t) x

noncomputable def Th (j : ℕ) : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator fun x : ℝ => ∑' z : ℤ × ℤ,
    ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ (4 * j) *
      Complex.exp (-(Real.pi : ℂ) * x * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2))

lemma hasSum_mellin (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) :
    HasSum (fun z : ℤ × ℤ => cz j z * Gm j t (Nz z)) (mellin (Th j) (sp j t)) := by
  have hb : ∀ z, ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ ≤ 25 * wt z := fun z => by
    refine (term_bound j hj hj1 t z).trans ?_
    have h0 : 0 ≤ wt z := by unfold wt; positivity
    have := mul_le_mul_of_nonneg_right (pow_le_one' (Nz z)) h0
    linarith
  have hs : Summable fun z : ℤ × ℤ => ∫ x in Ioi 1, ‖cz j z * g (Real.pi * Nz z) (sp j t) x‖ :=
    Summable.of_nonneg_of_le (fun z => integral_nonneg fun x => norm_nonneg _) hb
      (hasSum_wt.summable.mul_left 25)
  have key := hasSum_integral_of_summable_integral_norm (fun z => term_int j hj hj1 t z) hs
  have e1 : ∀ z : ℤ × ℤ, ∫ x in Ioi 1, cz j z * g (Real.pi * Nz z) (sp j t) x = cz j z * Gm j t (Nz z) :=
    fun z => integral_const_mul _ _
  simp only [e1] at key
  have e3 : mellin (Th j) (sp j t) = ∫ x in Ioi 1, ∑' z, cz j z * g (Real.pi * Nz z) (sp j t) x := by
    change ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (sp j t - 1) • Th j x = _
    have e2 : (fun x : ℝ => (x : ℂ) ^ (sp j t - 1) • Th j x)
        = (Set.Ioi (1 : ℝ)).indicator fun x => ∑' z, cz j z * g (Real.pi * Nz z) (sp j t) x := by
      funext x
      by_cases hx : x ∈ Set.Ioi (1 : ℝ)
      · rw [Th, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, ← tsum_mul_left]
        congr 1
        funext z
        have : (Nz z : ℂ) = (z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2 := by
          exact_mod_cast congrArg (fun k : ℝ => (k : ℂ)) (Nz_real z)
        rw [cz, g, Complex.ofReal_mul, Complex.ofReal_natCast, this,
          show -((Real.pi : ℂ) * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2)) * x
            = -(Real.pi : ℂ) * x * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) by ring]
        ring
      · rw [Th, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
    rw [e2, setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by linarith, h⟩
  rw [e3]
  exact key

noncomputable def box : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-4 : ℤ) 4) ×ˢ (Finset.Icc (-4 : ℤ) 4)).filter fun z => Nz z < 25

lemma not_box (z : ℤ × ℤ) (hz : z ∉ box) : 25 ≤ Nz z := by
  by_contra hlt
  apply hz
  have h := Nz_int z
  have h1 : z.1 ^ 2 + z.2 ^ 2 < 25 := by omega
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by omega⟩ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

lemma mellin_box (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (t : ℝ) :
    ‖mellin (Th j) (sp j t) - ∑ z ∈ box, cz j z * Gm j t (Nz z)‖ ≤ 1 / 10 ^ 20 := by
  have h1 := hasSum_mellin j hj hj1 t
  have h2 : HasSum (fun z : ℤ × ℤ => if z ∈ box then cz j z * Gm j t (Nz z) else 0)
      (∑ z ∈ box, cz j z * Gm j t (Nz z)) := by
    have : HasSum (fun z : ℤ × ℤ => if z ∈ box then cz j z * Gm j t (Nz z) else 0)
        (∑ z ∈ box, if z ∈ box then cz j z * Gm j t (Nz z) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun z hz => if_neg hz)
    convert this using 1
    exact Finset.sum_congr rfl fun z hz => (if_pos hz).symm
  have h3 := h1.sub h2
  have h4 := hasSum_wt.mul_left (25 * ((25 : ℝ) ^ 6 / 20 ^ 25))
  refine (h3.norm_le_of_bounded h4 ?_).trans (by norm_num)
  intro z
  have h0 : 0 ≤ wt z := by unfold wt; positivity
  by_cases hz : z ∈ box
  · simp only [hz, if_true, sub_self, norm_zero]; positivity
  · simp only [hz, if_false, sub_zero]
    have e1 : cz j z * Gm j t (Nz z) = ∫ x in Ioi 1, cz j z * g (Real.pi * Nz z) (sp j t) x :=
      (integral_const_mul _ _).symm
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans ((term_bound j hj hj1 t z).trans ?_)
    have := pow_step 25 (by norm_num) _ (not_box z hz)
    have h5 := mul_le_mul_of_nonneg_right this h0
    push_cast at h5
    linarith

/-! Coefficients -/

def cp : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, _ => (1, 0)
  | j + 1, z =>
    let p := cp j z
    let a := z.1 ^ 4 - 6 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4
    let b := 4 * z.1 ^ 3 * z.2 - 4 * z.1 * z.2 ^ 3
    (p.1 * a - p.2 * b, p.1 * b + p.2 * a)

lemma cz_eq (j : ℕ) (z : ℤ × ℤ) : cz j z = ((cp j z).1 : ℂ) + ((cp j z).2 : ℂ) * Complex.I := by
  induction j with
  | zero => simp [cz, cp]
  | succ j ih =>
    have : cz (j + 1) z = cz j z * ((z.1 : ℂ) + Complex.I * (z.2 : ℂ)) ^ 4 := by
      rw [cz, cz, ← pow_add]; ring_nf
    rw [this, ih]
    simp only [cp]
    push_cast
    have h2 := Complex.I_sq
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
    have h4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; norm_num
    ring_nf
    simp only [h2, h3, h4, show Complex.I ^ 5 = Complex.I by rw [pow_succ, h4, one_mul]]
    ring

def coefOK (j : ℕ) (a : ℕ → ℤ) : Prop := ∀ m ∈ Finset.range 25,
  ∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).1 = a m ∧
  ∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).2 = 0

lemma box_sum (j : ℕ) (a : ℕ → ℤ) (ha : coefOK j a) (t : ℝ) :
    ∑ z ∈ box, cz j z * Gm j t (Nz z) = ∑ m ∈ Finset.range 25, ((a m : ℝ) : ℂ) * Gm j t m := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nz) (t := Finset.range 25)
    (fun z hz => by
      simp only [box, Finset.mem_filter] at hz
      exact Finset.mem_range.2 hz.2)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : ∑ z ∈ box.filter (fun z => Nz z = m), cz j z * Gm j t (Nz z)
      = (∑ z ∈ box.filter (fun z => Nz z = m), cz j z) * Gm j t m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(Finset.mem_filter.1 hz).2]
  rw [e]
  congr 1
  obtain ⟨h1, h2⟩ := ha m hm
  have : ∑ z ∈ box.filter (fun z => Nz z = m), cz j z
      = ((∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).1 : ℤ) : ℂ)
      + ((∑ z ∈ box.filter (fun z => Nz z = m), (cp j z).2 : ℤ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => cz_eq j z
  rw [this, h1, h2]
  simp

/-! ### Powers of `exp (-π)` -/

lemma exp_quarter : (2.193280050738015456558320239325 : ℝ) ≤ Real.exp (3.14159265358979323846 / 4) ∧
    Real.exp (3.14159265358979323846 / 4) ≤ 2.193280050738015456558320239326 := by
  constructor
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 32)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 26) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_pi_enc : |Real.exp (-Real.pi) - 432139182637722497745319681207082711488 / 10 ^ 40| ≤ 5 / 10 ^ 22 := by
  obtain ⟨hL, hH⟩ := exp_quarter
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  set Y := Real.exp (3.14159265358979323846 / 4) with hY
  have hYpos : 0 < Y := Real.exp_pos _
  have hp : Real.exp (-(3.14159265358979323846 : ℝ)) = 1 / Y ^ 4 := by
    rw [hY, ← Real.exp_nat_mul, Real.exp_neg, one_div]; norm_num
  have up : Real.exp (-Real.pi) ≤ 1 / Y ^ 4 := by
    rw [← hp]; exact Real.exp_le_exp.2 (by linarith)
  have lo : 1 / Y ^ 4 * (1 - 1 / 10 ^ 20) ≤ Real.exp (-Real.pi) := by
    have : Real.exp (-(3.14159265358979323846 : ℝ)) * Real.exp (-(1 / 10 ^ 20 : ℝ)) ≤ Real.exp (-Real.pi) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      norm_num at h2 ⊢
      linarith
    refine le_trans ?_ this
    rw [hp]
    have h3 := Real.add_one_le_exp (-(1 / 10 ^ 20 : ℝ))
    gcongr
    linarith
  have u2 : 1 / Y ^ 4 ≤ 1 / (2.193280050738015456558320239325 : ℝ) ^ 4 := by gcongr
  have l2 : 1 / (2.193280050738015456558320239326 : ℝ) ^ 4 ≤ 1 / Y ^ 4 := by gcongr
  have l3 : 1 / (2.193280050738015456558320239326 : ℝ) ^ 4 * (1 - 1 / 10 ^ 20) ≤ 1 / Y ^ 4 * (1 - 1 / 10 ^ 20) :=
    mul_le_mul_of_nonneg_right l2 (by norm_num)
  have u3 := up.trans u2
  have l4 := l3.trans lo
  rw [abs_le]
  constructor
  · refine le_trans ?_ (sub_le_sub_right l4 _)
    norm_num
  · refine le_trans (sub_le_sub_right u3 _) ?_
    norm_num

def el (m : ℕ) : ℕ := [0, 432139182637722497745319681207082711488, 18674427317079888144400856686118825698,
  806995175703045992398449931905745011, 34873423562089954918121397951053480, 1507017275390064610768034740816299,
  65124121360799007283154521248155, 2814268457485552721143250740304, 121615567094093083976627317205,
  5255485176006448555347558714, 227110106832409383873930914, 9814317593532322682877500, 424115118301607754415200,
  18327676056715775685269, 792010695079811226388, 34225885441212408679, 1479034615961785653, 63914881003462384,
  2762012443522353, 119357379977897, 5157900062543, 222893071715, 9632082983, 416240047, 17987363].getD m 0
def eta (m : ℕ) : ℕ := [0, 5000000000000000001, 434782608695652175, 28355387523629491, 1643790581079971,
  89336444623912, 4661031893422, 236429154015, 11748032498, 574632025, 27760002, 1327653, 62973, 2967, 140, 7,
  1, 1, 1, 1, 1, 1, 1, 1, 1].getD m 0

lemma el_ok (m : ℕ) (h1 : 1 ≤ m) (h2 : m < 25) :
    |Real.exp (-(Real.pi * m)) - (el m : ℝ) / 10 ^ 40| ≤ (eta m : ℝ) / 10 ^ 40 := by
  rw [exp_pi_mul]
  set E := Real.exp (-Real.pi) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have he := exp_pi_enc
  rw [← hE] at he
  set e : ℝ := 432139182637722497745319681207082711488 / 10 ^ 40 with hedef
  have hE1 : E ≤ 1 / 23 := by
    have := (abs_le.1 he).2
    have h3 : e + 5 / 10 ^ 22 ≤ 1 / 23 := by rw [hedef]; norm_num
    linarith
  have h3 : |E ^ m - e ^ m| ≤ 5 / 10 ^ 22 * m * (1 / 23) ^ (m - 1) := by
    refine (abs_pow_sub_pow_le E e m).trans ?_
    have hm : max |E| |e| ≤ 1 / 23 := by
      refine max_le ?_ ?_
      · rw [abs_of_pos hE0]; exact hE1
      · rw [hedef]; norm_num [abs_le]
    gcongr
  have h4 : |e ^ m - (el m : ℝ) / 10 ^ 40| + 5 / 10 ^ 22 * m * (1 / 23) ^ (m - 1) ≤ (eta m : ℝ) / 10 ^ 40 := by
    rw [hedef, ← le_sub_iff_add_le, abs_le]
    clear h3 he hE1 hedef
    interval_cases m <;> norm_num [el, eta]
  calc _ = |(E ^ m - e ^ m) + (e ^ m - (el m : ℝ) / 10 ^ 40)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-! ### The certificate -/

def nl (m : ℕ) : ℕ := if m = 1 then 85 else if m = 2 then 55 else if m ≤ 5 then 36 else 26

def acc (A β : ℤ) (a : ℕ → ℤ) : ℕ → ℤ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    match a k, acc A β a k with
    | Int.ofNat 0, p => p
    | c, p =>
      match termN A β k (nl k) with
      | (v, w) => (p.1 + c * (el k) * v * (8000 * ten20),
          p.2 + c.natAbs * (v.natAbs * 8000 * 100000000000000000000 * eta k + (el k + eta k) * 25 * w))

lemma acc_zero (A β : ℤ) (a : ℕ → ℤ) (k : ℕ) (h : a k = 0) : acc A β a (k + 1) = acc A β a k := by
  rw [acc, h]; rfl

lemma acc_succ (A β : ℤ) (a : ℕ → ℤ) (k : ℕ) (h : a k ≠ 0) :
    acc A β a (k + 1) = ((acc A β a k).1 + a k * (el k) * (termN A β k (nl k)).1 * (8000 * ten20),
      (acc A β a k).2 + (a k).natAbs * ((termN A β k (nl k)).1.natAbs * 8000 * 100000000000000000000 * eta k
        + (el k + eta k) * 25 * (termN A β k (nl k)).2)) := by
  rw [acc]
  split
  · next h0 => exact absurd h0 h
  · rfl

lemma acc_ok (j : ℕ) (hj : j ≤ 3) (β : ℤ) (a : ℕ → ℤ) (h0 : a 0 = 0) : ∀ k ≤ 25,
    |(∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re)
      + ((acc (500 * (4 * j - 1)) β a k).1 : ℝ) / (10 ^ 40 * (8000 * ten20 * Dn))|
      ≤ ((acc (500 * (4 * j - 1)) β a k).2 : ℝ) / (10 ^ 40 * (8000 * ten20 * Dn)) := by
  intro k
  induction k with
  | zero => intro _; simp [acc]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [Finset.sum_range_succ]
    by_cases hz : a k = 0
    · rw [acc_zero _ _ _ _ hz, hz]; simpa using ih
    rw [acc_succ _ _ _ _ hz]
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hz; exact absurd h0 hz
      · exact h
    have r := re_cert j hj β k hk1 (nl k)
    have e := el_ok k hk1 (by omega)
    set A : ℤ := 500 * (4 * j - 1) with hA
    set v := (termN A β k (nl k)).1 with hv
    set w := (termN A β k (nl k)).2 with hw
    set p := acc A β a k with hp
    set E := Real.exp (-(Real.pi * k)) with hE
    set x := (Gm j ((β : ℝ) / 1000) k).re with hx
    have hD : (0 : ℝ) < Dn := by norm_num [Dn]
    have hT : (0 : ℝ) < ten20 := by norm_num [ten20]
    have hTe : (ten20 : ℝ) = 100000000000000000000 := by norm_num [ten20]
    set S : ℝ := 8000 * ten20 * Dn with hS
    have hSpos : 0 < S := by positivity
    have r' : |x + E * (v / Dn)| ≤ (w : ℝ) / S * (25 * E) := r
    have hE2 : E ≤ ((el k : ℝ) + eta k) / 10 ^ 40 := by
      have := (abs_le.1 e).2
      rw [add_div]; linarith
    have key : |x + (el k : ℝ) / 10 ^ 40 * (v / Dn)| ≤
        (|(v : ℝ)| * 8000 * ten20 * eta k + ((el k : ℝ) + eta k) * 25 * w) / (10 ^ 40 * S) := by
      have e1 : x + (el k : ℝ) / 10 ^ 40 * (v / Dn)
          = (x + E * (v / Dn)) - (E - (el k : ℝ) / 10 ^ 40) * (v / Dn) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      have t1 : (w : ℝ) / S * (25 * E) ≤ (w : ℝ) / S * (25 * (((el k : ℝ) + eta k) / 10 ^ 40)) := by gcongr
      have t2 : |(E - (el k : ℝ) / 10 ^ 40) * (v / Dn)| ≤ (eta k : ℝ) / 10 ^ 40 * (|(v : ℝ)| / Dn) := by
        rw [abs_mul, abs_div, abs_of_pos hD]
        gcongr
      refine (add_le_add (r'.trans t1) t2).trans (le_of_eq ?_)
      rw [hS]
      field_simp
      ring
    have e2 : (∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re) + (a k : ℝ) * x
        + ((p.1 + a k * (el k) * v * (8000 * ten20) : ℤ) : ℝ) / (10 ^ 40 * S)
        = ((∑ m ∈ Finset.range k, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re) + (p.1 : ℝ) / (10 ^ 40 * S))
        + (a k : ℝ) * (x + (el k : ℝ) / 10 ^ 40 * (v / Dn)) := by
      rw [hS]; push_cast; field_simp; ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left key (abs_nonneg _))).trans (le_of_eq ?_)
    rw [hTe]
    push_cast [Nat.cast_natAbs]
    ring

/-- `c = ±1` is the certified sign of the value at `β / 1000`. -/
def chk (j : ℕ) (a : ℕ → ℤ) (β c : ℤ) : Bool :=
  match acc (500 * (4 * j - 1)) β a 25 with
  | (p, w) => decide ((w : ℤ) + 100000000000000000000 * (8000 * ten20 * Dn) < c * (-p))

theorem sign_ok (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (a : ℕ → ℤ) (h0 : a 0 = 0) (ha : coefOK j a) (β c : ℤ)
    (hc : c = 1 ∨ c = -1) (h : chk j a β c = true) :
    0 < (c : ℝ) * (mellin (Th j) (sp j ((β : ℝ) / 1000))).re := by
  have h' : ((acc (500 * (4 * j - 1)) β a 25).2 : ℤ) + 100000000000000000000 * (8000 * ten20 * Dn)
      < c * (-(acc (500 * (4 * j - 1)) β a 25).1) := by
    have := h
    unfold chk at this
    exact of_decide_eq_true this
  have h1 := acc_ok j hj β a h0 25 le_rfl
  have h2 := mellin_box j hj hj1 ((β : ℝ) / 1000)
  rw [box_sum j a ha] at h2
  have h3 := (Complex.abs_re_le_norm _).trans h2
  have e : (∑ m ∈ Finset.range 25, ((a m : ℝ) : ℂ) * Gm j ((β : ℝ) / 1000) m).re
      = ∑ m ∈ Finset.range 25, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ => Complex.re_ofReal_mul _ _
  rw [Complex.sub_re, e] at h3
  set V := (mellin (Th j) (sp j ((β : ℝ) / 1000))).re
  set s := ∑ m ∈ Finset.range 25, (a m : ℝ) * (Gm j ((β : ℝ) / 1000) m).re
  set q := acc (500 * (4 * j - 1)) β a 25
  set S : ℝ := 8000 * ten20 * Dn with hS
  have hSpos : 0 < S := by norm_num [hS, ten20, Dn]
  have h4 : (q.2 : ℝ) + 10 ^ 20 * S < c * (-(q.1 : ℝ)) := by
    have : ((q.2 : ℤ) : ℝ) + 100000000000000000000 * (8000 * ten20 * Dn) < c * (-(q.1 : ℝ)) := by
      exact_mod_cast h'
    rw [hS]
    norm_num at this ⊢
    exact this
  have h5 : (q.2 : ℝ) / (10 ^ 40 * S) + 1 / 10 ^ 20 < c * (-((q.1 : ℝ) / (10 ^ 40 * S))) := by
    have : (q.2 : ℝ) / (10 ^ 40 * S) + 1 / 10 ^ 20 = ((q.2 : ℝ) + 10 ^ 20 * S) / (10 ^ 40 * S) := by
      field_simp
    rw [this, show (c : ℝ) * (-((q.1 : ℝ) / (10 ^ 40 * S))) = (c * (-(q.1 : ℝ))) / (10 ^ 40 * S) by ring]
    exact div_lt_div_of_pos_right h4 (by positivity)
  rw [abs_le] at h1 h3
  rcases hc with rfl | rfl
  · push_cast at h5 ⊢; linarith [h1.1, h1.2, h3.1, h3.2]
  · push_cast at h5 ⊢; linarith [h1.1, h1.2, h3.1, h3.2]

theorem sign_change (j : ℕ) (hj : j ≤ 3) (hj1 : 1 ≤ j) (a : ℕ → ℤ) (h0 : a 0 = 0) (ha : coefOK j a) (B c : ℤ)
    (hc : c = 1 ∨ c = -1) (h : chk j a (B - 1) c = true) (h' : chk j a B (-c) = true) :
    (mellin (Th j) (sp j (((B : ℝ) - 1) / 1000))).re * (mellin (Th j) (sp j ((B : ℝ) / 1000))).re < 0 := by
  have h1 := sign_ok j hj hj1 a h0 ha (B - 1) c hc h
  have h2 := sign_ok j hj hj1 a h0 ha B (-c) (by rcases hc with rfl | rfl <;> simp) h'
  push_cast at h1 h2
  rcases hc with rfl | rfl
  · push_cast at h1 h2; nlinarith
  · push_cast at h1 h2; nlinarith

def a3 (m : ℕ) : ℤ := [0, 4, -256, 0, 16384, 94024, 0, 0, -1048576, 2125764, -6017536, 0, 0, 27645128, 0, 0,
  67108864, -189180152, -136048896, 0, 385122304, 0, 0, 0, 0].getD m 0

set_option maxRecDepth 100000 in
lemma a3_ok : coefOK 3 a3 := by
  unfold coefOK
  decide +kernel

set_option maxRecDepth 100000 in
lemma c0 : chk 3 a3 (1727 - 1) (1) = true ∧ chk 3 a3 1727 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c1 : chk 3 a3 (6448 - 1) (-1) = true ∧ chk 3 a3 6448 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c2 : chk 3 a3 (9100 - 1) (1) = true ∧ chk 3 a3 9100 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c3 : chk 3 a3 (10654 - 1) (-1) = true ∧ chk 3 a3 10654 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c4 : chk 3 a3 (13324 - 1) (1) = true ∧ chk 3 a3 13324 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c5 : chk 3 a3 (15752 - 1) (-1) = true ∧ chk 3 a3 15752 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c6 : chk 3 a3 (17514 - 1) (1) = true ∧ chk 3 a3 17514 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c7 : chk 3 a3 (18515 - 1) (-1) = true ∧ chk 3 a3 18515 (-(-1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c8 : chk 3 a3 (20568 - 1) (1) = true ∧ chk 3 a3 20568 (-(1)) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c9 : chk 3 a3 (21742 - 1) (-1) = true ∧ chk 3 a3 21742 (-(-1)) = true := by decide +kernel
end HM

theorem oeis_a263979_R2_H3_R1_H2_R1_H1_case3Proof : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro i
  have key : ∀ (n : ℕ) (b c : ℤ), (n : ℤ) = b → (c = 1 ∨ c = -1) →
      (HM.chk 3 HM.a3 (b - 1) c = true ∧ HM.chk 3 HM.a3 b (-c) = true) →
      (mellin (HM.Th 3) (HM.sp 3 (((n : ℝ) - 1) / 1000))).re * (mellin (HM.Th 3) (HM.sp 3 ((n : ℝ) / 1000))).re < 0 := by
    intro n b c hb hc h
    have := HM.sign_change 3 le_rfl (by norm_num) HM.a3 rfl HM.a3_ok b c hc h.1 h.2
    rw [← hb, Int.cast_natCast] at this
    exact this
  fin_cases i
  · exact key 1727 1727 (1) (by norm_num) (by norm_num) HM.c0
  · exact key 6448 6448 (-1) (by norm_num) (by norm_num) HM.c1
  · exact key 9100 9100 (1) (by norm_num) (by norm_num) HM.c2
  · exact key 10654 10654 (-1) (by norm_num) (by norm_num) HM.c3
  · exact key 13324 13324 (1) (by norm_num) (by norm_num) HM.c4
  · exact key 15752 15752 (-1) (by norm_num) (by norm_num) HM.c5
  · exact key 17514 17514 (1) (by norm_num) (by norm_num) HM.c6
  · exact key 18515 18515 (-1) (by norm_num) (by norm_num) HM.c7
  · exact key 20568 20568 (1) (by norm_num) (by norm_num) HM.c8
  · exact key 21742 21742 (-1) (by norm_num) (by norm_num) HM.c9

end OMACombCase3


theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1.main OMACombCase1.oeis_a263979_R2_H3_R1_H2_R1_H1_case1Proof OMACombCase2.oeis_a263979_R2_H3_R1_H2_R1_H1_case2Proof OMACombCase3.oeis_a263979_R2_H3_R1_H2_R1_H1_case3Proof
