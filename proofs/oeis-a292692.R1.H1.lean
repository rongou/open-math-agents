import OMAReductions.R_oeis_a292692_R1
import Mathlib

open OMA.S_oeis_a292692 PowerSeries Filter
open scoped Topology

namespace OMA.OeisA292692

private abbrev Series := PowerSeries ℚ

private def S : Series :=
  PowerSeries.mk fun j => (j.centralBinom : ℚ) / 2 ^ j

private noncomputable def h (m n : ℕ) : ℚ :=
  coeff m (S * (S - 1) ^ n)

private def b (m : ℕ) : ℚ :=
  (m.centralBinom : ℚ) / 4 ^ m

private noncomputable def θ (V : Series) : Series :=
  X * derivative ℚ V

private theorem coeff_θ (V : Series) (m : ℕ) :
    coeff m (θ V) = (m : ℚ) * coeff m V := by
  cases m with
  | zero =>
    simp [θ, coeff_zero_eq_constantCoeff_apply]
  | succ m =>
    rw [θ, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

private theorem θ_mul (V W : Series) : θ (V * W) = θ V * W + V * θ W := by
  simp only [θ, Derivation.leibniz, smul_eq_mul]
  ring

private theorem θ_pow (V : Series) (p : ℕ) :
    θ (V ^ (p + 1)) = C (p + 1 : ℚ) * (V ^ p * θ V) := by
  simp only [θ, derivative_pow, show p + 1 - 1 = p by omega,
    map_natCast, map_add, Nat.cast_add, map_one, Nat.cast_one]
  ring

private def pref (k d h : ℕ) (t : Bool) : ℚ :=
  dyckPrefix (2 * d + h) (h : ℤ) t k

private theorem dyck_outside (k x : ℕ) (y : ℤ) (t : Bool)
    (hy : y < 0 ∨ (x : ℤ) < y) : dyckPrefix x y t k = 0 := by
  cases x with
  | zero =>
    rw [dyckPrefix]
    rw [if_neg (by omega : y ≠ 0)]
  | succ x =>
    rw [dyckPrefix]
    push_cast at hy
    rw [if_pos (by omega : y < 0 ∨ (↑x + 1 : ℤ) < y)]

private theorem pref_up (k d j : ℕ) (t : Bool) :
    pref k d (j + 1) t =
      pref k d j false * (if t then (↑(2 * d + (j + 1) : ℕ) + (k : ℚ) * ↑(j + 1 : ℕ)) /
        ↑(j + 1 : ℕ) else 1) +
        (match d with | 0 => 0 | e + 1 => pref k e (j + 2) true) := by
  unfold pref
  rw [show 2 * d + (j + 1) = (2 * d + j) + 1 by omega, dyckPrefix]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [if_neg (by omega : ¬ ((j : ℤ) + 1 < 0 ∨ (↑(2 * d) + ↑j + 1 : ℤ) < ↑j + 1)),
    show (j : ℤ) + 1 - 1 = j by omega]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
  cases d with
  | zero =>
    rw [dyck_outside k _ _ true (by right; omega)]
  | succ e =>
    rw [show 2 * (e + 1) + j = 2 * e + (j + 2) by omega]
    rw [show ((j : ℤ) + 1) + 1 = ↑(j + 2 : ℕ) by push_cast; ring]
    rfl

private theorem pref_down (k d : ℕ) (t : Bool) :
    pref k (d + 1) 0 t = pref k d 1 true := by
  unfold pref
  rw [show 2 * (d + 1) + 0 = (2 * d + 1) + 1 by omega, dyckPrefix]
  simp only [Nat.cast_zero, Nat.cast_one]
  rw [if_neg (by omega : ¬ ((0 : ℤ) < 0 ∨ (↑(2 * d + 1) + 1 : ℤ) < 0)),
    dyck_outside k _ _ false (by left; omega)]
  simp

private theorem pref_true (k d j : ℕ) :
    pref k d (j + 1) true = pref k d (j + 1) false +
      ((k : ℚ) + 2 * d / (j + 1 : ℚ)) * pref k d j false := by
  rw [pref_up k d j true, pref_up k d j false]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one]
  push_cast
  field_simp
  ring

private theorem pref_zero (k j : ℕ) : pref k 0 j false = 1 := by
  induction j with
  | zero => simp [pref, dyckPrefix]
  | succ j ih => rw [pref_up]; simp [ih]

private def Riccati (k : ℚ) (G : Series) : Prop :=
  2 * X * θ G + 1 + C k * X * G - G + X * G ^ 2 = 0

private theorem coeff_riccati_pow (k : ℕ) (G : Series) (H : Riccati k G) (d p : ℕ) :
    coeff (d + 1) (G ^ (p + 1)) = coeff (d + 1) (G ^ p) + coeff d (G ^ (p + 2)) +
      ((k : ℚ) + 2 * d / (p + 1 : ℚ)) * coeff d (G ^ (p + 1)) := by
  have hp : (p + 1 : ℚ) ≠ 0 := by positivity
  have ht : (p + 1 : ℚ) * coeff d (G ^ p * θ G) = (d : ℚ) * coeff d (G ^ (p + 1)) := by
    have := congrArg (coeff d) (θ_pow G p)
    simpa only [coeff_θ, coeff_C_mul] using this.symm
  have he : G ^ (p + 1) = G ^ p +
      X * (G ^ (p + 2) + C (k : ℚ) * G ^ (p + 1) + C 2 * (G ^ p * θ G)) := by
    unfold Riccati at H
    rw [map_ofNat C 2]
    simp only [pow_add, pow_one]
    linear_combination -(G ^ p) * H
  have hh := congrArg (coeff (d + 1)) he
  simp only [map_add, coeff_succ_X_mul, coeff_C_mul] at hh
  rw [hh]
  field_simp
  linear_combination 2 * ht

-- The Dyck-prefix power identity is adapted from proofs/oeis-a258219.lean.
private theorem pref_coeff (k : ℕ) (G : Series) (hG : constantCoeff G = 1)
    (H : Riccati k G) (d j : ℕ) : pref k d j false = coeff d (G ^ (j + 1)) := by
  induction d generalizing j with
  | zero =>
    simp [pref_zero, coeff_zero_eq_constantCoeff_apply, hG]
  | succ d ih =>
    induction j with
    | zero =>
      rw [pref_down, pref_true, ih, ih, coeff_riccati_pow k G H d 0]
      simp
    | succ j ihj =>
      rw [pref_up]
      simp only [Bool.false_eq_true, if_false, mul_one]
      rw [pref_true, ihj, ih, ih, coeff_riccati_pow k G H d (j + 1)]
      push_cast
      ring

private theorem b_zero : b 0 = 1 := by simp [b]

private theorem b_pos (m : ℕ) : 0 < b m := by
  have : (0 : ℚ) < m.centralBinom := by exact_mod_cast m.centralBinom_pos
  exact div_pos this (by positivity)

private theorem binom_recurrence (m : ℕ) :
    ((m : ℚ) + 1) * ((m + 1).centralBinom : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (m.centralBinom : ℚ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ m

private theorem b_succ (m : ℕ) :
    ((m : ℚ) + 1) * b (m + 1) = ((2 * (m : ℚ) + 1) / 2) * b m := by
  unfold b
  rw [pow_succ, ← mul_div_assoc, binom_recurrence]
  field_simp
  ring

private theorem S_zero : constantCoeff S = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [S, coeff_mk]

private theorem S_ode : (1 - 2 * X) * derivative ℚ S = S := by
  have hrec (m : ℕ) :
      ((m : ℚ) + 1) * coeff (m + 1) S = (2 * (m : ℚ) + 1) * coeff m S := by
    simp only [S, coeff_mk, pow_succ, ← mul_div_assoc, binom_recurrence]
    field_simp
  have he : (1 - 2 * X) * derivative ℚ S = derivative ℚ S - C 2 * θ S := by
    rw [map_ofNat C 2]
    unfold θ
    ring
  rw [he]
  apply PowerSeries.ext
  intro m
  simp only [map_sub, coeff_C_mul, coeff_θ, coeff_derivative]
  linarith [hrec m]

private noncomputable def P : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 => (Polynomial.X + Polynomial.C (2 * (m : ℚ) + 1)) * P m

private noncomputable def total (k : ℚ) : Series :=
  PowerSeries.mk fun m => b m * (P m).eval k

private theorem coeff_S_pow (m k : ℕ) :
    coeff m (S ^ (k + 1)) = (P m).eval (k : ℚ) / (m.factorial : ℚ) := by
  have hode : (1 - 2 * X) * derivative ℚ (S ^ (k + 1)) =
      C (k + 1 : ℚ) * S ^ (k + 1) := by
    rw [derivative_pow, show k + 1 - 1 = k by omega]
    push_cast
    rw [show (1 - 2 * X) * ((↑k + 1) * S ^ k * derivative ℚ S) =
      C (k + 1 : ℚ) * S ^ k * ((1 - 2 * X) * derivative ℚ S) by
        simp only [map_add, map_natCast, map_one]; ring,
      S_ode, pow_succ]
    ring
  have he : ∀ V : Series, (1 - 2 * X) * derivative ℚ V = derivative ℚ V - C 2 * θ V := by
    intro V
    rw [map_ofNat C 2]
    unfold θ
    ring
  induction m with
  | zero =>
    simp [coeff_zero_eq_constantCoeff_apply, S_zero, P]
  | succ m ih =>
    have hr := congrArg (coeff m) hode
    simp only [he, map_sub, coeff_C_mul, coeff_derivative, coeff_θ] at hr
    rw [ih] at hr
    rw [P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Nat.factorial_succ]
    push_cast
    field_simp at hr
    field_simp
    linear_combination hr

private theorem coeff_total (k : ℚ) (m : ℕ) :
    coeff m (total k) = b m * (P m).eval k := coeff_mk _ _

private theorem total_zero (k : ℚ) : constantCoeff (total k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_total, b_zero]
  simp [P]

private theorem total_succ (k : ℚ) (m : ℕ) :
    2 * ((m : ℚ) + 1) * coeff (m + 1) (total k) =
      (2 * m + 1) * (2 * m + k + 1) * coeff m (total k) := by
  simp only [coeff_total, P, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  linear_combination (2 * (P m).eval k * (k + (2 * m + 1))) * b_succ m

private noncomputable def L (V : Series) : Series := V + 2 * θ V

private theorem coeff_L (V : Series) (m : ℕ) :
    coeff m (L V) = (2 * (m : ℚ) + 1) * coeff m V := by
  unfold L
  rw [← map_ofNat C 2, map_add, coeff_C_mul, coeff_θ]
  ring

private noncomputable def rootSeries (k : ℚ) : Series := L (total k) * (total k)⁻¹

-- The logarithmic derivative linearizes the Riccati equation.
private theorem rootSeries_mul (k : ℚ) : rootSeries k * total k = L (total k) := by
  rw [rootSeries, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [total_zero]), mul_one]

private theorem rootSeries_zero (k : ℚ) : constantCoeff (rootSeries k) = 1 := by
  have hr := congrArg constantCoeff (rootSeries_mul k)
  simpa only [map_mul, total_zero, mul_one, L, θ, map_add,
    constantCoeff_X, zero_mul, add_zero, mul_zero] using hr

private theorem rootSeries_riccati (k : ℚ) : Riccati k (rootSeries k) := by
  let F := total k
  let G := rootSeries k
  have hGF : G * F = L F := rootSeries_mul k
  have hL : (G ^ 2 + 2 * θ G) * F = L (L F) := by
    rw [← hGF, L, θ_mul]
    have h := hGF
    unfold L at h
    linear_combination G * h
  have hlinear : X * (L (L F) + C (k : ℚ) * L F) = 2 * θ F := by
    apply PowerSeries.ext
    intro m
    cases m with
    | zero => simp [θ, coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      rw [coeff_succ_X_mul, ← map_ofNat C 2, coeff_C_mul, coeff_θ,
        map_add, coeff_L, coeff_C_mul, coeff_L]
      push_cast
      change _ * (_ * coeff m (total k)) + _ * (_ * coeff m (total k)) =
        _ * (_ * coeff (m + 1) (total k))
      linear_combination -(total_succ k m)
  change 2 * X * θ G + 1 + C (k : ℚ) * X * G - G + X * G ^ 2 = 0
  have hF : F ≠ 0 := by
    intro hz
    have := congrArg constantCoeff hz
    simp [F, total_zero] at this
  apply (mul_eq_zero.mp ?_).resolve_right hF
  have hdef : F + 2 * θ F = L F := rfl
  linear_combination X * hL + hlinear + (C k * X - 1) * hGF + hdef

private theorem A_coeff (m k : ℕ) : A258219 m k = coeff m (rootSeries k) := by
  simpa [pref, A258219] using
    pref_coeff k (rootSeries k) (rootSeries_zero k) (rootSeries_riccati k) m 0

private abbrev Poly := Polynomial ℚ

private noncomputable def f (m : ℕ) : Poly :=
  Polynomial.C (b m) * P m

private noncomputable def F : PowerSeries Poly := PowerSeries.mk f

private noncomputable def G : PowerSeries Poly :=
  PowerSeries.mk (fun m => Polynomial.C (2 * m + 1 : ℚ) * f m) *
    PowerSeries.invOfUnit F 1

private noncomputable def g (m : ℕ) : Poly := coeff m G

private theorem f_zero : f 0 = 1 := by simp [f, P, b_zero]

private theorem G_mul_F :
    G * F = PowerSeries.mk (fun m => Polynomial.C (2 * m + 1 : ℚ) * f m) := by
  have hF : constantCoeff F = (↑(1 : Polyˣ) : Poly) := by
    rw [← coeff_zero_eq_constantCoeff_apply, F, coeff_mk, f_zero, Units.val_one]
  rw [G, mul_assoc, PowerSeries.invOfUnit_mul _ _ hF, mul_one]

private theorem G_eval (k : ℚ) :
    PowerSeries.map (Polynomial.evalRingHom k) G = rootSeries k := by
  let e := Polynomial.evalRingHom k
  have hF : PowerSeries.map e F = total k := by
    apply PowerSeries.ext
    intro m
    rw [coeff_map e, F, coeff_mk, coeff_total]
    simp [e, f]
  have hL : PowerSeries.map e
      (PowerSeries.mk (fun m => Polynomial.C (2 * m + 1 : ℚ) * f m)) = L (total k) := by
    apply PowerSeries.ext
    intro m
    rw [coeff_map e, coeff_mk, coeff_L, coeff_total]
    simp [e, f]
  have h := congrArg (PowerSeries.map e) G_mul_F
  rw [map_mul, hF, hL, ← rootSeries_mul k] at h
  have hn : total k ≠ 0 := by
    intro hh
    have := congrArg constantCoeff hh
    simp [total_zero] at this
  exact mul_right_cancel₀ hn h

private theorem g_eval (k : ℚ) (m : ℕ) :
    (g m).eval k = coeff m (rootSeries k) := by
  rw [← G_eval k, coeff_map]
  rfl

private theorem g_zero : g 0 = 1 := by
  apply Polynomial.funext
  intro k
  rw [g_eval, coeff_zero_eq_constantCoeff_apply, rootSeries_zero, Polynomial.eval_one]

private theorem FG_coeff (m : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, g p.1 * f p.2) =
      Polynomial.C (2 * m + 1 : ℚ) * f m := by
  have h := congrArg (coeff m) G_mul_F
  simpa only [coeff_mul, F, coeff_mk, g] using h

private noncomputable def difference : Poly →ₗ[ℚ] Poly :=
  Polynomial.taylor 1 - LinearMap.id

-- The divided forward difference extracts the contribution using all n distinguished colors.
private noncomputable def D (n : ℕ) : Poly →ₗ[ℚ] ℚ :=
  (n.factorial : ℚ)⁻¹ • (Polynomial.leval 0).comp (difference ^ n)

private theorem difference_eval (p : Poly) (k : ℚ) :
    (difference p).eval k = p.eval (k + 1) - p.eval k := by
  simp [difference, Polynomial.taylor_eval]

private theorem difference_iter_eval (p : Poly) (n : ℕ) (k : ℚ) :
    ((difference ^ n) p).eval k = (fwdDiff (1 : ℚ))^[n] (fun x => p.eval x) k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, difference_eval, ih, ih,
      Function.iterate_succ_apply', fwdDiff]

private theorem D_eq_sum (n : ℕ) (p : Poly) :
    D n p = (∑ i ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n - i) * (n.choose i : ℚ) * p.eval (i : ℚ)) / (n.factorial : ℚ) := by
  change (n.factorial : ℚ)⁻¹ * ((difference ^ n) p).eval 0 = _
  rw [difference_iter_eval, fwdDiff_iter_eq_sum_shift]
  simp only [nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, div_eq_mul_inv]
  exact mul_comm _ _

private theorem D_g (n : ℕ) : D n (g (2 * n)) = a n := by
  simp only [D_eq_sum, a, A258220, g_eval, A_coeff]

private theorem D_P (m n : ℕ) :
    D n (P m) = (m.factorial : ℚ) * h m n / (n.factorial : ℚ) := by
  have hsum : S * (S - 1) ^ n = ∑ i ∈ Finset.range (n + 1),
      C ((-1 : ℚ) ^ (n - i) * (n.choose i : ℚ)) * S ^ (i + 1) := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_succ _ i]
    ring
  rw [D_eq_sum, h, hsum, map_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_C_mul, coeff_S_pow]
  field_simp

private theorem D_C_mul (n : ℕ) (c : ℚ) (p : Poly) :
    D n (Polynomial.C c * p) = c * D n p := by
  rw [← Polynomial.smul_eq_C_mul]
  exact (D n).map_smul c p

private theorem D_f (m n : ℕ) :
    D n (f m) = b m * (m.factorial : ℚ) * h m n / (n.factorial : ℚ) := by
  rw [f, D_C_mul, D_P]
  ring

private abbrev PolyLE (p q : Poly) := ∀ j, p.coeff j ≤ q.coeff j
private abbrev PolyNN (p : Poly) := PolyLE 0 p

private theorem nn_one : PolyNN (1 : Poly) := by
  intro j
  simp only [Polynomial.coeff_zero, Polynomial.coeff_one]
  split <;> norm_num

private theorem nn_X : PolyNN (Polynomial.X : Poly) := by
  intro j
  simp only [Polynomial.coeff_zero, Polynomial.coeff_X]
  split <;> norm_num

private theorem nn_C {c : ℚ} (hc : 0 ≤ c) : PolyNN (Polynomial.C c) := by
  intro j
  simp only [Polynomial.coeff_zero, Polynomial.coeff_C]
  split <;> simp [hc]

private theorem nn_add {p q : Poly} (hp : PolyNN p) (hq : PolyNN q) : PolyNN (p + q) := by
  intro j
  simp only [Polynomial.coeff_zero, Polynomial.coeff_add] at *
  exact add_nonneg (hp j) (hq j)

private theorem nn_mul {p q : Poly} (hp : PolyNN p) (hq : PolyNN q) : PolyNN (p * q) := by
  intro j
  simp only [Polynomial.coeff_zero, Polynomial.coeff_mul] at *
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i.1) (hq i.2)

private theorem nn_sum {ι : Type*} (s : Finset ι) (p : ι → Poly)
    (hp : ∀ i ∈ s, PolyNN (p i)) : PolyNN (∑ i ∈ s, p i) := by
  intro j
  simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at *
  exact Finset.sum_nonneg fun i hi => hp i hi j

private theorem ple_mul_right {p q t : Poly} (hpq : PolyLE p q) (ht : PolyNN t) :
    PolyLE (p * t) (q * t) := by
  intro j
  simp only [Polynomial.coeff_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpq i.1) (by simpa using ht i.2)

private theorem ple_mul_left {p q t : Poly} (hpq : PolyLE p q) (ht : PolyNN t) :
    PolyLE (t * p) (t * q) := by
  simpa only [mul_comm t] using ple_mul_right hpq ht

private theorem ple_add {p q s t : Poly} (hp : PolyLE p q) (hs : PolyLE s t) :
    PolyLE (p + s) (q + t) := by
  intro j
  simpa only [Polynomial.coeff_add] using add_le_add (hp j) (hs j)

private theorem ple_trans {p q t : Poly} (hp : PolyLE p q) (hq : PolyLE q t) : PolyLE p t :=
  fun j => (hp j).trans (hq j)

private theorem ple_of_sub {p q : Poly} : PolyLE p q ↔ PolyNN (q - p) := by
  simp only [PolyNN, PolyLE, Polynomial.coeff_zero, Polynomial.coeff_sub, sub_nonneg]

private theorem P_nn (m : ℕ) : PolyNN (P m) := by
  induction m with
  | zero => exact nn_one
  | succ m ih => exact nn_mul (nn_add nn_X (nn_C (by positivity))) ih

private theorem f_nn (m : ℕ) : PolyNN (f m) :=
  nn_mul (nn_C (b_pos m).le) (P_nn m)

private theorem g_succ (m : ℕ) : g (m + 1) = (Polynomial.C (2 * m : ℚ) + Polynomial.X) * g m +
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, g p.1 * g p.2 := by
  apply Polynomial.funext
  intro k
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_finsetSum, g_eval]
  have hr := congrArg (coeff (m + 1)) (rootSeries_riccati k)
  have he : 2 * X * θ (rootSeries k) = X * (C 2 * θ (rootSeries k)) := by
    rw [map_ofNat C 2]
    ring
  change coeff (m + 1) (2 * X * θ (rootSeries k) + 1 +
    C k * X * rootSeries k - rootSeries k + X * rootSeries k ^ 2) = coeff (m + 1) 0 at hr
  rw [he, show C k * X * rootSeries k = X * (C k * rootSeries k) by ring] at hr
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_one, Nat.add_one_ne_zero, if_false,
    coeff_C_mul, coeff_θ, map_zero, add_zero] at hr
  rw [pow_two, coeff_mul] at hr
  linear_combination -hr

private theorem g_nn (m : ℕ) : PolyNN (g m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [g_zero]; exact nn_one
    | succ m =>
      rw [g_succ]
      apply nn_add (nn_mul (nn_add (nn_C (by positivity)) nn_X) (ih m (by omega)))
      apply nn_sum
      intro ⟨i, j⟩ hij
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      exact nn_mul (ih i (by omega)) (ih j (by omega))

private theorem difference_sub_derivative_nn {p : Poly} (hp : PolyNN p) :
    PolyNN (difference p - p.derivative) := by
  let M := difference - (Polynomial.derivative : Poly →ₗ[ℚ] Poly)
  change PolyNN (M p)
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  apply nn_sum
  intro i hi
  rw [← Polynomial.smul_eq_C_mul, map_smul]
  intro j
  simp only [Polynomial.coeff_zero, Polynomial.coeff_smul, smul_eq_mul]
  apply mul_nonneg (by simpa using hp i)
  change 0 ≤ (difference ((Polynomial.X : Poly) ^ i) - ((Polynomial.X : Poly) ^ i).derivative).coeff j
  simp only [difference, LinearMap.sub_apply, LinearMap.id_apply, Polynomial.coeff_sub,
    Polynomial.taylor_X_pow, Polynomial.C_1, Polynomial.coeff_X_add_one_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_derivative]
  by_cases hij : j = i
  · subst j
    simp
  · by_cases hs : j + 1 = i
    · subst i
      rw [if_neg hij, if_pos rfl, Nat.choose_succ_self_right]
      push_cast
      ring_nf
      exact le_rfl
    · simp [hij, hs]

private theorem derivative_nn {p : Poly} (hp : PolyNN p) : PolyNN p.derivative := by
  intro j
  rw [Polynomial.coeff_zero, Polynomial.coeff_derivative]
  exact mul_nonneg (by simpa using hp (j + 1)) (by positivity)

private theorem difference_nn {p : Poly} (hp : PolyNN p) : PolyNN (difference p) :=
  ple_trans (derivative_nn hp) (ple_of_sub.mpr (difference_sub_derivative_nn hp))

private theorem difference_succ (n : ℕ) (p : Poly) :
    (difference ^ (n + 1)) p = difference ((difference ^ n) p) := by
  rw [pow_succ', Module.End.mul_apply]

private theorem D_nonneg (n : ℕ) {p : Poly} (hp : PolyNN p) : 0 ≤ D n p := by
  have hh : PolyNN ((difference ^ n) p) := by
    induction n with
    | zero => exact hp
    | succ n ih => rw [difference_succ]; exact difference_nn ih
  change 0 ≤ (n.factorial : ℚ)⁻¹ * ((difference ^ n) p).eval 0
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact mul_nonneg (by positivity) (by simpa using hh 0)

private theorem D_le (n : ℕ) {p q : Poly} (hp : PolyLE p q) : D n p ≤ D n q := by
  have h := D_nonneg n (ple_of_sub.mp hp)
  simpa only [map_sub, sub_nonneg] using h

private theorem D_derivative_le (n : ℕ) {p : Poly} (hp : PolyNN p) :
    D n p.derivative ≤ (n + 1 : ℚ) * D (n + 1) p := by
  calc
    _ ≤ D n (difference p) := D_le n (ple_of_sub.mpr (difference_sub_derivative_nn hp))
    _ = _ := by
      change (n.factorial : ℚ)⁻¹ * ((difference ^ n) (difference p)).eval 0 =
        (n + 1 : ℚ) * ((↑(n + 1).factorial : ℚ)⁻¹ * ((difference ^ (n + 1)) p).eval 0)
      rw [show (difference ^ n) (difference p) = (difference ^ (n + 1)) p by
        rw [pow_succ, Module.End.mul_apply]]
      rw [Nat.factorial_succ]
      push_cast
      field_simp

private theorem difference_X_mul (p : Poly) : difference (Polynomial.X * p) =
    Polynomial.X * difference p + (difference p + p) := by
  simp only [difference, LinearMap.sub_apply, LinearMap.id_apply, Polynomial.taylor_mul,
    Polynomial.taylor_X, Polynomial.C_1]
  ring

private theorem difference_pow_X_mul (n : ℕ) (p : Poly) :
    (difference ^ (n + 1)) (Polynomial.X * p) = Polynomial.X * (difference ^ (n + 1)) p +
      Polynomial.C (n + 1 : ℚ) * ((difference ^ (n + 1)) p + (difference ^ n) p) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_one, pow_zero, Module.End.one_apply,
      Polynomial.C_1, one_mul, difference_X_mul]
  | succ n ih =>
    rw [difference_succ (n + 1) (Polynomial.X * p), ih, map_add, difference_X_mul, ← Polynomial.smul_eq_C_mul,
      map_smul, map_add, ← difference_succ, ← difference_succ]
    simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, Polynomial.C_1]
    ring

private theorem D_X_mul (n : ℕ) (p : Poly) :
    D (n + 1) (Polynomial.X * p) = (n + 1 : ℚ) * D (n + 1) p + D n p := by
  change (↑(n + 1).factorial : ℚ)⁻¹ * ((difference ^ (n + 1)) (Polynomial.X * p)).eval 0 =
    (n + 1 : ℚ) * ((↑(n + 1).factorial : ℚ)⁻¹ * ((difference ^ (n + 1)) p).eval 0) +
      (n.factorial : ℚ)⁻¹ * ((difference ^ n) p).eval 0
  rw [difference_pow_X_mul, Nat.factorial_succ]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    zero_mul, zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  field_simp

private theorem D_zero_X_mul (p : Poly) : D 0 (Polynomial.X * p) = 0 := by
  change (↑(0 : ℕ).factorial : ℚ)⁻¹ * (Polynomial.X * p).eval 0 = _
  simp

private theorem D_X_pow_self (n : ℕ) : D n ((Polynomial.X : Poly) ^ n) = 1 := by
  change (n.factorial : ℚ)⁻¹ * ((difference ^ n) ((Polynomial.X : Poly) ^ n)).eval 0 = _
  rw [difference_iter_eval]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, fwdDiff_iter_eq_factorial]
  exact inv_mul_cancel₀ (by positivity)

private theorem X_pow_le_P (n m : ℕ) (hnm : n ≤ m) : PolyLE (Polynomial.X ^ n) (P m) := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp only [P, pow_zero]
    exact fun _ => le_rfl
  | succ m ih =>
    rw [P]
    cases n with
    | zero =>
      have hC : PolyLE 1 (Polynomial.C (2 * (m : ℚ) + 1)) := by
        intro j
        simp only [Polynomial.coeff_one, Polynomial.coeff_C]
        split <;> simp
      have hp := ple_mul_right hC (P_nn m)
      simp only [one_mul] at hp
      apply ple_trans (ih 0 (by omega))
      rw [add_mul]
      have ht := ple_add (nn_mul nn_X (P_nn m))
        (fun j => le_rfl : PolyLE (Polynomial.C (2 * (m : ℚ) + 1) * P m) _)
      exact ple_trans hp (by simpa only [zero_add] using ht)
    | succ n =>
      rw [pow_succ', add_mul]
      have ht := ple_add (fun j => le_rfl : PolyLE (Polynomial.X * P m) _)
        (nn_mul (nn_C (by positivity : 0 ≤ 2 * (m : ℚ) + 1)) (P_nn m))
      exact ple_trans (ple_mul_left (ih n (by omega)) nn_X) (by simpa only [add_zero] using ht)

private noncomputable def r : ℝ := (23 - Real.sqrt 17) / 64

private noncomputable def ratio (n : ℕ) : ℝ :=
  (D n (g (2 * n)) : ℝ) / (4 * (n : ℝ) * (D n (f (2 * n)) : ℝ))

private theorem diagonal_pos (n : ℕ) : 0 < D n (f (2 * n)) := by
  rw [f, D_C_mul]
  have he := D_le n (X_pow_le_P n (2 * n) (by omega))
  rw [D_X_pow_self] at he
  exact mul_pos (b_pos _) (by linarith)

private theorem S_square : (1 - 2 * X) * S ^ 2 = 1 := by
  apply PowerSeries.derivative.ext (R := ℚ)
  · have hs : derivative ℚ (1 - 2 * X : Series) = -2 := by
      rw [← map_ofNat C 2, map_sub, derivative_one, Derivation.leibniz, derivative_X,
        derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, add_zero, zero_sub]
    rw [Derivation.leibniz, hs, derivative_one, derivative_pow]
    simp only [smul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    linear_combination 2 * S * S_ode
  · simp [S_zero]

private noncomputable def I (j : ℕ) : Series := (invOneSubPow ℚ j).val

private theorem I_add (j k : ℕ) : I (j + k) = I j * I k := by
  exact congrArg Units.val (invOneSubPow_add ℚ j k)

private theorem I_cancel (j : ℕ) : (1 - X) ^ j * I j = 1 := by
  simpa only [I, ← invOneSubPow_inv_eq_one_sub_pow] using (invOneSubPow ℚ j).inv_val

private theorem I_coeff (j l : ℕ) :
    coeff l (I (j + 1)) = ((j + l).choose l : ℚ) := by
  rw [I, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.choose_symm_add]

private noncomputable def A : Series := 1 - C (1 / 2 : ℚ) * X

private noncomputable def U : Series := X * A

private theorem U_subst : PowerSeries.HasSubst U :=
  .of_constantCoeff_zero' (by simp [U])

private noncomputable def J (j : ℕ) : Series := rescale (1 / 2 : ℚ) (I j)

private theorem J_coeff (j l : ℕ) :
    coeff l (J (j + 1)) = ((j + l).choose l : ℚ) / 2 ^ l := by
  rw [J, coeff_rescale, I_coeff, one_div, inv_pow, div_eq_mul_inv]
  ring

private theorem A_J (j k : ℕ) : A ^ j * J (k + j) = J k := by
  have hr := congrArg (rescale (1 / 2 : ℚ))
    (one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ k j)
  have he : rescale (1 / 2 : ℚ) (1 - X : Series) = A := by
    rw [A, map_sub, map_one, rescale_X]
  simpa only [J, I, map_mul, map_pow, he] using hr

private theorem S_subst : PowerSeries.subst U S = I 1 := by
  let e : Series →ₐ[ℚ] Series := PowerSeries.substAlgHom U_subst
  have hr := congrArg e S_square
  have hU : e X = U := PowerSeries.substAlgHom_X U_subst
  have hA : 1 - 2 * U = (1 - X) ^ 2 := by
    simp only [U, A]
    have hhalf : C (1 / 2 : ℚ) * 2 = (1 : Series) := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    linear_combination X ^ 2 * hhalf
  simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, hU, hA, ← mul_pow] at hr
  have hfac : ((1 - X) * e S - 1) * ((1 - X) * e S + 1) = 0 := by
    linear_combination hr
  have hz : (1 - X) * e S = 1 := by
    have hne : (1 - X) * e S + 1 ≠ 0 := by
      intro h
      have hh := congrArg constantCoeff h
      have ht : constantCoeff (e S) = 1 := by
        change MvPowerSeries.constantCoeff (e S) = _
        rw [coe_substAlgHom, constantCoeff_subst U_subst]
        have hU0 : MvPowerSeries.constantCoeff U = 0 := by
          change constantCoeff U = 0
          simp [U]
        rw [finsum_eq_single _ 0]
        · simp [S_zero, coeff_zero_eq_constantCoeff_apply]
        · intro i hi
          simp [hU0, zero_pow hi]
      simp [ht] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  have hI : (1 - X) * I 1 = 1 := by simpa only [pow_one] using I_cancel 1
  rw [← coe_substAlgHom U_subst]
  change e S = I 1
  apply mul_left_cancel₀ _ (hz.trans hI.symm)
  intro h
  have hh := congrArg (constantCoeff (R := ℚ)) h
  simp at hh

private theorem coeff_J_residue (d : ℕ) :
    coeff d ((1 - X) * J (d + 1)) = if d = 0 then 1 else 0 := by
  rw [sub_mul, one_mul, map_sub]
  cases d with
  | zero =>
    rw [J_coeff, coeff_zero_eq_constantCoeff_apply _]
    simp
  | succ d =>
    rw [coeff_succ_X_mul, J_coeff, J_coeff, if_neg (by omega : d + 1 ≠ 0)]
    rw [show (d + 1 + (d + 1) : ℕ) = (d + d + 1) + 1 by omega, Nat.choose_succ_succ,
      show (d + 1 + d : ℕ) = 2 * d + 1 by omega,
      show (d + d + 1 : ℕ) = 2 * d + 1 by omega, ← Nat.choose_symm_half]
    push_cast
    rw [pow_succ]
    field_simp
    ring

-- Under x = u(1 - u/2), the coefficient functional acquires the factor
-- (1 - u)(1 - u/2)^(-(m + 1)).
private theorem coeff_subst_residue (V : Series) (m : ℕ) :
    coeff m ((1 - X) * J (m + 1) * PowerSeries.subst U V) = coeff m V := by
  let e : Series →ₐ[ℚ] Series := PowerSeries.substAlgHom U_subst
  let T : Series →ₗ[ℚ] ℚ :=
    (coeff m).comp ((LinearMap.mulLeft ℚ ((1 - X) * J (m + 1))).comp e.toLinearMap)
  rw [← coe_substAlgHom U_subst]
  change T V = coeff m V
  have htr := eq_X_pow_mul_shift_add_trunc (m + 1) V
  rw [htr, map_add, map_add]
  have hz (W : Series) : T (X ^ (m + 1) * W) = 0 := by
    change coeff m ((1 - X) * J (m + 1) * e (X ^ (m + 1) * W)) = 0
    rw [map_mul e, map_pow e, show e X = U from substAlgHom_X U_subst, U, mul_pow]
    rw [show (1 - X) * J (m + 1) * (X ^ (m + 1) * A ^ (m + 1) * e W) =
      X ^ (m + 1) * ((1 - X) * J (m + 1) * A ^ (m + 1) * e W) by ring]
    rw [coeff_X_pow_mul', if_neg (by omega)]
  rw [hz, coeff_X_pow_mul', if_neg (by omega), zero_add, zero_add]
  rw [trunc_apply]
  change T (Polynomial.coeToPowerSeries.ringHom
      (∑ j ∈ Finset.Ico 0 (m + 1), Polynomial.monomial j (coeff j V))) =
    coeff m (Polynomial.coeToPowerSeries.ringHom
      (∑ j ∈ Finset.Ico 0 (m + 1), Polynomial.monomial j (coeff j V)))
  simp only [map_sum, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
  let c := coeff j V
  rw [PowerSeries.monomial_eq_C_mul_X_pow]
  change coeff m ((1 - X) * J (m + 1) * e (C c * X ^ j)) = _
  rw [map_mul e, map_pow e, show e X = U from substAlgHom_X U_subst,
    show e (C c) = C c from e.commutes c,
    U, mul_pow]
  rw [show (1 - X) * J (m + 1) * (C c * (X ^ j * A ^ j)) =
    C c * (X ^ j * ((1 - X) * (A ^ j * J (m + 1)))) by ring]
  rw [show A ^ j * J (m + 1) = J (m - j + 1) by
    rw [← A_J j (m - j + 1)]
    congr 2
    omega]
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos hjm, coeff_J_residue, coeff_C_mul, coeff_X_pow]
  by_cases h : m = j
  · simp [h, c]
  · simp [h, show m - j ≠ 0 by omega]

private theorem I_one_sub : I 1 - 1 = X * I 1 := by
  have h := I_cancel 1
  rw [pow_one] at h
  linear_combination h

private theorem I_one_pow (n : ℕ) : I 1 ^ n = I n := by
  induction n with
  | zero => simp [I, invOneSubPow_zero]
  | succ n ih => rw [I_add, pow_succ, ih]

private theorem h_lagrange (m n : ℕ) :
    h m n = coeff m (X ^ n * (J (m + 1) * I n)) := by
  have hone : PowerSeries.subst U (1 : Series) = 1 := by
    rw [← coe_substAlgHom U_subst, map_one]
  rw [h, ← coeff_subst_residue _ m, subst_mul U_subst, subst_pow U_subst,
    subst_sub U_subst, S_subst, hone, I_one_sub, mul_pow, I_one_pow]
  congr 1
  have hI : (1 - X) * I 1 = 1 := by simpa only [pow_one] using I_cancel 1
  linear_combination J (m + 1) * X ^ n * I n * hI

private noncomputable def W (m n l : ℕ) : ℝ :=
  ((m + l).choose l : ℝ) / 2 ^ l * ((m - l - 1).choose (n - 1) : ℝ)

private theorem h_sum (m n : ℕ) (hn : 0 < n) (hm : n ≤ m) :
    (h m n : ℝ) = ∑ l ∈ Finset.range (m - n + 1), W m n l := by
  rw [h_lagrange, coeff_X_pow_mul', if_pos hm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (J (m + 1)) * coeff j (I n))]
  push_cast
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l ≤ m - n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hI : coeff (m - n - l) (I n) = ((m - l - 1).choose (n - 1) : ℚ) := by
    rw [← Nat.sub_one_add_one_eq_of_pos hn, I_coeff, ← Nat.choose_symm_add]
    congr 2; omega
  rw [J_coeff, hI, W]
  push_cast
  rfl

private theorem D_linear (n : ℕ) (c : ℚ) (p : Poly) :
    D (n + 1) ((Polynomial.X + Polynomial.C c) * p) = (n + 1 + c : ℚ) * D (n + 1) p + D n p := by
  rw [add_mul, map_add, D_X_mul, D_C_mul]
  ring

private theorem linear_le {a b : ℚ} (h : a ≤ b) :
    PolyLE (Polynomial.X + Polynomial.C a) (Polynomial.X + Polynomial.C b) := by
  intro j
  simp only [Polynomial.coeff_add, Polynomial.coeff_C]
  split <;> linarith

private theorem b_factor (n : ℕ) :
    b (n + 1) = ((n : ℚ) + 1 / 2) / ((n : ℚ) + 1) * b n := by
  have h := b_succ n
  field_simp
  linear_combination 2 * h

private theorem b_mul_le (i j : ℕ) : b i * b j ≤ b (i + j) := by
  induction i with
  | zero => simp [b_zero]
  | succ i ih =>
    rw [show i + 1 + j = i + j + 1 by omega, b_factor, b_factor, mul_assoc]
    apply mul_le_mul _ ih (mul_nonneg (b_pos i).le (b_pos j).le) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith

private theorem P_mul_le (i j : ℕ) : PolyLE (P i * P j) (P (i + j)) := by
  induction i with
  | zero =>
    simp only [P, one_mul, zero_add]
    exact fun _ => le_rfl
  | succ i ih =>
    rw [P, mul_assoc, show i + 1 + j = i + j + 1 by omega, P]
    exact ple_trans (ple_mul_left ih (nn_add nn_X (nn_C (by positivity))))
      (ple_mul_right (linear_le (by push_cast; linarith [Nat.cast_nonneg (α := ℚ) j]))
        (P_nn _))

private theorem f_mul_le (i j : ℕ) : PolyLE (f i * f j) (f (i + j)) := by
  unfold f
  rw [show Polynomial.C (b i) * P i * (Polynomial.C (b j) * P j) = Polynomial.C (b i * b j) * (P i * P j) by
    rw [map_mul]; ring]
  apply ple_trans (ple_mul_left (P_mul_le i j) (nn_C (by have := b_pos i; have := b_pos j; positivity)))
  intro l
  simp only [Polynomial.coeff_C_mul]
  exact mul_le_mul_of_nonneg_right (b_mul_le i j)
    (by simpa using P_nn (i + j) l)

private noncomputable def prodLinear (xs : List ℚ) : Poly :=
  (xs.map (fun x => Polynomial.X + Polynomial.C x)).prod

private theorem prodLinear_cons (a : ℚ) (xs : List ℚ) :
    prodLinear (a :: xs) = (Polynomial.X + Polynomial.C a) * prodLinear xs := rfl

private theorem prodLinear_append (xs ys : List ℚ) :
    prodLinear (xs ++ ys) = prodLinear xs * prodLinear ys := by
  simp [prodLinear]

private theorem prodLinear_nn (xs : List ℚ) (h : ∀ a ∈ xs, 0 ≤ a) :
    PolyNN (prodLinear xs) := by
  induction xs with
  | nil => exact nn_one
  | cons a xs ih =>
    exact nn_mul (nn_add nn_X (nn_C (h a (by simp)))) (ih (by
      intro b hb
      exact h b (by simp [hb])))

private theorem prodLinear_derivative (xs : List ℚ) (B : ℚ)
    (h : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ B) :
    PolyLE (Polynomial.C (xs.length : ℚ) * prodLinear xs)
      ((Polynomial.X + Polynomial.C B) * (prodLinear xs).derivative) := by
  induction xs with
  | nil =>
    simp [prodLinear]
    exact fun _ => le_rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have htail : ∀ b ∈ xs, 0 ≤ b ∧ b ≤ B := by
      intro b hb
      exact h b (by simp [hb])
    have h₁ := ple_mul_right (linear_le ha.2) (prodLinear_nn xs fun b hb => (htail b hb).1)
    have h₂ := ple_mul_left (ih htail) (nn_add nn_X (nn_C ha.1))
    have he := ple_add h₁ h₂
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, map_add, map_one, prodLinear_cons,
      Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, one_mul, add_mul, mul_add] at *
    convert he using 1 <;> ring

private theorem replace_factor (n : ℕ) (xs : List ℚ) (a b : ℚ)
    (hlen : xs.length = 2 * (n + 2) - 1)
    (hxs : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 4 * (n + 2 : ℚ))
    (hb : b ≤ 4 * (n + 2 : ℚ)) (hab : 2 * (n + 2 : ℚ) ≤ b - a) :
    D (n + 2) (prodLinear (a :: xs)) ≤
      (4 / 5 : ℚ) * D (n + 2) (prodLinear (b :: xs)) := by
  let Q := prodLinear xs
  have hQ : PolyNN Q := prodLinear_nn xs fun x hx => (hxs x hx).1
  have hlen' : (xs.length : ℚ) = 2 * (n + 2 : ℚ) - 1 := by
    rw [hlen, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hd := D_le (n + 1) (prodLinear_derivative xs (4 * (n + 2 : ℚ)) hxs)
  rw [D_C_mul, D_linear, hlen'] at hd
  change (2 * (n + 2 : ℚ) - 1) * D (n + 1) Q ≤
    (n + 1 + 4 * (n + 2) : ℚ) * D (n + 1) Q.derivative + D n Q.derivative at hd
  have h₁ := mul_le_mul_of_nonneg_left (D_derivative_le (n + 1) hQ)
    (by positivity : 0 ≤ (n + 1 + 4 * (n + 2) : ℚ))
  push_cast at h₁
  have h₂ := D_derivative_le n hQ
  have h₃ : (n + 2 : ℚ) * D (n + 1) Q ≤
      (n + 2 : ℚ) * ((5 * (n + 2) - 1) * D (n + 2) Q) := by
    linarith [add_le_add h₁ h₂]
  have hprev : D (n + 1) Q ≤ (5 * (n + 2) - 1) * D (n + 2) Q :=
    le_of_mul_le_mul_left h₃ (by positivity)
  have h₀ := D_nonneg (n + 2) hQ
  rw [prodLinear_cons, prodLinear_cons, D_linear (n + 1), D_linear (n + 1)]
  push_cast
  change (n + 1 + 1 + a : ℚ) * D (n + 2) Q + D (n + 1) Q ≤
    (4 / 5 : ℚ) * ((n + 1 + 1 + b : ℚ) * D (n + 2) Q + D (n + 1) Q)
  have h₄ := mul_le_mul_of_nonneg_right hb h₀
  have h₅ := mul_le_mul_of_nonneg_right hab h₀
  linarith

-- Merging two blocks shifts the linear factors of the smaller block.
private theorem replace_shift (n j : ℕ) (ts : List ℕ) (zs : List ℚ)
    (hj : n + 2 ≤ j) (ht : ∀ t ∈ ts, j + t < 2 * (n + 2))
    (hzs : ∀ z ∈ zs, 0 ≤ z ∧ z ≤ 4 * (n + 2 : ℚ))
    (hlen : ts.length + zs.length = 2 * (n + 2)) :
    D (n + 2) (prodLinear (ts.map (fun t : ℕ => 2 * (t : ℚ) + 1) ++ zs)) ≤
      (4 / 5 : ℚ) ^ ts.length *
        D (n + 2) (prodLinear (ts.map (fun t : ℕ => 2 * ((j : ℚ) + t) + 1) ++ zs)) := by
  induction ts generalizing zs with
  | nil => simp
  | cons t ts ih =>
    let a : ℚ := 2 * (t : ℚ) + 1
    let b' : ℚ := 2 * ((j : ℚ) + t) + 1
    let ys := ts.map (fun t : ℕ => 2 * (t : ℚ) + 1)
    let ys' := ts.map (fun t : ℕ => 2 * ((j : ℚ) + t) + 1)
    have htb : ∀ u ∈ t :: ts, 2 * ((j : ℚ) + (u : ℚ)) + 1 ≤ 4 * (n + 2 : ℚ) := by
      intro u hu
      have hu' : (j : ℚ) + u + 1 ≤ 2 * (n + 2 : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt (ht u hu)
      linarith
    have hb' : b' ≤ 4 * (n + 2 : ℚ) := htb t (by simp)
    have hj' : (n + 2 : ℚ) ≤ j := by exact_mod_cast hj
    have hrep := replace_factor n (ys ++ zs) a b'
      (by dsimp [ys]; simp only [List.length_append, List.length_map, List.length_cons] at *; omega)
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          exact ⟨by positivity, by linarith [htb u (by simp [hu]), Nat.cast_nonneg (α := ℚ) j]⟩
        · exact hzs x hx)
      hb' (by dsimp [b', a]; linarith)
    have htail := ih (b' :: zs) (fun u hu => ht u (by simp [hu]))
      (by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨by dsimp [b']; positivity, hb'⟩
        · exact hzs _ hu) (by simp only [List.length_cons] at *; omega)
    change D (n + 2) (prodLinear (a :: (ys ++ zs))) ≤
      (4 / 5 : ℚ) ^ (ts.length + 1) * D (n + 2) (prodLinear (b' :: (ys' ++ zs)))
    apply hrep.trans
    rw [pow_succ', mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hcomm (ys : List ℚ) :
        prodLinear (b' :: (ys ++ zs)) = prodLinear (ys ++ b' :: zs) := by
      simp only [prodLinear_append, prodLinear_cons]
      ring
    rw [hcomm ys, hcomm ys']
    exact htail

private theorem P_prod (m : ℕ) :
    P m = prodLinear ((List.range m).map (fun i : ℕ => 2 * (i : ℚ) + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [P, List.range_succ, List.map_append, prodLinear_append, ← ih]
    simp only [List.map_cons, List.map_nil, prodLinear_cons]
    change _ = P m * ((Polynomial.X + Polynomial.C (2 * (m : ℚ) + 1)) * 1)
    ring

private theorem P_prod_add (j i : ℕ) :
    P (j + i) = prodLinear ((List.range i).map (fun t : ℕ => 2 * ((j : ℚ) + t) + 1)) * P j := by
  induction i with
  | zero => simp [prodLinear]
  | succ i ih =>
    rw [show j + (i + 1) = (j + i) + 1 by omega, P, ih, List.range_succ, List.map_append,
      prodLinear_append]
    simp only [List.map_cons, List.map_nil, prodLinear_cons]
    push_cast
    change _ = _ * ((Polynomial.X + Polynomial.C (2 * ((j : ℚ) + i) + 1)) * 1) * P j
    ring

private theorem small_factor_bound (n i j : ℕ) (hm : i + j = 2 * (n + 2)) (hij : i ≤ j) :
    D (n + 2) (f i * f j) ≤ (4 / 5 : ℚ) ^ i * D (n + 2) (f (i + j)) := by
  have hs := replace_shift n j (List.range i) ((List.range j).map (fun t : ℕ => 2 * (t : ℚ) + 1))
    (by omega)
    (fun t ht => by have := List.mem_range.mp ht; omega)
    (by
      intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      have ht' : (t : ℚ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt (List.mem_range.mp ht)
      have hj' : (j : ℚ) ≤ 2 * (n + 2 : ℚ) := by exact_mod_cast (by omega : j ≤ 2 * (n + 2))
      constructor <;> linarith [Nat.cast_nonneg (α := ℚ) t])
    (by simpa using hm)
  rw [List.length_range, prodLinear_append, prodLinear_append, ← P_prod, ← P_prod,
    ← P_prod_add, Nat.add_comm j i] at hs
  simp only [f, show Polynomial.C (b i) * P i * (Polynomial.C (b j) * P j) =
    Polynomial.C (b i * b j) * (P i * P j) by rw [map_mul]; ring, D_C_mul]
  calc
    _ ≤ b i * b j * ((4 / 5 : ℚ) ^ i * D (n + 2) (P (i + j))) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (b_pos i).le (b_pos j).le)
    _ ≤ _ := by
      rw [mul_left_comm ((4 / 5 : ℚ) ^ i)]
      exact mul_le_mul_of_nonneg_right (b_mul_le i j)
        (mul_nonneg (by positivity) (D_nonneg _ (P_nn _)))

private theorem split_factor_bound (n i j : ℕ) (hn : 2 ≤ n) (hm : i + j = 2 * n) :
    D n (f i * f j) ≤ (4 / 5 : ℚ) ^ min i j * D n (f (2 * n)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 n] at *
  rcases le_total i j with hij | hij
  · simpa only [hm, min_eq_left hij] using small_factor_bound n i j hm hij
  · rw [mul_comm (f i), min_eq_right hij]
    have hm' : j + i = 2 * (n + 2) := by omega
    simpa only [hm'] using small_factor_bound n j i hm' hij

private noncomputable def τ : ℝ := (5 - Real.sqrt 17) / 2

private theorem τ_bounds : 0 < τ ∧ τ < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  have ht := Real.sqrt_nonneg 17
  unfold τ
  constructor <;> nlinarith

private theorem τ_eq : τ ^ 2 - 5 * τ + 2 = 0 := by
  unfold τ
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)

private theorem r_bounds : 1 / 4 < r ∧ r < 1 / 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  have h := Real.sqrt_nonneg 17
  unfold r
  constructor <;> nlinarith

private theorem r_τ : r * (4 - τ ^ 2) = 2 * (1 - τ) := by
  have he : r = (9 + τ) / 32 := by unfold r τ; ring
  rw [he]
  linear_combination (-(τ + 14) / 32) * τ_eq

private theorem W_nn (m n l : ℕ) : 0 ≤ W m n l := by unfold W; positivity

private theorem h_pos (m n : ℕ) (hn : 0 < n) (hm : n ≤ m) : 0 < (h m n : ℝ) := by
  rw [h_sum m n hn hm]
  apply Finset.sum_pos' (fun l _ => W_nn m n l)
  use 0, Finset.mem_range.mpr (by omega)
  unfold W
  have h : (0 : ℝ) < ((m - 0 - 1).choose (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ m - 0 - 1)
  simpa using h

private noncomputable def μ (m n l : ℕ) : ℝ := W m n l / (h m n : ℝ)

private theorem μ_nn (m n l : ℕ) (hn : 0 < n) (hm : n ≤ m) : 0 ≤ μ m n l :=
  div_nonneg (W_nn m n l) (h_pos m n hn hm).le

private theorem sum_μ (m n : ℕ) (hn : 0 < n) (hm : n ≤ m) :
    (∑ l ∈ Finset.range (m - n + 1), μ m n l) = 1 := by
  simp only [μ]
  rw [← Finset.sum_div, ← h_sum m n hn hm, div_self (h_pos m n hn hm).ne']

private theorem W_step (m n l : ℕ) (hn : 2 ≤ n) (hl : l < m - n) :
    ((m : ℝ) - n - l) * (m + l + 1) * W m n l =
      2 * ((l : ℝ) + 1) * (m - (l + 1)) * W m n (l + 1) := by
  have h₁ : ((m : ℝ) + l + 1) * ((m + l).choose l : ℝ) =
      ((m + (l + 1)).choose (l + 1) : ℝ) * (l + 1) := by
    exact_mod_cast (by
      simpa only [Nat.add_assoc] using Nat.add_one_mul_choose_eq (m + l) l)
  have h₂ : ((m : ℝ) - l - 1) * ((m - (l + 1) - 1).choose (n - 1) : ℝ) =
      ((m - l - 1).choose (n - 1) : ℝ) * (m - n - l) := by
    have he := Nat.choose_mul_succ_eq (m - (l + 1) - 1) (n - 1)
    rw [show m - (l + 1) - 1 + 1 = m - l - 1 by omega,
      show m - l - 1 - (n - 1) = m - n - l by omega] at he
    have hc : ((m - l - 1 : ℕ) : ℝ) = (m : ℝ) - l - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    have hd : ((m - n - l : ℕ) : ℝ) = (m : ℝ) - n - l := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [← hc, ← hd, mul_comm ((m - l - 1 : ℕ) : ℝ)]
    exact_mod_cast he
  unfold W
  rw [pow_succ]
  field_simp
  linear_combination
    ((m - l - 1).choose (n - 1) : ℝ) * ((m : ℝ) - n - l) * h₁ -
    ((m + (l + 1)).choose (l + 1) : ℝ) * ((l : ℝ) + 1) * h₂

private theorem W_prev (m n l : ℕ) (hn : 2 ≤ n) (hl : l ≤ m - n) (hm : n < m) :
    ((m : ℝ) - l - 1) * (m + l) * W (m - 1) n l =
      ((m : ℝ) - n - l) * m * W m n l := by
  have h₁ : ((m : ℝ) + l) * (((m - 1 + l).choose l : ℕ) : ℝ) =
      ((m + l).choose l : ℝ) * m := by
    have he := Nat.choose_mul_succ_eq (m - 1 + l) l
    rw [show m - 1 + l + 1 = m + l by omega, Nat.add_sub_cancel] at he
    exact_mod_cast (mul_comm _ _).trans he
  have h₂ : ((m : ℝ) - l - 1) * (((m - 1 - l - 1).choose (n - 1) : ℕ) : ℝ) =
      ((m - l - 1).choose (n - 1) : ℝ) * (m - n - l) := by
    have he := Nat.choose_mul_succ_eq (m - 1 - l - 1) (n - 1)
    rw [show m - 1 - l - 1 + 1 = m - l - 1 by omega,
      show m - l - 1 - (n - 1) = m - n - l by omega] at he
    have hc : ((m - l - 1 : ℕ) : ℝ) = (m : ℝ) - l - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    have hd : ((m - n - l : ℕ) : ℝ) = (m : ℝ) - n - l := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [← hc, ← hd, mul_comm ((m - l - 1 : ℕ) : ℝ)]
    exact_mod_cast he
  unfold W
  field_simp
  linear_combination
    ((m : ℝ) - l - 1) * ((m - 1 - l - 1).choose (n - 1) : ℝ) * h₁ +
      (m : ℝ) * ((m + l).choose l : ℝ) * h₂

private theorem W_moment (m n : ℕ) (hn : 2 ≤ n) (hm : n < m) (t : ℝ) :
    (∑ l ∈ Finset.range (m - n + 1), μ m n l *
      (((m : ℝ) - n - l) * (m + l + 1) - 2 * l * (m - l)) * (l - t)) =
      -(∑ l ∈ Finset.range (m - n + 1), μ m n l * (2 * l * (m - l))) := by
  let k := m - n
  let a' (l : ℕ) := μ m n l * (((m : ℝ) - n - l) * (m + l + 1))
  let b' (l : ℕ) := μ m n l * (2 * (l : ℝ) * (m - l))
  have hab (l : ℕ) (hl : l < k) : a' l = b' (l + 1) := by
    dsimp [a', b', μ]
    push_cast
    linear_combination ((h m n : ℝ)⁻¹) * W_step m n l hn hl
  have hA : a' k = 0 := by
    have hcast : (k : ℝ) = (m : ℝ) - n := Nat.cast_sub hm.le
    simp [a', hcast]
  have hB : b' 0 = 0 := by simp [b']
  have hx : (∑ l ∈ Finset.range (k + 1), a' l * ((l : ℝ) - t)) =
      ∑ l ∈ Finset.range (k + 1), b' l * ((l : ℝ) - t - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hA, hB, zero_mul, zero_mul, add_zero, add_zero]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hab l (Finset.mem_range.mp hl)]
    push_cast
    ring
  have he : ∀ l : ℕ, μ m n l *
      (((m : ℝ) - n - l) * (m + l + 1) - 2 * l * (m - l)) * (l - t) =
      a' l * (l - t) - b' l * (l - t) := by intro l; dsimp [a', b']; ring
  simp_rw [he]
  change (∑ l ∈ Finset.range (k + 1), (a' l * ((l : ℝ) - t) -
    b' l * ((l : ℝ) - t))) = -(∑ l ∈ Finset.range (k + 1), b' l)
  rw [Finset.sum_sub_distrib, hx, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  ring

private noncomputable def shiftFactor (m n l : ℕ) : ℝ :=
  (((m : ℝ) - n - l) * m) / (((m : ℝ) - l - 1) * (m + l))

private theorem h_shift_avg (m n : ℕ) (hn : 2 ≤ n) (hm : n < m) :
    (h (m - 1) n : ℝ) / (h m n : ℝ) =
      ∑ l ∈ Finset.range (m - n + 1), μ m n l * shiftFactor m n l := by
  have hk : (m - 1) - n + 1 = m - n := by omega
  rw [h_sum (m - 1) n (by omega) (by omega), hk,
    Finset.sum_div, Finset.sum_range_succ]
  have hlast : shiftFactor m n (m - n) = 0 := by
    unfold shiftFactor
    rw [Nat.cast_sub hm.le]
    have he : (m : ℝ) - n - ((m : ℝ) - n) = 0 := sub_self _
    rw [he, zero_mul, zero_div]
  rw [hlast, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l ≤ m - n := (Finset.mem_range.mp hl).le
  have hml : (l : ℝ) + n ≤ m := by exact_mod_cast (by omega : l + n ≤ m)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 < ((m : ℝ) - l - 1) * (m + l) :=
    mul_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) l])
  rw [μ, shiftFactor]
  have hw : W (m - 1) n l =
      (((m : ℝ) - n - l) * m * W m n l) / (((m : ℝ) - l - 1) * (m + l)) :=
    (eq_div_iff hh.ne').mpr (by
      rw [mul_comm (W (m - 1) n l)]
      exact W_prev m n l hn hl' hm)
  rw [hw]
  ring

private theorem variance_point (x u v : ℝ)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hx' : x + u ≤ 1) :
    3 * (x - τ) ^ 2 ≤ 3 * u + v -
      ((1 - x - u) * (2 + x - u + v) - 2 * x * (2 - x - u)) * (x - τ) := by
  have hrw :
      ((1 - x - u) * (2 + x - u + v) - 2 * x * (2 - x - u)) * (x - τ) =
        (x + τ - 5) * (x - τ) ^ 2 +
          (u * (u + 2 * x - 3) + v * (1 - x - u)) * (x - τ) := by
    linear_combination (x - τ) * τ_eq
  rw [hrw]
  have hτ := τ_bounds
  have h₁ : (x + τ - 5) * (x - τ) ^ 2 ≤ -3 * (x - τ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h₂ : |x - τ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |u * (u + 2 * x - 3) + v * (1 - x - u)| ≤ 3 * u + v := calc
    _ ≤ |u * (u + 2 * x - 3)| + |v * (1 - x - u)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      apply add_le_add
      · simpa only [mul_comm u] using
          mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩ :
            |u + 2 * x - 3| ≤ 3) hu
      · simpa using
          mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩ :
            |1 - x - u| ≤ 1) hv
  have he := mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity : 0 ≤ 3 * u + v)
  rw [← abs_mul, mul_one] at he
  linarith [le_abs_self ((u * (u + 2 * x - 3) + v * (1 - x - u)) * (x - τ))]

private theorem shift_point (x u v : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hx' : x + u ≤ 1) (hv' : u + v ≤ 1 / 2) :
    |(1 - x - u) * (2 - u) / ((2 - x - u - v) * (2 + x - u)) - r| ≤
      6 * |x - τ| + 12 * (u + v) := by
  let A := (1 - x - u) * (2 - u)
  let B := (2 - x - u - v) * (2 + x - u)
  let A₀ := 2 * (1 - x)
  let B₀ := 4 - x ^ 2
  have hB : 1 / 2 ≤ B := by
    dsimp [B]
    have h₁ : 1 / 2 ≤ 2 - x - u - v := by linarith
    have h₂ : 1 ≤ 2 + x - u := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 2 - x - u - v - 1 / 2 by linarith)
      (show 0 ≤ 2 + x - u - 1 by linarith)]
  have hBpos : 0 < B := by linarith
  have hrpos : 0 ≤ r := by linarith [r_bounds.1]
  have hr₀ : A₀ - r * B₀ = (x - τ) * (-2 + r * (x + τ)) := by
    dsimp [A₀, B₀]
    linear_combination -r_τ
  have hmain : |A₀ - r * B₀| ≤ 3 * |x - τ| := by
    have hc : |-2 + r * (x + τ)| ≤ 3 := by
      have hτ := τ_bounds
      have h₁ := mul_nonneg hrpos (show 0 ≤ x + τ by linarith)
      have h₂ := mul_le_mul_of_nonneg_left (show x + τ ≤ 2 by linarith) hrpos
      exact abs_le.mpr ⟨by linarith, by linarith [r_bounds.2]⟩
    rw [hr₀, abs_mul, mul_comm 3]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hA₁ : |A - A₀| ≤ 3 * u := by
    have he : A - A₀ = u * (x + u - 3) := by dsimp [A, A₀]; ring
    rw [he, abs_mul, abs_of_nonneg hu, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hu
  have hB₁ : |B - B₀| ≤ 5 * (u + v) := by
    have he : B - B₀ = -((u + v) * (2 + x) + u * (2 - x - u - v)) := by
      dsimp [B, B₀]
      ring
    have hp : 0 ≤ (u + v) * (2 + x) + u * (2 - x - u - v) := by
      exact add_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg hu (by linarith))
    rw [he, abs_neg, abs_of_nonneg hp]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 + x ≤ 3 by linarith) (add_nonneg hu hv),
      mul_le_mul_of_nonneg_left (show 2 - x - u - v ≤ 2 by linarith) hu]
  have hErr : |A - r * B| ≤ 3 * |x - τ| + 6 * (u + v) := calc
    _ = |(A₀ - r * B₀) + (A - A₀) - r * (B - B₀)| := by congr 1; ring
    _ ≤ |(A₀ - r * B₀) + (A - A₀)| + |r * (B - B₀)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hrpos]
      have h₁ := abs_add_le (A₀ - r * B₀) (A - A₀)
      have h₂ := mul_le_mul_of_nonneg_left hB₁ hrpos
      have h₃ := mul_le_mul_of_nonneg_right r_bounds.2.le
        (by positivity : 0 ≤ 5 * (u + v))
      linarith
  change |A / B - r| ≤ _
  rw [div_sub' hBpos.ne', mul_comm B r, abs_div, abs_of_nonneg hBpos.le, div_le_iff₀ hBpos]
  nlinarith only [hErr, mul_le_mul_of_nonneg_left hB
    (by positivity : 0 ≤ 6 * |x - τ| + 12 * (u + v))]

private theorem h_shift_error (d n : ℕ) (hn : 2 ≤ n) (hd : 2 * (d + 1) ≤ n)
    (δ : ℝ) (hδ : 0 < δ) :
    |(h (2 * n - d - 1) n : ℝ) / (h (2 * n - d) n : ℝ) - r| ≤
      6 * δ + (6 * (3 * d + 5) / δ + 12 * (d + 1)) / (n : ℝ) := by
  let m := 2 * n - d
  let s := Finset.range (m - n + 1)
  let x (l : ℕ) : ℝ := l / (n : ℝ)
  let u : ℝ := d / (n : ℝ)
  let v : ℝ := 1 / (n : ℝ)
  let w (l : ℕ) : ℝ := μ m n l
  let α (l : ℕ) := (1 - x l - u) * (2 + x l - u + v)
  let β (l : ℕ) := 2 * x l * (2 - x l - u)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmn : n < m := by dsimp [m]; omega
  have hmc : (m : ℝ) = 2 * n - d := by
    dsimp [m]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hx (l) : 0 ≤ x l := by dsimp [x]; positivity
  have hxu (l) (hl : l ∈ s) : x l + u ≤ 1 := by
    have hn' : (l : ℝ) + d ≤ n := by
      have hh := Finset.mem_range.mp hl
      dsimp [m] at hh
      exact_mod_cast (by omega : l + d ≤ n)
    dsimp [x, u]
    rw [← add_div, div_le_iff₀ hnp, one_mul]
    exact hn'
  have huv : u + v ≤ 1 / 2 := by
    have hd' : 2 * ((d : ℝ) + 1) ≤ n := by exact_mod_cast hd
    dsimp [u, v]
    rw [← add_div, div_le_iff₀ hnp]
    linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hw (l) : 0 ≤ w l := μ_nn m n l (by omega) hmn.le
  have hws : (∑ l ∈ s, w l) = 1 := sum_μ m n (by omega) hmn.le
  have hm₀ :
      (∑ l ∈ s, w l * (α l - β l) * (x l - τ)) =
      -(∑ l ∈ s, w l * β l) / (n : ℝ) := by
    have hh := congrArg (fun z : ℝ => z / (n : ℝ) ^ 3)
      (W_moment m n hn hmn ((n : ℝ) * τ))
    simp only [neg_div, Finset.sum_div] at hh ⊢
    convert hh using 1
    · apply Finset.sum_congr rfl
      intro l hl
      dsimp [w, α, β, x, u, v]
      rw [hmc]
      field_simp
      ring
    · congr 1
      apply Finset.sum_congr rfl
      intro l hl
      dsimp [w, β, x, u]
      rw [hmc]
      field_simp
      ring
  have hβ : (∑ l ∈ s, w l * β l) ≤ 4 := calc
    _ ≤ ∑ l ∈ s, w l * 4 := by
      apply Finset.sum_le_sum
      intro l hl
      apply mul_le_mul_of_nonneg_left _ (hw l)
      change 2 * x l * (2 - x l - u) ≤ 4
      nlinarith [hx l, hxu l hl, mul_nonneg (hx l) (show 0 ≤ x l + u by positivity)]
    _ = _ := by rw [← Finset.sum_mul, hws, one_mul]
  have hvar : (∑ l ∈ s, w l * (x l - τ) ^ 2) ≤ (3 * u + 5 * v) := by
    have hsum := Finset.sum_le_sum (s := s) fun l hl =>
      mul_le_mul_of_nonneg_left (variance_point (x l) u v (hx l) hu hv (hxu l hl)) (hw l)
    have he₁ : (∑ l ∈ s, w l * (3 * (x l - τ) ^ 2)) =
        3 * ∑ l ∈ s, w l * (x l - τ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    have he₂ : (∑ l ∈ s, w l * (3 * u + v - (α l - β l) * (x l - τ))) =
        3 * u + v - ∑ l ∈ s, w l * (α l - β l) * (x l - τ) := by
      have he (l : ℕ) : w l * (3 * u + v - (α l - β l) * (x l - τ)) =
          w l * (3 * u + v) - w l * (α l - β l) * (x l - τ) := by ring
      simp_rw [he, Finset.sum_sub_distrib, ← Finset.sum_mul, hws, one_mul]
    change (∑ l ∈ s, w l * (3 * (x l - τ) ^ 2)) ≤
      ∑ l ∈ s, w l * (3 * u + v - (α l - β l) * (x l - τ)) at hsum
    rw [he₁, he₂, hm₀, neg_div, sub_neg_eq_add] at hsum
    have hh := div_le_div_of_nonneg_right hβ hnp.le
    change (∑ l ∈ s, w l * β l) / (n : ℝ) ≤ 4 / (n : ℝ) at hh
    have hv' : 4 / (n : ℝ) = 4 * v := by dsimp [v]; ring
    rw [hv'] at hh
    linarith [mul_nonneg hu hv]
  have habs : (∑ l ∈ s, w l * |x l - τ|) ≤ δ + (3 * u + 5 * v) / δ := calc
    _ ≤ ∑ l ∈ s, w l * (δ + (x l - τ) ^ 2 / δ) := by
      apply Finset.sum_le_sum
      intro l hl
      apply mul_le_mul_of_nonneg_left _ (hw l)
      apply le_of_mul_le_mul_right _ hδ
      rw [add_mul, div_mul_cancel₀ _ hδ.ne']
      rw [← sq_abs]
      nlinarith [sq_nonneg (|x l - τ| - δ)]
    _ = δ + (∑ l ∈ s, w l * (x l - τ) ^ 2) / δ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hws, one_mul,
        ← mul_div_assoc, ← Finset.sum_div]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hvar hδ.le) δ
  have hpt (l) (hl : l ∈ s) : |shiftFactor m n l - r| ≤
      6 * |x l - τ| + 12 * (u + v) := by
    convert shift_point (x l) u v (hx l) hu hv (hxu l hl) huv using 3
    unfold shiftFactor x u v
    rw [hmc]
    have hm' : (l : ℝ) + n ≤ m := by
      have hh := Finset.mem_range.mp hl
      exact_mod_cast (by omega : l + n ≤ m)
    rw [hmc] at hm'
    have h₁ : (2 * (n : ℝ) - d - l - 1) ≠ 0 := by
      have hnn : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h₂ : (2 * (n : ℝ) - d + l) ≠ 0 := by linarith
    have H₁ : 2 - (l : ℝ) / n - (d : ℝ) / n - 1 / n =
        (2 * (n : ℝ) - d - l - 1) / n := by field_simp; ring
    have H₂ : 2 + (l : ℝ) / n - (d : ℝ) / n =
        (2 * (n : ℝ) - d + l) / n := by field_simp; ring
    rw [H₁, H₂, div_mul_div_comm]
    field_simp [h₁, h₂]
    ring
  change |(h (m - 1) n : ℝ) / (h m n : ℝ) - r| ≤ _
  rw [h_shift_avg m n hn hmn]
  change |(∑ l ∈ s, w l * shiftFactor m n l) - r| ≤ _
  have hrewrite : (∑ l ∈ s, w l * shiftFactor m n l) - r =
      ∑ l ∈ s, w l * (shiftFactor m n l - r) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hws, one_mul]
  rw [hrewrite]
  calc
    _ ≤ ∑ l ∈ s, |w l * (shiftFactor m n l - r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ s, w l * (6 * |x l - τ| + 12 * (u + v)) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul, abs_of_nonneg (hw l)]
      exact mul_le_mul_of_nonneg_left (hpt l hl) (hw l)
    _ = 6 * (∑ l ∈ s, w l * |x l - τ|) + 12 * (u + v) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hws, one_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro l hl
        ring
      · ring
    _ ≤ 6 * (δ + (3 * u + 5 * v) / δ) + 12 * (u + v) := by linarith
    _ = _ := by dsimp [u, v]; ring

private theorem h_shift_limit (d : ℕ) :
    Tendsto (fun n : ℕ => (h (2 * n - d - 1) n : ℝ) / (h (2 * n - d) n : ℝ))
      atTop (𝓝 r) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ : ℝ := ε / 12
  let K : ℝ := 6 * (3 * d + 5) / δ + 12 * (d + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / ε)
  use max N (2 * (d + 1))
  intro n hn
  have hle : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNK : K / (n : ℝ) < ε / 2 := by
    have h₁ := (div_lt_iff₀ hε).mp (hN.trans_le hle)
    apply (div_lt_iff₀ hnp).mpr
    linarith
  rw [Real.dist_eq]
  exact (h_shift_error d n (by omega) (by omega) δ (by dsimp [δ]; positivity)).trans_lt (by
    change 6 * δ + K / (n : ℝ) < ε
    dsimp [δ]
    linarith)

private noncomputable def q : ℝ := 1 - 2 * r

private theorem q_bounds : 0 < q ∧ q < 1 / 2 := by
  have hr := r_bounds
  unfold q
  constructor <;> linarith

private def size (n : ℕ) : ℕ := 2 * n

private theorem shift_atTop (d : ℕ) : Tendsto (fun n => size n - d) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k + d)] with n hn
  unfold size
  omega

private theorem size_inv : Tendsto (fun n => ((size n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (shift_atTop 0))
  simpa only [Nat.sub_zero, Function.comp_def] using h

private theorem cast_shift_div (d : ℕ) :
    Tendsto (fun n => (((size n - d : ℕ) : ℝ) / (size n : ℝ))) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (size_inv.const_mul (d : ℝ))
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (d + 1)] with n hn
  have hle : d ≤ size n := by unfold size; omega
  have hz : (size n : ℝ) ≠ 0 := by
    have : 0 < size n := by unfold size; omega
    positivity
  rw [Nat.cast_sub hle]
  field_simp

private theorem shift_linear_div (d : ℕ) :
    Tendsto (fun n => (2 * ((size n - d : ℕ) : ℝ) + 1) / (size n : ℝ)) atTop (𝓝 2) := by
  simpa only [add_div, mul_div_assoc, one_div, mul_one, add_zero] using
    ((cast_shift_div d).const_mul 2).add size_inv

private theorem b_shift_div (d : ℕ) :
    Tendsto (fun n => (b (size n - d) : ℝ) / (b (size n) : ℝ)) atTop (𝓝 1) := by
  have hbase : Tendsto (fun n => (b n : ℝ) * Real.sqrt n) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    simpa [b, mul_div_right_comm] using OMA.R_oeis_a292692_R1.central_limit
  have hconst : 1 / Real.sqrt Real.pi ≠ 0 := by positivity
  have hs := (cast_shift_div d).sqrt
  rw [Real.sqrt_one] at hs
  have hmain := ((hbase.comp (shift_atTop d)).div
    (hbase.comp (by simpa only [Nat.sub_zero] using shift_atTop 0)) hconst).div hs one_ne_zero
  rw [div_self hconst, div_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (d + 1)] with n hn
  have h₁ : 0 < size n - d := by unfold size; omega
  have h₂ : 0 < size n := by unfold size; omega
  have hb : (0 : ℝ) < (b (size n) : ℝ) := by exact_mod_cast b_pos (size n)
  change ((b (size n - d) : ℝ) * Real.sqrt ((size n - d : ℕ) : ℝ)) /
    ((b (size n) : ℝ) * Real.sqrt (size n : ℝ)) /
      Real.sqrt (((size n - d : ℕ) : ℝ) / (size n : ℝ)) = _
  rw [Real.sqrt_div (by positivity)]
  have hn₁ : Real.sqrt ((size n - d : ℕ) : ℝ) ≠ 0 := by positivity
  have hn₂ : Real.sqrt (size n : ℝ) ≠ 0 := by positivity
  field_simp

private noncomputable def E (d j n : ℕ) : ℝ :=
  (size n : ℝ) ^ (d - j) * (D n (Polynomial.X ^ j * P (size n - d)) : ℝ) /
    (D n (P (size n)) : ℝ)

private theorem D_P_diag_pos (n : ℕ) : (0 : ℝ) < D n (P (size n)) := by
  have he := D_le n (X_pow_le_P n (size n) (by unfold size; omega))
  rw [D_X_pow_self] at he
  have : (0 : ℚ) < D n (P (size n)) := by linarith
  exact_mod_cast this

private theorem E_zero (d : ℕ) : Tendsto (E d 0) atTop (𝓝 (r ^ d)) := by
  induction d with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    simp [E, (D_P_diag_pos n).ne']
  | succ d ih =>
    have he := h_shift_limit d
    change Tendsto (fun n => (h (size n - d - 1) n : ℝ) / (h (size n - d) n : ℝ)) _ _ at he
    have hmain := (ih.mul he).div (cast_shift_div d) one_ne_zero
    rw [div_one, ← pow_succ] at hmain
    refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop (d + 1)] with n hn
    have he₁ : size n - (d + 1) = size n - d - 1 := by omega
    have he₂ : size n - d = (size n - d - 1) + 1 := by unfold size; omega
    have hd : n ≤ size n - d := by unfold size; omega
    have hh : (h (size n - d) n : ℝ) ≠ 0 := (h_pos _ _ (by omega) hd).ne'
    have hm : (0 : ℝ) < (size n : ℝ) := by
      have : 0 < size n := by unfold size; omega
      positivity
    have hm' : (0 : ℝ) < ((size n - d : ℕ) : ℝ) := by
      have : 0 < size n - d := by omega
      positivity
    simp only [E, pow_zero, one_mul, Nat.sub_zero, D_P, Rat.cast_mul, Rat.cast_div,
      Rat.cast_natCast, he₁, pow_succ]
    have hfac : ((size n - d).factorial : ℝ) =
        ((size n - d : ℕ) : ℝ) * ((size n - d - 1).factorial : ℝ) := by
      exact_mod_cast (show (size n - d).factorial =
        (size n - d) * (size n - d - 1).factorial by
          conv_lhs => rw [he₂, Nat.factorial_succ]
          rw [← he₂])
    simp only [Pi.div_apply]
    rw [hfac]
    have hmainpos := h_pos (size n) n (by omega) (by unfold size; omega)
    field_simp

private theorem E_limit (j d : ℕ) (hj : j ≤ d) :
    Tendsto (E d j) atTop (𝓝 (r ^ (d - j) * q ^ j)) := by
  induction j generalizing d with
  | zero => simpa only [Nat.sub_zero, pow_zero, mul_one] using E_zero d
  | succ j ih =>
    have hj' : j ≤ d - 1 := by omega
    have hl := (ih (d - 1) hj').sub ((shift_linear_div d).mul (ih d (by omega)))
    have he : r ^ (d - 1 - j) * q ^ j - 2 * (r ^ (d - j) * q ^ j) =
        r ^ (d - (j + 1)) * q ^ (j + 1) := by
      rw [show d - j = d - 1 - j + 1 by omega, pow_succ r, pow_succ q,
        show d - 1 - j = d - (j + 1) by omega, q]
      ring
    rw [he] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (d + 1)] with n hn
    have hm : (size n : ℝ) ≠ 0 := by
      have : 0 < size n := by unfold size; omega
      positivity
    have hstep : P (size n - (d - 1)) =
        (Polynomial.X + Polynomial.C (2 * ((size n - d : ℕ) : ℚ) + 1)) * P (size n - d) := by
      have hsz : d ≤ size n := by unfold size; omega
      rw [show size n - (d - 1) = size n - d + 1 by omega, P]
    have hp : (Polynomial.X : Poly) ^ j * P (size n - (d - 1)) =
        Polynomial.X ^ (j + 1) * P (size n - d) +
          Polynomial.C (2 * ((size n - d : ℕ) : ℚ) + 1) * (Polynomial.X ^ j * P (size n - d)) := by
      rw [hstep, pow_succ]
      ring
    unfold E
    rw [hp, map_add, D_C_mul]
    push_cast
    rw [show d - 1 - j = d - (j + 1) by omega,
      show d - j = d - (j + 1) + 1 by omega, pow_succ]
    field_simp
    ring

private theorem fixed_product_limit (p : Poly) (d : ℕ) (hd : p.natDegree ≤ d) :
    Tendsto (fun n => (D n (p * P (size n - d)) : ℝ) / (D n (P (size n)) : ℝ))
      atTop (𝓝 ((p.coeff d : ℝ) * q ^ d)) := by
  have hterm (i : ℕ) (hi : i ≤ d) :
      Tendsto (fun n => (D n (Polynomial.X ^ i * P (size n - d)) : ℝ) / (D n (P (size n)) : ℝ))
        atTop (𝓝 (if i = d then q ^ d else 0)) := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have he := E_limit i i le_rfl
      unfold E at he
      simpa using he
    · rw [if_neg hlt.ne]
      have he := (E_limit i d hi).mul (size_inv.pow (d - i))
      rw [zero_pow (by omega : d - i ≠ 0), mul_zero] at he
      refine he.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hm : (size n : ℝ) ≠ 0 := by
        have : 0 < size n := by unfold size; omega
        positivity
      unfold E
      rw [inv_pow]
      field_simp
  have ht := tendsto_finsetSum (Finset.range (d + 1)) fun i hi =>
    (hterm i (by have := Finset.mem_range.mp hi; omega)).const_mul (p.coeff i : ℝ)
  have hs : (∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * (if i = d then q ^ d else 0)) =
      (p.coeff d : ℝ) * q ^ d := by
    rw [Finset.sum_eq_single_of_mem d (by simp)]
    · simp
    · intro i hi hne
      simp [hne]
  rw [hs] at ht
  refine ht.congr fun n => ?_
  change (∑ i ∈ Finset.range (d + 1), _ * (_ / _)) = _
  simp_rw [← mul_div_assoc, ← Rat.cast_mul, ← D_C_mul, ← mul_assoc, ← Finset.sum_div]
  norm_cast
  rw [← map_sum, ← Finset.sum_mul, ← p.as_sum_range_C_mul_X_pow' (by omega)]

private noncomputable def baseNorm (p : Poly) (d n : ℕ) : ℝ :=
  ((size n - d : ℕ) : ℝ) / (size n : ℝ) *
    ((D n (p * f (size n - d)) : ℝ) / (D n (f (size n)) : ℝ))

private theorem baseNorm_limit (p : Poly) (d : ℕ) (hd : p.natDegree ≤ d) :
    Tendsto (baseNorm p d) atTop (𝓝 ((p.coeff d : ℝ) * q ^ d)) := by
  have ht := (cast_shift_div d).mul ((b_shift_div d).mul (fixed_product_limit p d hd))
  simp only [one_mul] at ht
  refine ht.congr fun n => ?_
  unfold baseNorm f
  rw [mul_left_comm p, D_C_mul, D_C_mul]
  push_cast
  ring

private theorem P_monic (j : ℕ) : (P j).Monic := by
  induction j with
  | zero => exact Polynomial.monic_one
  | succ j ih => exact (Polynomial.monic_X_add_C _).mul ih

private theorem P_degree (j : ℕ) : (P j).natDegree = j := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    rw [P, (Polynomial.monic_X_add_C _).natDegree_mul (P_monic j),
      Polynomial.natDegree_X_add_C, ih, add_comm]

private theorem f_degree (j : ℕ) : (f j).natDegree = j := by
  rw [f, Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (b_pos j).ne'), P_degree]

private theorem f_lead (j : ℕ) : (f j).coeff j = b j := by
  have hh : (P j).coeff j = 1 := by
    have hh := (P_monic j).leadingCoeff
    rwa [Polynomial.leadingCoeff, P_degree] at hh
  rw [f, Polynomial.coeff_C_mul, hh, mul_one]

private theorem top_product (p : Poly) (d j : ℕ) (hp : p.natDegree ≤ d) :
    (p * f j).coeff (d + j) = p.coeff d * b j := by
  rcases eq_or_lt_of_le hp with he | hlt
  · have hh := Polynomial.coeff_mul_degree_add_degree p (f j)
    change (p * f j).coeff (p.natDegree + (f j).natDegree) =
      p.coeff p.natDegree * (f j).coeff (f j).natDegree at hh
    rwa [he, f_degree, f_lead] at hh
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hd := Polynomial.natDegree_mul_le (p := p) (q := f j)
    rw [f_degree] at hd
    omega

private theorem g_relation (m : ℕ) (hm : 0 < m) :
    g m + (∑ i ∈ Finset.range (m - 1), g (m - (i + 1)) * f (i + 1)) =
      Polynomial.C (2 * (m : ℚ)) * f m := by
  cases m with
  | zero => omega
  | succ m =>
    have he := FG_coeff (m + 1)
    rw [← Finset.Nat.sum_antidiagonal_swap] at he
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1), g p.2 * f p.1) = _ at he
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g j * f i),
      Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero,
      g_zero, f_zero, one_mul, mul_one, map_add, map_one, add_mul, one_mul] at he
    simp only [Nat.add_one_sub_one]
    linear_combination he

private theorem g_le (m : ℕ) (hm : 0 < m) : PolyLE (g m) (Polynomial.C (2 * (m : ℚ)) * f m) := by
  intro j
  have he := congrArg (fun p : Poly => p.coeff j) (g_relation m hm)
  have hn := nn_sum (Finset.range (m - 1)) (fun i => g (m - (i + 1)) * f (i + 1))
    (fun i _ => nn_mul (g_nn _) (f_nn _)) j
  simp only [Polynomial.coeff_zero] at hn
  simp only [Polynomial.coeff_add] at he
  linarith

private noncomputable def R (p : Poly) (d n : ℕ) : ℝ :=
  (D n (p * g (size n - d)) : ℝ) / (2 * (size n : ℝ) * (D n (f (size n)) : ℝ))

private theorem R_nn (p : Poly) (d n : ℕ) (hp : PolyNN p) : 0 ≤ R p d n := by
  have h₁ : (0 : ℝ) ≤ D n (p * g (size n - d)) := by
    exact_mod_cast D_nonneg n (nn_mul hp (g_nn _))
  have h₂ : (0 : ℝ) < D n (f (size n)) := by exact_mod_cast diagonal_pos n
  exact div_nonneg h₁ (by positivity)

private theorem R_le_base (p : Poly) (d n : ℕ) (hp : PolyNN p) (hn : d < size n) :
    R p d n ≤ baseNorm p d n := by
  have hh := D_le n (ple_mul_left (g_le (size n - d) (by omega)) hp)
  rw [mul_left_comm p, D_C_mul] at hh
  have hh' : (D n (p * g (size n - d)) : ℝ) ≤
      2 * ((size n - d : ℕ) : ℝ) * (D n (p * f (size n - d)) : ℝ) := by
    exact_mod_cast hh
  have h₁ : (0 : ℝ) < (size n : ℝ) := by exact_mod_cast (by omega : 0 < size n)
  have h₂ : (0 : ℝ) < D n (f (size n)) := by exact_mod_cast diagonal_pos n
  calc
    _ ≤ (2 * ((size n - d : ℕ) : ℝ) * (D n (p * f (size n - d)) : ℝ)) /
        (2 * (size n : ℝ) * (D n (f (size n)) : ℝ)) :=
      div_le_div_of_nonneg_right hh' (by positivity)
    _ = _ := by unfold baseNorm; field_simp

private theorem R_relation (p : Poly) (d n : ℕ) (hn : d < size n) :
    R p d n + (∑ i ∈ Finset.range (size n - d - 1), R (p * f (i + 1)) (d + (i + 1)) n) =
      baseNorm p d n := by
  have h₁ : (0 : ℝ) < (size n : ℝ) := by exact_mod_cast (by omega : 0 < size n)
  have h₂ : (0 : ℝ) < D n (f (size n)) := by exact_mod_cast diagonal_pos n
  unfold R
  simp_rw [mul_assoc (a := p)]
  rw [← Finset.sum_div, ← add_div, ← Rat.cast_sum, ← Rat.cast_add, ← map_sum, ← map_add]
  have hre : (∑ i ∈ Finset.range (size n - d - 1), p * (f (i + 1) * g (size n - (d + (i + 1))))) =
      p * ∑ i ∈ Finset.range (size n - d - 1), g (size n - d - (i + 1)) * f (i + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.sub_sub, mul_comm (g _)]
  rw [hre, ← mul_add, g_relation _ (by omega), mul_left_comm p, D_C_mul]
  unfold baseNorm
  push_cast
  field_simp

private noncomputable def amplitude (p : Poly) (d : ℕ) : ℝ := (p.coeff d : ℝ) * q ^ d

private noncomputable def kernel (i : ℕ) : ℝ := (b (i + 1) : ℝ) * q ^ (i + 1)

private theorem amplitude_nn {p : Poly} (hp : PolyNN p) (d : ℕ) : 0 ≤ amplitude p d := by
  have h₁ : (0 : ℝ) ≤ p.coeff d := by exact_mod_cast (show 0 ≤ p.coeff d from hp d)
  exact mul_nonneg h₁ (pow_nonneg q_bounds.1.le _)

private theorem kernel_nn (i : ℕ) : 0 ≤ kernel i :=
  mul_nonneg (by exact_mod_cast (b_pos (i + 1)).le) (pow_nonneg q_bounds.1.le _)

private theorem amplitude_mul (p : Poly) (d i : ℕ) (hp : p.natDegree ≤ d) :
    amplitude (p * f (i + 1)) (d + (i + 1)) = amplitude p d * kernel i := by
  unfold amplitude kernel
  rw [top_product p d _ hp, Rat.cast_mul, pow_add]
  ring

private theorem f_mul_degree (p : Poly) (d j : ℕ) (hp : p.natDegree ≤ d) :
    (p * f j).natDegree ≤ d + j := by
  have h := Polynomial.natDegree_mul_le (p := p) (q := f j)
  rw [f_degree] at h
  omega

private theorem pref_bound_mul {p : Poly} {d : ℕ} (hp : PolyLE p (f d)) (i : ℕ) :
    PolyLE (p * f i) (f (d + i)) :=
  ple_trans (ple_mul_right hp (f_nn i)) (f_mul_le d i)

private noncomputable def limitValue : ℝ := Real.sqrt (2 * r)

private theorem limitValue_bounds : 1 / 2 < limitValue ∧ limitValue < 1 := by
  have h := r_bounds
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * r by linarith)
  have hn := Real.sqrt_nonneg (2 * r)
  unfold limitValue
  constructor <;> nlinarith

private noncomputable def kernelSum : ℝ := limitValue⁻¹ - 1

private theorem kernelSum_bounds : 0 ≤ kernelSum ∧ kernelSum < 1 := by
  have hl := limitValue_bounds
  have hpos : 0 < limitValue := by linarith
  unfold kernelSum
  rw [← one_div]
  constructor
  · rw [sub_nonneg, le_div_iff₀ hpos]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
    linarith

private theorem kernelSum_eq : limitValue * (1 + kernelSum) = 1 := by
  unfold kernelSum
  have h : limitValue ≠ 0 := by linarith [limitValue_bounds.1]
  field_simp
  ring

private theorem b_le_one (i : ℕ) : (b i : ℝ) ≤ 1 := by
  have hi : (i.centralBinom : ℚ) ≤ (4 : ℚ) ^ i := by exact_mod_cast i.centralBinom_le_four_pow
  exact_mod_cast (show b i ≤ 1 by
    unfold b
    rw [div_le_iff₀ (by positivity), one_mul]
    exact hi)

private theorem rescaled_S : (rescale (1 / 2 : ℚ) S) ^ 2 = I 1 := by
  have hm := congrArg (rescale (1 / 2 : ℚ)) S_square
  have he : rescale (1 / 2 : ℚ) (1 - 2 * X : Series) = 1 - X := by
    rw [map_sub, map_one, map_mul, map_ofNat, rescale_X, ← mul_assoc, ← map_ofNat C 2, ← map_mul]
    norm_num
  have h := I_cancel 1
  simp only [pow_one] at h
  have hz : (1 - X : Series) ≠ 0 := by
    intro he
    have hc := congrArg constantCoeff he
    simp at hc
  apply mul_left_cancel₀ hz
  rw [h]
  simpa only [map_mul, map_pow, map_one, he] using hm

private theorem rescaled_S_coeff (j : ℕ) : coeff j (rescale (1 / 2 : ℚ) S) = b j := by
  rw [coeff_rescale, S, coeff_mk, b, one_div, inv_pow,
    show (4 : ℚ) = 2 * 2 by norm_num, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private theorem hasSum_kernel : HasSum kernel kernelSum := by
  let a (i : ℕ) := (b i : ℝ) * q ^ i
  let V := ∑' i, a i
  have hq := q_bounds
  have ha (i : ℕ) : 0 ≤ a i :=
    mul_nonneg (by exact_mod_cast (b_pos i).le) (pow_nonneg hq.1.le _)
  have hs : Summable a := by
    apply Summable.of_nonneg_of_le ha _ (summable_geometric_of_lt_one hq.1.le (by linarith))
    intro i
    dsimp [a]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (b_le_one i) (pow_nonneg hq.1.le i)
  have hsn : Summable fun i => ‖a i‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (ha _)] using hs
  have hconv (m : ℕ) :
      (∑ v ∈ Finset.HasAntidiagonal.antidiagonal m, a v.1 * a v.2) = q ^ m := by
    have he : (∑ v ∈ Finset.HasAntidiagonal.antidiagonal m, b v.1 * b v.2) = 1 := by
      have hh := congrArg (coeff m) rescaled_S
      simpa only [pow_two, coeff_mul, rescaled_S_coeff, I_coeff 0, zero_add, Nat.choose_self,
        Nat.cast_one] using hh
    calc
      _ = (∑ v ∈ Finset.HasAntidiagonal.antidiagonal m, (b v.1 : ℝ) * (b v.2 : ℝ)) * q ^ m := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v hv
        have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
        dsimp [a]
        rw [← hh, pow_add]
        ring
      _ = _ := by
        have hreal : (∑ v ∈ Finset.HasAntidiagonal.antidiagonal m, (b v.1 : ℝ) * (b v.2 : ℝ)) = 1 := by
          exact_mod_cast he
        rw [hreal, one_mul]
  have hV : V * V = 1 / (1 - q) := by
    unfold V
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn]
    simp_rw [hconv]
    simpa only [one_div] using (hasSum_geometric_of_lt_one hq.1.le (by linarith)).tsum_eq
  have hVpos : 0 ≤ V := tsum_nonneg ha
  have hL : 0 < limitValue := by linarith [limitValue_bounds.1]
  have hLsq : limitValue ^ 2 = 1 - q := by
    rw [limitValue, Real.sq_sqrt (by linarith [r_bounds.1]), q]
    ring
  have hVL : V = limitValue⁻¹ := by
    have hsquare : V ^ 2 = limitValue⁻¹ ^ 2 := by
      rw [pow_two V, hV, inv_pow, hLsq, one_div]
    nlinarith [sq_nonneg (V - limitValue⁻¹), inv_pos.mpr hL,
      mul_pos (show V + limitValue⁻¹ > 0 by positivity) (show limitValue⁻¹ > 0 by positivity)]
  have hhas : HasSum a (limitValue⁻¹) := hVL ▸ hs.hasSum
  have hh := (hasSum_nat_add_iff' (f := a) 1).2 hhas
  change HasSum (fun i => (b (i + 1) : ℝ) * q ^ (i + 1)) (limitValue⁻¹ - 1)
  simpa [a, b_zero] using hh

private theorem R_term_bound (p : Poly) (d n i : ℕ) (hp : PolyNN p)
    (hpf : PolyLE p (f d)) (hn : 2 ≤ n) (hi : i < size n - d - 1) :
    R (p * f (i + 1)) (d + (i + 1)) n ≤
      (4 / 5 : ℝ) ^ (i + 1) + (size n : ℝ)⁻¹ *
        (((size n - d - 1 - i : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (size n - d - 1 - i)) := by
  let e := d + (i + 1)
  let j := size n - e
  have hj : 0 < j := by dsimp [j, e]; omega
  have hje : e + j = size n := by dsimp [j, e]; omega
  have hjs : j = size n - d - 1 - i := by dsimp [j, e]; omega
  have hden : 0 < (D n (f (size n)) : ℝ) := by exact_mod_cast diagonal_pos n
  have hsize : (0 : ℝ) < (size n : ℝ) := by exact_mod_cast (by omega : 0 < size n)
  have hpart : (D n ((p * f (i + 1)) * f j) : ℝ) ≤
      (4 / 5 : ℝ) ^ min e j * (D n (f (size n)) : ℝ) := by
    have ha := D_le n (ple_mul_right (pref_bound_mul hpf (i + 1)) (f_nn j))
    have hb := ha.trans (split_factor_bound n e j hn hje)
    have hc : (D n ((p * f (i + 1)) * f j) : ℝ) ≤
        (((4 / 5 : ℚ) ^ min e j * D n (f (size n)) : ℚ) : ℝ) := by exact_mod_cast hb
    push_cast at hc
    exact hc
  have hfrac : (D n ((p * f (i + 1)) * f j) : ℝ) / (D n (f (size n)) : ℝ) ≤
      (4 / 5 : ℝ) ^ min e j := (div_le_iff₀ hden).2 hpart
  have hgeo : (4 / 5 : ℝ) ^ min e j ≤ (4 / 5 : ℝ) ^ (i + 1) + (4 / 5 : ℝ) ^ j := by
    rcases le_total e j with h | h
    · rw [min_eq_left h]
      have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (4 / 5 : ℝ)) (by norm_num : (4 / 5 : ℝ) ≤ 1)
        (show i + 1 ≤ e by dsimp [e]; omega)
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (4 / 5 : ℝ)) j]
    · rw [min_eq_right h]
      have hh : 0 ≤ (4 / 5 : ℝ) ^ (i + 1) := by positivity
      linarith
  have hjfrac : ((j : ℕ) : ℝ) / (size n : ℝ) ≤ 1 := by
    rw [div_le_one hsize]
    exact_mod_cast (by omega : j ≤ size n)
  calc
    _ ≤ baseNorm (p * f (i + 1)) e n :=
      R_le_base _ _ _ (nn_mul hp (f_nn _)) (by omega)
    _ ≤ (j : ℝ) / (size n : ℝ) * ((4 / 5 : ℝ) ^ (i + 1) + (4 / 5 : ℝ) ^ j) := by
      unfold baseNorm
      exact mul_le_mul_of_nonneg_left (hfrac.trans hgeo) (by positivity)
    _ ≤ (4 / 5 : ℝ) ^ (i + 1) + (size n : ℝ)⁻¹ * ((j : ℝ) * (4 / 5 : ℝ) ^ j) := by
      rw [mul_add]
      have hf := mul_le_mul_of_nonneg_right hjfrac (by positivity : 0 ≤ (4 / 5 : ℝ) ^ (i + 1))
      rw [one_mul] at hf
      have he : (j : ℝ) / (size n : ℝ) * (4 / 5 : ℝ) ^ j = (size n : ℝ)⁻¹ * ((j : ℝ) * (4 / 5 : ℝ) ^ j) := by ring
      rw [he]
      exact add_le_add hf le_rfl
    _ = _ := by rw [hjs]

private theorem R_tail (p : Poly) (d n K : ℕ) (hp : PolyNN p) (hpf : PolyLE p (f d))
    (hn : 2 ≤ n) :
    (∑ i ∈ Finset.Ico K (size n - d - 1), R (p * f (i + 1)) (d + (i + 1)) n) ≤
      5 * (4 / 5 : ℝ) ^ K + 25 * (size n : ℝ)⁻¹ := by
  classical
  let k := size n - d - 1
  let s := Finset.Ico K k
  have hgeo : HasSum (fun j : ℕ => (4 / 5 : ℝ) ^ j) 5 := by
    have h := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 4 / 5 by norm_num) (by norm_num : (4 / 5 : ℝ) < 1)
    have he : (1 - (4 / 5 : ℝ))⁻¹ = 5 := by norm_num
    rwa [he] at h
  have hweighted : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (4 / 5 : ℝ) ^ j) 25 := by
    have hh := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := (4 / 5 : ℝ)) (by norm_num [Real.norm_eq_abs])
    have he : (1 : ℝ) / (1 - (4 / 5 : ℝ)) ^ ((1 : ℕ) + 1) = 25 := by norm_num
    rw [he] at hh
    simpa [Nat.choose_one_right] using hh
  have hfirst : (∑ i ∈ s, (4 / 5 : ℝ) ^ (i + 1)) ≤ 5 * (4 / 5 : ℝ) ^ K := by
    unfold s
    rw [Finset.sum_Ico_eq_sum_range]
    have he (i : ℕ) : (4 / 5 : ℝ) ^ (K + i + 1) = (4 / 5 : ℝ) ^ K * (4 / 5 : ℝ) ^ (i + 1) := by
      rw [← pow_add, Nat.add_assoc]
    simp_rw [he, ← Finset.mul_sum]
    rw [mul_comm 5]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ j ∈ Finset.range (k - K), (4 / 5 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ ∑' j : ℕ, (4 / 5 : ℝ) ^ j := hgeo.summable.sum_le_tsum _ (fun j _ => by positivity)
      _ = _ := hgeo.tsum_eq
  have hinj : Set.InjOn (fun i : ℕ => k - i) (↑s : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_Ico.mp (show x ∈ s from hx)).2
    have hy' := (Finset.mem_Ico.mp (show y ∈ s from hy)).2
    change k - x = k - y at hxy
    omega
  have hsecond : (∑ i ∈ s, (((k - i : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (k - i))) ≤ 25 := by
    have hi : (∑ j ∈ s.image (fun i => k - i), ((j : ℝ) * (4 / 5 : ℝ) ^ j)) =
        ∑ i ∈ s, ((k - i : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (k - i) :=
      Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
    rw [← hi]
    calc
      _ ≤ ∑ j ∈ s.image (fun i => k - i), ((j : ℝ) + 1) * (4 / 5 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := hweighted.tsum_eq ▸ hweighted.summable.sum_le_tsum _ (fun j _ => by positivity)
  change (∑ i ∈ s, R (p * f (i + 1)) (d + (i + 1)) n) ≤ _
  calc
    _ ≤ ∑ i ∈ s, ((4 / 5 : ℝ) ^ (i + 1) + (size n : ℝ)⁻¹ * (((k - i : ℕ) : ℝ) * (4 / 5 : ℝ) ^ (k - i))) := by
      apply Finset.sum_le_sum
      intro i hi
      exact R_term_bound p d n i hp hpf hn (Finset.mem_Ico.mp hi).2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm 25]
      exact add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond (by positivity))

private theorem kernel_partial_le (K : ℕ) : (∑ i ∈ Finset.range K, kernel i) ≤ kernelSum :=
  hasSum_kernel.tsum_eq ▸ hasSum_kernel.summable.sum_le_tsum _ (fun i _ => kernel_nn i)

-- A convolution step contracts the limiting error by the sum of the kernel.
private theorem R_approx (L : ℕ) (p : Poly) (d : ℕ) (hp : PolyNN p)
    (hpf : PolyLE p (f d)) (hd : p.natDegree ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |R p d n - limitValue * amplitude p d| ≤
      amplitude p d * kernelSum ^ L + ε := by
  have ha := amplitude_nn hp d
  have hc : 0 ≤ limitValue := by linarith [limitValue_bounds.1]
  have ht : Tendsto (baseNorm p d) atTop (𝓝 (amplitude p d)) := baseNorm_limit p d hd
  induction L generalizing p d ε with
  | zero =>
    have hbase := Metric.tendsto_nhds.mp ht ε hε
    filter_upwards [hbase, eventually_gt_atTop (d + 1)] with n hb hn
    rw [Real.dist_eq] at hb
    have hsize : d < size n := by unfold size; omega
    have h₁ := R_nn p d n hp
    have h₂ := R_le_base p d n hp hsize
    have h₃ := mul_nonneg hc ha
    have h₄ := mul_le_mul_of_nonneg_right limitValue_bounds.2.le ha
    simp only [pow_zero, mul_one]
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (baseNorm p d n - amplitude p d)]
  | succ L ih =>
    let c := limitValue
    let a := amplitude p d
    have hε' : 0 < ε / 5 := by positivity
    have hKlim := ((tendsto_const_nhds (x := kernelSum)).sub
      hasSum_kernel.tendsto_sum_nat).const_mul (c * a)
    rw [sub_self, mul_zero] at hKlim
    have hGlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (4 / 5 : ℝ)) (by norm_num : (4 / 5 : ℝ) < 1)).const_mul 5
    rw [mul_zero] at hGlim
    obtain ⟨K, hK₁, hK₂⟩ :=
      ((hGlim.eventually (gt_mem_nhds hε')).and (hKlim.eventually (gt_mem_nhds hε'))).exists
    change 5 * (4 / 5 : ℝ) ^ K < ε / 5 at hK₁
    change c * a * (kernelSum - ∑ i ∈ Finset.range K, kernel i) < ε / 5 at hK₂
    have hK₀ := kernel_partial_le K
    let σ : ℝ := (ε / 5) / ((K : ℝ) + 1)
    have hσ : 0 < σ := by dsimp [σ]; positivity
    have hfin : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range K,
        |R (p * f (i + 1)) (d + (i + 1)) n -
          c * amplitude (p * f (i + 1)) (d + (i + 1))| ≤
          amplitude (p * f (i + 1)) (d + (i + 1)) * kernelSum ^ L + σ := by
      apply (eventually_all_finset _).2
      intro i hi
      exact ih (p * f (i + 1)) (d + (i + 1)) (nn_mul hp (f_nn _)) (pref_bound_mul hpf _)
        (f_mul_degree p d _ hd) σ hσ
        (amplitude_nn (nn_mul hp (f_nn _)) _) (baseNorm_limit _ _ (f_mul_degree p d _ hd))
    have hIlim := size_inv.const_mul 25
    rw [mul_zero] at hIlim
    have hbase := Metric.tendsto_nhds.mp ht (ε / 5) hε'
    filter_upwards [hbase, hfin, hIlim.eventually (gt_mem_nhds hε'),
      eventually_ge_atTop (d + K + 2)] with n hbase hfin hInv hn
    rw [Real.dist_eq] at hbase
    change 25 * (size n : ℝ)⁻¹ < ε / 5 at hInv
    have hn' : 2 ≤ n := by omega
    have hsize : d < size n := by unfold size; omega
    have hK : K ≤ size n - d - 1 := by unfold size; omega
    let BK := ∑ i ∈ Finset.range K, kernel i
    let rest := ∑ i ∈ Finset.Ico K (size n - d - 1), R (p * f (i + 1)) (d + (i + 1)) n
    let err := ∑ i ∈ Finset.range K,
      (R (p * f (i + 1)) (d + (i + 1)) n - c * amplitude (p * f (i + 1)) (d + (i + 1)))
    have hrt : 0 ≤ rest :=
      Finset.sum_nonneg fun i _ => R_nn _ _ _ (nn_mul hp (f_nn _))
    have htail := R_tail p d n K hp hpf hn'
    change rest ≤ _ at htail
    have herr : |err| ≤ a * kernelSum ^ (L + 1) + ε / 5 := by
      have hσK : (K : ℝ) * σ ≤ ε / 5 := by
        dsimp [σ]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (K : ℝ) + 1)]
        nlinarith
      have hpow : 0 ≤ kernelSum ^ L := pow_nonneg kernelSum_bounds.1 _
      calc
        _ ≤ ∑ i ∈ Finset.range K, |R (p * f (i + 1)) (d + (i + 1)) n -
            c * amplitude (p * f (i + 1)) (d + (i + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range K, (amplitude (p * f (i + 1)) (d + (i + 1)) *
            kernelSum ^ L + σ) := Finset.sum_le_sum hfin
        _ = a * BK * kernelSum ^ L + (K : ℝ) * σ := by
          simp_rw [amplitude_mul p d _ hd, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rfl
        _ ≤ _ := by
          rw [pow_succ']
          apply add_le_add _ hσK
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK₀ ha) hpow
    have hrem : 0 ≤ c * a * (kernelSum - BK) := by
      exact mul_nonneg (mul_nonneg hc ha) (sub_nonneg.mpr hK₀)
    have hrec := R_relation p d n hsize
    have hsplit : (∑ i ∈ Finset.range (size n - d - 1), R (p * f (i + 1)) (d + (i + 1)) n) =
        (∑ i ∈ Finset.range K, R (p * f (i + 1)) (d + (i + 1)) n) + rest := by
      dsimp [rest]
      rw [Finset.sum_Ico_eq_sub _ hK]
      ring
    rw [hsplit] at hrec
    have herr_eq : err =
        (∑ i ∈ Finset.range K, R (p * f (i + 1)) (d + (i + 1)) n) - c * a * BK := by
      dsimp [err, BK, a]
      simp_rw [amplitude_mul p d _ hd, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hid : R p d n - c * a =
        (baseNorm p d n - a) - err - rest + c * a * (kernelSum - BK) := by
      rw [herr_eq]
      change R p d n + ((∑ i ∈ Finset.range K, R (p * f (i + 1)) (d + (i + 1)) n) + rest) =
        baseNorm p d n at hrec
      have hprod : c * (1 + kernelSum) = 1 := kernelSum_eq
      linear_combination hrec - a * hprod
    change |R p d n - c * a| ≤ a * kernelSum ^ (L + 1) + ε
    rw [hid]
    have htri := abs_add_le ((baseNorm p d n - a) - err - rest) (c * a * (kernelSum - BK))
    rw [abs_of_nonneg hrem] at htri
    have ht₁ := abs_sub ((baseNorm p d n - a) - err) rest
    rw [abs_of_nonneg hrt] at ht₁
    have ht₂ := abs_sub (baseNorm p d n - a) err
    exact le_of_lt (by linarith only [htri, ht₁, ht₂, hbase, herr, htail, hInv, hK₁, hK₂])

private theorem ratio_limit : Tendsto ratio atTop (𝓝 (Real.sqrt (2 * r))) := by
  have hA : amplitude (1 : Poly) 0 = 1 := by simp [amplitude, Polynomial.coeff_one]
  have hbound : PolyLE 1 (f 0) := by
    rw [f_zero]
    exact fun _ => le_rfl
  change Tendsto ratio atTop (𝓝 limitValue)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one kernelSum_bounds.1 kernelSum_bounds.2
  obtain ⟨L, hL⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).exists
  change kernelSum ^ L < ε / 2 at hL
  have ha := R_approx L (1 : Poly) 0 nn_one hbound (by simp) (ε / 2) (by positivity)
  rw [hA, mul_one, one_mul] at ha
  filter_upwards [ha] with n hn
  have he : R (1 : Poly) 0 n = ratio n := by
    unfold R ratio size
    simp only [Nat.sub_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [Real.dist_eq, ← he]
  linarith

end OMA.OeisA292692

open OMA.OeisA292692 in
theorem OMA.solution : OMA.R_oeis_a292692_R1.H1 := by
  refine ⟨ratio, ratio_limit, ?_⟩
  intro n hn
  change (a n : ℝ) = ratio n * (4 * (n : ℝ)) * ((2 * n).centralBinom : ℝ) /
    4 ^ (2 * n) * (n.centralBinom : ℝ) * (n.factorial : ℝ) * (h (2 * n) n : ℝ)
  have hc : (n.centralBinom : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
      ((2 * n).factorial : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] using
        Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega))
  have he : (D n (f (2 * n)) : ℝ) =
      ((2 * n).centralBinom : ℝ) / 4 ^ (2 * n) *
        (n.centralBinom : ℝ) * (n.factorial : ℝ) * (h (2 * n) n : ℝ) := by
    rw [D_f, b]
    push_cast
    rw [← hc]
    field_simp
  have hd : (0 : ℝ) < (D n (f (2 * n)) : ℝ) := by exact_mod_cast diagonal_pos n
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    _ = ratio n * (4 * (n : ℝ) * (D n (f (2 * n)) : ℝ)) := by
      rw [ratio, D_g, div_mul_cancel₀ _ (by positivity)]
    _ = _ := by rw [he]; ring
