import OMAStatements.S_mo_482516
import Mathlib

open Polynomial

namespace OMA.Helper
open OMA.S_mo_482516

def Rep (f : Poly) (p : ℤ[X]) : Prop := ∀ k, f k = p.coeff k

theorem sumRange_eq (m : ℕ) (h : ℕ → ℤ) : sumRange m h = ∑ i ∈ Finset.range m, h i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem rep_add {f g : Poly} {p q : ℤ[X]} (hf : Rep f p) (hg : Rep g q) :
    Rep (polyAdd f g) (p + q) := by
  intro k; simp [polyAdd, hf k, hg k]

theorem rep_sub {f g : Poly} {p q : ℤ[X]} (hf : Rep f p) (hg : Rep g q) :
    Rep (polySub f g) (p - q) := by
  intro k; simp [polySub, hf k, hg k]

theorem rep_scale (c : ℤ) {f : Poly} {p : ℤ[X]} (hf : Rep f p) :
    Rep (polyScale c f) (C c * p) := by
  intro k; simp [polyScale, hf k]

theorem rep_const (c : ℤ) : Rep (polyConst c) (C c) := by
  intro k; simp only [polyConst, coeff_C]

theorem rep_mono (d : ℕ) : Rep (polyMonomial d) (X ^ d) := by
  intro k; simp [polyMonomial, coeff_X_pow]

theorem rep_mulX {f : Poly} {p : ℤ[X]} (hf : Rep f p) : Rep (polyMulX f) (X * p) := by
  intro k; cases k with
  | zero => simp [polyMulX]
  | succ k => simp [polyMulX, hf k, coeff_X_mul]

theorem rep_mul {f g : Poly} {p q : ℤ[X]} (hf : Rep f p) (hg : Rep g q) :
    Rep (polyMul f g) (p * q) := by
  intro k
  unfold Rep at hf hg
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [polyMul, sumRange_eq, hf, hg]

theorem rep_deriv {f : Poly} {p : ℤ[X]} (hf : Rep f p) : Rep (polyDeriv f) (derivative p) := by
  intro k; simp [polyDeriv, coeff_derivative, hf (k+1)]; ring

theorem rep_sl {s t f : Poly} {S T P : ℤ[X]} (hs : Rep s S) (ht : Rep t T) (hf : Rep f P) :
    Rep (slOp s t f) (S * derivative (derivative P) + T * derivative P) :=
  rep_add (rep_mul hs (rep_deriv (rep_deriv hf))) (rep_mul ht (rep_deriv hf))

theorem polyMul_single (f g : Poly) (d : ℕ) (hg : ∀ j, j ≠ d → g j = 0) (k : ℕ) :
    polyMul f g k = if d ≤ k then f (k - d) * g d else 0 := by
  unfold polyMul; rw [sumRange_eq]
  split_ifs with h
  · rw [Finset.sum_eq_single (k - d)]
    · rw [show k - (k - d) = d by omega]
    · intro i hi hne; simp [hg (k - i) (by simp at hi; omega)]
    · intro hn; simp at hn <;> omega
  · apply Finset.sum_eq_zero; intro i hi; rw [hg (k - i) (by omega)]; ring

theorem d1van (n j : ℕ) (h : j ≠ n - 1) : polyDeriv (polyMonomial n) j = 0 := by
  simp only [polyDeriv, polyMonomial]; rw [if_neg (by omega)]; ring

theorem d2van (n j : ℕ) (h : j ≠ n - 2) : polyDeriv (polyDeriv (polyMonomial n)) j = 0 := by
  simp only [polyDeriv, polyMonomial]; rw [if_neg (by omega)]; ring

theorem slkey (σ τ : Poly) (n k : ℕ) : slOp σ τ (polyMonomial n) k =
    (if n - 2 ≤ k then σ (k - (n - 2)) * polyDeriv (polyDeriv (polyMonomial n)) (n - 2) else 0)
    + (if n - 1 ≤ k then τ (k - (n - 1)) * polyDeriv (polyMonomial n) (n - 1) else 0) := by
  unfold slOp polyAdd
  rw [polyMul_single _ _ _ (d2van n), polyMul_single _ _ _ (d1van n)]

theorem part1 : ∀ (σ τ : Poly),
      degLe (slOp σ τ (polyMonomial 1)) 1 →
      degLe (slOp σ τ (polyMonomial 2)) 2 →
      degLe τ 1 ∧ degLe σ 2 := by
  intro σ τ h1 h2
  have ht : degLe τ 1 := by
    intro k hk
    have := h1 k hk
    rw [slkey] at this
    simpa [polyDeriv, polyMonomial] using this
  refine ⟨ht, ?_⟩
  intro k hk
  have := h2 k hk
  rw [slkey] at this
  simp [polyDeriv, polyMonomial] at this
  rw [if_pos (by omega), ht (k - 1) (by omega)] at this
  omega

theorem part2 : ∀ (σ τ : Poly) (n : Nat),
        degLe σ 2 → degLe τ 1 →
        degLe (slOp σ τ (polyMonomial n)) n ∧
        slOp σ τ (polyMonomial n) n =
          ((n : Int) * ((n : Int) - 1)) * σ 2 + (n : Int) * τ 1 := by
  intro σ τ n hσ hτ
  rcases n with _ | _ | m
  · refine ⟨fun k hk => ?_, ?_⟩ <;> simp [slkey, polyDeriv, polyMonomial]
  · refine ⟨fun k hk => ?_, ?_⟩ <;> simp [slkey, polyDeriv, polyMonomial]
    exact hτ k hk
  · refine ⟨fun k hk => ?_, ?_⟩
    · rw [slkey, hσ _ (by omega), hτ _ (by omega)]; simp
    · rw [slkey, if_pos (by omega), if_pos (by omega)]
      rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 2 - m = 2 by omega, show m + 2 - (m + 1) = 1 by omega]
      simp [polyDeriv, polyMonomial]
      ring

noncomputable def H : ℕ → ℤ[X]
  | 0 => C 1
  | 1 => X ^ 1
  | n + 2 => X * H (n + 1) - C ((n + 1 : ℕ) : ℤ) * H n

theorem rep_H : ∀ n, Rep (hermite n) (H n)
  | 0 => rep_const 1
  | 1 => rep_mono 1
  | n + 2 => rep_sub (rep_mulX (rep_H (n + 1))) (rep_scale _ (rep_H n))

theorem H2 (n : ℕ) : H (n + 2) = X * H (n + 1) - ((n : ℤ[X]) + 1) * H n := by
  simp [H]

theorem H_deriv : ∀ n : ℕ, derivative (H (n + 1)) = ((n : ℤ[X]) + 1) * H n
  | 0 => by simp [H]
  | 1 => by simp [H, derivative_mul]; ring
  | n + 2 => by
    have h1 : derivative (H (n + 2)) = ((n : ℤ[X]) + 2) * H (n + 1) := by
      have := H_deriv (n + 1); push_cast at this; rw [this]; ring
    have h0 := H_deriv n
    have e := H2 n
    have d : derivative (H (n + 3)) = H (n + 2) + X * derivative (H (n + 2))
        - ((n : ℤ[X]) + 2) * derivative (H (n + 1)) := by
      have e2 : H (n + 3) = X * H (n + 2) - ((n : ℤ[X]) + 2) * H (n + 1) := by
        have := H2 (n + 1); push_cast at this; rw [this]; ring
      rw [e2, derivative_sub, derivative_mul, derivative_mul, derivative_X, derivative_add,
        derivative_natCast, derivative_ofNat]
      ring
    push_cast
    show derivative (H (n + 3)) = _
    linear_combination d + X * h1 - ((n : ℤ[X]) + 2) * h0 - ((n : ℤ[X]) + 2) * e

theorem H_ode (n : ℕ) : C 1 * derivative (derivative (H n)) + C (-1) * X ^ 1 * derivative (H n)
    = C (-(n : ℤ)) * H n := by
  rcases n with _ | _ | n
  · simp [H]
  · simp [H]
  · have h1 : derivative (H (n + 2)) = ((n : ℤ[X]) + 2) * H (n + 1) := by
      have := H_deriv (n + 1); push_cast at this; rw [this]; ring
    have h0 := H_deriv n
    have h2 : derivative (derivative (H (n + 2))) = ((n : ℤ[X]) + 2) * derivative (H (n + 1)) := by
      rw [h1, derivative_mul, derivative_add, derivative_natCast, derivative_ofNat]; ring
    have e := H2 n
    simp only [map_one, one_mul, map_neg, map_natCast, pow_one]
    push_cast
    linear_combination h2 + ((n : ℤ[X]) + 2) * h0 - X * h1 + ((n : ℤ[X]) + 2) * e

noncomputable def Tc : ℕ → ℤ[X]
  | 0 => C 1
  | 1 => X ^ 1
  | n + 2 => C 2 * (X * Tc (n + 1)) - Tc n

noncomputable def Uc : ℕ → ℤ[X]
  | 0 => C 1
  | 1 => C 2 * X ^ 1
  | n + 2 => C 2 * (X * Uc (n + 1)) - Uc n

noncomputable def Lg : ℕ → ℤ[X]
  | 0 => C 1
  | 1 => C 1 - X ^ 1
  | n + 2 => C ((2 * n + 3 : ℕ) : ℤ) * Lg (n + 1) - X * Lg (n + 1)
      - C (((n + 1) * (n + 1) : ℕ) : ℤ) * Lg n

noncomputable def Q : ℕ → ℤ[X]
  | 0 => C 1
  | 1 => C (-2) * X ^ 1
  | 2 => C 1
  | _ + 3 => C 0

theorem rep_T : ∀ n, Rep (chebT n) (Tc n)
  | 0 => rep_const 1
  | 1 => rep_mono 1
  | n + 2 => rep_sub (rep_scale 2 (rep_mulX (rep_T (n + 1)))) (rep_T n)

theorem rep_U : ∀ n, Rep (chebU n) (Uc n)
  | 0 => rep_const 1
  | 1 => rep_scale 2 (rep_mono 1)
  | n + 2 => rep_sub (rep_scale 2 (rep_mulX (rep_U (n + 1)))) (rep_U n)

theorem rep_L : ∀ n, Rep (laguerreInt n) (Lg n)
  | 0 => rep_const 1
  | 1 => rep_sub (rep_const 1) (rep_mono 1)
  | n + 2 => rep_sub (rep_sub (rep_scale _ (rep_L (n + 1))) (rep_mulX (rep_L (n + 1))))
      (rep_scale _ (rep_L n))

theorem rep_Q : ∀ j, Rep (chebDenom j) (Q j)
  | 0 => rep_const 1
  | 1 => rep_scale (-2) (rep_mono 1)
  | 2 => rep_const 1
  | _ + 3 => rep_const 0

theorem fps_key (A : FPS) (P : ℕ → ℤ[X]) (hA : ∀ m, Rep (A m) (P m)) (n k : ℕ) :
    fpsMul chebDenom A n k = (∑ j ∈ Finset.range (n + 1), Q j * P (n - j)).coeff k := by
  unfold fpsMul; rw [sumRange_eq, finsetSum_coeff]
  exact Finset.sum_congr rfl (fun j _ => rep_mul (rep_Q j) (hA _) k)

theorem Q3 (j : ℕ) : Q (j + 3) = 0 := by simp [Q]

theorem fps0 (P : ℕ → ℤ[X]) : ∑ j ∈ Finset.range (0 + 1), Q j * P (0 - j) = P 0 := by
  simp [Q]

theorem fps1 (P : ℕ → ℤ[X]) : ∑ j ∈ Finset.range (1 + 1), Q j * P (1 - j) = P 1 - 2 * X * P 0 := by
  simp [Finset.sum_range_succ, Q]; ring

theorem fps2 (P : ℕ → ℤ[X]) (n : ℕ) : ∑ j ∈ Finset.range (n + 2 + 1), Q j * P (n + 2 - j)
    = P (n + 2) - 2 * X * P (n + 1) + P n := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∀ j ∈ Finset.range n, Q (j + 1 + 1 + 1) * P (n + 2 - (j + 1 + 1 + 1)) = 0 := by
    intro j _; rw [Q3 j]; simp
  rw [Finset.sum_eq_zero this]
  simp [Q]; ring

theorem T2 (n : ℕ) : Tc (n + 2) = 2 * X * Tc (n + 1) - Tc n := by
  simp [Tc]; ring

theorem U2 (n : ℕ) : Uc (n + 2) = 2 * X * Uc (n + 1) - Uc n := by
  simp [Uc]; ring

theorem L2 (n : ℕ) : Lg (n + 2) = (2 * (n : ℤ[X]) + 3 - X) * Lg (n + 1) - ((n : ℤ[X]) + 1) ^ 2 * Lg n := by
  simp [Lg]; ring

theorem T_A : ∀ n : ℕ, (1 - X ^ 2) * derivative (Tc (n + 1)) = ((n : ℤ[X]) + 1) * (Tc n - X * Tc (n + 1))
  | 0 => by simp [Tc]; ring
  | 1 => by simp [Tc, derivative_mul]; ring
  | n + 2 => by
    have a1 : (1 - X ^ 2) * derivative (Tc (n + 2)) = ((n : ℤ[X]) + 2) * (Tc (n + 1) - X * Tc (n + 2)) := by
      have := T_A (n + 1); push_cast at this; rw [this]; ring
    have a0 := T_A n
    have e1 := T2 n
    have e2 : Tc (n + 3) = 2 * X * Tc (n + 2) - Tc (n + 1) := T2 (n + 1)
    have d : derivative (Tc (n + 3)) = 2 * Tc (n + 2) + 2 * X * derivative (Tc (n + 2))
        - derivative (Tc (n + 1)) := by
      rw [e2, derivative_sub, derivative_mul, derivative_mul, derivative_X, derivative_ofNat]; ring
    push_cast
    show (1 - X ^ 2) * derivative (Tc (n + 3)) = _
    linear_combination (1 - X ^ 2) * d + 2 * X * a1 - a0 + ((n : ℤ[X]) + 3) * X * e2
      - ((n : ℤ[X]) + 1) * e1

theorem T_B : ∀ n : ℕ, (1 - X ^ 2) * derivative (derivative (Tc n)) - X * derivative (Tc n)
    = -((n : ℤ[X]) ^ 2) * Tc n
  | 0 => by simp [Tc]
  | 1 => by simp [Tc]
  | n + 2 => by
    have b1 : (1 - X ^ 2) * derivative (derivative (Tc (n + 1))) - X * derivative (Tc (n + 1))
        = -((n : ℤ[X]) + 1) ^ 2 * Tc (n + 1) := by
      exact_mod_cast T_B (n + 1)
    have b0 := T_B n
    have a0 := T_A n
    have e1 := T2 n
    have d1 : derivative (Tc (n + 2)) = 2 * Tc (n + 1) + 2 * X * derivative (Tc (n + 1))
        - derivative (Tc n) := by
      rw [e1, derivative_sub, derivative_mul, derivative_mul, derivative_X, derivative_ofNat]; ring
    have dd1 : derivative (derivative (Tc (n + 2))) = 4 * derivative (Tc (n + 1))
        + 2 * X * derivative (derivative (Tc (n + 1))) - derivative (derivative (Tc n)) := by
      rw [d1, derivative_sub, derivative_add, derivative_mul, derivative_mul, derivative_mul,
        derivative_X, derivative_ofNat]; ring
    push_cast
    linear_combination (1 - X ^ 2) * dd1 - X * d1 + 2 * X * b1 - b0 + 4 * a0
      + ((n : ℤ[X]) + 2) ^ 2 * e1

theorem L_C : ∀ n : ℕ, X * derivative (Lg (n + 1)) = ((n : ℤ[X]) + 1) * Lg (n + 1) - ((n : ℤ[X]) + 1) ^ 2 * Lg n
  | 0 => by simp [Lg]
  | 1 => by simp [Lg, derivative_mul]; ring
  | n + 2 => by
    have c1 : X * derivative (Lg (n + 2)) = ((n : ℤ[X]) + 2) * Lg (n + 2) - ((n : ℤ[X]) + 2) ^ 2 * Lg (n + 1) := by
      have := L_C (n + 1); push_cast at this; rw [this]; ring
    have c0 := L_C n
    have e1 := L2 n
    have e2 : Lg (n + 3) = (2 * (n : ℤ[X]) + 5 - X) * Lg (n + 2) - ((n : ℤ[X]) + 2) ^ 2 * Lg (n + 1) := by
      have := L2 (n + 1); push_cast at this; rw [this]; ring
    have d : derivative (Lg (n + 3)) = (2 * (n : ℤ[X]) + 5 - X) * derivative (Lg (n + 2)) - Lg (n + 2)
        - ((n : ℤ[X]) + 2) ^ 2 * derivative (Lg (n + 1)) := by
      rw [e2]; simp [derivative_mul, derivative_pow]; ring
    push_cast
    show X * derivative (Lg (n + 3)) = _
    linear_combination X * d + (2 * (n : ℤ[X]) + 5 - X) * c1 - ((n : ℤ[X]) + 2) ^ 2 * c0
      - ((n : ℤ[X]) + 3) * e2 + ((n : ℤ[X]) + 2) ^ 2 * e1

theorem L_A : ∀ n : ℕ, derivative (Lg (n + 1)) - ((n : ℤ[X]) + 1) * derivative (Lg n) = -((n : ℤ[X]) + 1) * Lg n
  | 0 => by simp [Lg]
  | n + 1 => by
    have a := L_A n
    have c0 := L_C n
    have e1 := L2 n
    have d1 : derivative (Lg (n + 2)) = (2 * (n : ℤ[X]) + 3 - X) * derivative (Lg (n + 1)) - Lg (n + 1)
        - ((n : ℤ[X]) + 1) ^ 2 * derivative (Lg n) := by
      rw [e1]; simp [derivative_mul, derivative_pow]; ring
    push_cast
    show derivative (Lg (n + 2)) - _ = _
    linear_combination d1 + ((n : ℤ[X]) + 1) * a - c0

theorem L_B : ∀ n : ℕ, X * derivative (derivative (Lg n)) + (1 - X) * derivative (Lg n) = -(n : ℤ[X]) * Lg n
  | 0 => by simp [Lg]
  | n + 1 => by
    have a := L_A n
    have c0 := L_C n
    have dc0 : derivative (Lg (n + 1)) + X * derivative (derivative (Lg (n + 1)))
        = ((n : ℤ[X]) + 1) * derivative (Lg (n + 1)) - ((n : ℤ[X]) + 1) ^ 2 * derivative (Lg n) := by
      have := congrArg derivative c0
      simp [derivative_mul, derivative_pow] at this
      linear_combination this
    push_cast
    linear_combination dc0 + ((n : ℤ[X]) + 1) * a - c0

end OMA.Helper

open OMA.Helper OMA.S_mo_482516 in
theorem OMA.solution : type_of% @OMA.S_mo_482516.main := by
  refine ⟨part1, part2, ?_, ?_, ?_, by decide⟩
  · intro n k
    constructor
    · rw [rep_deriv (rep_H (n + 1)) k, rep_scale _ (rep_H n) k, H_deriv]
      simp
    · rw [rep_sl (rep_const 1) (rep_scale (-1) (rep_mono 1)) (rep_H n) k,
        rep_scale _ (rep_H n) k, H_ode]
  · intro n k
    refine ⟨?_, ?_, ?_⟩
    · rw [rep_sl (rep_sub (rep_const 1) (rep_mono 2)) (rep_scale (-1) (rep_mono 1)) (rep_T n) k,
        rep_scale _ (rep_T n) k]
      congr 1
      have := T_B n
      simp
      linear_combination this
    · rw [fps_key chebU Uc rep_U]
      rcases n with _ | _ | n
      · rw [fps0]; simp [Uc, polyConst]; rw [coeff_one]
      · rw [fps1]; simp [Uc]
      · rw [fps2, U2]; simp
    · rw [fps_key chebT Tc rep_T]
      rcases n with _ | _ | n
      · rw [fps0]; simp [Tc, polyConst]; rw [coeff_one]
      · rw [fps1, rep_scale _ (rep_mono 1) k]; simp [Tc]; ring_nf
      · rw [fps2, T2]; simp
  · intro n k
    constructor
    · rw [rep_sub (rep_deriv (rep_L (n + 1))) (rep_scale _ (rep_deriv (rep_L n))) k,
        rep_scale _ (rep_L n) k]
      congr 1
      have := L_A n
      simp
      linear_combination this
    · rw [rep_sl (rep_mono 1) (rep_sub (rep_const 1) (rep_mono 1)) (rep_L n) k,
        rep_scale _ (rep_L n) k]
      congr 1
      have := L_B n
      simp
      linear_combination this
