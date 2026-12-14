import OMAReductions.R_oeis_a008978_R1
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.PowerSeries.Order

-- Step oeis-a008978.R1.H2: hypothesis H2 of reduction oeis-a008978.R1
-- The merged root proof is copied verbatim below (only its final theorem is renamed from
-- OMA.solution to OMA.rootSolution_oeis_a008978); credit to its authors as stated in its header.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a008978.lean (author @hungryfish123)
-- Step proof (@YevhenDiachenko0): the root theorem needs some E with E(0) = 1 and
-- X E' = E B; W13A008978.ecoef builds one by the recursion (n+1) e_{n+1} = sum b_{k+1} e_{n-k},
-- and the second conjunct of the root theorem gives integrality of F.
/-
Copyright (c) 2026 Seiichi Manyama. All rights reserved.
Released under Apache 2.0 license.
Lagrange–Bürmann lemmas adapted from Seiichi Manyama, commit 21d5273c20a3771ded85855b0f429fdc76c1b080.
https://github.com/manman4/mathlib4/blob/21d5273c20a3771ded85855b0f429fdc76c1b080/Mathlib/RingTheory/PowerSeries/LagrangeInversion.lean
-/

namespace PowerSeries


open Finset

section CommRing

variable {R : Type*} [CommRing R]
variable {P Y : R⟦X⟧}

private lemma bala_constantCoeff_eq_zero (hY : Y = X * P.subst Y) : Y.constantCoeff = 0 := by
  simpa using congrArg constantCoeff hY

private lemma bala_hasSubst_of_fixedPoint (hY : Y = X * P.subst Y) : HasSubst Y :=
  HasSubst.of_constantCoeff_zero' (bala_constantCoeff_eq_zero hY)

end CommRing


private theorem bala_coeff_subst {R : Type*} [CommRing R] {P Y : PowerSeries R}
    (hY : Y = X * P.subst Y) (f : PowerSeries R) (n : ℕ) :
    coeff n (f.subst Y) = ∑ d ∈ range (n + 1), coeff d f * coeff n (Y ^ d) := by
  rw [coeff_subst' (bala_hasSubst_of_fixedPoint hY)]
  rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · simp only [smul_eq_mul]
  · intro d hd
    by_contra hn
    have hzero : coeff n (Y ^ d) = 0 := by
      nth_rw 1 [hY]
      rw [mul_pow, coeff_X_pow_mul', if_neg (by simpa using hn)]
    exact hd (by simp [hzero])

private theorem bala_coeff_derivative_mul {R : Type*} [CommRing R] (f g : PowerSeries R)
    (n : ℕ) :
    coeff n (derivative R f * g) =
      ∑ d ∈ range (n + 2), coeff d f * (d • coeff (n + 1 - d) g) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j =>
    coeff i (derivative R f) * coeff j g)]
  conv_rhs => rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ']
  simp only [zero_nsmul, mul_zero, add_zero]
  refine sum_congr rfl fun d hd => ?_
  simp [coeff_derivative, nsmul_eq_mul, mul_left_comm, mul_comm]

section TorsionFree

variable {R : Type*} [CommRing R] [IsAddTorsionFree R]
variable {P Y : R⟦X⟧}
variable (hY : Y = X * P.subst Y)
include hY

private theorem bala_lagrange_inversion_coeff_pow_of_le {m k : ℕ} (hk : k ≤ m + 1) :
    (m + 1) • (Y ^ k).coeff (m + 1) = k • (P ^ (m + 1)).coeff (m + 1 - k) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    obtain ⟨t, hmt⟩ := Nat.exists_eq_add_of_le hk
    have hcoe : (Y ^ k).coeff (m + 1) = coeff t ((P ^ k).subst Y) := by
      nth_rw 1 [hmt, hY, mul_pow, ← subst_pow (bala_hasSubst_of_fixedPoint hY), add_comm k t,
        coeff_X_pow_mul]
    rcases t with _ | t
    · rw [hcoe, bala_coeff_subst hY, hmt]
      simp
    have hih : ∀ l ∈ range (t + 2), (t + 1) • ((P ^ k).coeff l * (Y ^ l).coeff (t + 1)) =
        (P ^ k).coeff l * (l • (P ^ (t + 1)).coeff (t + 1 - l)) := by
      intro l hl
      rw [← mul_smul_comm, ih t (by omega) (mem_range_succ_iff.mp hl)]
    have hpoly : (k + t + 1) • (d⁄dX R (P ^ k) * P ^ (t + 1)) = k • d⁄dX R (P ^ (k + (t + 1))) := by
      rw [derivative_pow, derivative_pow, Nat.sub_add_comm hk0, pow_add]
      push_cast
      ring
    have hcoeff : (k + t + 1) • (d⁄dX R (P ^ k) * P ^ (t + 1)).coeff t =
        k • (t + 1) • (P ^ (k + (t + 1))).coeff (t + 1) := by
      simpa only [map_nsmul, coeff_derivative, ← Nat.cast_add_one, ← nsmul_eq_mul'] using
        congrArg (coeff t) hpoly
    have hsum : (t + 1) • (Y ^ k).coeff (m + 1) = (d⁄dX R (P ^ k) * P ^ (t + 1)).coeff t := by
      rw [hcoe, bala_coeff_subst hY, smul_sum,
        bala_coeff_derivative_mul]
      exact sum_congr rfl hih
    apply nsmul_right_injective (Nat.succ_ne_zero t)
    simp [hmt] at *
    linear_combination (k + t + 1) • hsum + hcoeff
/-- Lagrange–Bürmann coefficient transfer, adapted from Manyama's formalization. -/
theorem bala_lagrange_burmann_coeff (n : ℕ) (H : R⟦X⟧) :
    (n + 1) • coeff (n + 1) (H.subst Y) = (d⁄dX R H * P ^ (n + 1)).coeff n := by
  rw [bala_coeff_subst hY, smul_sum, bala_coeff_derivative_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← mul_smul_comm, bala_lagrange_inversion_coeff_pow_of_le hY (mem_range_succ_iff.mp hi)]

end TorsionFree

end PowerSeries

namespace PowerSeries

theorem bala_exists_integral_inverse (EI : PowerSeries ℤ)
    (hEI : constantCoeff EI = 1) :
    ∃ YI : PowerSeries ℤ, YI.constantCoeff = 0 ∧
      (X * EI ^ 120).subst YI = X := by
  let W : PowerSeries ℤ := X * EI ^ 120
  have hW : W.constantCoeff = 0 := by simp [W]
  have hW1 : W.coeff 1 = 1 := by
    simpa [W, coeff_zero_eq_constantCoeff_apply, hEI] using coeff_X_pow_mul (EI ^ 120) 1 0
  have hWu : IsUnit (W.coeff 1) := hW1 ▸ isUnit_one
  exact ⟨W.substInvOfIsUnit hWu, constantCoeff_substInvOfIsUnit W hWu,
    subst_substInvOfIsUnit_right W hW hWu⟩

theorem bala_fixedPoint_of_subst (e : (PowerSeries ℚ)ˣ) {Y : PowerSeries ℚ}
    (hY0 : Y.constantCoeff = 0)
    (hY : (X * (↑e : PowerSeries ℚ) ^ 120).subst Y = X) :
    Y = X * (((↑e⁻¹ : PowerSeries ℚ) ^ 120).subst Y) := by
  have hYs := HasSubst.of_constantCoeff_zero' hY0
  rw [subst_mul hYs, subst_X hYs] at hY
  rw [← hY, mul_assoc, ← subst_mul hYs, ← mul_pow, Units.mul_inv, one_pow]
  rw [← coe_substAlgHom hYs, map_one, mul_one]

end PowerSeries

namespace PowerSeries

private theorem bala_derivative_zpow_units (e : (PowerSeries ℚ)ˣ) (k : ℤ) :
    derivative ℚ (↑(e ^ k) : PowerSeries ℚ) =
      (k : ℚ) • ((↑(e ^ (k - 1)) : PowerSeries ℚ) * derivative ℚ ↑e) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      rw [show ((Int.ofNat (n + 1)) - 1) = (n : ℤ) by simp [Int.ofNat_eq_natCast]]
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, derivative_pow,
        Nat.add_sub_cancel, Int.cast_natCast]
      rw [Algebra.smul_def]
      simp [mul_assoc]
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      show -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) by omega]
    simp only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, derivative_pow, derivative_inv, Nat.add_sub_cancel]
    rw [Algebra.smul_def, map_neg, map_natCast, pow_add]
    ring

end PowerSeries

namespace PowerSeries

private theorem bala_diag_substitution (e : (PowerSeries ℚ)ˣ)
    {Y : PowerSeries ℚ} (hY0 : Y.constantCoeff = 0)
    (hY : (X * (↑e : PowerSeries ℚ) ^ 120).subst Y = X)
    (n q : ℕ) :
    ((n + 1 : ℕ) : ℚ) * coeff (n + 1) (((↑e : PowerSeries ℚ).subst Y) ^ q) =
      (q : ℚ) * coeff n ((↑(e ^ ((q : ℤ) - 1 - 120 * (n + 1))) : PowerSeries ℚ) *
        derivative ℚ (↑e : PowerSeries ℚ)) := by
  have hYs := HasSubst.of_constantCoeff_zero' hY0
  let P : PowerSeries ℚ := ↑(e ^ (-120 : ℤ))
  have hf : Y = X * P.subst Y := by
    have hP : P = (↑e⁻¹ : PowerSeries ℚ) ^ 120 := by
      change (↑(e ^ (-((120 : ℕ) : ℤ))) : PowerSeries ℚ) = _
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hP]
    exact bala_fixedPoint_of_subst e hY0 hY
  have h := bala_lagrange_burmann_coeff hf n ((↑e : PowerSeries ℚ) ^ q)
  rw [subst_pow hYs] at h
  have hD := bala_derivative_zpow_units e (q : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast] at hD
  have hp : P ^ (n + 1) =
      (↑(e ^ (-120 * ((n + 1 : ℕ) : ℤ))) : PowerSeries ℚ) := by
    dsimp [P]
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [hD, hp, smul_mul_assoc, map_smul] at h
  simp only [smul_eq_mul, nsmul_eq_mul] at h
  convert h using 3
  rw [mul_right_comm, ← Units.val_mul, ← zpow_add]
  congr 3

private theorem bala_power_diff_factor (F G : PowerSeries ℚ)
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1) (q : ℕ) :
    ∃ S : PowerSeries ℚ, F ^ q - G ^ q = (F - G) * S ∧ S.constantCoeff = q := by
  induction q with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨S, hS, hS0⟩ := ih
    refine ⟨F * S + G ^ q, ?_, ?_⟩
    · rw [pow_succ', pow_succ']
      linear_combination F * hS
    · simp [hF, hG, hS0, Nat.cast_succ]

theorem bala_diagonal_unique {F G : PowerSeries ℚ}
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1)
    (hFG : ∀ n : ℕ, 0 < n → coeff n (F ^ (120 * n)) = coeff n (G ^ (120 * n))) :
    F = G := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [coeff_zero_eq_constantCoeff_apply] using hF.trans hG.symm
    have hd : X ^ n ∣ F - G := X_pow_dvd_iff.mpr fun i hi => by
      rw [map_sub, ih i hi, sub_self]
    obtain ⟨S, hS⟩ := hd
    obtain ⟨T, hT, hT0⟩ := bala_power_diff_factor F G hF hG (120 * n)
    have hc : ∀ W : PowerSeries ℚ, coeff n (X ^ n * W) = W.constantCoeff := by
      intro W
      simpa [coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul W n 0
    have hz : coeff n (F ^ (120 * n) - G ^ (120 * n)) = 0 := by
      rw [map_sub, hFG n (by omega), sub_self]
    rw [hT, hS, mul_assoc, hc, map_mul, hT0] at hz
    have hSq : S.constantCoeff = 0 := (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast
      (show 120 * n ≠ 0 by omega))
    apply sub_eq_zero.mp
    rw [← map_sub, hS, hc, hSq]

end PowerSeries

namespace PowerSeries

private theorem bala_map_subst_int (f y : PowerSeries ℤ) (hy : y.constantCoeff = 0) :
    map (Int.castRingHom ℚ) (f.subst y) =
      (map (Int.castRingHom ℚ) f).subst (map (Int.castRingHom ℚ) y) :=
  map_subst (HasSubst.of_constantCoeff_zero' hy) f

private theorem bala_constantCoeff_map_int (f : PowerSeries ℤ) :
    (map (Int.castRingHom ℚ) f).constantCoeff = (f.constantCoeff : ℚ) := rfl

theorem bala_inversion_transfer
    (b : ℕ → ℚ) (E F : PowerSeries ℚ) (e : (PowerSeries ℚ)ˣ)
    (he : (↑e : PowerSeries ℚ) = E)
    (hE : E.constantCoeff = 1)
    (hDE : X * derivative ℚ E = E * mk b)
    (hF : F.constantCoeff = 1)
    (hFd : ∀ n : ℕ, 0 < n → coeff n (F ^ (120 * n)) = (120 : ℚ) * b n)
    (hEI : ∃ EI : PowerSeries ℤ, EI.map (Int.castRingHom ℚ) = E) :
    (∃ FI : PowerSeries ℤ, FI.map (Int.castRingHom ℚ) = F) ∧
    (∀ r n : ℕ, 0 < n → ((r : ℚ) - 120) * coeff n (F ^ (r * n)) =
      (r : ℚ) * coeff n (↑(e ^ (((r : ℤ) - 120) * (n : ℤ))) : PowerSeries ℚ)) := by
  obtain ⟨EI, hEI⟩ := hEI
  have hEI' : EI.constantCoeff = 1 := by
    have ha : (↑EI.constantCoeff : ℚ) = 1 := by
      simpa [← hEI, bala_constantCoeff_map_int] using hE
    exact_mod_cast ha
  obtain ⟨YI, hYI0, hYIX⟩ := bala_exists_integral_inverse EI hEI'
  let Y := YI.map (Int.castRingHom ℚ)
  have hY0 : Y.constantCoeff = 0 := by simp [Y, bala_constantCoeff_map_int, hYI0]
  have hYX : (X * (↑e : PowerSeries ℚ) ^ 120).subst Y = X := by
    have hm := congrArg (map (Int.castRingHom ℚ)) hYIX
    rw [bala_map_subst_int _ _ hYI0] at hm
    simpa [Y, he, map_X, hEI] using hm
  let F0 : PowerSeries ℚ := E.subst Y
  have hF0 : F0.constantCoeff = 1 := by
    dsimp only [F0]
    rw [← coeff_zero_eq_constantCoeff_apply,
      bala_coeff_subst (bala_fixedPoint_of_subst e hY0 hYX), Finset.sum_range_one]
    simpa [coeff_zero_eq_constantCoeff_apply] using hE
  have hlog : X * ((↑e⁻¹ : PowerSeries ℚ) * derivative ℚ ↑e) = mk b := by
    calc
      _ = (↑e⁻¹ : PowerSeries ℚ) * (X * derivative ℚ ↑e) := by ring
      _ = mk b := by
        rw [he, hDE, ← he, ← mul_assoc, Units.inv_mul, one_mul]
  have hdiag0 : ∀ n : ℕ, 0 < n →
      coeff n (F0 ^ (120 * n)) = (120 : ℚ) * b n := by
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hc := bala_diag_substitution e hY0 hYX j (120 * (j + 1))
    have hx : ((120 * (j + 1) : ℕ) : ℤ) - 1 - 120 * (↑j + 1) = -1 := by
      push_cast
      ring
    rw [hx, zpow_neg_one, he] at hc
    have hl := congrArg (coeff (j + 1)) hlog
    have hX (U : PowerSeries ℚ) : coeff (j + 1) (X * U) = coeff j U := by
      simpa using coeff_X_pow_mul U 1 j
    rw [hX, coeff_mk, he] at hl
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℚ) ≠ 0)
    dsimp only [F0]
    rw [hc, hl, Nat.cast_mul]
    ring
  have hFF0 : F = F0 := bala_diagonal_unique hF hF0 (fun n hn => (hFd n hn).trans (hdiag0 n hn).symm)
  constructor
  · refine ⟨EI.subst YI, ?_⟩
    rw [bala_map_subst_int _ _ hYI0, hEI, hFF0]
  · intro r n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let s : ℤ := (r : ℤ) - 120
    have hc := bala_diag_substitution e hY0 hYX j (r * (j + 1))
    have hexp : ((r * (j + 1) : ℕ) : ℤ) - 1 - 120 * (↑j + 1) =
        s * ((j + 1 : ℕ) : ℤ) - 1 := by
      dsimp [s]
      push_cast
      ring
    rw [hexp, he] at hc
    have hd := congrArg (coeff j) (bala_derivative_zpow_units e (s * ((j + 1 : ℕ) : ℤ)))
    rw [coeff_derivative, map_smul, he] at hd
    rw [hFF0]
    change ((r : ℚ) - 120) * coeff (j + 1) (F0 ^ (r * (j + 1))) =
      (r : ℚ) * coeff (j + 1) (↑(e ^ (s * ((j + 1 : ℕ) : ℤ))) : PowerSeries ℚ)
    rw [← show (s : ℚ) = (r : ℚ) - 120 by simp [s]]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℚ) ≠ 0)
    simp only [F0, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul, Int.cast_mul, Int.cast_add,
      Int.cast_one, Int.cast_natCast] at hc hd ⊢
    linear_combination (s : ℚ) * hc - (r : ℚ) * hd

end PowerSeries

namespace OMA.R_oeis_a008978_R2

open PowerSeries
open OMA.S_oeis_a008978 (a)
open scoped BigOperators

/-- Arithmetic inputs for the normalized five-part multinomial sequence.
The third clause states a relative congruence with a denominator prime to `p`.
The final clause records the truncated Legendre carry bound, including at `p = 5`. -/
def H1 : Prop :=
  let b : ℕ → ℚ := fun n => if n = 0 then 0 else a n / 120
  (∀ n, ∃ z : ℤ, b n = (z : ℚ)) ∧
  (∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
    ∃ z : ℤ, b (m * p ^ k) - b (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ)) ∧
  (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m k : ℕ, 0 < m → 0 < k →
    ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
      (d : ℚ) * (b (m * p ^ k) - b (m * p ^ (k - 1))) =
        (p : ℚ) ^ (3 * k) * b (m * p ^ (k - 1)) * (z : ℚ)) ∧
  (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n →
    ∃ z : ℤ, b n =
      (p : ℚ) ^ ((∑ h ∈ Finset.Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
        (if p = 5 then 1 else 0)) * (z : ℚ))

/-- The partition expansion theorem for a logarithmic derivative with the
given Gauss, relative scaling, and carry estimates. The signed exponent is
retained on the right to preserve its contribution to the congruence. -/
def H2 : Prop :=
  ∀ (b : ℕ → ℚ) (E : PowerSeries ℚ) (e : (PowerSeries ℚ)ˣ),
    b 0 = 0 →
    (∀ n, ∃ z : ℤ, b n = (z : ℚ)) →
    (∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z : ℤ, b (m * p ^ k) - b (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ)) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) * (b (m * p ^ k) - b (m * p ^ (k - 1))) =
          (p : ℚ) ^ (3 * k) * b (m * p ^ (k - 1)) * (z : ℚ)) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n →
      ∃ z : ℤ, b n =
        (p : ℚ) ^ ((∑ h ∈ Finset.Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
          (if p = 5 then 1 else 0)) * (z : ℚ)) →
    (↑e : PowerSeries ℚ) = E → constantCoeff E = 1 →
    X * derivative ℚ E = E * PowerSeries.mk b →
    (∃ EI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) EI = E) ∧
    (∀ (r : ℤ) (p : ℕ), p.Prime → 5 ≤ p → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) *
          (coeff (m * p ^ k) (↑(e ^ (r * (m * p ^ k : ℕ))) : PowerSeries ℚ) -
            coeff (m * p ^ (k - 1))
              (↑(e ^ (r * (m * p ^ (k - 1) : ℕ))) : PowerSeries ℚ)) =
          (p : ℚ) ^ (3 * k) * (r : ℚ) * (z : ℚ))

theorem power_coeff_integer {G : PowerSeries ℚ}
    (hG : ∃ GI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) GI = G)
    (n j : ℕ) : ∃ z : ℤ, coeff n (G ^ j) = (z : ℚ) := by
  obtain ⟨GI, rfl⟩ := hG
  refine ⟨coeff n (GI ^ j), ?_⟩
  rw [← map_pow, PowerSeries.coeff_map]
  rfl

private theorem power_coeff_sub_integer {G : PowerSeries ℚ}
    (hG : ∃ GI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) GI = G)
    (n m j l : ℕ) : ∃ z : ℤ, coeff n (G ^ j) - coeff m (G ^ l) = (z : ℚ) := by
  obtain ⟨x, hx⟩ := power_coeff_integer hG n j
  obtain ⟨y, hy⟩ := power_coeff_integer hG m l
  exact ⟨x - y, by rw [hx, hy, Int.cast_sub]⟩

private theorem clear_prime_denominator {p t : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : ∃ a : ℤ, x = (a : ℚ))
    (h : ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧ (d : ℚ) * x = (p : ℚ) ^ t * (z : ℚ)) :
    ∃ z : ℤ, x = (p : ℚ) ^ t * (z : ℚ) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨z, d, hd, h⟩ := h
  have heq : d * a = (p : ℤ) ^ t * z := by exact_mod_cast h
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdiv : (p : ℤ) ^ t ∣ d * a := ⟨z, heq⟩
  obtain ⟨w, hw⟩ := hp'.pow_dvd_of_dvd_mul_left t hd hdiv
  exact ⟨w, by exact_mod_cast hw⟩

private theorem signed_pow_nat {E : PowerSeries ℚ} (e : (PowerSeries ℚ)ˣ)
    (he : (↑e : PowerSeries ℚ) = E) (r n : ℕ) :
    (↑(e ^ ((r : ℤ) * (n : ℤ))) : PowerSeries ℚ) = E ^ (r * n) := by
  rw [← Int.natCast_mul, zpow_natCast, Units.val_pow_eq_pow_val, he]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a008978.main := by
  intro h1 h2 E F hE₀ hE hF₀ hF
  let b : ℕ → ℚ := fun n => if n = 0 then 0 else a n / 120
  change X * derivative ℚ E = E * PowerSeries.mk b at hE
  change _ ∧ _ ∧ _ ∧ _ at h1
  obtain ⟨hBI, hGauss, hRatio, hCarry⟩ := h1
  have hb₀ : b 0 = 0 := by simp [b]
  have heUnit : IsUnit E := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hE₀])
  obtain ⟨e, he⟩ := heUnit
  obtain ⟨hEI, hEcong⟩ := h2 b E e hb₀ hBI hGauss hRatio hCarry he hE₀ hE
  have hA (n : ℕ) (hn : 0 < n) : a n = 120 * b n := by
    simp only [b, if_neg hn.ne']
    ring
  have hF' (n : ℕ) (hn : 0 < n) : coeff n (F ^ (120 * n)) = (120 : ℚ) * b n :=
    (hF n).trans (hA n hn)
  obtain ⟨hFI, hBridge⟩ := PowerSeries.bala_inversion_transfer b E F e he hE₀ hE hF₀ hF' hEI
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simpa using power_coeff_integer hEI n 1
  · intro n
    simpa using power_coeff_integer hFI n 1
  · intro r hr p hp hp₅ m hm k hk
    let N : ℕ := m * p ^ k
    let M : ℕ := m * p ^ (k - 1)
    have hN : 0 < N := Nat.mul_pos hm (pow_pos hp.pos _)
    have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
    change (∃ z : ℤ, coeff N (E ^ (r * N)) - coeff M (E ^ (r * M)) =
      (p : ℚ) ^ (3 * k) * (z : ℚ)) ∧
      (∃ z : ℤ, coeff N (F ^ (r * N)) - coeff M (F ^ (r * M)) =
        (p : ℚ) ^ (3 * k) * (z : ℚ))
    constructor
    · apply clear_prime_denominator hp (power_coeff_sub_integer hEI N M (r * N) (r * M))
      obtain ⟨z, d, hd, h⟩ := hEcong (r : ℤ) p hp hp₅ m k hm hk
      change (d : ℚ) * (coeff N (↑(e ^ ((r : ℤ) * (N : ℤ)))) -
        coeff M (↑(e ^ ((r : ℤ) * (M : ℤ))))) = (p : ℚ) ^ (3 * k) * ((r : ℤ) : ℚ) * z at h
      rw [signed_pow_nat e he r N, signed_pow_nat e he r M] at h
      exact ⟨(r : ℤ) * z, d, hd, by rw [h, Int.cast_mul]; ring⟩
    · apply clear_prime_denominator hp (power_coeff_sub_integer hFI N M (r * N) (r * M))
      by_cases hr₁₂₀ : r = 120
      · obtain ⟨z, d, hd, h⟩ := hRatio p hp hp₅ m k hm hk
        obtain ⟨zM, hzM⟩ := hBI M
        change b M = (zM : ℚ) at hzM
        change (d : ℚ) * (b N - b M) = (p : ℚ) ^ (3 * k) * b M * (z : ℚ) at h
        refine ⟨120 * zM * z, d, hd, ?_⟩
        rw [hr₁₂₀, hF' N hN, hF' M hM]
        calc
          (d : ℚ) * (120 * b N - 120 * b M) = 120 * ((d : ℚ) * (b N - b M)) := by ring
          _ = (p : ℚ) ^ (3 * k) * ((120 * zM * z : ℤ) : ℚ) := by
            rw [h, hzM]
            push_cast
            ring
      · let s : ℤ := (r : ℤ) - 120
        let L : ℚ := coeff N (↑(e ^ (s * (N : ℤ)))) - coeff M (↑(e ^ (s * (M : ℤ))))
        let R : ℚ := coeff N (F ^ (r * N)) - coeff M (F ^ (r * M))
        have hs : (s : ℚ) = (r : ℚ) - 120 := by simp [s]
        have hs₀ : (s : ℚ) ≠ 0 := by
          rw [hs, sub_ne_zero]
          exact_mod_cast hr₁₂₀
        have hscale : (s : ℚ) * R = (r : ℚ) * L := by
          rw [hs]
          simpa [R, L, s, mul_sub] using
            congrArg₂ (· - ·) (hBridge r N hN) (hBridge r M hM)
        obtain ⟨z, d, hd, h⟩ := hEcong s p hp hp₅ m k hm hk
        change (d : ℚ) * L = (p : ℚ) ^ (3 * k) * (s : ℚ) * (z : ℚ) at h
        refine ⟨(r : ℤ) * z, d, hd, ?_⟩
        change (d : ℚ) * R = (p : ℚ) ^ (3 * k) * (((r : ℤ) * z : ℤ) : ℚ)
        apply mul_left_cancel₀ hs₀
        calc
          (s : ℚ) * ((d : ℚ) * R) = (d : ℚ) * ((s : ℚ) * R) := by ring
          _ = (r : ℚ) * ((d : ℚ) * L) := by rw [hscale]; ring
          _ = (s : ℚ) * ((p : ℚ) ^ (3 * k) * (((r : ℤ) * z : ℤ) : ℚ)) := by
            rw [h]
            push_cast
            ring

end OMA.R_oeis_a008978_R2



namespace OMA.A008978.Normalization

open Finset

theorem product_choose_mul_factorial_pow (n m : ℕ) :
    (∏ j ∈ range m, ((j + 1) * n).choose n) * n.factorial ^ m = (m * n).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ]
    calc
      _ = ((m + 1) * n).choose n *
          ((∏ j ∈ range m, ((j + 1) * n).choose n) * n.factorial ^ m) * n.factorial := by ac_rfl
      _ = ((m + 1) * n).factorial := by
        rw [ih, Nat.succ_mul]
        exact Nat.add_choose_mul_factorial_mul_factorial (m * n) n

theorem factorial_dvd_product_choose {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    m.factorial ∣ ∏ j ∈ range m, ((j + 1) * n).choose n := by
  simp_rw [Nat.choose_mul_right hn]
  rw [Finset.prod_mul_distrib, Finset.prod_range_add_one_eq_factorial]
  exact dvd_mul_right _ _

theorem factorial_ratio_eq_choose_product (n : ℕ) :
    ((5 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5 =
      ↑(∏ j ∈ range 5, ((j + 1) * n).choose n) := by
  apply (div_eq_iff (by positivity)).mpr
  exact_mod_cast (product_choose_mul_factorial_pow n 5).symm

theorem factorial_ratio_multiple {n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ, ((5 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5 = (120 : ℚ) * a := by
  obtain ⟨a, ha⟩ := factorial_dvd_product_choose (Nat.ne_of_gt hn) 5
  refine ⟨a, ?_⟩
  rw [factorial_ratio_eq_choose_product, ha, Nat.cast_mul]
  norm_num [Nat.factorial]

theorem normalized_factorial_ratio_nat {n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ, ((5 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5 / 120 = a := by
  obtain ⟨a, ha⟩ := factorial_ratio_multiple hn
  refine ⟨a, (div_eq_iff (by decide)).mpr ?_⟩
  exact ha.trans (mul_comm _ _)

theorem padicValNat_120 {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    padicValNat p 120 = if p = 5 then 1 else 0 := by
  by_cases h : p = 5
  · subst p
    rw [if_pos rfl, show (120 : ℕ) = 5 * 24 by decide,
      padicValNat.mul (by decide) (by decide), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 24), Nat.add_zero]
  · rw [if_neg h]
    apply padicValNat.eq_zero_of_not_dvd
    have hprime : p.Prime := Fact.out
    have hlarge : 5 < p := lt_of_le_of_ne hp (Ne.symm h)
    have hsmall (a : ℕ) (hpos : 0 < a) (hle : a ≤ 5) : ¬ p ∣ a := by
      intro hd
      exact (not_le_of_gt (hle.trans_lt hlarge)) (Nat.le_of_dvd hpos hd)
    rw [show (120 : ℕ) = 2 * 2 * 2 * 3 * 5 by decide]
    simp only [hprime.dvd_mul, hsmall 2 (by decide) (by decide),
      hsmall 3 (by decide) (by decide), hsmall 5 (by decide) (by decide), or_self, not_false_eq_true]

theorem padicValRat_120 {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    padicValRat p (120 : ℚ) = if p = 5 then 1 else 0 := by
  change padicValRat p ((120 : ℕ) : ℚ) = _
  rw [padicValRat.of_nat, padicValNat_120 hp]
  split <;> rfl

theorem normalized_factorial_ratio_val {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    padicValRat p (((5 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5 / 120) =
      padicValRat p (((5 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5) - (if p = 5 then 1 else 0) := by
  rw [padicValRat.div (by positivity) (by decide), padicValRat_120 hp]

end OMA.A008978.Normalization


open scoped BigOperators

namespace BalaCubic

theorem unit_square_sum_eq_zero {R : Type*} [CommRing R] [Fintype Rˣ]
    (d : Rˣ) (hd : IsUnit ((d : R) ^ 2 - 1)) :
    (∑ u : Rˣ, (u : R) ^ 2) = 0 := by
  classical
  have hperm : (∑ u : Rˣ, ((d * u : Rˣ) : R) ^ 2) = ∑ u : Rˣ, (u : R) ^ 2 := by
    exact Equiv.sum_comp (Equiv.mulLeft d) (fun u : Rˣ => (u : R) ^ 2)
  simp only [Units.val_mul, mul_pow, ← Finset.mul_sum] at hperm
  apply hd.mul_left_cancel
  rw [mul_zero, sub_mul, one_mul, hperm, sub_self]

theorem primePower_inverse_square_sum_eq_zero {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (h5 : 5 ≤ p) (hk : 0 < k) :
    (∑ u : (ZMod (p ^ k))ˣ, ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2) = 0 := by
  classical
  have h2 : IsUnit (2 : ZMod (p ^ k)) := by
    change IsUnit ((2 : ℕ) : ZMod (p ^ k))
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : IsUnit (3 : ZMod (p ^ k)) := by
    change IsUnit ((3 : ℕ) : ZMod (p ^ k))
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  calc
    _ = ∑ u : (ZMod (p ^ k))ˣ, (u : ZMod (p ^ k)) ^ 2 := by
      exact Equiv.sum_comp (Equiv.inv ((ZMod (p ^ k))ˣ)) (fun u : (ZMod (p ^ k))ˣ => (u : ZMod (p ^ k)) ^ 2)
    _ = 0 := by
      apply unit_square_sum_eq_zero h2.unit
      rw [IsUnit.unit_spec]
      convert h3 using 1
      ring

theorem inverse_pair_identity {R : Type*} [CommRing R] (u v : Rˣ)
    (q : R) (h : (u : R) + (v : R) = q) :
    (↑u⁻¹ : R) + (↑v⁻¹ : R) + q * (↑u⁻¹ : R) ^ 2 =
      q ^ 2 * (↑u⁻¹ : R) ^ 2 * (↑v⁻¹ : R) := by
  have h1 : (↑u⁻¹ : R) + (↑v⁻¹ : R) = q * (↑u⁻¹ : R) * (↑v⁻¹ : R) := by
    calc
      _ = ((v : R) * (↑v⁻¹ : R)) * (↑u⁻¹ : R) +
          ((u : R) * (↑u⁻¹ : R)) * (↑v⁻¹ : R) := by simp [Units.mul_inv]
      _ = _ := by rw [← h]; ring
  have h2 : (↑u⁻¹ : R) * (↑v⁻¹ : R) + (↑u⁻¹ : R) ^ 2 =
      q * (↑u⁻¹ : R) ^ 2 * (↑v⁻¹ : R) := by
    linear_combination (↑u⁻¹ : R) * h1
  linear_combination h1 + q * h2

theorem two_mul_prod_one_add_eq_quadratic {R ι : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) (q : R) (hq : q ^ 3 = 0) :
    2 * ∏ i ∈ s, (1 + q * a i) =
      2 + 2 * q * (∑ i ∈ s, a i) +
        q ^ 2 * ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    linear_combination (1 + q * a i) * ih +
      a i * ((∑ j ∈ s, a j) ^ 2 - ∑ j ∈ s, (a j) ^ 2) * hq

theorem prod_one_add_eq_one_of_moments {R ι : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) (q : R) (hq : q ^ 3 = 0) (h2 : IsUnit (2 : R))
    (h1 : q * (∑ i ∈ s, a i) = 0)
    (hsq : q ^ 2 * (∑ i ∈ s, (a i) ^ 2) = 0) :
    ∏ i ∈ s, (1 + q * a i) = 1 := by
  apply h2.mul_left_cancel
  rw [two_mul_prod_one_add_eq_quadratic s a q hq, mul_one, mul_sub, hsq,
    ← mul_pow, h1, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_assoc, h1, mul_zero, add_zero, sub_zero, add_zero]

theorem prod_one_add_inverse_eq_one_of_pairing {R ι : Type*} [CommRing R] [Fintype ι]
    (a : ι → Rˣ) (pair : ι ≃ ι) (q : R) (hq : q ^ 3 = 0) (h2 : IsUnit (2 : R))
    (hpair : ∀ i, (a i : R) + (a (pair i) : R) = q)
    (hsq : q ^ 2 * (∑ i, (↑(a i)⁻¹ : R) ^ 2) = 0) (j : R) :
    ∏ i, (1 + q * (j * (↑(a i)⁻¹ : R))) = 1 := by
  classical
  let b : ι → R := fun i => ↑(a i)⁻¹
  have hsum : (∑ i, (b i + b (pair i) + q * b i ^ 2)) =
      ∑ i, q ^ 2 * (b i ^ 2 * b (pair i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [b, mul_assoc] using inverse_pair_identity (a i) (a (pair i)) q (hpair i)
  have hperm : (∑ i, b (pair i)) = ∑ i, b i := Equiv.sum_comp pair b
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hperm] at hsum
  change q ^ 2 * (∑ i, b i ^ 2) = 0 at hsq
  have hfirst : q * (∑ i, b i) = 0 := by
    apply h2.mul_left_cancel
    rw [mul_zero]
    linear_combination q * hsum - hsq + (∑ i, b i ^ 2 * b (pair i)) * hq
  apply prod_one_add_eq_one_of_moments Finset.univ (fun i => j * b i) q hq h2
  · rw [← Finset.mul_sum, mul_left_comm, hfirst, mul_zero]
  · simp only [mul_pow, ← Finset.mul_sum]
    rw [mul_left_comm, hsq, mul_zero]

private def cubeReduce (n : ℕ) : ZMod (n ^ 3) →+* ZMod n :=
  ZMod.castHom (show n ∣ n ^ 3 from ⟨n ^ 2, by ring⟩) (ZMod n)

private def unitLift {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) : (ZMod (n ^ 3))ˣ :=
  ZMod.unitOfCoprime ((u : ZMod n).val)
    ((Nat.coprime_pow_right_iff (by decide : 0 < 3) _ _).mpr (ZMod.val_coe_unit_coprime u))

private theorem unitLift_reduce {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    Units.map (cubeReduce n).toMonoidHom (unitLift u) = u := by
  apply Units.ext
  rw [Units.coe_map]
  change cubeReduce n (((u : ZMod n).val : ℕ) : ZMod (n ^ 3)) = (u : ZMod n)
  rw [map_natCast, ZMod.natCast_zmod_val]

private theorem cubeReduce_ker_mul_square {n : ℕ} [NeZero (n ^ 3)] (x : ZMod (n ^ 3))
    (hx : cubeReduce n x = 0) : (n : ZMod (n ^ 3)) ^ 2 * x = 0 := by
  have hx' : (x.val : ZMod n) = 0 := by
    rw [← map_natCast (cubeReduce n), ZMod.natCast_zmod_val, hx]
  have hdiv : n ∣ x.val := (CharP.cast_eq_zero_iff (ZMod n) n x.val).mp hx'
  obtain ⟨a, ha⟩ := hdiv
  nth_rw 1 [← ZMod.natCast_zmod_val x]
  rw [ha, Nat.cast_mul]
  calc
    _ = ((n ^ 3 : ℕ) : ZMod (n ^ 3)) * (a : ZMod (n ^ 3)) := by push_cast; ring
    _ = 0 := by rw [ZMod.natCast_self, zero_mul]

private theorem unitLift_pair {n : ℕ} [NeZero n] [Fact (1 < n)] (u : (ZMod n)ˣ) :
    (unitLift u : ZMod (n ^ 3)) + (unitLift ((-1 : (ZMod n)ˣ) * u) : ZMod (n ^ 3)) = n := by
  let _ : NeZero (u : ZMod n) := ⟨Units.ne_zero u⟩
  change (((u : ZMod n).val : ℕ) : ZMod (n ^ 3)) +
    (((↑((-1 : (ZMod n)ˣ) * u) : ZMod n).val : ℕ) : ZMod (n ^ 3)) = n
  rw [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, ZMod.val_neg_of_ne_zero]
  rw [← Nat.cast_add, Nat.add_sub_of_le (ZMod.val_lt (u : ZMod n)).le]

private theorem cubes_nilpotent (n : ℕ) : (n : ZMod (n ^ 3)) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private theorem one_lt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : 1 < p ^ k := by
  rcases k with _ | k
  · omega
  rw [pow_succ]
  have hpos : 0 < p ^ k := pow_pos hp.pos _
  have hp1 := hp.one_lt
  nlinarith

theorem shifted_primePower_unit_block {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (h5 : 5 ≤ p) (hk : 0 < k) (j : ℕ) :
    (∏ u : (ZMod (p ^ k))ˣ, ((j * p ^ k + (u : ZMod (p ^ k)).val : ℕ) :
      ZMod ((p ^ k) ^ 3))) =
      ∏ u : (ZMod (p ^ k))ˣ, (((u : ZMod (p ^ k)).val : ℕ) : ZMod ((p ^ k) ^ 3)) := by
  classical
  let n := p ^ k
  let _ : NeZero (n ^ 3) := ⟨pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)⟩
  let _ : Fact (1 < n) := ⟨one_lt_prime_pow hp hk⟩
  let R := ZMod (n ^ 3)
  have h2 : IsUnit (2 : R) := by
    have hpow : n ^ 3 = p ^ (k * 3) := by simp only [n, pow_mul]
    change IsUnit ((2 : ℕ) : ZMod (n ^ 3))
    rw [hpow]
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let lift : (ZMod n)ˣ → Rˣ := unitLift
  let b : (ZMod n)ˣ → R := fun u => ↑(lift u)⁻¹
  have hred : ∀ u : (ZMod n)ˣ, cubeReduce n (b u) = (↑u⁻¹ : ZMod n) := by
    intro u
    calc
      _ = (↑(Units.map (cubeReduce n).toMonoidHom (unitLift u))⁻¹ : ZMod n) :=
        (Units.coe_map_inv (cubeReduce n).toMonoidHom (unitLift u)).symm
      _ = _ := by rw [unitLift_reduce]
  have hsq : (n : R) ^ 2 * (∑ u, b u ^ 2) = 0 := by
    apply cubeReduce_ker_mul_square
    rw [map_sum]
    simp only [map_pow, hred]
    exact primePower_inverse_square_sum_eq_zero hp h5 hk
  have hprod : (∏ u : (ZMod n)ˣ, (1 + (n : R) * ((j : R) * b u))) = 1 :=
    prod_one_add_inverse_eq_one_of_pairing lift (Equiv.mulLeft (-1 : (ZMod n)ˣ))
      (n : R) (cubes_nilpotent n) h2 (fun u => unitLift_pair u) hsq (j : R)
  change (∏ u : (ZMod n)ˣ, ((j * n + (u : ZMod n).val : ℕ) : R)) =
    ∏ u : (ZMod n)ˣ, (((u : ZMod n).val : ℕ) : R)
  calc
    _ = ∏ u : (ZMod n)ˣ, ((lift u : R) * (1 + (n : R) * ((j : R) * b u))) := by
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Nat.cast_add, Nat.cast_mul]
      change (j : R) * (n : R) + (lift u : R) =
        (lift u : R) * (1 + (n : R) * ((j : R) * b u))
      have hu : (lift u : R) * b u = 1 := Units.mul_inv (lift u)
      linear_combination -(j : R) * (n : R) * hu
    _ = _ := by
      rw [Finset.prod_mul_distrib, hprod, mul_one]
      try rfl

theorem shifted_primePower_block_modEq {p k : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hk : 0 < k) (j : ℕ) :
    (∏ i ∈ Finset.range (p ^ k), if p ∣ j * p ^ k + i then 1 else j * p ^ k + i) ≡
      (∏ i ∈ Finset.range (p ^ k), if p ∣ i then 1 else i) [MOD p ^ (3 * k)] := by
  classical
  let q := p ^ k
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod (q ^ 3)
  let s := (Finset.range q).filter fun i => ¬ p ∣ i
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hunit (i : ℕ) : IsUnit (i : ZMod q) ↔ ¬ p ∣ i :=
    ZMod.isUnit_natCast_iff_not_dvd_pow hp hk
  let toIndex (u : (ZMod q)ˣ) : s := ⟨(u : ZMod q).val, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), (hunit _).mp ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit⟩
  have hindex (i : s) : IsUnit (i.val : ZMod q) := (hunit _).mpr (Finset.mem_filter.mp i.property).2
  let e : (ZMod q)ˣ ≃ s :=
    { toFun := toIndex
      invFun := fun i => (hindex i).unit
      left_inv := fun u => Units.ext (by
        rw [IsUnit.unit_spec]
        exact ZMod.natCast_zmod_val (u : ZMod q))
      right_inv := fun i => Subtype.ext (by
        change ((↑(hindex i).unit : ZMod q).val) = i.val
        rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt]
        exact Finset.mem_range.mp (Finset.mem_filter.mp i.property).1) }
  have hindex_prod (f : ℕ → R) :
      (∏ u : (ZMod q)ˣ, f (u : ZMod q).val) = ∏ i ∈ s, f i := by
    calc
      _ = ∏ i : s, f i := Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = _ := by rw [Finset.prod_coe_sort_eq_attach, Finset.prod_attach]
  have hfilter (a : ℕ) (ha : p ∣ a) :
      (∏ i ∈ Finset.range q, if p ∣ a + i then 1 else a + i) = ∏ i ∈ s, (a + i) := by
    change _ = ∏ i ∈ (Finset.range q).filter (fun i => ¬ p ∣ i), (a + i)
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    have h := (Nat.dvd_add_iff_right ha : (p ∣ i) ↔ (p ∣ a + i))
    by_cases hi : p ∣ i <;> simp [hi, ← h]
  have hnmod : q ^ 3 = p ^ (3 * k) := by rw [Nat.mul_comm 3 k, pow_mul]
  have hunshift :
      (∏ i ∈ Finset.range q, if p ∣ i then 1 else i) = ∏ i ∈ s, i := by
    simpa only [zero_add] using hfilter 0 (dvd_zero p)
  rw [← hnmod, ← ZMod.natCast_eq_natCast_iff, hfilter (j * q) (dvd_mul_of_dvd_right hpq j),
    hunshift, Nat.cast_prod, Nat.cast_prod]
  have h := shifted_primePower_unit_block hp h5 hk j
  change (∏ u : (ZMod q)ˣ, ((j * q + (u : ZMod q).val : ℕ) : R)) =
    ∏ u : (ZMod q)ˣ, (((u : ZMod q).val : ℕ) : R) at h
  rw [hindex_prod (fun i => ((j * q + i : ℕ) : R)), hindex_prod (fun i => (i : R))] at h
  exact h

end BalaCubic





open scoped BigOperators

namespace A008978Factorial

def multinomialRatio (n : ℕ) : ℚ :=
  ((5 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5

theorem multinomialRatio_nat (n : ℕ) : ∃ a : ℕ, multinomialRatio n = a := by
  have h : n.factorial ^ 5 ∣ (5 * n).factorial := by
    simpa [Nat.mul_comm 5 n] using
      (Nat.prod_factorial_dvd_factorial_sum (Finset.range 5) (fun _ => n))
  obtain ⟨a, ha⟩ := h
  refine ⟨a, (div_eq_iff (by positivity)).mpr ?_⟩
  exact_mod_cast ha.trans (Nat.mul_comm _ _)

theorem divide_five_mul {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (5 * n) / q = 5 * (n / q) + (5 * (n % q)) / q := by
  calc
    (5 * n) / q = (q * (5 * (n / q)) + 5 * (n % q)) / q := by
      congr 1
      conv_lhs => rw [← Nat.mod_add_div n q]
      ring
    _ = 5 * (n / q) + (5 * (n % q)) / q := by
      rw [Nat.mul_add_div hq]

theorem multinomialRatio_val {p n bound : ℕ} [Fact p.Prime]
    (h₁ : Nat.log p n < bound) (h₅ : Nat.log p (5 * n) < bound) :
    padicValRat p (multinomialRatio n) =
      ∑ h ∈ Finset.Ico 1 bound, ((5 * (n % p ^ h) / p ^ h : ℕ) : ℤ) := by
  unfold multinomialRatio
  rw [padicValRat.div (by positivity) (by positivity), padicValRat.pow]
  simp only [padicValRat.of_nat, padicValNat_factorial h₁, padicValNat_factorial h₅]
  simp only [Nat.cast_sum]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [divide_five_mul (pow_pos (Fact.out : Nat.Prime p).pos _)]
  push_cast
  ring

theorem normalization_val {p : ℕ} [Fact p.Prime] (hp₅ : 5 ≤ p) :
    padicValRat p 120 = if p = 5 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  change padicValRat p ((120 : ℕ) : ℚ) = _
  rw [padicValRat.of_nat]
  by_cases h : p = 5
  · subst p
    rw [show (120 : ℕ) = 5 * 24 by decide,
      padicValNat.mul (by decide) (by decide), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 24)]
    decide
  · rw [if_neg h]
    have h₂ : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
    have h₃ : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
    have h₅ : ¬ p ∣ 5 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
    have hd : ¬ p ∣ 120 := by
      rw [show (120 : ℕ) = (2 ^ 3 * 3) * 5 by decide]
      intro hd
      rcases hp.dvd_mul.mp hd with hd | hd
      · exact (hp.dvd_mul.mp hd).elim (fun h => h₂ (hp.dvd_of_dvd_pow h)) h₃
      · exact h₅ hd
    rw [padicValNat.eq_zero_of_not_dvd hd]
    rfl

theorem normalizedRatio_val {p n bound : ℕ} [Fact p.Prime] (hp₅ : 5 ≤ p)
    (h₁ : Nat.log p n < bound) (h₅ : Nat.log p (5 * n) < bound) :
    padicValRat p (multinomialRatio n / 120) =
      (∑ h ∈ Finset.Ico 1 bound, ((5 * (n % p ^ h) / p ^ h : ℕ) : ℤ)) -
        (if p = 5 then 1 else 0) := by
  have hpos : 0 < multinomialRatio n := by unfold multinomialRatio; positivity
  rw [padicValRat.div (ne_of_gt hpos) (by decide), multinomialRatio_val h₁ h₅,
    normalization_val hp₅]

theorem normalizedRatio_carry {p n k a : ℕ} [Fact p.Prime] (hp₅ : 5 ≤ p)
    (ha : multinomialRatio n / 120 = (a : ℚ)) :
    ∃ z : ℕ, multinomialRatio n / 120 =
      (p : ℚ) ^ ((∑ h ∈ Finset.Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
        (if p = 5 then 1 else 0)) * (z : ℚ) := by
  let bound := max (max (Nat.log p n) (Nat.log p (5 * n))) k + 1
  have h₁ : Nat.log p n < bound := by unfold bound; omega
  have h₅ : Nat.log p (5 * n) < bound := by unfold bound; omega
  have hk : k < bound := by unfold bound; omega
  have hsub : Finset.Icc 1 k ⊆ Finset.Ico 1 bound := by
    intro h hh
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hh
    exact Finset.mem_Ico.mpr ⟨hpos, lt_of_le_of_lt hle hk⟩
  let f (h : ℕ) := 5 * (n % p ^ h) / p ^ h
  have hsum : (∑ h ∈ Finset.Icc 1 k, f h) ≤ ∑ h ∈ Finset.Ico 1 bound, f h :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => Nat.zero_le (f h))
  have hval := normalizedRatio_val (p := p) (n := n) hp₅ h₁ h₅
  rw [ha, padicValRat.of_nat] at hval
  let e : ℕ := if p = 5 then 1 else 0
  have hval' : (padicValNat p a : ℤ) =
      ((∑ h ∈ Finset.Ico 1 bound, f h) : ℕ) - (e : ℤ) := by
    rw [Nat.cast_sum]
    by_cases h : p = 5 <;> simpa only [f, e, h, if_true, if_false, Nat.cast_zero, Nat.cast_one] using hval
  have hle : (∑ h ∈ Finset.Icc 1 k, f h) - e ≤ padicValNat p a := by
    omega
  have ha₀ : a ≠ 0 := by
    have hpos : 0 < multinomialRatio n / 120 := by unfold multinomialRatio; positivity
    rw [ha] at hpos
    exact_mod_cast ne_of_gt hpos
  obtain ⟨z, hz⟩ := (padicValNat_dvd_iff_le (p := p) ha₀).mpr hle
  refine ⟨z, ha.trans ?_⟩
  exact_mod_cast hz

def primeFreeFactorial (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => if p ∣ n + 1 then primeFreeFactorial p n else (n + 1) * primeFreeFactorial p n

theorem factorial_split (p n : ℕ) :
    n.factorial = p ^ (n / p) * (n / p).factorial * primeFreeFactorial p n := by
  induction n with
  | zero => simp [primeFreeFactorial]
  | succ n ih =>
    by_cases h : p ∣ n + 1
    · have hd : (n + 1) / p = n / p + 1 := Nat.succ_div_of_dvd h
      have hn : n + 1 = (n / p + 1) * p := by
        rw [← hd, Nat.div_mul_cancel h]
      simp only [Nat.factorial_succ, ih, primeFreeFactorial, if_pos h, hd, pow_succ]
      rw [hn]
      ring
    · have hd : (n + 1) / p = n / p := Nat.succ_div_of_not_dvd h
      simp only [Nat.factorial_succ, ih, primeFreeFactorial, if_neg h, hd]
      ring

theorem primeFreeFactorial_pos (p n : ℕ) : 0 < primeFreeFactorial p n := by
  induction n with
  | zero => simp [primeFreeFactorial]
  | succ n ih =>
    rw [primeFreeFactorial]
    split <;> positivity

theorem multinomialRatio_split {p n : ℕ} (hp : 0 < p) (hn : p ∣ n) :
    multinomialRatio n = multinomialRatio (n / p) *
      (primeFreeFactorial p (5 * n) : ℚ) / (primeFreeFactorial p n : ℚ) ^ 5 := by
  have hdiv : (5 * n) / p = 5 * (n / p) := by
    rw [divide_five_mul hp, Nat.mod_eq_zero_of_dvd hn]
    simp
  have hpow : (p : ℚ) ^ (5 * (n / p)) = ((p : ℚ) ^ (n / p)) ^ 5 := by
    rw [Nat.mul_comm 5 (n / p), pow_mul]
  have hunit (m : ℕ) : (primeFreeFactorial p m : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (primeFreeFactorial_pos p m)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  simp only [multinomialRatio]
  conv_lhs => rw [factorial_split p (5 * n), factorial_split p n]
  rw [hdiv]
  push_cast
  rw [hpow]
  field_simp [hpq, hunit, Nat.factorial_ne_zero]

theorem primeFreeFactorial_shift {p q m : ℕ} (hpm : p ∣ m) (hqm : q ∣ m) (n : ℕ) :
    primeFreeFactorial p (m + n) ≡
      primeFreeFactorial p m * primeFreeFactorial p n [MOD q] := by
  induction n with
  | zero => simp [primeFreeFactorial, Nat.ModEq]
  | succ n ih =>
    have shifted : p ∣ m + (n + 1) ↔ p ∣ n + 1 := (Nat.dvd_add_iff_right hpm).symm
    have hmod : m + (n + 1) ≡ n + 1 [MOD q] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr hqm).add (Nat.ModEq.refl (n + 1))
    rw [show m + (n + 1) = m + n + 1 by omega]
    rw [primeFreeFactorial, primeFreeFactorial]
    rw [show m + n + 1 = m + (n + 1) by omega]
    by_cases h : p ∣ n + 1
    · simpa [shifted, h] using ih
    · simpa [shifted, h, mul_left_comm] using hmod.mul ih

theorem primeFreeFactorial_blocks {p q n : ℕ} (hpn : p ∣ n) (hqn : q ∣ n) (j : ℕ) :
    primeFreeFactorial p (j * n) ≡ primeFreeFactorial p n ^ j [MOD q] := by
  induction j with
  | zero => simp [primeFreeFactorial, Nat.ModEq]
  | succ j ih =>
    rw [Nat.succ_mul, add_comm (j * n) n, pow_succ']
    exact (primeFreeFactorial_shift hpn hqn (j * n)).trans ((Nat.ModEq.refl _).mul ih)

theorem primeFreeFactorial_coprime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ primeFreeFactorial p n := by
  induction n with
  | zero => simp [primeFreeFactorial, hp.ne_one]
  | succ n ih =>
    rw [primeFreeFactorial]
    split
    · exact ih
    · next h => exact fun hd => (hp.dvd_mul.mp hd).elim h ih

theorem multinomialRatio_relative_of_pow_mod {p q n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hmod : primeFreeFactorial p (5 * n) ≡ primeFreeFactorial p n ^ 5 [MOD q]) :
    ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
      (d : ℚ) * (multinomialRatio n - multinomialRatio (n / p)) =
        (q : ℚ) * multinomialRatio (n / p) * (z : ℚ) := by
  let d : ℕ := primeFreeFactorial p n ^ 5
  have hnd : ¬ p ∣ d := by
    intro hd
    exact primeFreeFactorial_coprime hp n (hp.dvd_of_dvd_pow hd)
  have hd0 : (d : ℚ) ≠ 0 := by
    change ((primeFreeFactorial p n ^ 5 : ℕ) : ℚ) ≠ 0
    exact_mod_cast pow_ne_zero 5 (Nat.ne_of_gt (primeFreeFactorial_pos p n))
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hmod.symm
  have hzq : (primeFreeFactorial p (5 * n) : ℚ) - (d : ℚ) = (q : ℚ) * (z : ℚ) := by
    exact_mod_cast hz
  refine ⟨z, d, ?_, ?_⟩
  · exact_mod_cast hnd
  · calc
      (d : ℚ) * (multinomialRatio n - multinomialRatio (n / p)) =
          multinomialRatio (n / p) * ((primeFreeFactorial p (5 * n) : ℚ) - d) := by
            rw [multinomialRatio_split hp.pos hpn]
            change (d : ℚ) * (multinomialRatio (n / p) * _ / (d : ℚ) - _) = _
            field_simp [hd0]
      _ = (q : ℚ) * multinomialRatio (n / p) * (z : ℚ) := by rw [hzq]; ring

theorem multinomialRatio_gauss_relative {p q n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hqn : q ∣ n) :
    ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
      (d : ℚ) * (multinomialRatio n - multinomialRatio (n / p)) =
        (q : ℚ) * multinomialRatio (n / p) * (z : ℚ) :=
  multinomialRatio_relative_of_pow_mod hp hpn (primeFreeFactorial_blocks hpn hqn 5)

theorem normalizedRatio_relative_of_pow_mod {p q n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hmod : primeFreeFactorial p (5 * n) ≡ primeFreeFactorial p n ^ 5 [MOD q]) :
    ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
      (d : ℚ) * (multinomialRatio n / 120 - multinomialRatio (n / p) / 120) =
        (q : ℚ) * (multinomialRatio (n / p) / 120) * (z : ℚ) := by
  obtain ⟨z, d, hd, h⟩ := multinomialRatio_relative_of_pow_mod hp hpn hmod
  refine ⟨z, d, hd, ?_⟩
  calc
    (d : ℚ) * (_ - _) = ((d : ℚ) * (multinomialRatio n - multinomialRatio (n / p))) / 120 := by ring
    _ = _ := by rw [h]; ring

def primeFreeRange (p start len : ℕ) : ℕ :=
  ∏ j ∈ Finset.range len, if p ∣ start + j then 1 else start + j

theorem primeFreeRange_append (p start n m : ℕ) :
    primeFreeRange p start (n + m) = primeFreeRange p start n * primeFreeRange p (start + n) m := by
  unfold primeFreeRange
  rw [Finset.prod_range_add]
  simp only [Nat.add_assoc]

theorem primeFreeFactorial_eq_range_succ (p n : ℕ) :
    primeFreeFactorial p n = primeFreeRange p 0 (n + 1) := by
  induction n with
  | zero => simp [primeFreeRange, primeFreeFactorial]
  | succ n ih =>
    have hr : primeFreeRange p 0 (n + 1 + 1) =
        primeFreeRange p 0 (n + 1) * (if p ∣ n + 1 then 1 else n + 1) := by
      unfold primeFreeRange
      rw [Finset.prod_range_succ]
      simp only [zero_add]
    change primeFreeFactorial p (n + 1) = primeFreeRange p 0 (n + 1 + 1)
    rw [primeFreeFactorial, hr, ← ih]
    by_cases h : p ∣ n + 1 <;> simp [h, mul_comm]

theorem primeFreeFactorial_eq_range {p n : ℕ} (hpn : p ∣ n) :
    primeFreeFactorial p n = primeFreeRange p 0 n := by
  rw [primeFreeFactorial_eq_range_succ, primeFreeRange, Finset.prod_range_succ]
  simp [hpn, primeFreeRange]

theorem primeFreeRange_repeat {p q modulus : ℕ}
    (hshift : ∀ j : ℕ, primeFreeRange p (j * q) q ≡ primeFreeRange p 0 q [MOD modulus])
    (m : ℕ) : primeFreeRange p 0 (m * q) ≡ primeFreeRange p 0 q ^ m [MOD modulus] := by
  induction m with
  | zero => simp [primeFreeRange, Nat.ModEq]
  | succ m ih =>
    rw [Nat.succ_mul, primeFreeRange_append, zero_add, pow_succ]
    exact ih.mul (hshift m)

theorem primeFreeFactorial_blocks_of_shift {p q modulus : ℕ} (hpq : p ∣ q)
    (hshift : ∀ j : ℕ, primeFreeRange p (j * q) q ≡ primeFreeRange p 0 q [MOD modulus]) (m : ℕ) :
    primeFreeFactorial p (5 * (m * q)) ≡ primeFreeFactorial p (m * q) ^ 5 [MOD modulus] := by
  have hm : p ∣ m * q := hpq.trans (dvd_mul_left q m)
  have hm₅ : p ∣ 5 * (m * q) := hm.trans (dvd_mul_left _ _)
  rw [primeFreeFactorial_eq_range hm, primeFreeFactorial_eq_range hm₅, ← mul_assoc]
  have h₅ := primeFreeRange_repeat hshift (5 * m)
  have he : primeFreeRange p 0 q ^ (5 * m) = (primeFreeRange p 0 q ^ m) ^ 5 := by
    rw [Nat.mul_comm 5 m, pow_mul]
  rw [he] at h₅
  exact h₅.trans ((primeFreeRange_repeat hshift m).pow 5).symm

theorem divide_scaled_power_by_prime {p m k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ∣ m * p ^ k ∧ (m * p ^ k) / p = m * p ^ (k - 1) := by
  have hmul : m * p ^ k = (m * p ^ (k - 1)) * p := by
    calc
      m * p ^ k = m * p ^ ((k - 1) + 1) := by
        congr 2
        omega
      _ = _ := by rw [pow_succ, mul_assoc]
  rw [hmul, Nat.mul_div_cancel _ hp.pos]
  exact ⟨dvd_mul_left _ _, rfl⟩

theorem normalizedRatio_gauss {p m k b₁ b₀ : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h₁ : multinomialRatio (m * p ^ k) / 120 = (b₁ : ℚ))
    (h₀ : multinomialRatio (m * p ^ (k - 1)) / 120 = (b₀ : ℚ)) :
    ∃ z : ℤ, multinomialRatio (m * p ^ k) / 120 -
      multinomialRatio (m * p ^ (k - 1)) / 120 = (p : ℚ) ^ k * (z : ℚ) := by
  obtain ⟨hd₁, hdiv⟩ := divide_scaled_power_by_prime (m := m) hp hk
  have hd₂ : p ^ k ∣ m * p ^ k := dvd_mul_left _ _
  obtain ⟨z, d, hd, h⟩ :=
    normalizedRatio_relative_of_pow_mod hp hd₁ (primeFreeFactorial_blocks hd₁ hd₂ 5)
  rw [hdiv, h₁, h₀] at h
  push_cast at h
  have hnormalizedInt : d * ((b₁ : ℤ) - (b₀ : ℤ)) =
      (p : ℤ) ^ k * ((b₀ : ℤ) * z) := by
    exact_mod_cast (show (d : ℚ) * ((b₁ : ℚ) - (b₀ : ℚ)) =
      (p : ℚ) ^ k * ((b₀ : ℚ) * (z : ℚ)) by rw [h, mul_assoc])
  have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ^ k ∣ (b₁ : ℤ) - (b₀ : ℤ) :=
    hpInt.pow_dvd_of_dvd_mul_left k hd ⟨_, hnormalizedInt⟩
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨w, ?_⟩
  rw [h₁, h₀]
  exact_mod_cast hw

theorem normalizedRatio_cubic_of_shift {p m k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hshift : ∀ j : ℕ, primeFreeRange p (j * p ^ k) (p ^ k) ≡
      primeFreeRange p 0 (p ^ k) [MOD p ^ (3 * k)]) :
    ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
      (d : ℚ) * (multinomialRatio (m * p ^ k) / 120 -
        multinomialRatio (m * p ^ (k - 1)) / 120) =
        (p : ℚ) ^ (3 * k) * (multinomialRatio (m * p ^ (k - 1)) / 120) * (z : ℚ) := by
  obtain ⟨hd₁, hdiv⟩ := divide_scaled_power_by_prime (m := m) hp hk
  have hd₂ : p ∣ p ^ k := dvd_pow_self _ hk.ne'
  obtain ⟨z, d, hd, h⟩ :=
    normalizedRatio_relative_of_pow_mod hp hd₁ (primeFreeFactorial_blocks_of_shift hd₂ hshift m)
  rw [hdiv] at h
  push_cast at h
  exact ⟨z, d, hd, h⟩

end A008978Factorial

open scoped BigOperators

theorem OMA.a008978_arithmetic : OMA.R_oeis_a008978_R2.H1 := by
  let b : ℕ → ℚ := fun n => if n = 0 then 0 else OMA.S_oeis_a008978.a n / 120
  have hb (n : ℕ) (hn : 0 < n) : b n = A008978Factorial.multinomialRatio n / 120 := by
    simp [b, hn.ne', A008978Factorial.multinomialRatio, OMA.S_oeis_a008978.a]
  have hnat (n : ℕ) (hn : 0 < n) : ∃ y : ℕ, A008978Factorial.multinomialRatio n / 120 = y := by
    exact OMA.A008978.Normalization.normalized_factorial_ratio_nat hn
  change (∀ n, ∃ z : ℤ, b n = (z : ℚ)) ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · exact ⟨0, by simp [b, hn]⟩
    · obtain ⟨y, hy⟩ := hnat n (Nat.pos_of_ne_zero hn)
      refine ⟨y, ?_⟩
      simpa only [Int.cast_natCast] using (hb n (Nat.pos_of_ne_zero hn)).trans hy
  · intro p hp m k hm hk
    have hn₁ : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos _)
    have hn₀ : 0 < m * p ^ (k - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    obtain ⟨y₁, hy₁⟩ := hnat _ hn₁
    obtain ⟨y₀, hy₀⟩ := hnat _ hn₀
    simpa only [if_neg hn₁.ne', if_neg hn₀.ne', OMA.S_oeis_a008978.a,
      A008978Factorial.multinomialRatio] using A008978Factorial.normalizedRatio_gauss hp hk hy₁ hy₀
  · intro p hp hp₅ m k hm hk
    have hn₁ : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos _)
    have hn₀ : 0 < m * p ^ (k - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    have hshift (j : ℕ) : A008978Factorial.primeFreeRange p (j * p ^ k) (p ^ k) ≡
        A008978Factorial.primeFreeRange p 0 (p ^ k) [MOD p ^ (3 * k)] := by
      simpa only [A008978Factorial.primeFreeRange, zero_add] using
        BalaCubic.shifted_primePower_block_modEq hp hp₅ hk j
    simpa only [if_neg hn₁.ne', if_neg hn₀.ne', OMA.S_oeis_a008978.a,
      A008978Factorial.multinomialRatio] using
      (A008978Factorial.normalizedRatio_cubic_of_shift (m := m) hp hk hshift)
  · intro p hp hp₅ n k hn
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := hnat _ hn
    obtain ⟨z, hz⟩ := A008978Factorial.normalizedRatio_carry (k := k) hp₅ hy
    refine ⟨z, ?_⟩
    simpa only [Int.cast_natCast] using (hb n hn).trans hz



open scoped BigOperators

namespace A008978Padic

def Bound (p : ℕ) (t : ℤ) (x : ℚ) : Prop := x = 0 ∨ t ≤ padicValRat p x

theorem Bound.zero (p : ℕ) (t : ℤ) : Bound p t 0 := Or.inl rfl

theorem Bound.one (p : ℕ) : Bound p 0 1 := Or.inr (by simp)

theorem Bound.of_le {p : ℕ} {a b : ℤ} {x : ℚ} (h : Bound p b x) (hab : a ≤ b) : Bound p a x :=
  h.elim Or.inl (fun hx => Or.inr (hab.trans hx))

theorem Bound.add {p : ℕ} [Fact p.Prime] {t : ℤ} {x y : ℚ}
    (hx : Bound p t x) (hy : Bound p t y) : Bound p t (x + y) := by
  rcases hx with hx | hx
  · simpa only [hx, zero_add] using hy
  rcases hy with hy | hy
  · rw [hy, add_zero]
    exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy))

theorem Bound.neg {p : ℕ} {t : ℤ} {x : ℚ} (hx : Bound p t x) : Bound p t (-x) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  · exact Or.inr (by simpa using hx)

theorem Bound.sub {p : ℕ} [Fact p.Prime] {t : ℤ} {x y : ℚ}
    (hx : Bound p t x) (hy : Bound p t y) : Bound p t (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Bound.mul {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (hx : Bound p a x) (hy : Bound p b y) : Bound p (a + b) (x * y) := by
  by_cases h₁ : x = 0
  · exact Or.inl (by simp [h₁])
  by_cases h₂ : y = 0
  · exact Or.inl (by simp [h₂])
  apply Or.inr
  rw [padicValRat.mul h₁ h₂]
  exact add_le_add (hx.resolve_left h₁) (hy.resolve_left h₂)

theorem Bound.div {p : ℕ} [Fact p.Prime] {a : ℤ} {x y : ℚ}
    (hx : Bound p a x) (hy : y ≠ 0) : Bound p (a - padicValRat p y) (x / y) := by
  by_cases h₁ : x = 0
  · exact Or.inl (by simp [h₁])
  apply Or.inr
  rw [padicValRat.div h₁ hy]
  exact sub_le_sub_right (hx.resolve_left h₁) _

theorem Bound.pow {p : ℕ} [Fact p.Prime] {a : ℤ} {x : ℚ}
    (hx : Bound p a x) (n : ℕ) : Bound p (n * a) (x ^ n) := by
  induction n with
  | zero => simpa using Bound.one p
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hx

theorem Bound.sum {p : ℕ} [Fact p.Prime] {t : ℤ} {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, Bound p t (f i)) : Bound p t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bound.zero p t
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Bound.prod {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {v : ι → ℤ} {f : ι → ℚ}
    (h : ∀ i ∈ s, Bound p (v i) (f i)) : Bound p (∑ i ∈ s, v i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bound.one p
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Bound.intCast (p : ℕ) (x : ℤ) : Bound p 0 (x : ℚ) := by
  exact Or.inr (by rw [padicValRat.of_int]; positivity)

theorem Bound.mul_sub_mul {p : ℕ} [Fact p.Prime] {t : ℤ} {x x' y y' : ℚ}
    (hxx' : Bound p t (x - x')) (hyy' : Bound p t (y - y'))
    (hx : Bound p 0 x) (hy' : Bound p 0 y') : Bound p t (x * y - x' * y') := by
  have h₁ : Bound p t (x * (y - y')) := by simpa only [zero_add] using hx.mul hyy'
  have h₂ : Bound p t ((x - x') * y') := by simpa only [add_zero] using hxx'.mul hy'
  rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
  exact h₁.add h₂

theorem Bound.prod_sub_one {p : ℕ} [Fact p.Prime] {t : ℤ} {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (ht : 0 ≤ t) (h : ∀ i ∈ s, Bound p t (f i - 1)) : Bound p t ((∏ i ∈ s, f i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bound.zero p t
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := h a (Finset.mem_insert_self a s)
    have hfa₀ : Bound p 0 (f a) := by
      simpa only [sub_add_cancel] using (hfa.of_le ht).add (Bound.one p)
    simpa only [mul_one] using
      hfa.mul_sub_mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) hfa₀ (Bound.one p)

theorem Bound.pow_sub_one {p : ℕ} [Fact p.Prime] {t : ℤ} {x : ℚ}
    (ht : 0 ≤ t) (hx : Bound p t (x - 1)) (m : ℕ) : Bound p t (x ^ m - 1) := by
  simpa using (Bound.prod_sub_one (s := Finset.range m) (f := fun _ => x) ht (fun _ _ => hx))

theorem Bound.scaled_product_sub {p : ℕ} [Fact p.Prime] {t u : ℤ} {ι : Type*} {s : Finset ι}
    {c f : ι → ℚ} (ht : 0 ≤ t) (hc : ∀ i ∈ s, Bound p t (c i - 1))
    (hf : Bound p u (∏ i ∈ s, f i)) :
    Bound p (t + u) ((∏ i ∈ s, c i * f i) - ∏ i ∈ s, f i) := by
  rw [Finset.prod_mul_distrib, ← sub_one_mul]
  exact (Bound.prod_sub_one ht hc).mul hf

theorem Bound.div_factorial {p n : ℕ} [Fact p.Prime] {t : ℤ} {x : ℚ} (ht : 1 ≤ t) (hn : 0 < n)
    (h : Bound p (n * t) x) : Bound p t (x / (n.factorial : ℚ)) := by
  apply (h.div (by positivity)).of_le
  rw [padicValRat.of_nat]
  have hl : (padicValNat p n.factorial : ℤ) < n := by
    exact_mod_cast padicValNat_factorial_lt_of_ne_zero p hn.ne'
  have hm : 0 ≤ ((n : ℤ) - 1) * (t - 1) := by
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt hn)) (sub_nonneg.mpr ht)
  nlinarith

theorem Bound.cleared {p k : ℕ} [Fact p.Prime] {x : ℚ} (h : Bound p k x) :
    ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧ (d : ℚ) * x = (p : ℚ) ^ k * (z : ℚ) := by
  have hp : p.Prime := Fact.out
  rcases h with hx | hx
  · refine ⟨0, 1, ?_, by simp [hx]⟩
    exact_mod_cast (show ¬ p ∣ 1 by simp [hp.ne_one])
  have hunit : ¬ p ∣ x.den := by
    intro hd
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have hg := Nat.dvd_gcd (Int.natCast_dvd.mp hn) hd
      rw [x.reduced.gcd_eq_one] at hg
      exact hp.ne_one (Nat.dvd_one.mp hg)
    have hden := one_le_padicValNat_of_dvd x.den_nz hd
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnum] at hx
    omega
  have hk : k ≤ padicValInt p x.num := by
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hunit, Nat.cast_zero, sub_zero] at hx
    exact_mod_cast hx
  obtain ⟨z, hz⟩ := (padicValInt_dvd_iff (p := p) k x.num).mpr (Or.inr hk)
  refine ⟨z, x.den, ?_, ?_⟩
  · exact_mod_cast hunit
  · have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    push_cast
    calc
      (x.den : ℚ) * x = (x.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (x.num : ℚ) := by field_simp [hd]
      _ = (p : ℚ) ^ k * (z : ℚ) := by exact_mod_cast hz

theorem Bound.of_cleared_scaled {p k : ℕ} [Fact p.Prime] {x r : ℚ} {d z : ℤ}
    (hr : r ≠ 0) (hd : ¬ (p : ℤ) ∣ d)
    (h : (d : ℚ) * x = (p : ℚ) ^ k * r * (z : ℚ)) :
    Bound p ((k : ℤ) + padicValRat p r) x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  have hp : p.Prime := Fact.out
  have hd₀ : d ≠ 0 := fun h₀ => hd (h₀ ▸ dvd_zero _)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd₀
  have hz₀ : z ≠ 0 := by
    intro hz
    have he : (d : ℚ) * x = 0 := h.trans (by simp [hz])
    exact mul_ne_zero hdq hx he
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz₀
  have hpq : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have he := congrArg (padicValRat p) h
  rw [padicValRat.mul hdq hx, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hd,
    Nat.cast_zero, zero_add, padicValRat.mul (mul_ne_zero hpq hr) hzq,
    padicValRat.mul hpq hr, padicValRat.pow, padicValRat.self hp.one_lt, mul_one,
    padicValRat.of_int] at he
  exact Or.inr (by omega)

theorem Bound.cleared_scaled {p k : ℕ} [Fact p.Prime] {x r : ℚ} (hr : r ≠ 0)
    (h : Bound p ((k : ℤ) + padicValRat p r) x) :
    ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧ (d : ℚ) * x = (p : ℚ) ^ k * r * (z : ℚ) := by
  have hdiv : Bound p k (x / r) := by simpa only [add_sub_cancel_right] using h.div hr
  obtain ⟨z, d, hd, hdq⟩ := hdiv.cleared
  refine ⟨z, d, hd, ?_⟩
  calc
    (d : ℚ) * x = (d : ℚ) * (x / r) * r := by field_simp [hr]
    _ = (p : ℚ) ^ k * r * (z : ℚ) := by rw [hdq]; ring

end A008978Padic


open scoped BigOperators

namespace A008978Padic

theorem ratio_of_cleared {p k : ℕ} [Fact p.Prime] {x y : ℚ} {d z : ℤ}
    (hd : ¬ (p : ℤ) ∣ d)
    (h : (d : ℚ) * (x - y) = (p : ℚ) ^ k * y * (z : ℚ)) :
    ∃ c : ℚ, x = c * y ∧ Bound p k (c - 1) := by
  by_cases hy : y = 0
  · have hd₀ : d ≠ 0 := fun h₀ => hd (h₀ ▸ dvd_zero _)
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd₀
    have hmul : (d : ℚ) * x = 0 := by simpa [hy] using h
    have hx : x = 0 := (mul_eq_zero.mp hmul).resolve_left hdq
    exact ⟨1, by simp [hx, hy], by simpa only [sub_self] using Bound.zero p k⟩
  have hval := Bound.of_cleared_scaled hy hd h
  have hdiv : Bound p k ((x - y) / y) := by
    simpa only [add_sub_cancel_right] using hval.div hy
  refine ⟨x / y, (div_mul_cancel₀ x hy).symm, ?_⟩
  rwa [sub_div, div_self hy] at hdiv

theorem fine_term_comparison {p : ℕ} [Fact p.Prime] {t u : ℤ} {ι : Type*}
    {s : Finset ι} {new old c : ι → ℚ} {m : ι → ℕ}
    (ht : 0 ≤ t) (hratio : ∀ i ∈ s, m i ≠ 0 → new i = c i * old i)
    (hc : ∀ i ∈ s, m i ≠ 0 → Bound p t (c i - 1))
    (hold : Bound p u (∏ i ∈ s, old i ^ m i / ((m i).factorial : ℚ))) :
    Bound p (t + u) ((∏ i ∈ s, new i ^ m i / ((m i).factorial : ℚ)) -
      ∏ i ∈ s, old i ^ m i / ((m i).factorial : ℚ)) := by
  have hc' (i : ι) (hi : i ∈ s) : Bound p t (c i ^ m i - 1) := by
    by_cases h : m i = 0
    · simpa only [h, pow_zero, sub_self] using Bound.zero p t
    · exact Bound.pow_sub_one ht (hc i hi h) _
  have hprod : (∏ i ∈ s, new i ^ m i / ((m i).factorial : ℚ)) =
      (∏ i ∈ s, c i ^ m i * (old i ^ m i / ((m i).factorial : ℚ))) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : m i = 0
    · simp [h]
    · rw [hratio i hi h, mul_pow, mul_div_assoc]
  rw [hprod]
  exact Bound.scaled_product_sub ht hc' hold

end A008978Padic


open scoped PowerSeries

namespace OMA.A008978.Exponential

open PowerSeries Finset

noncomputable def formalExp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := (PowerSeries.exp ℚ).subst f

theorem constantCoeff_formalExp {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff (formalExp f) = 1 := by
  let hsub := HasSubst.of_constantCoeff_zero' hf
  have hz := constantCoeff_subst_eq_zero (a := f) hf (PowerSeries.exp ℚ - 1) (by simp)
  change constantCoeff ((PowerSeries.exp ℚ - 1).subst f) = 0 at hz
  have hone : (1 : ℚ⟦X⟧).subst f = 1 := by rw [← coe_substAlgHom hsub, map_one]
  rw [subst_sub hsub, hone, map_sub, map_one] at hz
  exact sub_eq_zero.mp hz

theorem derivative_formalExp {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ (formalExp f) = formalExp f * derivative ℚ f := by
  unfold formalExp
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp]

theorem derivative_mul_unique {f g L : ℚ⟦X⟧} (hc : constantCoeff f = constantCoeff g)
    (hf : derivative ℚ f = f * L) (hg : derivative ℚ g = g * L) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hc
    | succ m =>
      have he : coeff m (f * L) = coeff m (g * L) := by
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hisum := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
        rw [ih i.1 (by omega)]
      have h₁ := congrArg (coeff m) hf
      have h₂ := congrArg (coeff m) hg
      simp only [coeff_derivative] at h₁ h₂
      exact mul_right_cancel₀ (by positivity : (m + 1 : ℚ) ≠ 0) (h₁.trans (he.trans h₂.symm))

theorem formalExp_zero : formalExp 0 = 1 := by
  apply derivative_mul_unique (L := 0)
  · simp only [constantCoeff_formalExp (by simp : constantCoeff (0 : ℚ⟦X⟧) = 0), map_one]
  · rw [derivative_formalExp (by simp : constantCoeff (0 : ℚ⟦X⟧) = 0), map_zero]
  · simp

theorem formalExp_add {f g : ℚ⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    formalExp (f + g) = formalExp f * formalExp g := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  apply derivative_mul_unique (L := derivative ℚ f + derivative ℚ g)
  · simp [constantCoeff_formalExp hfg, constantCoeff_formalExp hf, constantCoeff_formalExp hg]
  · rw [derivative_formalExp hfg, map_add]
  · rw [(derivative ℚ).leibniz, derivative_formalExp hf, derivative_formalExp hg]
    simp only [smul_eq_mul]
    ring

theorem formalExp_sum {ι : Type*} (S : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ j ∈ S, constantCoeff (f j) = 0) :
    formalExp (∑ j ∈ S, f j) = ∏ j ∈ S, formalExp (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [formalExp_zero]
  | @insert i T hi ih =>
    have hit : constantCoeff (f i) = 0 := hf i (mem_insert_self i T)
    have hT : ∀ j ∈ T, constantCoeff (f j) = 0 := fun j hj => hf j (mem_insert_of_mem hj)
    have hsum : constantCoeff (∑ j ∈ T, f j) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero hT
    rw [sum_insert hi, prod_insert hi, formalExp_add hit hsum, ih hT]

theorem formalExp_nsmul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (m : ℕ) :
    formalExp (m • f) = formalExp f ^ m := by
  induction m with
  | zero => simp [formalExp_zero]
  | succ m ih =>
    have hzero : constantCoeff (m • f) = 0 := by simp [hf]
    rw [show (m + 1) • f = m • f + f by simp only [add_nsmul, one_nsmul],
      formalExp_add hzero hf, ih, pow_succ]

theorem coeff_formalExp_monomial (a : ℚ) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    coeff n (formalExp (C a * (X : ℚ⟦X⟧) ^ d)) =
      if d ∣ n then a ^ (n / d) / ((n / d).factorial : ℚ) else 0 := by
  have hx : HasSubst ((X : ℚ⟦X⟧) ^ d) := HasSubst.X_pow hd
  have ha : HasSubst (a • (X : ℚ⟦X⟧)) :=
    HasSubst.of_constantCoeff_zero' (by simp [Algebra.smul_def])
  have he : (rescale a (PowerSeries.exp ℚ)).subst ((X : ℚ⟦X⟧) ^ d) =
      formalExp (C a * (X : ℚ⟦X⟧) ^ d) := by
    rw [rescale_eq_subst, subst_comp_subst_apply ha hx, subst_smul hx, subst_X hx, formalExp]
    simp [Algebra.smul_def]
  rw [← he, coeff_subst_X_pow hd]
  simp [coeff_rescale, div_eq_mul_inv]

theorem coeff_formalExp_sum_monomial {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι → ℚ) (d : ι → ℕ) (hd : ∀ j ∈ S, d j ≠ 0) (n : ℕ) :
    coeff n (formalExp (∑ j ∈ S, C (a j) * (X : ℚ⟦X⟧) ^ d j)) =
      ∑ l ∈ finsuppAntidiag S n, ∏ j ∈ S,
        if d j ∣ l j then (a j) ^ (l j / d j) / ((l j / d j).factorial : ℚ) else 0 := by
  have hzero : ∀ j ∈ S, constantCoeff (C (a j) * (X : ℚ⟦X⟧) ^ d j) = 0 := by
    intro j hj
    simp [map_pow, zero_pow (hd j hj)]
  rw [formalExp_sum S _ hzero, coeff_prod]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.prod_congr rfl
  intro j hj
  exact coeff_formalExp_monomial (a j) (hd j hj) (l j)

theorem coeff_formalExp_sum_monomial_filter {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι → ℚ) (d : ι → ℕ) (hd : ∀ j ∈ S, d j ≠ 0) (n : ℕ) :
    coeff n (formalExp (∑ j ∈ S, C (a j) * (X : ℚ⟦X⟧) ^ d j)) =
      ∑ l ∈ (finsuppAntidiag S n).filter (fun l => ∀ j ∈ S, d j ∣ l j),
        ∏ j ∈ S, (a j) ^ (l j / d j) / ((l j / d j).factorial : ℚ) := by
  classical
  rw [coeff_formalExp_sum_monomial S a d hd n, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : ∀ j ∈ S, d j ∣ l j
  · rw [if_pos h]
    exact Finset.prod_congr rfl (fun j hj => if_pos (h j hj))
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hmem : j ∈ S := by
      by_contra hnot
      exact hj fun hmem => (hnot hmem).elim
    have hndvd : ¬ d j ∣ l j := fun hdvd => hj (fun _ => hdvd)
    rw [if_neg h]
    exact Finset.prod_eq_zero hmem (if_neg hndvd)

theorem coeff_formalExp_congr {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (n : ℕ) (hcoeff : ∀ i ≤ n, coeff i f = coeff i g) :
    coeff n (formalExp f) = coeff n (formalExp g) := by
  unfold formalExp
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  apply finsum_congr
  intro m
  apply congrArg (fun x : ℚ => coeff m (PowerSeries.exp ℚ) • x)
  rw [coeff_pow, coeff_pow]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.prod_congr rfl
  intro i hi
  have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
  have hle : l i ≤ (range m).sum l :=
    Finset.single_le_sum (f := fun j => l j) (fun _ _ => Nat.zero_le _) hi
  exact hcoeff (l i) (hsum ▸ hle)

theorem coeff_formalExp_mk_trunc (a : ℕ → ℚ) (ha : a 0 = 0) (n : ℕ) :
    coeff n (formalExp (PowerSeries.mk a)) =
      coeff n (formalExp (∑ j ∈ range n, C (a (j + 1)) * (X : ℚ⟦X⟧) ^ (j + 1))) := by
  have hconst : constantCoeff (PowerSeries.mk a) = 0 := by
    simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_mk] using ha
  have hconst' : constantCoeff (∑ j ∈ range n, C (a (j + 1)) * (X : ℚ⟦X⟧) ^ (j + 1)) = 0 := by
    simp [map_sum, map_pow]
  apply coeff_formalExp_congr hconst hconst' n
  intro i hi
  rw [coeff_mk, map_sum]
  simp only [coeff_C_mul_X_pow]
  cases i with
  | zero => simp [ha]
  | succ i =>
    symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hnot
      exact (hnot (mem_range.mpr (by omega))).elim

theorem coeff_formalExp_mk_eq_sum (a : ℕ → ℚ) (ha : a 0 = 0) (n : ℕ) :
    coeff n (formalExp (PowerSeries.mk a)) =
      ∑ l ∈ (finsuppAntidiag (range n) n).filter (fun l => ∀ j ∈ range n, j + 1 ∣ l j),
        ∏ j ∈ range n, (a (j + 1)) ^ (l j / (j + 1)) / ((l j / (j + 1)).factorial : ℚ) := by
  rw [coeff_formalExp_mk_trunc a ha n]
  exact coeff_formalExp_sum_monomial_filter (range n) (fun j => a (j + 1)) (fun j => j + 1)
    (fun j _ => Nat.succ_ne_zero j) n

theorem weighted_multiplicities_sum {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {n : ℕ} {l : ι →₀ ℕ} (hl : l ∈ finsuppAntidiag S n)
    {d : ι → ℕ} (hd : ∀ j ∈ S, d j ∣ l j) :
    ∑ j ∈ S, d j * (l j / d j) = n := by
  calc
    _ = ∑ j ∈ S, l j := Finset.sum_congr rfl (fun j hj => Nat.mul_div_cancel' (hd j hj))
    _ = n := (Finset.mem_finsuppAntidiag.mp hl).1

end OMA.A008978.Exponential


open scoped PowerSeries

namespace OMA.A008978.Exponential

open PowerSeries Finset

def logSeries (b : ℕ → ℚ) (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun i => if i = 0 then 0 else a * b i / (i : ℚ)

def fineLog (q : ℕ) (b : ℕ → ℚ) (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun i => if q ∣ i then 0 else a * (q : ℚ) * b i / (i : ℚ)

def lowerFineLog (p q : ℕ) (b : ℕ → ℚ) (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun i =>
    if p ∣ i ∧ ¬ p * q ∣ i then a * ((p * q : ℕ) : ℚ) * b (i / p) / (i : ℚ) else 0

theorem coeff_logSeries (b : ℕ → ℚ) (a : ℚ) (i : ℕ) :
    coeff i (logSeries b a) = if i = 0 then 0 else a * b i / (i : ℚ) := by
  simp only [logSeries, coeff_mk]

theorem coeff_fineLog (q : ℕ) (b : ℕ → ℚ) (a : ℚ) (i : ℕ) :
     coeff i (fineLog q b a) = if q ∣ i then 0 else a * (q : ℚ) * b i / (i : ℚ) := by
  simp only [fineLog, coeff_mk]

theorem constantCoeff_logSeries (b : ℕ → ℚ) (a : ℚ) : constantCoeff (logSeries b a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries, if_pos rfl]

theorem constantCoeff_fineLog (q : ℕ) (b : ℕ → ℚ) (a : ℚ) :
    constantCoeff (fineLog q b a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_fineLog, if_pos (dvd_zero q)]

theorem constantCoeff_lowerFineLog (p q : ℕ) (b : ℕ → ℚ) (a : ℚ) :
    constantCoeff (lowerFineLog p q b a) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, lowerFineLog, coeff_mk]

theorem logSeries_natScale (b : ℕ → ℚ) (a : ℚ) (m : ℕ) :
    logSeries b ((m : ℚ) * a) = m • logSeries b a := by
  ext i
  rw [map_nsmul, coeff_logSeries, coeff_logSeries]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

theorem formalExp_logSeries_natScale (b : ℕ → ℚ) (a : ℚ) (m : ℕ) :
    formalExp (logSeries b ((m : ℚ) * a)) = formalExp (logSeries b a) ^ m := by
  rw [logSeries_natScale, formalExp_nsmul (constantCoeff_logSeries b a)]

theorem logSeries_intScale (b : ℕ → ℚ) (a : ℚ) (m : ℤ) :
    logSeries b ((m : ℚ) * a) = m • logSeries b a := by
  ext i
  rw [map_zsmul, coeff_logSeries, coeff_logSeries]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi, zsmul_eq_mul, div_eq_mul_inv, mul_assoc]

theorem logSeries_derivative (b : ℕ → ℚ) (hb : b 0 = 0) :
    X * derivative ℚ (logSeries b 1) = PowerSeries.mk b := by
  ext i
  cases i with
  | zero => rw [coeff_zero_X_mul, coeff_mk, hb]
  | succ i =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_logSeries, if_neg (Nat.succ_ne_zero i), coeff_mk]
    push_cast
    field_simp

theorem eq_formalExp_of_logDerivative (b : ℕ → ℚ) (hb : b 0 = 0) (E : ℚ⟦X⟧)
    (h0 : constantCoeff E = 1) (hE : X * derivative ℚ E = E * PowerSeries.mk b) :
    E = formalExp (logSeries b 1) := by
  have hc := constantCoeff_logSeries b 1
  apply derivative_mul_unique (L := derivative ℚ (logSeries b 1))
  · exact h0.trans ((constantCoeff_formalExp hc).symm)
  · apply PowerSeries.mul_X_cancel
    calc
      _ = X * derivative ℚ E := mul_comm _ _
      _ = E * PowerSeries.mk b := hE
      _ = _ := by rw [← logSeries_derivative b hb]; ring
  · exact derivative_formalExp hc

theorem formalExp_zsmul_unit {f : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (e : (ℚ⟦X⟧)ˣ) (he : (↑e : ℚ⟦X⟧) = formalExp f) (r : ℤ) :
    formalExp (r • f) = (↑(e ^ r) : ℚ⟦X⟧) := by
  have hpow (m : ℕ) : (↑(e ^ m) : ℚ⟦X⟧) = formalExp (m • f) := by
    rw [Units.val_pow_eq_pow_val, he, formalExp_nsmul hf]
  cases r with
  | ofNat m =>
    change formalExp ((m : ℤ) • f) = (↑(e ^ (m : ℤ)) : ℚ⟦X⟧)
    rw [natCast_zsmul, zpow_natCast, hpow]
  | negSucc m =>
    change formalExp ((-((m + 1 : ℕ) : ℤ)) • f) =
      (↑(e ^ (-((m + 1 : ℕ) : ℤ))) : ℚ⟦X⟧)
    rw [neg_zsmul, natCast_zsmul, zpow_neg, zpow_natCast]
    have hpos : constantCoeff ((m + 1) • f) = 0 := by simp [hf]
    have hneg : constantCoeff (-((m + 1) • f)) = 0 := by simp [hf]
    have hprod : formalExp (-((m + 1) • f)) * (↑(e ^ (m + 1)) : ℚ⟦X⟧) = 1 := by
      rw [hpow, ← formalExp_add hneg hpos, neg_add_cancel, formalExp_zero]
    have hunit : (↑(e ^ (m + 1)) : ℚ⟦X⟧) * (↑((e ^ (m + 1))⁻¹) : ℚ⟦X⟧) = 1 := by
      exact congrArg Units.val (mul_inv_cancel (e ^ (m + 1)))
    calc
      _ = formalExp (-((m + 1) • f)) *
          ((↑(e ^ (m + 1)) : ℚ⟦X⟧) * (↑((e ^ (m + 1))⁻¹) : ℚ⟦X⟧)) := by rw [hunit, mul_one]
      _ = _ := by rw [← mul_assoc, hprod, one_mul]

theorem signed_pow_eq_formalExp_logSeries (b : ℕ → ℚ) (hb : b 0 = 0) (E : ℚ⟦X⟧)
    (e : (ℚ⟦X⟧)ˣ) (he : (↑e : ℚ⟦X⟧) = E) (h0 : constantCoeff E = 1)
    (hE : X * derivative ℚ E = E * PowerSeries.mk b) (r : ℤ) :
    (↑(e ^ r) : ℚ⟦X⟧) = formalExp (logSeries b (r : ℚ)) := by
  have hs : logSeries b (r : ℚ) = r • logSeries b 1 := by simpa using logSeries_intScale b 1 r
  rw [hs, formalExp_zsmul_unit (constantCoeff_logSeries b 1) e
    (he.trans (eq_formalExp_of_logDerivative b hb E h0 hE)) r]

theorem scaled_log_split (b : ℕ → ℚ) (a : ℚ) (q : ℕ) (hq : q ≠ 0) :
    logSeries b (a * q) = (logSeries (fun j => b (q * j)) a).expand q hq + fineLog q b a := by
  ext i
  rw [map_add, PowerSeries.coeff_expand, coeff_logSeries, coeff_fineLog]
  by_cases hi : q ∣ i
  · obtain ⟨j, rfl⟩ := hi
    rw [if_pos (dvd_mul_right q j), if_pos (dvd_mul_right q j), add_zero,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq), coeff_logSeries]
    by_cases hj : j = 0
    · simp [hj]
    · have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
      have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj
      simp only [if_neg (Nat.mul_ne_zero hq hj), if_neg hj, Nat.cast_mul]
      field_simp
  · have hi0 : i ≠ 0 := fun h => hi (h ▸ dvd_zero q)
    rw [if_neg hi, if_neg hi, if_neg hi0, zero_add]

theorem expand_formalExp {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (q : ℕ) (hq : q ≠ 0) :
     (formalExp f).expand q hq = formalExp (f.expand q hq) := by
  unfold formalExp
  exact PowerSeries.expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (PowerSeries.exp ℚ)

theorem formalExp_scaled_log_split (b : ℕ → ℚ) (a : ℚ) (q : ℕ) (hq : q ≠ 0) :
    formalExp (logSeries b (a * q)) =
      (formalExp (logSeries (fun j => b (q * j)) a)).expand q hq * formalExp (fineLog q b a) := by
  have he : constantCoeff ((logSeries (fun j => b (q * j)) a).expand q hq) = 0 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_logSeries]
  rw [scaled_log_split b a q hq, formalExp_add he (constantCoeff_fineLog q b a),
    ← expand_formalExp (constantCoeff_logSeries (fun j => b (q * j)) a) q hq]

theorem formalExp_lower_log_split (b : ℕ → ℚ) (a : ℚ) (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (formalExp (logSeries b (a * q))).expand p hp =
      (formalExp (logSeries (fun j => b (q * j)) a)).expand (p * q) (Nat.mul_ne_zero hp hq) *
        (formalExp (fineLog q b a)).expand p hp := by
  rw [formalExp_scaled_log_split b a q hq, map_mul, ← PowerSeries.expand_mul p hp q hq]

theorem expand_fineLog (b : ℕ → ℚ) (a : ℚ) (p q : ℕ) (hp : p ≠ 0) :
    (fineLog q b a).expand p hp = lowerFineLog p q b a := by
  ext i
  rw [PowerSeries.coeff_expand]
  simp only [lowerFineLog, coeff_mk]
  by_cases hi : p ∣ i
  · obtain ⟨j, rfl⟩ := hi
    have hdvd : p ∣ p * j := dvd_mul_right p j
    have hmul : p * q ∣ p * j ↔ q ∣ j := Nat.mul_dvd_mul_iff_left hp.pos
    simp only [Nat.mul_div_cancel_left _ hp.pos, coeff_fineLog, hdvd, true_and, hmul]
    by_cases hj : q ∣ j
    · simp [hj]
    · have hj0 : j ≠ 0 := fun h => hj (h ▸ dvd_zero q)
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
      have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj0
      simp [hj, Nat.cast_mul]
      field_simp
  · simp [hi]

theorem formalExp_lower_log_split_mk (b : ℕ → ℚ) (a : ℚ) (p q : ℕ)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (formalExp (logSeries b (a * q))).expand p hp =
      (formalExp (logSeries (fun j => b (q * j)) a)).expand (p * q) (Nat.mul_ne_zero hp hq) *
        formalExp (lowerFineLog p q b a) := by
  rw [formalExp_lower_log_split b a p q hp hq,
    expand_formalExp (constantCoeff_fineLog q b a) p hp, expand_fineLog b a p q hp]

theorem sum_closed {ι : Type*} (P : ℚ → Prop) (hzero : P 0)
    (hadd : ∀ {x y : ℚ}, P x → P y → P (x + y)) (S : Finset ι) (u : ι → ℚ)
    (hu : ∀ i ∈ S, P (u i)) : P (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact hadd (hu i (mem_insert_self i T)) (ih (fun j hj => hu j (mem_insert_of_mem hj)))

theorem coeff_mul_sub_supported {q n : ℕ} (hn : q ∣ n) (P I : ℚ → Prop)
    (hzero : P 0) (hadd : ∀ {x y : ℚ}, P x → P y → P (x + y))
    (hmul_left : ∀ {x y : ℚ}, P x → I y → P (x * y))
    (hmul_right : ∀ {x y : ℚ}, I x → P y → P (x * y))
    {G G' H H' : ℚ⟦X⟧}
    (hGsupp : ∀ i, ¬ q ∣ i → coeff i G = 0) (hG'supp : ∀ i, ¬ q ∣ i → coeff i G' = 0)
    (hGdiff : ∀ i, q ∣ i → P (coeff i G - coeff i G'))
    (hHdiff : ∀ i, q ∣ i → P (coeff i H - coeff i H'))
    (hG'int : ∀ i, q ∣ i → I (coeff i G')) (hHint : ∀ i, q ∣ i → I (coeff i H)) :
    P (coeff n (G * H) - coeff n (G' * H')) := by
  rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  apply sum_closed P hzero hadd
  intro j hj
  by_cases hleft : q ∣ j.1
  · have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    have hright : q ∣ j.2 := by
      rw [show j.2 = n - j.1 by omega]
      exact Nat.dvd_sub hn hleft
    rw [show coeff j.1 G * coeff j.2 H - coeff j.1 G' * coeff j.2 H' =
        (coeff j.1 G - coeff j.1 G') * coeff j.2 H +
          coeff j.1 G' * (coeff j.2 H - coeff j.2 H') by ring]
    exact hadd (hmul_left (hGdiff _ hleft) (hHint _ hright))
      (hmul_right (hG'int _ hleft) (hHdiff _ hright))
  · rw [hGsupp _ hleft, hG'supp _ hleft, zero_mul, zero_mul, sub_self]
    exact hzero

end OMA.A008978.Exponential


open PowerSeries

namespace A008978Padic

open OMA.A008978.Exponential

noncomputable def expandCoarse (b : ℕ → ℚ) (a : ℚ) (q d : ℕ) (hd : d ≠ 0) : PowerSeries ℚ :=
  (formalExp (logSeries (fun j => b (q * j)) a)).expand d hd

theorem bound_signed_diagonal_by_components {p q : ℕ} [Fact p.Prime] (hq : q ≠ 0)
    (b : ℕ → ℚ) (hb : b 0 = 0) (E : PowerSeries ℚ) (e : (PowerSeries ℚ)ˣ)
    (he : (↑e : PowerSeries ℚ) = E) (hE₀ : constantCoeff E = 1)
    (hE : X * derivative ℚ E = E * PowerSeries.mk b)
    (m : ℕ) (r : ℤ) (L : ℤ)
    (hGdiff : ∀ i, p * q ∣ i → Bound p L
      (coeff i (expandCoarse b ((r * (m : ℤ) : ℤ) : ℚ) (p * q) (p * q)
        (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero hq)) -
      coeff i (expandCoarse b ((r * (m : ℤ) : ℤ) : ℚ) q (p * q)
        (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero hq))))
    (hHdiff : ∀ i, p * q ∣ i → Bound p L
      (coeff i (formalExp (fineLog (p * q) b ((r * (m : ℤ) : ℤ) : ℚ))) -
       coeff i (formalExp (lowerFineLog p q b ((r * (m : ℤ) : ℤ) : ℚ)))))
    (hG'int : ∀ i, p * q ∣ i → Bound p 0
      (coeff i (expandCoarse b ((r * (m : ℤ) : ℤ) : ℚ) q (p * q)
        (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero hq))))
    (hHint : ∀ i, p * q ∣ i → Bound p 0
      (coeff i (formalExp (fineLog (p * q) b ((r * (m : ℤ) : ℤ) : ℚ))))) :
    Bound p L (coeff (m * (p * q)) (↑(e ^ (r * (m * (p * q) : ℕ))) : PowerSeries ℚ) -
      coeff (m * q) (↑(e ^ (r * (m * q : ℕ))) : PowerSeries ℚ)) := by
  let a : ℚ := ((r * (m : ℤ) : ℤ) : ℚ)
  have hp : p.Prime := Fact.out
  have hupper : (↑(e ^ (r * (m * (p * q) : ℕ))) : PowerSeries ℚ) =
      expandCoarse b a (p * q) (p * q) (Nat.mul_ne_zero hp.ne_zero hq) *
        formalExp (fineLog (p * q) b a) := by
    rw [signed_pow_eq_formalExp_logSeries b hb E e he hE₀ hE]
    rw [show ((r * (m * (p * q) : ℕ) : ℤ) : ℚ) = a * ↑(p * q) by dsimp [a]; push_cast; ring]
    exact formalExp_scaled_log_split b a (p * q) (Nat.mul_ne_zero hp.ne_zero hq)
  have hlower : (↑(e ^ (r * (m * q : ℕ))) : PowerSeries ℚ).expand p hp.ne_zero =
      expandCoarse b a q (p * q) (Nat.mul_ne_zero hp.ne_zero hq) *
        formalExp (lowerFineLog p q b a) := by
    rw [signed_pow_eq_formalExp_logSeries b hb E e he hE₀ hE]
    rw [show ((r * (m * q : ℕ) : ℤ) : ℚ) = a * ↑q by dsimp [a]; push_cast; ring]
    exact formalExp_lower_log_split_mk b a p q hp.ne_zero hq
  have hlower_coeff : coeff (m * q) (↑(e ^ (r * (m * q : ℕ))) : PowerSeries ℚ) =
      coeff (m * (p * q)) ((↑(e ^ (r * (m * q : ℕ))) : PowerSeries ℚ).expand p hp.ne_zero) := by
    rw [show m * (p * q) = p * (m * q) by ring, PowerSeries.coeff_expand,
      if_pos (dvd_mul_right p (m * q)), Nat.mul_div_cancel_left _ hp.pos]
  rw [hupper, hlower_coeff, hlower]
  refine coeff_mul_sub_supported (dvd_mul_left (p * q) m) (Bound p L) (Bound p 0)
    (Bound.zero p L) (fun hx hy => hx.add hy)
    (fun hx hy => ?_) (fun hx hy => ?_) ?_ ?_ hGdiff hHdiff hG'int hHint
  · simpa only [add_zero] using hx.mul hy
  · simpa only [zero_add] using hx.mul hy
  · intro i hi
    rw [expandCoarse, PowerSeries.coeff_expand, if_neg hi]
  · intro i hi
    rw [expandCoarse, PowerSeries.coeff_expand, if_neg hi]

end A008978Padic


namespace OMA.A008978.Valuation

open Finset

def positiveIndicator (n : ℕ) : ℕ := if n = 0 then 0 else 1

def positiveCount {ι : Type*} (S : Finset ι) (a : ι → ℕ) : ℕ :=
  ∑ i ∈ S, positiveIndicator (a i)

theorem residue_sum_modEq {ι : Type*} (S : Finset ι) (a : ι → ℕ) (q : ℕ) :
    (∑ i ∈ S, a i % q) ≡ (∑ i ∈ S, a i) [MOD q] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hm : a i % q ≡ a i [MOD q] := Nat.mod_mod _ _
    exact hm.add ih

theorem dvd_residue_sum {ι : Type*} (S : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hdvd : q ∣ ∑ i ∈ S, a i) : q ∣ ∑ i ∈ S, a i % q := by
  have hm : (∑ i ∈ S, a i % q) % q = (∑ i ∈ S, a i) % q := residue_sum_modEq S a q
  exact Nat.dvd_of_mod_eq_zero (hm.trans (Nat.mod_eq_zero_of_dvd hdvd))

theorem positive_residue_multiple {ι : Type*} (S : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hdvd : q ∣ ∑ i ∈ S, a i) (hw : ∃ i ∈ S, 0 < a i % q) :
    ∃ t : ℕ, 0 < t ∧ (∑ i ∈ S, a i % q) = q * t := by
  obtain ⟨t, ht⟩ := dvd_residue_sum S a hdvd
  obtain ⟨i, hi, hpos⟩ := hw
  have hle : a i % q ≤ ∑ j ∈ S, a j % q :=
    Finset.single_le_sum (f := fun j : ι => a j % q) (fun _ _ => Nat.zero_le _) hi
  refine ⟨t, ?_, ht⟩
  by_contra! h
  have hz : t = 0 := Nat.eq_zero_of_le_zero h
  rw [hz, Nat.mul_zero] at ht
  omega

theorem five_mul_le_weight (n q : ℕ) (hq : 0 < q) :
    5 * n ≤ q * (positiveIndicator n + 5 * n / q) := by
  by_cases hn : n = 0
  · simp [hn, positiveIndicator]
  · have hd := Nat.div_add_mod (5 * n) q
    have hr := Nat.mod_lt (5 * n) hq
    simp only [positiveIndicator, if_neg hn, Nat.mul_add, Nat.mul_one]
    omega

theorem residueWeight_ge {ι : Type*} (S : Finset ι) (a : ι → ℕ) {q t : ℕ}
    (hq : 0 < q) (ht : 0 < t) (hsum : (∑ i ∈ S, a i) = q * t) :
    max 5 (positiveCount S a) ≤ ∑ i ∈ S, (positiveIndicator (a i) + 5 * a i / q) := by
  refine max_le ?_ ?_
  · have htotal : 5 * (∑ i ∈ S, a i) ≤
        q * ∑ i ∈ S, (positiveIndicator (a i) + 5 * a i / q) := by
      simpa only [Finset.mul_sum] using
        (Finset.sum_le_sum (s := S) fun i _ => five_mul_le_weight (a i) q hq)
    rw [hsum, Nat.mul_left_comm 5 q t] at htotal
    have hcancel := Nat.le_of_mul_le_mul_left htotal hq
    omega
  · exact Finset.sum_le_sum (fun _ _ => Nat.le_add_right _ _)

theorem residueWeight_of_dvd {ι : Type*} (S : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hq : 0 < q) (hdvd : q ∣ ∑ i ∈ S, a i) (hw : ∃ i ∈ S, 0 < a i % q) :
    max 5 (positiveCount S (fun i => a i % q)) ≤
      ∑ i ∈ S, (positiveIndicator (a i % q) + 5 * (a i % q) / q) := by
  obtain ⟨t, ht, hsum⟩ := positive_residue_multiple S a hdvd hw
  exact residueWeight_ge S (fun i => a i % q) hq ht hsum

theorem baseFive_digit_decomp (n q : ℕ) :
    n % (q * 5) = n % q + q * (n % (q * 5) / q) := by
  calc
    n % (q * 5) = q * (n % (q * 5) / q) + n % (q * 5) % q :=
      (Nat.div_add_mod (n % (q * 5)) q).symm
    _ = _ := by rw [Nat.mod_mod_of_dvd n (show q ∣ q * 5 from ⟨5, rfl⟩), Nat.add_comm]

theorem baseFive_digit_eq_floor (n q : ℕ) :
    n % (q * 5) / q = 5 * (n % (q * 5)) / (q * 5) := by
  rw [Nat.mul_comm 5 (n % (q * 5)), Nat.mul_div_mul_right _ _ (by decide : 0 < 5)]

theorem baseFive_total_digits {ι : Type*} (S : Finset ι) (a : ι → ℕ) {q u v : ℕ}
    (hq : 0 < q) (hprev : (∑ i ∈ S, a i % q) = q * u)
    (hnext : (∑ i ∈ S, a i % (q * 5)) = (q * 5) * v) :
    5 * v = u + ∑ i ∈ S, a i % (q * 5) / q := by
  have hd := Finset.sum_congr (rfl : S = S) (fun i _ => baseFive_digit_decomp (a i) q)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hprev, hnext] at hd
  exact Nat.eq_of_mul_eq_mul_left hq (by simpa only [Nat.mul_assoc, Nat.mul_add] using hd)

theorem residueQuotient_le_positiveCount {ι : Type*} (S : Finset ι) (a : ι → ℕ)
    {q u : ℕ} (hq : 0 < q) (hprev : (∑ i ∈ S, a i % q) = q * u) :
    u ≤ positiveCount S (fun i => a i % q) := by
  have hpoint (i : ι) : a i % q ≤ q * positiveIndicator (a i % q) := by
    by_cases h : a i % q = 0
    · simp [h, positiveIndicator]
    · simpa [positiveIndicator, h] using (Nat.mod_lt (a i) hq).le
  have hb : (∑ i ∈ S, a i % q) ≤ q * positiveCount S (fun i => a i % q) := by
    simpa only [positiveCount, Finset.mul_sum] using
      (Finset.sum_le_sum (s := S) fun i _ => hpoint i)
  rw [hprev] at hb
  exact Nat.le_of_mul_le_mul_left hb hq

theorem positiveIndicator_le_prev_add_digit (n q : ℕ) :
    positiveIndicator (n % (q * 5)) ≤ positiveIndicator (n % q) + n % (q * 5) / q := by
  by_cases hnext : n % (q * 5) = 0
  · simp [hnext, positiveIndicator]
  by_cases hprev : n % q = 0
  · have hpos : 0 < n % (q * 5) / q := by
      by_contra! hz
      have hz' : n % (q * 5) / q = 0 := Nat.eq_zero_of_le_zero hz
      exact hnext (by simpa only [hprev, hz', Nat.mul_zero, Nat.add_zero]
        using baseFive_digit_decomp n q)
    simpa only [positiveIndicator, if_neg hnext, if_pos hprev, Nat.zero_add]
      using (show 1 ≤ n % (q * 5) / q from hpos)
  · simp [positiveIndicator, hnext, hprev]

theorem baseFive_weight_ge {ι : Type*} (S : Finset ι) (a : ι → ℕ) {q u v : ℕ}
    (hq : 0 < q) (hv : 0 < v) (hprev : (∑ i ∈ S, a i % q) = q * u)
    (hnext : (∑ i ∈ S, a i % (q * 5)) = (q * 5) * v) :
    max 5 (positiveCount S (fun i => a i % (q * 5))) ≤
      positiveCount S (fun i => a i % q) + ∑ i ∈ S, a i % (q * 5) / q := by
  refine max_le ?_ ?_
  · have hd := baseFive_total_digits S a hq hprev hnext
    have hc := residueQuotient_le_positiveCount S a hq hprev
    omega
  · unfold positiveCount
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => positiveIndicator_le_prev_add_digit (a i) q)

theorem baseFive_weight_of_dvd {ι : Type*} (S : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hq : 0 < q) (hdvd : q * 5 ∣ ∑ i ∈ S, a i) (hw : ∃ i ∈ S, 0 < a i % (q * 5)) :
    max 5 (positiveCount S (fun i => a i % (q * 5))) ≤
      positiveCount S (fun i => a i % q) + ∑ i ∈ S, 5 * (a i % (q * 5)) / (q * 5) := by
  have hdvd' : q ∣ ∑ i ∈ S, a i := dvd_trans (show q ∣ q * 5 from ⟨5, rfl⟩) hdvd
  obtain ⟨u, hprev⟩ := dvd_residue_sum S a hdvd'
  obtain ⟨v, hv, hnext⟩ := positive_residue_multiple S a hdvd hw
  simpa only [baseFive_digit_eq_floor] using baseFive_weight_ge S a hq hv hprev hnext

theorem valuation_budget (w : ℕ → ℕ) {d c loss : ℕ} (hd : 0 < d)
    (hweights : ∀ i < d, 5 ≤ w i) (hlast : c ≤ w (d - 1)) (hloss : 4 * loss ≤ c) :
    3 * d + loss ≤ ∑ i ∈ range d, w i := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have ht : 5 * s ≤ ∑ i ∈ range s, w i := by
    have hc : (∑ _i ∈ range s, 5) ≤ ∑ i ∈ range s, w i :=
      Finset.sum_le_sum (fun i hi => hweights i (by have := mem_range.mp hi; omega))
    simpa [Nat.mul_comm] using hc
  have hs : 5 ≤ w s := hweights s (by omega)
  have hc : c ≤ w s := by simpa using hlast
  rw [Finset.sum_range_succ]
  omega

theorem prime_valuation_budget (w : ℕ → ℕ) {p d c loss : ℕ} (hp : 5 ≤ p) (hd : 0 < d)
    (hweights : ∀ i < d, 5 ≤ w i) (hlast : c ≤ w (d - 1))
    (hloss : (p - 1) * loss ≤ c) : 3 * d + loss ≤ ∑ i ∈ range d, w i := by
  have hfour : 4 * loss ≤ c := (Nat.mul_le_mul_right loss (show 4 ≤ p - 1 by omega)).trans hloss
  exact valuation_budget w hd hweights hlast hfour

end OMA.A008978.Valuation


open scoped BigOperators

namespace OMA.A008978.Partition

open Finset OMA.A008978.Valuation
open A008978Padic

def digitRow (p a h : ℕ) : ℕ :=
  positiveIndicator (a % p ^ (if p = 5 then h else h + 1)) +
    5 * (a % p ^ (h + 1)) / p ^ (h + 1)

def partWeight (p k a : ℕ) : ℕ :=
  ∑ h ∈ range k, digitRow p a h

private theorem indicator_residue_eq {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (h : ℕ) :
    positiveIndicator (a % p ^ h) = if h ≤ padicValNat p a then 0 else 1 := by
  have hz : a % p ^ h = 0 ↔ p ^ h ∣ a :=
    ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩
  simp only [positiveIndicator, hz, padicValNat_dvd_iff_le ha.ne']

private theorem indicator_sum_succ {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (k : ℕ) :
    (∑ h ∈ range k, positiveIndicator (a % p ^ (h + 1))) = k - padicValNat p a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, indicator_residue_eq ha]
    split_ifs <;> omega

private theorem indicator_sum_prev {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (k : ℕ) :
    (∑ h ∈ range k, positiveIndicator (a % p ^ h)) = k - (padicValNat p a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, indicator_residue_eq ha]
    split_ifs <;> omega

private theorem sum_floors_eq (p a k : ℕ) :
    (∑ h ∈ range k, 5 * (a % p ^ (h + 1)) / p ^ (h + 1)) =
      ∑ h ∈ Icc 1 k, 5 * (a % p ^ h) / p ^ h := by
  have hI : Icc 1 k = Ico 1 (k + 1) := by
    ext h
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hI, sum_Ico_eq_sum_range (fun h => 5 * (a % p ^ h) / p ^ h) 1 (k + 1)]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]

private theorem partWeight_eq {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (k : ℕ) :
    partWeight p k a =
      (k - (padicValNat p a + (if p = 5 then 1 else 0))) +
        ∑ h ∈ Icc 1 k, 5 * (a % p ^ h) / p ^ h := by
  unfold partWeight digitRow
  rw [Finset.sum_add_distrib, sum_floors_eq]
  by_cases hp5 : p = 5
  · simp only [if_pos hp5, indicator_sum_prev ha]
  · simp only [if_neg hp5, add_zero, indicator_sum_succ ha]

theorem part_factor_bound {p a k N : ℕ} [Fact p.Prime] (b : ℕ → ℚ) (ha : 0 < a)
    (hN : 0 < N) (hNdvd : p ^ k ∣ N) (hfine : ¬ p ^ k ∣ a)
    (hcarry : ∃ z : ℤ, b a =
      (p : ℚ) ^ ((∑ h ∈ Icc 1 k, 5 * (a % p ^ h) / p ^ h) -
        (if p = 5 then 1 else 0)) * (z : ℚ)) :
    Bound p (partWeight p k a) ((N : ℚ) * b a / (a : ℚ)) := by
  have hvalA : padicValNat p a < k := by
    rwa [padicValNat_dvd_iff_le ha.ne', not_le] at hfine
  have hNx : Bound p (k : ℤ) (N : ℚ) := Or.inr (by
    rw [padicValRat.of_nat]
    exact_mod_cast (padicValNat_dvd_iff_le hN.ne').mp hNdvd)
  let fl := ∑ h ∈ Icc 1 k, 5 * (a % p ^ h) / p ^ h
  let δ : ℕ := if p = 5 then 1 else 0
  have hd : δ ≤ 1 := by dsimp [δ]; split_ifs <;> decide
  have hB : Bound p ((fl - δ : ℕ) : ℤ) (b a) := by
    obtain ⟨z, hz⟩ := hcarry
    rw [hz]
    have hpv : Bound p 1 (p : ℚ) := Or.inr (by rw [padicValRat.of_nat, padicValNat_self]; rfl)
    simpa only [fl, δ, mul_one, add_zero] using
      (hpv.pow (fl - δ)).mul (Bound.intCast p z)
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  apply ((hNx.mul hB).div haQ).of_le
  rw [partWeight_eq ha k, padicValRat.of_nat]
  change ((k - (padicValNat p a + δ) + fl : ℕ) : ℤ) ≤
    (k : ℤ) + ((fl - δ : ℕ) : ℤ) - (padicValNat p a : ℤ)
  omega

private theorem row_sum_ge {p : ℕ} [Fact p.Prime] (S : Finset ι) (a : ι → ℕ) (h : ℕ)
    (hdvd : p ^ (h + 1) ∣ ∑ i ∈ S, a i)
    (hw : ∃ i ∈ S, 0 < a i % p ^ (h + 1)) :
    max 5 (positiveCount S (fun i => a i % p ^ (h + 1))) ≤
      ∑ i ∈ S, digitRow p (a i) h := by
  have hp := Fact.out (p := p.Prime)
  by_cases hp5 : p = 5
  · subst p
    simp only [digitRow, if_true, sum_add_distrib]
    exact baseFive_weight_of_dvd S a (q := (5:ℕ) ^ h) (pow_pos (by decide : 0 < (5 : ℕ)) h)
      (by simpa only [pow_succ] using hdvd) (by simpa only [pow_succ] using hw)
  · simpa only [digitRow, if_neg hp5] using
      residueWeight_of_dvd S a (pow_pos hp.pos (h + 1)) hdvd hw

theorem partition_weight_budget {ι : Type*} {p k v loss : ℕ} [Fact p.Prime]
    (S : Finset ι) (a : ι → ℕ) (hp5 : 5 ≤ p)
    (hdeg : p ^ k ∣ ∑ i ∈ S, a i)
    (hpositive : ∀ i ∈ S, 0 < a i)
    (hfine : ∀ i ∈ S, ¬ p ^ k ∣ a i)
    (hwit : ∃ i ∈ S, padicValNat p (a i) = v)
    (hloss : (p - 1) * loss ≤ S.card) :
    3 * (k - v) + loss ≤ ∑ i ∈ S, partWeight p k (a i) := by
  obtain ⟨j, hj, hjv⟩ := hwit
  have hlt : v < k := by
    have h := hfine j hj
    rwa [padicValNat_dvd_iff_le (hpositive j hj).ne', hjv, not_le] at h
  let w (i : ℕ) := ∑ j ∈ S, digitRow p (a j) (v + i)
  have hrow (h : ℕ) (hv : v ≤ h) (hk : h < k) :
      max 5 (positiveCount S (fun i => a i % p ^ (h + 1))) ≤
        ∑ i ∈ S, digitRow p (a i) h := by
    apply row_sum_ge S a h
    · exact dvd_trans (pow_dvd_pow p (by omega)) hdeg
    · refine ⟨j, hj, Nat.pos_of_ne_zero (fun hz => ?_)⟩
      have hd := (padicValNat_dvd_iff_le (hpositive j hj).ne').mp (Nat.dvd_of_mod_eq_zero hz)
      omega
  have hw (i : ℕ) (hi : i < k - v) : 5 ≤ w i :=
    (le_max_left _ _).trans (hrow (v + i) (by omega) (by omega))
  have hcount : positiveCount S (fun i => a i % p ^ k) = S.card := by
    unfold positiveCount
    calc
      _ = ∑ i ∈ S, (1 : ℕ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [positiveIndicator, if_neg (fun hz => hfine i hi (Nat.dvd_of_mod_eq_zero hz))]
      _ = _ := by simp
  have hlast : S.card ≤ w (k - v - 1) := by
    have h := hrow (v + (k - v - 1)) (by omega) (by omega)
    rw [show v + (k - v - 1) + 1 = k by omega, hcount] at h
    exact (le_max_right _ _).trans h
  have hb := prime_valuation_budget w hp5 (show 0 < k - v by omega) hw hlast hloss
  refine hb.trans ?_
  unfold w partWeight
  rw [Finset.sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_Ico_eq_sum_range (fun h => digitRow p (a i) h) v k]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (by omega)

theorem fine_term_bound {ι : Type*} {p k v N : ℕ} [Fact p.Prime]
    (S : Finset ι) (a m : ι → ℕ) (b : ℕ → ℚ) (r : ℤ) (hp5 : 5 ≤ p)
    (hN : 0 < N) (hNdvd : p ^ k ∣ N)
    (hdeg : p ^ k ∣ ∑ i ∈ S, a i * m i)
    (hpositive : ∀ i ∈ S, 0 < m i → 0 < a i)
    (hfine : ∀ i ∈ S, 0 < m i → ¬ p ^ k ∣ a i)
    (hwit : ∃ i ∈ S, 0 < m i ∧ padicValNat p (a i) = v)
    (hcarry : ∀ n : ℕ, 0 < n → ∃ z : ℤ, b n =
      (p : ℚ) ^ ((∑ h ∈ Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
        (if p = 5 then 1 else 0)) * (z : ℚ)) :
    Bound p (padicValRat p (r : ℚ) + (3 * (k - v) : ℕ))
      (∏ i ∈ S, (((r : ℚ) * (N : ℚ) * b (a i) / (a i : ℚ)) ^ m i /
        ((m i).factorial : ℚ))) := by
  classical
  let P := S.sigma (fun i => range (m i))
  let W (i : ι) := partWeight p k (a i)
  let L (i : ι) := padicValNat p (m i).factorial
  let loss := ∑ i ∈ S, L i
  let vr := padicValRat p (r : ℚ)
  have hmem (x : Sigma (fun _ : ι => ℕ)) (hx : x ∈ P) : x.1 ∈ S ∧ x.2 < m x.1 := by
    exact ⟨(mem_sigma.mp hx).1, mem_range.mp (mem_sigma.mp hx).2⟩
  have hsum (f : ι → ℕ) :
      (∑ x ∈ P, f x.1) = ∑ i ∈ S, m i * f i := by
    unfold P
    rw [Finset.sum_sigma]
    simp
  have hcount : P.card = ∑ i ∈ S, m i := by simp [P]
  have hdegP : p ^ k ∣ ∑ x ∈ P, a x.1 := by
    rw [hsum]
    simpa only [Nat.mul_comm] using hdeg
  obtain ⟨j, hj, hjm, hjv⟩ := hwit
  have hjP : (⟨j, 0⟩ : Sigma (fun _ : ι => ℕ)) ∈ P :=
    mem_sigma.mpr ⟨hj, mem_range.mpr hjm⟩
  have hnon : P.Nonempty := ⟨_, hjP⟩
  have hdLoss : (p - 1) * loss ≤ P.card := by
    simp only [hcount, loss, mul_sum]
    exact sum_le_sum (fun i _ => (sub_one_mul_padicValNat_factorial (p := p) (m i)).trans_le (Nat.sub_le _ _))
  have hbudget := partition_weight_budget P (fun x => a x.1) hp5 hdegP
    (fun x hx => hpositive x.1 (hmem x hx).1 (by have hx' := (hmem x hx).2; omega))
    (fun x hx => hfine x.1 (hmem x hx).1 (by have hx' := (hmem x hx).2; omega))
    ⟨⟨j, 0⟩, hjP, hjv⟩ hdLoss
  have hvr : 0 ≤ vr := by dsimp [vr]; rw [padicValRat.of_int]; positivity
  have hOne : (1 : ℤ) ≤ P.card := by exact_mod_cast card_pos.mpr hnon
  have hvr' : vr ≤ (P.card : ℤ) * vr := by simpa using mul_le_mul_of_nonneg_right hOne hvr
  have hlocal (i : ι) (hi : i ∈ S) :
      Bound p ((m i : ℤ) * (vr + (W i : ℤ)) - (L i : ℤ))
        ((((r : ℚ) * (N : ℚ) * b (a i) / (a i : ℚ)) ^ m i) /
          ((m i).factorial : ℚ)) := by
    by_cases hm : m i = 0
    · simpa [hm, L] using Bound.one p
    have hm' : 0 < m i := Nat.pos_of_ne_zero hm
    have ha := hpositive i hi hm'
    have ht := part_factor_bound b ha hN hNdvd (hfine i hi hm') (hcarry (a i) ha)
    have hr : Bound p vr (r : ℚ) := Or.inr le_rfl
    have hfac : ((m i).factorial : ℚ) ≠ 0 := by positivity
    have hdiv := ((hr.mul ht).pow (m i)).div hfac
    simpa only [W, L, padicValRat.of_nat, mul_div_assoc, mul_assoc] using hdiv
  refine (Bound.prod hlocal).of_le ?_
  have hexpand :
      (∑ i ∈ S, ((m i : ℤ) * (vr + (W i : ℤ)) - (L i : ℤ))) =
        (P.card : ℤ) * vr + ((∑ x ∈ P, W x.1 : ℕ) : ℤ) - (loss : ℤ) := by
    simp only [mul_add, sum_sub_distrib, sum_add_distrib, hcount, hsum W, loss, Nat.cast_sum,
      Nat.cast_mul, sum_mul]
  rw [hexpand]
  change vr + (3 * (k - v) : ℕ) ≤ (P.card : ℤ) * vr +
    ((∑ x ∈ P, partWeight p k (a x.1) : ℕ) : ℤ) - (loss : ℤ)
  omega

theorem active_part_of_weighted_sum_pos (S : Finset ι) (a m : ι → ℕ)
    (hdeg : 0 < ∑ i ∈ S, a i * m i) : ∃ i ∈ S, 0 < m i := by
  classical
  by_contra! h
  have hz : (∑ i ∈ S, a i * m i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [show m i = 0 by have := h i hi; omega, Nat.mul_zero]
  omega

theorem exists_min_active_valuation (p : ℕ) (S : Finset ι) (a m : ι → ℕ)
    (h : ∃ i ∈ S, 0 < m i) :
    ∃ v : ℕ, (∃ i ∈ S, 0 < m i ∧ padicValNat p (a i) = v) ∧
      (∀ i ∈ S, 0 < m i → v ≤ padicValNat p (a i)) := by
  classical
  let A := S.filter (fun i => 0 < m i)
  let f (i : ι) := padicValNat p (a i)
  have hA : (A.image f).Nonempty := by
    obtain ⟨i, hi, hm⟩ := h
    exact ⟨f i, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hi, hm⟩)⟩
  let v := (A.image f).min' hA
  obtain ⟨i, hi, hf⟩ := Finset.mem_image.mp (Finset.min'_mem (A.image f) hA)
  obtain ⟨hi', hm⟩ := Finset.mem_filter.mp hi
  refine ⟨v, ⟨i, hi', hm, hf⟩, ?_⟩
  intro j hj hjm
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hj, hjm⟩))

end OMA.A008978.Partition



open scoped BigOperators ArithmeticFunction

namespace A008978

/-- The Möbius transform of a candidate logarithmic derivative. -/
def eulerNumerator (B : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * B (n / d)

private theorem sum_divisors_coprime_mul {A : Type*} [AddCommMonoid A]
    {a b : ℕ} (hab : a.Coprime b) (F : ℕ → A) :
    (∑ d ∈ (a * b).divisors, F d) =
      ∑ d ∈ a.divisors, ∑ e ∈ b.divisors, F (d * e) := by
  rw [hab.divisors_mul, Finset.sum_map]
  exact (Finset.sum_attach _ (fun p : ℕ × ℕ ↦ F (p.1 * p.2))).trans (Finset.sum_product _ _ _)

private theorem eulerNumerator_prime_power_dvd (B : ℕ → ℤ)
    (hGauss : ∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      (p : ℤ) ^ k ∣ B (m * p ^ k) - B (m * p ^ (k - 1)))
    {p m : ℕ} (hp : p.Prime) (hcop : m.Coprime p) (t : ℕ) :
    (p : ℤ) ^ (t + 1) ∣ eulerNumerator B (m * p ^ (t + 1)) := by
  rw [eulerNumerator, sum_divisors_coprime_mul (hcop.pow_right _)]
  apply Finset.dvd_sum
  intro d hd
  obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
  have hdp := hcop.coprime_dvd_left hdm
  have hdiv : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdm)
    (Nat.pos_of_mem_divisors hd)
  rw [Nat.sum_divisors_prime_pow hp]
  simp_rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hdp.pow_right _)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hTail : (∑ i ∈ Finset.range t, ArithmeticFunction.moebius d *
      ArithmeticFunction.moebius (p ^ (i + 1 + 1)) *
        B (m * p ^ (t + 1) / (d * p ^ (i + 1 + 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  rw [hTail]
  simp only [zero_add, pow_zero, pow_one, mul_one, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp, mul_neg_one, neg_mul]
  have hquot : ∀ s w : ℕ, m * p ^ (s + w) / (d * p ^ w) = (m / d) * p ^ s := by
    intro s w
    nth_rw 1 [← Nat.div_mul_cancel hdm]
    have hprod : m / d * d * p ^ (s + w) = (m / d * p ^ s) * (d * p ^ w) := by
      rw [pow_add]
      ac_rfl
    rw [hprod, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pos_of_mem_divisors hd) (pow_pos hp.pos _))]
  have hquot₀ := hquot (t + 1) 0
  have hquot₁ := hquot t 1
  simp only [Nat.add_zero, pow_zero, pow_one, mul_one] at hquot₀ hquot₁
  rw [hquot₀, hquot₁]
  have hG := hGauss p hp (m / d) (t + 1) hdiv (Nat.succ_pos _)
  simp only [Nat.add_sub_cancel] at hG
  convert dvd_mul_of_dvd_right hG (ArithmeticFunction.moebius d) using 1
  ring

/-- Gauss congruences make every positive-index Euler exponent integral. -/
theorem eulerNumerator_dvd (B : ℕ → ℤ)
    (hGauss : ∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      (p : ℤ) ^ k ∣ B (m * p ^ k) - B (m * p ^ (k - 1)))
    {n : ℕ} (hn : 0 < n) : (n : ℤ) ∣ eulerNumerator B n := by
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  let j := n.factorization p
  let m := n / p ^ j
  have hcop : m.Coprime p := (Nat.coprime_ordCompl hp hn.ne').symm
  have heq : m * p ^ j = n := (Nat.ordProj_mul_ordCompl_eq_self n p).symm ▸ mul_comm _ _
  have hkj : k ≤ j := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpk
  have hstrong : (p : ℤ) ^ j ∣ eulerNumerator B n := by
    by_cases hj : j = 0
    · simp [hj]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [ht, ← heq, ht]
    exact eulerNumerator_prime_power_dvd B hGauss hp hcop t
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_pow]
  exact Int.dvd_natAbs.mpr (dvd_trans (pow_dvd_pow _ hkj) hstrong)

/-- The integral Euler exponents recover the original sequence by summing the
weighted exponents over divisors. -/
theorem exists_eulerExponents (B : ℕ → ℤ)
    (hGauss : ∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      (p : ℤ) ^ k ∣ B (m * p ^ k) - B (m * p ^ (k - 1))) :
    ∃ c : ℕ → ℤ, ∀ n > 0, (∑ d ∈ n.divisors, Int.ofNat d * c d) = B n := by
  classical
  let c : ℕ → ℤ := fun n ↦ if h : 0 < n then (eulerNumerator_dvd B hGauss h).choose else 0
  refine ⟨c, ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr ?_⟩
  intro n hn
  change (∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * B x.2) = _
  rw [Nat.sum_divisorsAntidiagonal (fun d e ↦ ArithmeticFunction.moebius d * B e)]
  change eulerNumerator B n = (n : ℤ) * c n
  rw [show c n = (eulerNumerator_dvd B hGauss hn).choose by simp [c, hn]]
  exact (eulerNumerator_dvd B hGauss hn).choose_spec

end A008978


open Finset PowerSeries
open scoped BigOperators

namespace A008978

noncomputable section

private def eulerGeometric (R : Type*) [CommRing R] (m : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun n ↦ if m ∣ n then 1 else 0)

private theorem eulerGeometric_shift {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    X ^ m * eulerGeometric R m = eulerGeometric R m - 1 := by
  ext n
  simp only [coeff_X_pow_mul', eulerGeometric, coeff_mk, map_sub, coeff_one]
  by_cases hmn : m ≤ n
  · have hn : n ≠ 0 := by omega
    have hdiv : m ∣ n - m ↔ m ∣ n := Nat.dvd_sub_iff_left hmn (dvd_refl m)
    simp [hmn, hn, hdiv]
  · by_cases hn : n = 0
    · simp [hn, hm.ne']
    · have hdiv : ¬m ∣ n := fun hd ↦ hmn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
      simp [hmn, hn, hdiv]

private def eulerBase (R : Type*) [CommRing R] (m : ℕ) (hm : 0 < m) : (PowerSeries R)ˣ :=
  Units.mkOfMulEqOne (1 - X ^ m) (eulerGeometric R m) (by
    rw [sub_mul, one_mul, eulerGeometric_shift hm, sub_sub_cancel])

private theorem eulerBase_const {R : Type*} [CommRing R] (m : ℕ) (hm : 0 < m) :
    Units.map (constantCoeff (R := R)).toMonoidHom (eulerBase R m hm) = 1 := by
  apply Units.ext
  change constantCoeff (1 - (X : PowerSeries R) ^ m) = 1
  simp [hm.ne']

private theorem eulerBase_map (f : ℤ →+* ℚ) (m : ℕ) (hm : 0 < m) :
    Units.map (PowerSeries.map f : PowerSeries ℤ →* PowerSeries ℚ) (eulerBase ℤ m hm) =
      eulerBase ℚ m hm := by
  apply Units.ext
  change PowerSeries.map f (1 - (X : PowerSeries ℤ) ^ m) = 1 - X ^ m
  simp

private theorem derivative_zpow_units (e : (PowerSeries ℚ)ˣ) (k : ℤ) :
    derivative ℚ (↑(e ^ k) : PowerSeries ℚ) =
      (k : ℚ) • ((↑(e ^ (k - 1)) : PowerSeries ℚ) * derivative ℚ ↑e) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      rw [show ((Int.ofNat (n + 1)) - 1) = (n : ℤ) by simp [Int.ofNat_eq_natCast]]
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, derivative_pow,
        Nat.add_sub_cancel, Int.cast_natCast]
      rw [Algebra.smul_def]
      simp [mul_assoc]
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      show -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) by omega]
    simp only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, derivative_pow, derivative_inv, Nat.add_sub_cancel]
    rw [Algebra.smul_def, map_neg, map_natCast, pow_add]
    ring

private theorem eulerBase_derivative (m : ℕ) (hm : 0 < m) (c : ℤ) :
    X * derivative ℚ (↑((eulerBase ℚ m hm) ^ (-c)) : PowerSeries ℚ) =
      (↑((eulerBase ℚ m hm) ^ (-c)) : PowerSeries ℚ) *
        ((Int.ofNat m * c : ℤ) : ℚ) • (X ^ m * eulerGeometric ℚ m) := by
  rw [derivative_zpow_units, sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ← Units.inv_eq_val_inv]
  change X * (((-c : ℤ) : ℚ) •
    ((↑((eulerBase ℚ m hm) ^ (-c)) : PowerSeries ℚ) * eulerGeometric ℚ m *
      derivative ℚ (1 - X ^ m))) = _
  rw [map_sub, derivative_one, zero_sub, derivative_pow, derivative_X, mul_one]
  rw [show (X : PowerSeries ℚ) ^ m = X * X ^ (m - 1) by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ']]
  simp only [Algebra.smul_def, Int.cast_neg, Int.cast_mul, Int.cast_natCast, map_neg, map_mul,
    Int.ofNat_eq_natCast, map_natCast]
  ring

private def eulerProduct (R : Type*) [CommRing R] (c : ℕ → ℤ) (N : ℕ) : (PowerSeries R)ˣ :=
  ∏ i ∈ range N, (eulerBase R (i + 1) (Nat.succ_pos i)) ^ (-(c (i + 1)))

private theorem eulerProduct_const {R : Type*} [CommRing R] (c : ℕ → ℤ) (N : ℕ) :
    constantCoeff (↑(eulerProduct R c N) : PowerSeries R) = 1 := by
  have hu : Units.map (constantCoeff (R := R)).toMonoidHom (eulerProduct R c N) = 1 := by
    rw [eulerProduct, map_prod]
    apply prod_eq_one
    intro i hi
    rw [map_zpow, eulerBase_const, one_zpow]
  exact congrArg Units.val hu

private theorem eulerProduct_map (c : ℕ → ℤ) (N : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (↑(eulerProduct ℤ c N) : PowerSeries ℤ) =
      (↑(eulerProduct ℚ c N) : PowerSeries ℚ) := by
  change (↑(Units.map (PowerSeries.map (Int.castRingHom ℚ) : PowerSeries ℤ →* PowerSeries ℚ)
    (eulerProduct ℤ c N)) : PowerSeries ℚ) = _
  simp [eulerProduct, eulerBase_map, map_prod]

private def eulerLogDerivative (c : ℕ → ℤ) (N : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ range N, ((Int.ofNat (i + 1) * c (i + 1) : ℤ) : ℚ) •
    (X ^ (i + 1) * eulerGeometric ℚ (i + 1))

private theorem eulerProduct_derivative (c : ℕ → ℤ) (N : ℕ) :
    X * derivative ℚ (↑(eulerProduct ℚ c N) : PowerSeries ℚ) =
      (↑(eulerProduct ℚ c N) : PowerSeries ℚ) * eulerLogDerivative c N := by
  induction N with
  | zero => simp [eulerProduct, eulerLogDerivative]
  | succ N ih =>
    rw [eulerLogDerivative, sum_range_succ]
    rw [show eulerProduct ℚ c (N + 1) = eulerProduct ℚ c N *
        ((eulerBase ℚ (N + 1) (Nat.succ_pos N)) ^ (-(c (N + 1)))) by exact prod_range_succ _ _,
      Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [mul_add, mul_left_comm X, eulerBase_derivative (N + 1) (Nat.succ_pos N),
      mul_left_comm X, ih]
    change _ = _ * (eulerLogDerivative c N + _)
    ring

private theorem eulerLogDerivative_coeff {c : ℕ → ℤ} {B : ℕ → ℤ}
    (hc : ∀ n > 0, (∑ d ∈ n.divisors, Int.ofNat d * c d) = B n) (hB₀ : B 0 = 0)
    {n N : ℕ} (hnN : n ≤ N) : coeff n (eulerLogDerivative c N) = (B n : ℚ) := by
  rw [eulerLogDerivative, map_sum]
  by_cases hn : n = 0
  · subst n
    simp [hB₀, coeff_X_pow_mul']
  have hterm (i : ℕ) : coeff n
      (((Int.ofNat (i + 1) * c (i + 1) : ℤ) : ℚ) •
        (X ^ (i + 1) * eulerGeometric ℚ (i + 1))) =
        if i + 1 ∣ n then ((Int.ofNat (i + 1) * c (i + 1) : ℤ) : ℚ) else 0 := by
    rw [map_smul, coeff_X_pow_mul']
    by_cases hi : i + 1 ≤ n
    · have hdiv : i + 1 ∣ n - (i + 1) ↔ i + 1 ∣ n := Nat.dvd_sub_iff_left hi (dvd_refl _)
      rw [if_pos hi, eulerGeometric, coeff_mk]
      by_cases hd : i + 1 ∣ n <;> simp [hdiv, hd]
    · rw [if_neg hi, if_neg (fun hd ↦ hi (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)), smul_zero]
  simp_rw [hterm]
  have hshift :
      (∑ i ∈ range N, if i + 1 ∣ n then ((Int.ofNat (i + 1) * c (i + 1) : ℤ) : ℚ) else 0) =
      ∑ i ∈ range (N + 1), if i ∣ n then ((Int.ofNat i * c i : ℤ) : ℚ) else 0 := by
    rw [sum_range_succ']
    simp [hn]
  rw [hshift, ← Finset.sum_filter]
  have hfilter : (range (N + 1)).filter (fun i ↦ i ∣ n) = n.divisors := by
    ext i
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    exact ⟨fun hi ↦ ⟨hi.2, hn⟩, fun hi ↦
      ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hi.1).trans hnN), hi.1⟩⟩
  rw [hfilter, ← Int.cast_sum, hc n (Nat.pos_of_ne_zero hn)]

private theorem coeff_eq_of_logDerivative {E G A C : PowerSeries ℚ} {N : ℕ}
    (hconst : constantCoeff E = constantCoeff G)
    (hE : X * derivative ℚ E = E * A) (hG : X * derivative ℚ G = G * C)
    (hA₀ : coeff 0 A = 0) (hAC : ∀ n ≤ N, coeff n A = coeff n C) :
    ∀ n ≤ N, coeff n E = coeff n G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnN
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hconst
    | succ n =>
      have hprod : coeff (n + 1) (E * A) = coeff (n + 1) (G * C) := by
        rw [coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro ij hij
        have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [← hAC ij.2 (by omega)]
        by_cases hj : ij.2 = 0
        · simp [hj, hA₀]
        · rw [ih ij.1 (by omega) (by omega)]
      have hcoef (V : PowerSeries ℚ) :
          coeff (n + 1) (X * derivative ℚ V) = ((n + 1 : ℕ) : ℚ) * coeff (n + 1) V := by
        rw [← pow_one X, coeff_X_pow_mul, coeff_derivative, mul_comm]
        simp
      rw [← hE, ← hG, hcoef, hcoef] at hprod
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hprod

/-- A rational formal power series with integral Gauss logarithmic derivative and
constant coefficient one is the image of an integral formal power series. -/
theorem integral_of_gauss_logDerivative (B : ℕ → ℤ) (hB₀ : B 0 = 0)
    (hGauss : ∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      (p : ℤ) ^ k ∣ B (m * p ^ k) - B (m * p ^ (k - 1)))
    (E : PowerSeries ℚ) (hE₀ : constantCoeff E = 1)
    (hE : X * derivative ℚ E = E * PowerSeries.mk (fun n ↦ (B n : ℚ))) :
    ∃ EI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) EI = E := by
  obtain ⟨c, hc⟩ := exists_eulerExponents B hGauss
  refine ⟨PowerSeries.mk fun n ↦ coeff n (↑(eulerProduct ℤ c n)), ?_⟩
  ext n
  have hmap := congrArg (coeff n) (eulerProduct_map c n)
  rw [PowerSeries.coeff_map] at hmap ⊢
  rw [coeff_mk, hmap]
  symm
  apply coeff_eq_of_logDerivative (hE₀.trans (eulerProduct_const c n).symm) hE
    (eulerProduct_derivative c n)
  · simp [hB₀]
  · intro j hj
    simp only [coeff_mk]
    exact (eulerLogDerivative_coeff hc hB₀ hj).symm
  · exact le_rfl

/-- Integral-rational formulation of the Gauss logarithmic derivative criterion. -/
theorem integral_of_gauss_logDerivative_rat (b : ℕ → ℚ) (hb₀ : b 0 = 0)
    (hB : ∀ n, ∃ z : ℤ, b n = (z : ℚ))
    (hGauss : ∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z : ℤ, b (m * p ^ k) - b (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ))
    (E : PowerSeries ℚ) (hE₀ : constantCoeff E = 1)
    (hE : X * derivative ℚ E = E * PowerSeries.mk b) :
    ∃ EI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) EI = E := by
  classical
  let B : ℕ → ℤ := fun n ↦ (hB n).choose
  have hb (n : ℕ) : b n = (B n : ℚ) := (hB n).choose_spec
  have hB₀ : B 0 = 0 := by exact_mod_cast (hb 0).symm.trans hb₀
  refine integral_of_gauss_logDerivative B hB₀ ?_ E hE₀ ?_
  · intro p hp m k hm hk
    obtain ⟨z, hz⟩ := hGauss p hp m k hm hk
    rw [hb, hb] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · rwa [← show b = (fun n ↦ (B n : ℚ)) from funext hb]

end

end A008978


open PowerSeries
open scoped PowerSeries

namespace A008978

open OMA.A008978.Exponential

/-- The primitive of the sequence's logarithmic derivative, with zero constant term. -/
noncomputable def logSeries (b : ℕ → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ b n / (n : ℚ)

@[simp] theorem coeff_logSeries (b : ℕ → ℚ) (n : ℕ) :
    coeff n (logSeries b) = b n / (n : ℚ) := coeff_mk _ _

@[simp] theorem constantCoeff_logSeries (b : ℕ → ℚ) : constantCoeff (logSeries b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries]
  simp

theorem logSeries_sub (b c : ℕ → ℚ) : logSeries b - logSeries c = logSeries (fun n ↦ b n - c n) := by
  ext n
  simp [sub_div]

theorem logSeries_derivative (b : ℕ → ℚ) (hb₀ : b 0 = 0) :
    X * derivative ℚ (logSeries b) = PowerSeries.mk b := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, coeff_mk, hb₀]
  | succ n =>
    rw [← pow_one X, coeff_X_pow_mul, coeff_derivative, coeff_logSeries, coeff_mk]
    rw [Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ _ (show (↑n + 1 : ℚ) ≠ 0 by positivity)

/-- Gauss congruences are inherited by a fixed positive index dilation and an integer scaling. -/
theorem integral_scaledExp_of_gauss (b : ℕ → ℚ) (hb₀ : b 0 = 0)
    (hBI : ∀ n, ∃ z : ℤ, b n = (z : ℚ))
    (hGauss : ∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z : ℤ, b (m * p ^ k) - b (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ))
    (s : ℕ) (hs : 0 < s) (T : ℤ) :
    ∃ EI : ℤ⟦X⟧, PowerSeries.map (Int.castRingHom ℚ) EI =
      formalExp (logSeries (fun n ↦ (T : ℚ) * b (s * n))) := by
  let f : ℕ → ℚ := fun n ↦ (T : ℚ) * b (s * n)
  have hf₀ : f 0 = 0 := by simp [f, hb₀]
  have hFI (n : ℕ) : ∃ z : ℤ, f n = (z : ℚ) := by
    obtain ⟨z, hz⟩ := hBI (s * n)
    exact ⟨T * z, by simp [f, hz]⟩
  have hFG (p : ℕ) (hp : p.Prime) (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
      ∃ z : ℤ, f (m * p ^ k) - f (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ) := by
    obtain ⟨z, hz⟩ := hGauss p hp (s * m) k (Nat.mul_pos hs hm) hk
    refine ⟨T * z, ?_⟩
    simp only [f, ← Nat.mul_assoc, ← mul_sub, hz, Int.cast_mul]
    ring
  apply integral_of_gauss_logDerivative_rat f hf₀ hFI hFG
    (formalExp (logSeries f)) (constantCoeff_formalExp (constantCoeff_logSeries f))
  rw [derivative_formalExp (constantCoeff_logSeries f), mul_left_comm X, logSeries_derivative f hf₀]

end A008978


open PowerSeries Finset A008978Padic
open scoped PowerSeries BigOperators

namespace A008978

open OMA.A008978.Exponential

/-- A relative cubic bound implies the absolute bound for an integral sequence. -/
theorem bound_cubic_of_relative {p : ℕ} [Fact p.Prime] {b : ℕ → ℚ}
    (hBI : ∀ n, ∃ z : ℤ, b n = (z : ℚ))
    (hRatio : ∀ m j : ℕ, 0 < m → 0 < j →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) * (b (m * p ^ j) - b (m * p ^ (j - 1))) =
          (p : ℚ) ^ (3 * j) * b (m * p ^ (j - 1)) * (z : ℚ)) :
    ∀ m j : ℕ, 0 < m → 0 < j →
      Bound p (3 * (j : ℤ)) (b (m * p ^ j) - b (m * p ^ (j - 1))) := by
  intro m j hm hj
  obtain ⟨z, d, hd, hEq⟩ := hRatio m j hm hj
  let old := b (m * p ^ (j - 1))
  let delta := b (m * p ^ j) - old
  change (d : ℚ) * delta = (p : ℚ) ^ (3 * j) * old * (z : ℚ) at hEq
  change Bound p (3 * (j : ℤ)) delta
  by_cases hzero : old = 0
  · have hd₀ : d ≠ 0 := fun h0 ↦ hd (h0 ▸ dvd_zero _)
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd₀
    have he : (d : ℚ) * delta = 0 := by simpa [hzero] using hEq
    exact Or.inl ((mul_eq_zero.mp he).resolve_left hdq)
  · have hOld : Bound p 0 old := by
      obtain ⟨z₀, hz₀⟩ := hBI (m * p ^ (j - 1))
      change old = (z₀ : ℚ) at hz₀
      rw [hz₀]
      exact Bound.intCast p z₀
    have hVal := hOld.resolve_left hzero
    exact (Bound.of_cleared_scaled hzero hd hEq).of_le (by rw [Nat.cast_mul]; simp [hVal])

theorem bound_coeff_mul {p : ℕ} [Fact p.Prime] {a b : ℤ} {F G : ℚ⟦X⟧}
    (hF : ∀ n, Bound p a (coeff n F)) (hG : ∀ n, Bound p b (coeff n G)) (n : ℕ) :
    Bound p (a + b) (coeff n (F * G)) := by
  rw [coeff_mul]
  exact Bound.sum (fun ij _ ↦ (hF ij.1).mul (hG ij.2))

private theorem bound_coeff_pow {p : ℕ} [Fact p.Prime] {L : ℤ} {F : ℚ⟦X⟧}
    (hF : ∀ n, Bound p L (coeff n F)) (j n : ℕ) :
    Bound p (j * L) (coeff n (F ^ j)) := by
  induction j generalizing n with
  | zero => by_cases hn : n = 0 <;> simp [hn, coeff_one, Bound.zero, Bound.one]
  | succ j ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using
      bound_coeff_mul ih hF n

/-- Once the coefficients of a zero-constant-term logarithm are divisible by a
positive power of `p`, exponentiation retains that bound after removing `1`. -/
theorem bound_coeff_formalExp_sub_one {p : ℕ} [Fact p.Prime] {L : ℤ} (hL : 1 ≤ L)
    {F : ℚ⟦X⟧} (hF₀ : constantCoeff F = 0)
    (hF : ∀ n, Bound p L (coeff n F)) (n : ℕ) :
    Bound p L (coeff n (formalExp F - 1)) := by
  by_cases hn : n = 0
  · subst n
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, constantCoeff_formalExp hF₀, sub_self]
    exact Bound.zero p L
  rw [map_sub, coeff_one, if_neg hn, sub_zero, formalExp,
    coeff_subst' (HasSubst.of_constantCoeff_zero' hF₀)]
  rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · apply Bound.sum
    intro j hj
    by_cases hj₀ : j = 0
    · subst j
      simpa [pow_zero, coeff_one, hn] using (Bound.zero p L)
    simpa [coeff_exp, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (Bound.div_factorial hL (Nat.pos_of_ne_zero hj₀) (bound_coeff_pow hF j n))
  · intro j hj
    by_contra hj'
    have hjn : n < j := by simpa [mem_range] using hj'
    have horder : (n : ℕ∞) < (F ^ j).order :=
      lt_of_lt_of_le (by exact_mod_cast hjn) (le_order_pow_of_constantCoeff_eq_zero j hF₀)
    exact hj (by simp [coeff_of_lt_order n horder])

/-- An integral baseline exponential preserves the valuation of a perturbation
of its logarithm. -/
theorem bound_coeff_formalExp_sub {p : ℕ} [Fact p.Prime] {L : ℤ} (hL : 1 ≤ L)
    {F G : ℚ⟦X⟧} (hF₀ : constantCoeff F = 0) (hG₀ : constantCoeff G = 0)
    (hI : ∀ n, Bound p 0 (coeff n (formalExp F)))
    (hFG : ∀ n, Bound p L (coeff n (G - F))) (n : ℕ) :
    Bound p L (coeff n (formalExp G - formalExp F)) := by
  have hdiff : constantCoeff (G - F) = 0 := by simp [hF₀, hG₀]
  have hsum : F + (G - F) = G := by abel
  rw [← hsum, formalExp_add hF₀ hdiff]
  rw [show formalExp F * formalExp (G - F) - formalExp F =
      formalExp F * (formalExp (G - F) - 1) by ring]
  simpa only [zero_add] using bound_coeff_mul hI (bound_coeff_formalExp_sub_one hL hdiff hFG) n

/-- Valuation of the rescaled coarse logarithm. The index `n` contributes its
own prime power to the input congruence before its denominator is divided out. -/
theorem bound_coarse_log_sub {p : ℕ} [Fact p.Prime] {b : ℕ → ℚ} {k : ℕ} (hk : 0 < k)
    (T : ℤ) (hCubic : ∀ m j : ℕ, 0 < m → 0 < j →
      Bound p (3 * (j : ℤ)) (b (m * p ^ j) - b (m * p ^ (j - 1)))) (n : ℕ) :
    Bound p (3 * (k : ℤ) + padicValRat p (T : ℚ))
      (coeff n (logSeries (fun j ↦ (T : ℚ) * b (p ^ k * j)) -
        logSeries (fun j ↦ (T : ℚ) * b (p ^ (k - 1) * j)))) := by
  by_cases hn : n = 0
  · subst n
    simpa using Bound.zero p (3 * (k : ℤ) + padicValRat p (T : ℚ))
  have hp : p.Prime := Fact.out
  let v := n.factorization p
  let m := n / p ^ v
  have hdec : p ^ v * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : 0 < m := Nat.ordCompl_pos p hn
  have hidx (j : ℕ) : p ^ j * n = m * p ^ (j + v) := by
    rw [← hdec, pow_add]
    ac_rfl
  have hj : k - 1 + v = k + v - 1 := by omega
  have hT : Bound p (padicValRat p (T : ℚ)) (T : ℚ) := Or.inr le_rfl
  have h := hT.mul (hCubic m (k + v) hm (by omega))
  rw [logSeries_sub, coeff_logSeries, ← mul_sub, hidx k, hidx (k - 1), hj]
  apply (h.div (Nat.cast_ne_zero.mpr hn)).of_le
  rw [padicValRat.of_nat, ← Nat.factorization_def n hp]
  simp only [Nat.cast_add]
  change 3 * (k : ℤ) + padicValRat p (T : ℚ) ≤
    padicValRat p (T : ℚ) + 3 * ((k : ℤ) + (v : ℤ)) - (v : ℤ)
  omega

/-- The two coarse factors, with the common degree dilation restored, differ
coefficientwise by an element of valuation at least `3k + v_p(T)`. -/
theorem bound_coarse_sub {p : ℕ} [Fact p.Prime] (b : ℕ → ℚ) (hb₀ : b 0 = 0)
    (hBI : ∀ n, ∃ z : ℤ, b n = (z : ℚ))
    (hGauss : ∀ q : ℕ, q.Prime → ∀ m j : ℕ, 0 < m → 0 < j →
      ∃ z : ℤ, b (m * q ^ j) - b (m * q ^ (j - 1)) = (q : ℚ) ^ j * (z : ℚ))
    {k : ℕ} (hk : 0 < k) (T : ℤ) (hCubic : ∀ m j : ℕ, 0 < m → 0 < j →
      Bound p (3 * (j : ℤ)) (b (m * p ^ j) - b (m * p ^ (j - 1)))) (n : ℕ) :
    Bound p (3 * (k : ℤ) + padicValRat p (T : ℚ))
      (coeff n ((formalExp (logSeries (fun j ↦ (T : ℚ) * b (p ^ k * j)))).subst
            ((X : ℚ⟦X⟧) ^ (p ^ k)) -
        (formalExp (logSeries (fun j ↦ (T : ℚ) * b (p ^ (k - 1) * j)))).subst
            ((X : ℚ⟦X⟧) ^ (p ^ k)))) := by
  have hp : p.Prime := Fact.out
  let F := logSeries (fun j ↦ (T : ℚ) * b (p ^ (k - 1) * j))
  let G := logSeries (fun j ↦ (T : ℚ) * b (p ^ k * j))
  let L := 3 * (k : ℤ) + padicValRat p (T : ℚ)
  have hL : 1 ≤ L := by
    have hv : 0 ≤ padicValRat p (T : ℚ) := by rw [padicValRat.of_int]; positivity
    omega
  have hF₀ : constantCoeff F = 0 := constantCoeff_logSeries _
  have hG₀ : constantCoeff G = 0 := constantCoeff_logSeries _
  have hI : ∀ j, Bound p 0 (coeff j (formalExp F)) := by
    obtain ⟨EI, hEI⟩ := integral_scaledExp_of_gauss b hb₀ hBI hGauss (p ^ (k - 1))
      (pow_pos hp.pos _) T
    intro j
    change PowerSeries.map (Int.castRingHom ℚ) EI = formalExp F at hEI
    rw [← hEI, PowerSeries.coeff_map]
    exact Bound.intCast p _
  have hFG (j : ℕ) : Bound p L (coeff j (G - F)) := bound_coarse_log_sub hk T hCubic j
  change Bound p L (coeff n ((formalExp G).subst _ - (formalExp F).subst _))
  rw [← subst_sub (.X_pow (pow_ne_zero k hp.ne_zero)), coeff_subst_X_pow (pow_ne_zero k hp.ne_zero)]
  split_ifs
  · simpa using bound_coeff_formalExp_sub hL hF₀ hG₀ hI hFG (n / p ^ k)
  · exact Bound.zero p L

end A008978


open PowerSeries A008978Padic
open scoped PowerSeries

namespace A008978

open OMA.A008978.Exponential (formalExp)

private theorem splitting_logSeries_eq (b : ℕ → ℚ) (a : ℚ) :
    OMA.A008978.Exponential.logSeries b a = logSeries (fun n ↦ a * b n) := by
  ext n
  rw [OMA.A008978.Exponential.coeff_logSeries, coeff_logSeries]
  by_cases hn : n = 0 <;> simp [hn]

/-- The coarse exponential remains integral after a positive degree dilation. -/
theorem integral_expanded_coarse_of_gauss (b : ℕ → ℚ) (hb₀ : b 0 = 0)
    (hBI : ∀ n, ∃ z : ℤ, b n = (z : ℚ))
    (hGauss : ∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z : ℤ, b (m * p ^ k) - b (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ))
    (s : ℕ) (hs : 0 < s) (q : ℕ) (hq : q ≠ 0) (T : ℤ) :
    ∃ GI : ℤ⟦X⟧, PowerSeries.map (Int.castRingHom ℚ) GI =
      (formalExp (OMA.A008978.Exponential.logSeries (fun n ↦ b (s * n)) (T : ℚ))).expand q hq := by
  obtain ⟨EI, hEI⟩ := integral_scaledExp_of_gauss b hb₀ hBI hGauss s hs T
  refine ⟨EI.expand q hq, ?_⟩
  rw [PowerSeries.map_expand, hEI, splitting_logSeries_eq]

/-- Coarse comparison written in the degree-dilation form used by the split. -/
theorem bound_expanded_coarse_sub {p : ℕ} [Fact p.Prime] (b : ℕ → ℚ) (hb₀ : b 0 = 0)
    (hBI : ∀ n, ∃ z : ℤ, b n = (z : ℚ))
    (hGauss : ∀ q : ℕ, q.Prime → ∀ m j : ℕ, 0 < m → 0 < j →
      ∃ z : ℤ, b (m * q ^ j) - b (m * q ^ (j - 1)) = (q : ℚ) ^ j * (z : ℚ))
    {k : ℕ} (hk : 0 < k) (r : ℤ) (hr : r ≠ 0) (m : ℕ) (hm : 0 < m)
    (hCubic : ∀ m j : ℕ, 0 < m → 0 < j →
      Bound p (3 * (j : ℤ)) (b (m * p ^ j) - b (m * p ^ (j - 1)))) (n : ℕ) :
    Bound p (3 * (k : ℤ) + padicValRat p (r : ℚ))
      (coeff n ((formalExp (OMA.A008978.Exponential.logSeries (fun j ↦ b (p ^ k * j))
           ((r : ℚ) * (m : ℚ)))).expand (p ^ k) (pow_ne_zero k (Fact.out : p.Prime).ne_zero) -
        (formalExp (OMA.A008978.Exponential.logSeries (fun j ↦ b (p ^ (k - 1) * j))
           ((r : ℚ) * (m : ℚ)))).expand (p ^ k) (pow_ne_zero k (Fact.out : p.Prime).ne_zero))) := by
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hvm : 0 ≤ padicValRat p (m : ℚ) := by rw [padicValRat.of_nat]; positivity
  let T := r * (m : ℤ)
  have ht : (T : ℚ) = (r : ℚ) * (m : ℚ) := by simp [T]
  have h := (bound_coarse_sub b hb₀ hBI hGauss hk T hCubic n).of_le
    (show 3 * (k : ℤ) + padicValRat p (r : ℚ) ≤ 3 * (k : ℤ) + padicValRat p (T : ℚ) by
      rw [ht, padicValRat.mul hrq hmq]
      omega)
  simpa only [ht, PowerSeries.expand_apply, splitting_logSeries_eq] using h

end A008978


open scoped BigOperators

namespace OMA.A008978.Partition

open A008978Padic
open Finset

def upperFineValue (p k N : ℕ) (b : ℕ → ℚ) (r : ℤ) (n : ℕ) : ℚ :=
  if p ^ k ∣ n then 0 else (r : ℚ) * (N : ℚ) * b n / (n : ℚ)

def lowerFineValue (p k N : ℕ) (b : ℕ → ℚ) (r : ℤ) (n : ℕ) : ℚ :=
  if p ∣ n ∧ ¬ p ^ k ∣ n then (r : ℚ) * (N : ℚ) * b (n / p) / (n : ℚ) else 0

private theorem inv_sub_one_bound {p : ℕ} [Fact p.Prime] {t : ℤ} {x : ℚ}
    (ht : 0 < t) (hx : Bound p t (x - 1)) :
    x ≠ 0 ∧ Bound p t (x⁻¹ - 1) := by
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    rcases hx with h | h
    · norm_num at h
    · exact ht.not_ge (by simpa using h)
  have hval0 : 0 ≤ padicValRat p x := by
    have h : Bound p 0 x := by
      simpa only [sub_add_cancel] using (hx.of_le ht.le).add (Bound.one p)
    exact h.resolve_left hx0
  have hval_le : padicValRat p x ≤ 0 := by
    by_contra! hpos
    have hxpos : Bound p 1 x := Or.inr (by omega)
    have h₁ : Bound p 1 (1 : ℚ) := by
      simpa only [sub_sub_cancel] using hxpos.sub (hx.of_le (by omega : 1 ≤ t))
    have hbad := h₁.resolve_left (by decide : (1 : ℚ) ≠ 0)
    simp at hbad
  have hval : padicValRat p x = 0 := le_antisymm hval_le hval0
  refine ⟨hx0, ?_⟩
  rw [show x⁻¹ - 1 = -(x - 1) / x by field_simp [hx0]; ring]
  simpa only [hval, sub_zero] using (hx.neg.div hx0)

private theorem lower_ratio_at_dvd {p : ℕ} [Fact p.Prime] (b : ℕ → ℚ)
    (hrelative : ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) * (b (m * p ^ k) - b (m * p ^ (k - 1))) =
          (p : ℚ) ^ (3 * k) * b (m * p ^ (k - 1)) * (z : ℚ))
    {n v : ℕ} (hn : 0 < n) (hv : 0 < v) (hdvd : p ^ v ∣ n) :
    ∃ c : ℚ, b (n / p) = c * b n ∧ Bound p (3 * v : ℕ) (c - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    simp [hz] at hn
  have hdiv : (p ^ v * m) / p = m * p ^ (v - 1) := by
    apply Nat.div_eq_of_eq_mul_left hp.pos
    calc
      p ^ v * m = p ^ (v - 1 + 1) * m := by rw [show v - 1 + 1 = v by omega]
      _ = (m * p ^ (v - 1)) * p := by rw [pow_succ]; ac_rfl
  obtain ⟨z, d, hd, h⟩ := hrelative m v hm hv
  rw [Nat.mul_comm m (p ^ v), ← hdiv] at h
  obtain ⟨c, hc, hcval⟩ := ratio_of_cleared hd h
  obtain ⟨hc0, hcinv⟩ := inv_sub_one_bound (by exact_mod_cast (show 0 < 3 * v by omega)) hcval
  refine ⟨c⁻¹, ?_, hcinv⟩
  rw [hc, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

theorem fine_term_bounds {ι : Type*} {p k N : ℕ} [Fact p.Prime]
    (S : Finset ι) (a m : ι → ℕ) (b : ℕ → ℚ) (r : ℤ) (hp5 : 5 ≤ p)
    (hN : 0 < N) (hNdvd : p ^ k ∣ N)
    (hdegPos : 0 < ∑ i ∈ S, a i * m i)
    (hdeg : p ^ k ∣ ∑ i ∈ S, a i * m i)
    (hpositive : ∀ i ∈ S, 0 < m i → 0 < a i)
    (hcarry : ∀ n : ℕ, 0 < n → ∃ z : ℤ, b n =
      (p : ℚ) ^ ((∑ h ∈ Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
        (if p = 5 then 1 else 0)) * (z : ℚ))
    (hrelative : ∀ m v : ℕ, 0 < m → 0 < v →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) * (b (m * p ^ v) - b (m * p ^ (v - 1))) =
          (p : ℚ) ^ (3 * v) * b (m * p ^ (v - 1)) * (z : ℚ)) :
    let U := ∏ i ∈ S, (upperFineValue p k N b r (a i)) ^ m i / ((m i).factorial : ℚ)
    let L := ∏ i ∈ S, (lowerFineValue p k N b r (a i)) ^ m i / ((m i).factorial : ℚ)
    Bound p 0 U ∧ Bound p (padicValRat p (r : ℚ) + (3 * k : ℕ)) (U - L) := by
  classical
  let fU (i : ι) := upperFineValue p k N b r (a i)
  let fL (i : ι) := lowerFineValue p k N b r (a i)
  let U := ∏ i ∈ S, (fU i) ^ m i / ((m i).factorial : ℚ)
  let L := ∏ i ∈ S, (fL i) ^ m i / ((m i).factorial : ℚ)
  change Bound p 0 U ∧ Bound p (padicValRat p (r : ℚ) + (3 * k : ℕ)) (U - L)
  by_cases hcoarse : ∃ i ∈ S, 0 < m i ∧ p ^ k ∣ a i
  · obtain ⟨i, hi, hm, ha⟩ := hcoarse
    have hU : U = 0 := by
      apply Finset.prod_eq_zero hi
      simp [fU, upperFineValue, ha, zero_pow hm.ne']
    have hL : L = 0 := by
      apply Finset.prod_eq_zero hi
      simp [fL, lowerFineValue, ha, zero_pow hm.ne']
    rw [hU, hL, sub_self]
    exact ⟨Bound.zero _ _, Bound.zero _ _⟩
  have hfine (i : ι) (hi : i ∈ S) (hm : 0 < m i) : ¬ p ^ k ∣ a i :=
    fun ha => hcoarse ⟨i, hi, hm, ha⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_active_valuation p S a m (active_part_of_weighted_sum_pos S a m hdegPos)
  have hb := fine_term_bound S a m b r hp5 hN hNdvd hdeg hpositive hfine hv hcarry
  have hUEq : U = ∏ i ∈ S, (((r : ℚ) * (N : ℚ) * b (a i) / (a i : ℚ)) ^ m i /
        ((m i).factorial : ℚ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hm : m i = 0
    · simp [hm]
    · simp only [fU, upperFineValue, if_neg (hfine i hi (Nat.pos_of_ne_zero hm))]
  have hUB : Bound p (padicValRat p (r : ℚ) + (3 * (k - v) : ℕ)) U := by rw [hUEq]; exact hb
  have hvr : 0 ≤ padicValRat p (r : ℚ) := by rw [padicValRat.of_int]; positivity
  refine ⟨hUB.of_le (by omega), ?_⟩
  by_cases hv0 : v = 0
  · obtain ⟨i, hi, hm, ha⟩ := hv
    have hpd : ¬ p ∣ a i := fun h =>
      ((dvd_iff_padicValNat_ne_zero (hpositive i hi hm).ne').mp h) (ha.trans hv0)
    have hL : L = 0 := by
      apply Finset.prod_eq_zero hi
      simp [fL, lowerFineValue, hpd, zero_pow hm.ne']
    simpa only [hL, sub_zero, hv0, Nat.sub_zero] using hUB
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
  have hvk : v < k := by
    obtain ⟨i, hi, hm, ha⟩ := hv
    have h := hfine i hi hm
    rwa [padicValNat_dvd_iff_le (hpositive i hi hm).ne', ha, not_le] at h
  have hscale (i : ι) : ∃ c : ℚ, Bound p (3 * v : ℕ) (c - 1) ∧
      (i ∈ S → m i ≠ 0 → fL i = c * fU i) := by
    by_cases hactive : i ∈ S ∧ m i ≠ 0
    · obtain ⟨hi, hm⟩ := hactive
      have hm' := Nat.pos_of_ne_zero hm
      have ha := hpositive i hi hm'
      have hdvd : p ^ v ∣ a i := (padicValNat_dvd_iff_le ha.ne').mpr (hmin i hi hm')
      have hpdiv : p ∣ a i := dvd_trans (dvd_pow_self p hv0) hdvd
      have hncoarse := hfine i hi hm'
      obtain ⟨c, hc, hcb⟩ := lower_ratio_at_dvd b hrelative ha hvpos hdvd
      refine ⟨c, hcb, fun _ _ => ?_⟩
      simp only [fL, lowerFineValue, hpdiv, hncoarse, not_false_eq_true, and_self,
        if_true, fU, upperFineValue, if_false, hc]
      ring
    · refine ⟨1, by simpa only [sub_self] using Bound.zero p (3 * v : ℕ), ?_⟩
      exact fun hi hm => (hactive ⟨hi, hm⟩).elim
  choose c hc hceq using hscale
  have hcomp := (A008978Padic.fine_term_comparison (t := (3 * v : ℕ))
    (by positivity) hceq (fun i _ _ => hc i) hUB).neg
  rw [neg_sub] at hcomp
  exact hcomp.of_le (by omega)

open PowerSeries OMA.A008978.Exponential in
theorem fine_coeff_bounds {p k N : ℕ} [Fact p.Prime]
    (b : ℕ → ℚ) (r : ℤ) (hp5 : 5 ≤ p) (hN : 0 < N) (hNdvd : p ^ k ∣ N)
    (D : ℕ) (hD : p ^ k ∣ D)
    (hcarry : ∀ n : ℕ, 0 < n → ∃ z : ℤ, b n =
      (p : ℚ) ^ ((∑ h ∈ Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
        (if p = 5 then 1 else 0)) * (z : ℚ))
    (hrelative : ∀ m v : ℕ, 0 < m → 0 < v →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) * (b (m * p ^ v) - b (m * p ^ (v - 1))) =
          (p : ℚ) ^ (3 * v) * b (m * p ^ (v - 1)) * (z : ℚ)) :
    let U := formalExp (PowerSeries.mk (upperFineValue p k N b r))
    let L := formalExp (PowerSeries.mk (lowerFineValue p k N b r))
    Bound p 0 (coeff D U) ∧
      Bound p (padicValRat p (r : ℚ) + (3 * k : ℕ)) (coeff D U - coeff D L) := by
  let fU := upperFineValue p k N b r
  let fL := lowerFineValue p k N b r
  change Bound p 0 (coeff D (formalExp (PowerSeries.mk fU))) ∧
    Bound p (padicValRat p (r : ℚ) + (3 * k : ℕ))
      (coeff D (formalExp (PowerSeries.mk fU)) - coeff D (formalExp (PowerSeries.mk fL)))
  have hU0 : fU 0 = 0 := by simp [fU, upperFineValue]
  have hL0 : fL 0 = 0 := by simp [fL, lowerFineValue]
  by_cases hD0 : D = 0
  · subst D
    have h0 (f : ℕ → ℚ) (hf : f 0 = 0) : coeff 0 (formalExp (PowerSeries.mk f)) = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply]
      apply constantCoeff_formalExp
      simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_mk] using hf
    rw [h0 _ hU0, h0 _ hL0, sub_self]
    exact ⟨Bound.one p, Bound.zero _ _⟩
  rw [coeff_formalExp_mk_eq_sum _ hU0 D, coeff_formalExp_mk_eq_sum _ hL0 D, ← Finset.sum_sub_distrib]
  let I := (finsuppAntidiag (range D) D).filter (fun l => ∀ j ∈ range D, j + 1 ∣ l j)
  have hweighted (l : ℕ →₀ ℕ) (hl : l ∈ I) : ∑ j ∈ range D, (j + 1) * (l j / (j + 1)) = D := by
    obtain ⟨hl', hd⟩ := Finset.mem_filter.mp hl
    exact weighted_multiplicities_sum hl' hd
  have hterm (l : ℕ →₀ ℕ) (hl : l ∈ I) :=
    fine_term_bounds (range D) (fun j => j + 1) (fun j => l j / (j + 1)) b r hp5 hN hNdvd
      (by rw [hweighted l hl]; exact Nat.pos_of_ne_zero hD0)
      (by rw [hweighted l hl]; exact hD) (fun j _ _ => Nat.succ_pos j) hcarry hrelative
  exact ⟨Bound.sum (fun l hl => (hterm l hl).1), Bound.sum (fun l hl => (hterm l hl).2)⟩

open PowerSeries OMA.A008978.Exponential in
theorem fineLog_exp_bounds {p k M : ℕ} [Fact p.Prime]
    (b : ℕ → ℚ) (r : ℤ) (hp5 : 5 ≤ p) (hM : 0 < M) (hk : 0 < k)
    (D : ℕ) (hD : p ^ k ∣ D)
    (hcarry : ∀ n : ℕ, 0 < n → ∃ z : ℤ, b n =
      (p : ℚ) ^ ((∑ h ∈ Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
        (if p = 5 then 1 else 0)) * (z : ℚ))
    (hrelative : ∀ m v : ℕ, 0 < m → 0 < v →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) * (b (m * p ^ v) - b (m * p ^ (v - 1))) =
          (p : ℚ) ^ (3 * v) * b (m * p ^ (v - 1)) * (z : ℚ)) :
    let U := formalExp (fineLog (p ^ k) b ((r : ℚ) * (M : ℚ)))
    let L := formalExp (lowerFineLog p (p ^ (k - 1)) b ((r : ℚ) * (M : ℚ)))
    Bound p 0 (coeff D U) ∧
      Bound p (padicValRat p (r : ℚ) + (3 * k : ℕ)) (coeff D U - coeff D L) := by
  dsimp
  have hp : p.Prime := Fact.out
  have hpq : p * p ^ (k - 1) = p ^ k := by
    calc
      _ = p ^ (k - 1 + 1) := (pow_succ' p (k - 1)).symm
      _ = _ := by rw [show k - 1 + 1 = k by omega]
  have hU : fineLog (p ^ k) b ((r : ℚ) * (M : ℚ)) =
      PowerSeries.mk (upperFineValue p k (M * p ^ k) b r) := by
    ext i
    simp only [fineLog, upperFineValue, coeff_mk, Nat.cast_mul, mul_assoc]
  have hL : lowerFineLog p (p ^ (k - 1)) b ((r : ℚ) * (M : ℚ)) =
      PowerSeries.mk (lowerFineValue p k (M * p ^ k) b r) := by
    ext i
    simp only [lowerFineLog, lowerFineValue, coeff_mk, hpq, Nat.cast_mul, mul_assoc]
  rw [hU, hL]
  exact fine_coeff_bounds b r hp5 (Nat.mul_pos hM (pow_pos hp.pos _))
    ⟨M, Nat.mul_comm _ _⟩ D hD hcarry hrelative

end OMA.A008978.Partition





open PowerSeries A008978Padic

namespace A008978

open OMA.A008978.Exponential (formalExp fineLog lowerFineLog)

/-- The two fine-factor coefficient bounds needed from the partition estimate. -/
def FineCoefficientBounds (b : ℕ → ℚ) : Prop :=
  ∀ (r : ℤ), r ≠ 0 → ∀ (p : ℕ), p.Prime → 5 ≤ p →
    ∀ m k : ℕ, 0 < m → 0 < k → ∀ i : ℕ, p ^ k ∣ i →
      Bound p 0 (coeff i (formalExp (fineLog (p ^ k) b ((r * (m : ℤ) : ℤ) : ℚ)))) ∧
      Bound p (3 * (k : ℤ) + padicValRat p (r : ℚ))
        (coeff i (formalExp (fineLog (p ^ k) b ((r * (m : ℤ) : ℤ) : ℚ))) -
         coeff i (formalExp (lowerFineLog p (p ^ (k - 1)) b ((r * (m : ℤ) : ℤ) : ℚ))))

/-- The fine coefficient estimates, together with the Gauss and relative scaling
inputs, imply the integrality and signed diagonal conclusions of `H2`. -/
theorem h2_from_fine (b : ℕ → ℚ) (E : PowerSeries ℚ) (e : (PowerSeries ℚ)ˣ)
    (hb₀ : b 0 = 0) (hBI : ∀ n, ∃ z : ℤ, b n = (z : ℚ))
    (hGauss : ∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z : ℤ, b (m * p ^ k) - b (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ))
    (hRatio : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) * (b (m * p ^ k) - b (m * p ^ (k - 1))) =
          (p : ℚ) ^ (3 * k) * b (m * p ^ (k - 1)) * (z : ℚ))
    (hFine : FineCoefficientBounds b)
    (he : (↑e : PowerSeries ℚ) = E) (hE₀ : constantCoeff E = 1)
    (hE : X * derivative ℚ E = E * PowerSeries.mk b) :
    (∃ EI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) EI = E) ∧
    (∀ (r : ℤ) (p : ℕ), p.Prime → 5 ≤ p → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) *
          (coeff (m * p ^ k) (↑(e ^ (r * (m * p ^ k : ℕ))) : PowerSeries ℚ) -
            coeff (m * p ^ (k - 1))
              (↑(e ^ (r * (m * p ^ (k - 1) : ℕ))) : PowerSeries ℚ)) =
          (p : ℚ) ^ (3 * k) * (r : ℚ) * (z : ℚ)) := by
  refine ⟨integral_of_gauss_logDerivative_rat b hb₀ hBI hGauss E hE₀ hE, ?_⟩
  intro r p hp hp₅ m k hm hk
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hr : r = 0
  · have hN : m * p ^ k ≠ 0 := Nat.mul_ne_zero hm.ne' (pow_ne_zero k hp.ne_zero)
    have hM : m * p ^ (k - 1) ≠ 0 := Nat.mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)
    refine ⟨0, 1, ?_, ?_⟩
    · exact_mod_cast (show ¬ p ∣ (1 : ℕ) by simpa using hp.ne_one)
    · simp [hr, coeff_one, hN, hM]
  let L := 3 * (k : ℤ) + padicValRat p (r : ℚ)
  let q := p ^ (k - 1)
  let T : ℤ := r * (m : ℤ)
  have hq : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hd : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq
  have hpq : p * p ^ (k - 1) = p ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have hCubic := bound_cubic_of_relative hBI (hRatio p hp hp₅)
  have hGdiff (i : ℕ) : Bound p L
      (coeff i (expandCoarse b (T : ℚ) (p * q) (p * q) hd) -
       coeff i (expandCoarse b (T : ℚ) q (p * q) hd)) := by
    have hi := bound_expanded_coarse_sub b hb₀ hBI hGauss hk r hr m hm hCubic i
    simpa only [L, q, T, hpq, expandCoarse, Int.cast_mul, Int.cast_natCast, map_sub] using hi
  have hGint (i : ℕ) : Bound p 0 (coeff i (expandCoarse b (T : ℚ) q (p * q) hd)) := by
    obtain ⟨GI, hGI⟩ := integral_expanded_coarse_of_gauss b hb₀ hBI hGauss q hq.pos (p * q) hd T
    change PowerSeries.map (Int.castRingHom ℚ) GI = expandCoarse b (T : ℚ) q (p * q) hd at hGI
    rw [← hGI, PowerSeries.coeff_map]
    exact Bound.intCast p _
  have hHdiff (i : ℕ) (hi : p * q ∣ i) : Bound p L
      (coeff i (formalExp (fineLog (p * q) b (T : ℚ))) -
       coeff i (formalExp (lowerFineLog p q b (T : ℚ)))) := by
    have hi' : p ^ k ∣ i := by simpa only [q, hpq] using hi
    simpa only [L, q, T, hpq] using (hFine r hr p hp hp₅ m k hm hk i hi').2
  have hHint (i : ℕ) (hi : p * q ∣ i) : Bound p 0
      (coeff i (formalExp (fineLog (p * q) b (T : ℚ)))) := by
    have hi' : p ^ k ∣ i := by simpa only [q, hpq] using hi
    simpa only [q, T, hpq] using (hFine r hr p hp hp₅ m k hm hk i hi').1
  have hbound := bound_signed_diagonal_by_components hq b hb₀ E e he hE₀ hE m r L
    (fun i _ ↦ hGdiff i) hHdiff (fun i _ ↦ hGint i) hHint
  exact Bound.cleared_scaled (k := 3 * k) (by exact_mod_cast hr)
    (by simpa only [L, q, hpq, Nat.cast_mul, Nat.cast_ofNat] using hbound)

end A008978

private theorem bala_series_coefficients : OMA.R_oeis_a008978_R2.H2 := by
  intro b E e hb₀ hBI hGauss hRatio hCarry he hE₀ hE
  have hFine : A008978.FineCoefficientBounds b := by
    intro r hr p hp hp₅ m k hm hk i hi
    let _ : Fact p.Prime := ⟨hp⟩
    simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, add_comm] using
      OMA.A008978.Partition.fineLog_exp_bounds b r hp₅ hm hk i hi
        (fun n hn => hCarry p hp hp₅ n k hn) (hRatio p hp hp₅)
  exact A008978.h2_from_fine b E e hb₀ hBI hGauss hRatio hFine he hE₀ hE

theorem OMA.rootSolution_oeis_a008978 : type_of% @OMA.S_oeis_a008978.main :=
  OMA.R_oeis_a008978_R2.main OMA.a008978_arithmetic bala_series_coefficients

namespace W13A008978
open PowerSeries

/-- Coefficients of the solution `E` of `X E' = E B` with `E(0) = 1`, where `B = ∑ b_n X^n`,
by the recursion `(n+1) e_{n+1} = ∑_{k ≤ n} b_{k+1} e_{n-k}`. -/
noncomputable def ecoef (b : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ k ∈ Finset.range (n + 1), b (k + 1) * ecoef b (n - k)) / (n + 1)
decreasing_by omega

theorem ecoef_succ (b : ℕ → ℚ) (n : ℕ) :
    ecoef b (n + 1) = (∑ k ∈ Finset.range (n + 1), b (k + 1) * ecoef b (n - k)) / (n + 1) := by
  rw [ecoef]

theorem ode (b : ℕ → ℚ) (hb : b 0 = 0) :
    X * derivative ℚ (PowerSeries.mk (ecoef b)) = PowerSeries.mk (ecoef b) * PowerSeries.mk b := by
  ext m
  rcases m with _ | n
  · simp [coeff_mul, hb]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (PowerSeries.mk (ecoef b)) * coeff j (PowerSeries.mk b)),
      Finset.sum_range_succ]
    simp only [coeff_mk, Nat.sub_self, hb, mul_zero, add_zero]
    rw [← Finset.sum_range_reflect, ecoef_succ]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    rw [div_mul_cancel₀ _ hn]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    rw [mul_comm]
    congr 2; omega

theorem h2 : OMA.R_oeis_a008978_R1.H2 := by
  intro F hF₀ hF n
  have hb : (fun n : ℕ => if n = 0 then (0 : ℚ) else OMA.S_oeis_a008978.a n / 120) 0 = 0 := by simp
  have hE₀ : constantCoeff (PowerSeries.mk (ecoef fun n : ℕ => if n = 0 then (0 : ℚ) else OMA.S_oeis_a008978.a n / 120)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, ecoef]
  exact (OMA.rootSolution_oeis_a008978 _ F hE₀ (ode _ hb) hF₀ hF).2.1 n

end W13A008978

theorem OMA.solution : OMA.R_oeis_a008978_R1.H2 := W13A008978.h2
