import OMAStatements.S_mo_417079
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_417079

namespace OMA.P_mo_417079
open PowerSeries

theorem sum_range (n : ℕ) (f : ℕ → ℚ) :
    sumUpTo n f = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, Finset.sum_range_succ, ih]

theorem mk_inj : Function.Injective (mk (R := ℚ)) := by
  intro f g h
  funext n
  exact (coeff_mk n f).symm.trans ((congrArg (coeff n) h).trans (coeff_mk n g))

@[simp] theorem mk_add (f g : ℕ → ℚ) : mk (serAdd f g) = mk f + mk g := by
  ext n
  simp [serAdd]

@[simp] theorem mk_neg (f : ℕ → ℚ) : mk (serNeg f) = -mk f := by
  ext n
  simp [serNeg]

@[simp] theorem mk_sub (f g : ℕ → ℚ) : mk (serSub f g) = mk f - mk g := by
  ext n
  simp [serSub]

@[simp] theorem mk_smul (c : ℚ) (f : ℕ → ℚ) : mk (serSmul c f) = c • mk f := by
  ext n
  simp [serSmul, smul_eq_mul]

@[simp] theorem mk_zero : mk serZero = 0 := by
  ext n
  simp [serZero]

@[simp] theorem mk_one : mk serOne = 1 := by
  ext n
  simp [serOne, coeff_one]

@[simp] theorem mk_X : mk serX = X := by
  ext n
  simp [serX, coeff_X]

@[simp] theorem mk_mul (f g : ℕ → ℚ) : mk (serMul f g) = mk f * mk g := by
  ext n
  simp [serMul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]

@[simp] theorem mk_deriv (f : ℕ → ℚ) : mk (serDeriv f) = derivative ℚ (mk f) := by
  ext n
  simp [serDeriv, coeff_derivative, mul_comm]

theorem example_T :
    nijenhuisT (serOne, serZero) (serX, serZero) (serZero, serX) =
      serSmul (1 / 4) serX := by
  apply mk_inj
  simp [nijenhuisT, pair, courant, dorfman, secQSmul, secSub,
    Derivation.leibniz, PowerSeries.derivative_one, Derivation.map_smul, smul_eq_mul,
    mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
  module

end OMA.P_mo_417079

open OMA.P_mo_417079

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_417079.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?nondeg, ?sample, ?universal⟩
  case nondeg =>
    intro a h
    apply Prod.ext <;> apply mk_inj
    · have e := congrArg PowerSeries.mk (h (serZero, serOne))
      simp [pair] at e
      simpa [smul_smul, show (2 : ℚ) * (1 / 2) = 1 by norm_num] using
        congrArg (fun z : PowerSeries ℚ => (2 : ℚ) • z) e
    · have e := congrArg PowerSeries.mk (h (serOne, serZero))
      simp [pair] at e
      simpa [smul_smul, show (2 : ℚ) * (1 / 2) = 1 by norm_num] using
        congrArg (fun z : PowerSeries ℚ => (2 : ℚ) • z) e
  case sample =>
    refine ⟨example_T, ?_, ?_⟩
    · decide +kernel
    · intro he
      have e := congrArg (fun a : (ℕ → ℚ) × (ℕ → ℚ) => a.2 0) he
      revert e
      decide +kernel
  case universal =>
    intro n d s ar al sr sl le sy _ br u v w
    dsimp only [br]
    have subR (a b c) : d a (vecSub b c) = vecSub (d a b) (d a c) := by
      have h : vecAdd (vecSub b c) c = b := by
        funext i
        exact sub_add_cancel (b i) (c i)
      have e := ar a (vecSub b c) c
      rw [h] at e
      funext i
      have ei := congrFun e i
      simp only [vecAdd, vecSub] at ei ⊢
      linear_combination -ei
    have subL (a b c) : d (vecSub a b) c = vecSub (d a c) (d b c) := by
      have h : vecAdd (vecSub a b) b = a := by
        funext i
        exact sub_add_cancel (a i) (b i)
      have e := al (vecSub a b) b c
      rw [h] at e
      funext i
      have ei := congrFun e i
      simp only [vecAdd, vecSub] at ei ⊢
      linear_combination -ei
    have hs (a b i) : s a b i = (1 / 2) * (d a b i + d b a i) := by
      have e := congrFun (sy a b) i
      simp only [vecAdd, vecSmul] at e
      linear_combination -(1 / 2) * e
    funext i
    simp only [vecAdd, hs, sl, sr, subL, subR, vecSub, vecSmul]
    have h (a b c) := congrFun (le a b c) i
    simp only [vecAdd] at h
    linear_combination -(h u v w + h v w u + h w u v -
      h v u w - h w v u - h u w v) / 6
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | apply Prod.ext | skip
    all_goals
      apply mk_inj
      simp [pair, anchor, diffD, dorfman, courant, nijenhuisT, secAdd, secSub, secNeg,
        secASmul, secQSmul, Derivation.leibniz, Derivation.map_smul, smul_eq_mul,
        mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_sub, smul_smul]
      <;> (try simp only [mul_assoc, mul_left_comm, mul_comm])
      <;> module
