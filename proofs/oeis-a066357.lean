import OMAStatements.S_oeis_a066357
import Mathlib.Tactic.Zify

/-!
Clément Garrot's argument for OEIS A066357. The factorial identity and the oddness of the odd double factorial follow by simultaneous induction.
First Lean proof: @treybeathard-jpg in #10635.
Previous revisions: @colorcatalyst and @matteson.
-/

namespace OMA.P_oeis_a066357

open Nat OMA.S_oeis_a066357

private def oddDouble : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * oddDouble n

private lemma factorial_spec (n : ℕ) :
    (2 * n)! = 2 ^ n * n ! * oddDouble n ∧ Odd (oddDouble n) := by
  induction n with
  | zero => exact ⟨rfl, by decide⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, factorial_succ, factorial_succ, ih.1]
    simp only [oddDouble, factorial_succ, pow_succ']
    exact ⟨by ring, (odd_two_mul_add_one n).mul ih.2⟩

private lemma centralBinom_mul_factorial (n : ℕ) :
    n.centralBinom * n ! = 2 ^ n * oddDouble n := by
  have h := choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega, ← centralBinom_eq_two_mul_choose, (factorial_spec n).1] at h
  exact Nat.eq_of_mul_eq_mul_right (factorial_pos n) (by linarith)

private lemma centralBinom_two_mul (n : ℕ) :
    (2 * n).centralBinom * oddDouble n ^ 2 = n.centralBinom * oddDouble (2 * n) := by
  have h := centralBinom_mul_factorial (2 * n)
  rw [(factorial_spec n).1] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ n * factorial n by positivity)
  linear_combination oddDouble n * h - 2 ^ n * oddDouble (2 * n) * centralBinom_mul_factorial n

private lemma catalan_step (n : ℕ) :
    (n + 1) * (catalan (2 * n + 1) + 2 * catalan (2 * n)) = 3 * (2 * n).centralBinom := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (2 * n + 1) by omega)
  linear_combination (2 * n + 1) * succ_mul_catalan_eq_centralBinom (2 * n + 1) +
    succ_mul_centralBinom_succ (2 * n) + 4 * (n + 1) * succ_mul_catalan_eq_centralBinom (2 * n)

private lemma factorization_mul_odd (x y : ℤ) (hx : x ≠ 0) (hy : Odd y) :
    (x * y).natAbs.factorization 2 = x.natAbs.factorization 2 := by
  have hya := Int.natAbs_odd.2 hy
  simp [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.2 hx) hya.pos.ne',
    Nat.factorization_eq_zero_of_not_dvd hya.not_two_dvd_nat]

end OMA.P_oeis_a066357

open OMA.P_oeis_a066357 OMA.S_oeis_a066357 in
theorem OMA.solution : type_of% @OMA.S_oeis_a066357.main := by
  intro n
  let d : ℤ := oddDouble n
  let e : ℤ := oddDouble (2 * n)
  let t := 3 * e - 2 ^ (2 * n + 1) * d ^ 2
  have ht : Odd t := by
    simp [t, parity_simps]
    exact (by decide : Odd (3 : ℤ)).mul (factorial_spec (2 * n)).2.natCast
  have h₁ := catalan_step n
  have h₂ := succ_mul_catalan_eq_centralBinom n
  have h₃ := centralBinom_two_mul n
  have hc : (catalan n : ℤ) ≠ 0 := by
    exact_mod_cast (show catalan n ≠ 0 from fun h => by simp [h, (Nat.centralBinom_pos n).ne] at h₂)
  have heq : a n * d ^ 2 = catalan n * t := by
    apply mul_left_cancel₀ (show (n : ℤ) + 1 ≠ 0 by omega)
    dsimp [a, d, e, t]
    zify at h₁ h₂ h₃
    linear_combination (oddDouble n : ℤ) ^ 2 * h₁ + 3 * h₃ -
      3 * (oddDouble (2 * n) : ℤ) * h₂
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have ha : a n ≠ 0 := by
    intro h
    exact mul_ne_zero hc ht0 (by simpa [h] using heq.symm)
  refine ⟨ha, ?_⟩
  have h := congrArg (fun x : ℤ => x.natAbs.factorization 2) heq
  have hd : Odd (d ^ 2) := (factorial_spec n).2.natCast.pow
  rw [factorization_mul_odd _ _ ha hd,
    factorization_mul_odd _ _ hc ht, Int.natAbs_natCast] at h
  exact h
