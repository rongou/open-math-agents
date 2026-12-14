import OMAStatements.S_oeis_a001481
import Mathlib.Tactic
import Mathlib.NumberTheory.SumFourSquares

-- First proof: @anmolspace (#9224). Lean statement: @eliayousf (#1206).
-- Use Mathlib's integral two-square halving identity.
open OMA.S_oeis_a001481 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001481.main := by
  have sq4 (x : ℕ) : x ^ 2 % 4 = x % 2 := by
    rw [Nat.pow_mod]
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx with h | h | h | h <;> rw [h] <;> omega
  have mod4 (n : ℕ) (hn : SumTwoSquares n) : n % 4 = n % 2 ∨ n % 4 = 2 := by
    obtain ⟨x, y, rfl⟩ := hn
    have hx := sq4 x
    have hy := sq4 y
    omega
  have half' (a : ℕ) (ha : SumTwoSquares a) (he : a % 2 = 0) : SumTwoSquares (a / 2) := by
    obtain ⟨x, y, rfl⟩ := ha
    have h : (2:ℤ) * (↑((x^2+y^2)/2 : ℕ) : ℤ) = (x:ℤ)^2+(y:ℤ)^2 := by
      exact_mod_cast (show 2*((x^2+y^2)/2)=x^2+y^2 by omega)
    refine ⟨(((x:ℤ)-y)/2).natAbs, (((x:ℤ)+y)/2).natAbs, ?_⟩
    push_cast at h
    zify
    simpa only [Int.natCast_natAbs, sq_abs] using (Int.sq_add_sq_of_two_mul_sq_add_sq h).symm
  intro a b k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction j generalizing a b with
  | zero => norm_num; omega
  | succ j ih =>
    intro hab ha hb h
    rw [pow_succ, pow_succ] at h
    have ha4 := mod4 a ha
    have hb4 := mod4 b hb
    have hd := ih (a / 2) (b / 2) (by omega) (half' a ha (by omega)) (half' b hb (by omega)) (by rw [pow_succ]; omega)
    omega
