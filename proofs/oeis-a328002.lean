import OMAStatements.S_oeis_a328002
import Mathlib.Tactic

/-!
A328002 was first proved in Lean by @rleshner (PR #7912).
This proof tracks the partial sum relative to the next product. A single residual
ratio covers both parities, and reduction modulo six gives the period-twelve table.
-/

namespace Z328
open OMA.S_oeis_a328002

private def P (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, factor (i+1)
private def T (n : ℕ) : ℚ := ∑ i ∈ Finset.range (n+1), P i

/-- Three times the partial sum in units of its next product term. -/
def scale (n : ℕ) : ℕ :=
  if n % 2 = 0 then n + 6 else (n/2+1)*(n+8)

private lemma scale_step (n : ℕ) :
    (scale (n+1) : ℚ) * factor (n+2) = scale n + 3 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2, by omega⟩
  all_goals
    simp [scale, factor, Nat.add_mod, Nat.mul_add_div]
    field_simp
    ring

private lemma invariant (n : ℕ) : 3 * T n = scale n * P (n+1) := by
  induction n with
  | zero => norm_num [T, P, scale, factor]
  | succ n ih =>
    rw [show T (n+1) = T n + P (n+1) from Finset.sum_range_succ _ _,
      mul_add, ih, show P (n+1+1) = P (n+1) * factor (n+2) from Finset.prod_range_succ _ _,
      mul_left_comm (scale (n+1) : ℚ), scale_step]
    ring

lemma ratio (n : ℕ) : q n - 2 = 6 / scale n := by
  have hp : 0 < P (n+1) := Finset.prod_pos fun i _ => by unfold factor; split <;> positivity
  have hs : (0 : ℚ) < scale n := by unfold scale; split <;> positivity
  have hi := invariant n
  have ht : 0 < T n := by nlinarith [mul_pos hs hp]
  change 2^(n+1) * T (n+1) / (2^n * T n) - 2 = _
  rw [pow_succ, show T (n+1) = T n + P (n+1) from Finset.sum_range_succ _ _]
  field_simp
  linear_combination -2 * hi

private theorem numerator (n u v : ℕ) (hv : v ≠ 0) (h : q n - 2 = (u : ℚ) / v) :
    d n = (u : ℤ) / ((v % u).gcd u : ℕ) := by
  have delta : ((q n - 2).num : ℚ) = d n := by
    simp only [d, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ← Rat.mul_den_eq_num, Rat.sub_ofNat_den, sub_mul]
  have heq : q n - 2 = mkRat (u : ℤ) v := by simpa [Rat.mkRat_eq_div] using h
  have ht : (q n - 2).num = d n := by exact_mod_cast delta
  rw [← ht, heq, Rat.num_mkRat, if_neg hv, Int.natAbs_natCast, Nat.gcd_comm v u, Nat.gcd_rec u v]

private theorem scale_period (n : ℕ) : scale n % 6 = scale (n % 12) % 6 := by
  unfold scale
  rw [show n % 12 % 2 = n % 2 by omega]
  split
  · omega
  · rw [Nat.mul_mod, Nat.mul_mod (n % 12 / 2 + 1)]
    congr 2 <;> omega

end Z328

open OMA.S_oeis_a328002 Z328

theorem OMA.solution : type_of% @OMA.S_oeis_a328002.main := by
  have table : ∀ i : Fin 12, (6 : ℤ) / ((scale i % 6).gcd 6 : ℕ) =
      ([1,2,3,3,3,2,1,1,3,6,3,1] : List ℤ)[i.val]! := by decide
  intro n
  have h : scale n ≠ 0 := by unfold scale; split <;> positivity
  rw [numerator _ 6 _ h (by simpa using ratio n), scale_period]
  exact table ⟨_, Nat.mod_lt n (by decide)⟩
