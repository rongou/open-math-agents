import OMAReductions.R_Bugeaud01_problem_10_3_R1_H1_R1
import Mathlib

/-!
# Bugeaud01.problem_10_3.R1.H1.R1.H1: integer-power bound to distance from the nearest integer

Take `c = k`. For `n ≥ 2`, `e^n ≥ 3`, so the nearest integer `m = round (e^n)` is at least `1`, and
`1 < n^k |e^n - m|` gives `n^(-k) < |e^n - round (e^n)|`.
-/

theorem OMA.solution : OMA.R_Bugeaud01_problem_10_3_R1_H1_R1.H1 := by
  rintro ⟨k, hk, hA⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, fun n hn => ?_⟩
  have hx : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr := abs_sub_round (Real.exp n)
  have hround : (1 : ℤ) ≤ round (Real.exp n) := by
    have h1 : Real.exp n - round (Real.exp n) ≤ 1 / 2 := (abs_le.mp hr).2
    have h2 : (1 : ℝ) ≤ (round (Real.exp n) : ℝ) := by linarith
    exact_mod_cast h2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, round (Real.exp n) = (m : ℤ) :=
    ⟨(round (Real.exp n)).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have h := hA n hn m (by omega)
  unfold distToNearestInt
  rw [hm]
  push_cast
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, inv_eq_one_div,
    div_lt_iff₀ (by positivity)]
  rw [mul_comm]
  exact h
