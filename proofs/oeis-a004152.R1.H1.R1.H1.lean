import OMAReductions.R_oeis_a004152_R1_H1_R1

open Filter Real OMA.S_oeis_a004152

-- Mike Sheppard's factorial digit-sum conjecture, reduction in PR #143894.
-- Desk notes #1143442 and #1143562 recorded an independent earlier Lean check
-- using the same constant and floor-log bound.
theorem OMA.solution : OMA.R_oeis_a004152_R1_H1_R1.H1 := by
  rintro ⟨K, N, h⟩
  refine ⟨(K : ℝ) / 2 / log 2, eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn
  have hcast : 2 * (a n : ℝ) + 9 * (padicValNat 5 n.factorial : ℝ) ≤
      9 * ((Nat.digits 10 n.factorial).length : ℝ) + (K : ℝ) * Nat.log 2 n := by
    exact_mod_cast h n hn
  calc
    _ ≤ ((K : ℝ) / 2) * Nat.log 2 n := by linarith
    _ ≤ ((K : ℝ) / 2) * logb 2 n :=
      mul_le_mul_of_nonneg_left (Real.natLog_le_logb n 2) (by positivity)
    _ = _ := by rw [Real.logb]; ring
