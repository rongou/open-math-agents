import OMAReductions.R_mse_5100758_R1_H2_R1

/-! A floor-and-remainder bound for the endpoint digit. -/
-- Credit: @DTitovAI

open Real

theorem OMA.solution : OMA.R_mse_5100758_R1_H2_R1.H2 := by
  intro B n b c m h
  have a : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let z := (n : ℝ) ^ n / (2 * π) - (m : ℝ)
  have d : |z * (n : ℝ)| ≤ (B : ℝ) := by
    rw [abs_mul, abs_of_nonneg a.le]
    exact (le_div_iff₀ a).mp h
  obtain ⟨e, f⟩ := abs_le.mp d
  let t : ℤ := ⌊z * (n : ℝ)⌋
  have g : -(B : ℤ) ≤ t := Int.le_floor.mpr (by exact_mod_cast e)
  have i : t ≤ (B : ℤ) := Int.floor_le_iff.mpr (by exact_mod_cast f.trans_lt (lt_add_one _))
  have j : (n : ℝ) ^ (n + 1) / (2 * π) =
      z * (n : ℝ) + ((m * (n : ℤ) : ℤ) : ℝ) := by
    dsimp [z]
    push_cast
    rw [pow_succ]
    ring
  dsimp only
  rw [j, Int.floor_add_intCast, Int.add_mul_emod_self_right]
  change min (t % (n : ℤ)) ((n : ℤ) - 1 - t % (n : ℤ)) ≤ (B : ℤ)
  by_cases k : 0 ≤ t
  · rw [Int.emod_eq_of_lt k (by omega)]
    exact (min_le_left _ _).trans i
  · have l : t % (n : ℤ) = t + (n : ℤ) := by
      rw [← Int.add_emod_right t (n : ℤ), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [l]
    exact (min_le_right _ _).trans (by omega)

