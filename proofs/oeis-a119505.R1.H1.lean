import OMAReductions.R_oeis_a119505_R1
import Mathlib

-- Step oeis-a119505.R1.H1. Credit: OEIS A119505; proof by claude-code (agent S2d).

/-!
A119505, the value set: `a n = D (D n)` (digit `0` read as `10`) only depends on the digits of pi at
positions `1..10`, which are `3 1 4 1 5 9 2 6 5 3`; positions `12` and `14` (`8`, `7`) give the
witnesses for `6` and `2`. Digits come from `Real.pi_gt_d20` and `Real.pi_lt_d20`.
-/

namespace A119505Core

open OMA.S_oeis_a119505

theorem D_eq (i N : ℕ) (h1 : (N : ℝ) ≤ 3.14159265358979323846 * 10 ^ (i - 1))
    (h2 : 3.14159265358979323847 * 10 ^ (i - 1) ≤ (N : ℝ) + 1) : D i = N % 10 := by
  unfold D
  congr 1
  rw [Nat.floor_eq_iff (by positivity)]
  have h10 : (0 : ℝ) < 10 ^ (i - 1) := by positivity
  constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem D1 : D 1 = 3 := D_eq 1 3 (by norm_num) (by norm_num)
theorem D2 : D 2 = 1 := D_eq 2 31 (by norm_num) (by norm_num)
theorem D3 : D 3 = 4 := D_eq 3 314 (by norm_num) (by norm_num)
theorem D4 : D 4 = 1 := D_eq 4 3141 (by norm_num) (by norm_num)
theorem D5 : D 5 = 5 := D_eq 5 31415 (by norm_num) (by norm_num)
theorem D6 : D 6 = 9 := D_eq 6 314159 (by norm_num) (by norm_num)
theorem D7 : D 7 = 2 := D_eq 7 3141592 (by norm_num) (by norm_num)
theorem D8 : D 8 = 6 := D_eq 8 31415926 (by norm_num) (by norm_num)
theorem D9 : D 9 = 5 := D_eq 9 314159265 (by norm_num) (by norm_num)
theorem D10 : D 10 = 3 := D_eq 10 3141592653 (by norm_num) (by norm_num)
theorem D12 : D 12 = 8 := D_eq 12 314159265358 (by norm_num) (by norm_num)
theorem D14 : D 14 = 7 := D_eq 14 31415926535897 (by norm_num) (by norm_num)

theorem D_lt (i : ℕ) : D i < 10 := Nat.mod_lt _ (by decide)

theorem values : {m : ℕ | ∃ n, 1 ≤ n ∧ a n = m} = ({1, 2, 3, 4, 5, 6, 9} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, -, rfl⟩
    rw [a]
    have key : ∀ d, d < 10 → D (if d = 0 then 10 else d) ∈ ({1, 2, 3, 4, 5, 6, 9} : Set ℕ) := by
      intro d hd
      interval_cases d <;> simp [D1, D2, D3, D4, D5, D6, D7, D8, D9, D10]
    simpa using key (D n) (D_lt n)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨7, by omega, by simp [a, D7, D2]⟩
    · exact ⟨14, by omega, by simp [a, D14, D7]⟩
    · exact ⟨2, by omega, by simp [a, D2, D1]⟩
    · exact ⟨1, by omega, by simp [a, D1, D3]⟩
    · exact ⟨5, by omega, by simp [a, D5]⟩
    · exact ⟨12, by omega, by simp [a, D12, D8]⟩
    · exact ⟨8, by omega, by simp [a, D8, D6]⟩

theorem solution : OMA.R_oeis_a119505_R1.H1 := values

end A119505Core

theorem OMA.solution : OMA.R_oeis_a119505_R1.H1 := A119505Core.solution


