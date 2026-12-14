import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1

-- Step oeis-a171751.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a171751.R1.H2.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 1 ≤ n → 1000 < n → 3000 < n → n ≤ 3500 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

-- The least working multiplier never exceeds 36 on this interval.
private theorem smallMultiplier (n : ℕ) (lo : 3001 ≤ n) (hi : n ≤ 3500) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 36 ∧ (n * k + 1).Prime := by
  let codes : List ℕ := [
    10, 3, 2, 3, 2, 5, 6, 6, 4, 1, 32, 4, 24, 2, 8, 3,
    8, 1, 12, 5, 2, 1, 2, 4, 4, 2, 4, 4, 14, 3, 12, 5,
    2, 3, 6, 1, 4, 6, 2, 1, 8, 3, 10, 2, 2, 7, 30, 1,
    4, 2, 6, 3, 12, 5, 22, 2, 20, 7, 8, 1, 6, 3, 4, 19,
    2, 1, 4, 11, 4, 4, 2, 4, 6, 8, 2, 6, 24, 1, 24, 3,
    2, 1, 12, 7, 10, 2, 6, 1, 18, 5, 10, 3, 4, 3, 14, 7,
    6, 2, 2, 4, 2, 4, 4, 14, 2, 3, 14, 1, 4, 2, 8, 3,
    6, 2, 6, 3, 26, 1, 8, 1, 16, 8, 2, 4, 12, 6, 10, 2,
    4, 3, 2, 3, 16, 2, 2, 1, 8, 2, 10, 3, 12, 4, 2, 3,
    16, 3, 4, 7, 2, 2, 10, 5, 4, 3, 2, 7, 16, 2, 4, 4,
    2, 1, 4, 2, 8, 1, 36, 1, 30, 3, 2, 4, 26, 4, 6, 2,
    10, 4, 2, 1, 6, 3, 2, 9, 18, 1, 16, 11, 2, 1, 30, 8,
    12, 2, 4, 13, 6, 2, 10, 3, 6, 1, 6, 3, 4, 3, 4, 1,
    8, 2, 6, 5, 2, 3, 20, 1, 16, 5, 10, 1, 12, 4, 4, 2,
    2, 3, 14, 1, 4, 6, 6, 3, 14, 2, 4, 2, 6, 4, 8, 2,
    6, 9, 4, 3, 2, 3, 6, 6, 10, 1, 6, 1, 10, 9, 6, 1,
    6, 1, 4, 2, 10, 3, 12, 2, 12, 6, 6, 6, 8, 1, 22, 3,
    2, 19, 2, 2, 4, 14, 18, 4, 2, 5, 6, 2, 2, 3, 8, 2,
    34, 2, 10, 6, 6, 3, 12, 5, 10, 1, 2, 1, 16, 3, 2, 4,
    14, 1, 4, 11, 2, 3, 6, 1, 30, 8, 6, 3, 14, 1, 10, 8,
    6, 1, 12, 3, 12, 2, 4, 1, 2, 1, 10, 5, 10, 4, 6, 2,
    6, 5, 2, 15, 6, 1, 22, 2, 2, 1, 8, 5, 4, 2, 2, 6,
    12, 2, 4, 3, 6, 1, 2, 1, 16, 5, 12, 3, 8, 2, 4, 2,
    4, 1, 18, 1, 24, 5, 10, 7, 8, 4, 10, 2, 2, 21, 12, 4,
    10, 3, 6, 1, 2, 1, 6, 3, 6, 4, 2, 2, 34, 6, 4, 7,
    2, 5, 4, 5, 6, 1, 6, 4, 18, 8, 2, 1, 2, 2, 18, 2,
    4, 6, 18, 2, 10, 3, 4, 3, 6, 8, 4, 2, 12, 4, 2, 1,
    6, 2, 2, 10, 14, 5, 4, 3, 2, 10, 24, 3, 4, 5, 4, 1,
    2, 7, 6, 3, 2, 7, 2, 1, 4, 2, 8, 1, 8, 1, 10, 5,
    10, 1, 8, 1, 4, 5, 26, 9, 2, 2, 4, 3, 8, 4, 2, 2,
    6, 11, 2, 3, 2, 3, 10, 2, 14, 1, 2, 3, 6, 5, 2, 7,
    6, 1, 4, 2]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 500).all (fun i =>
      let m := 3001 + i
      let code := codes.getD i 0
      decide (1 ≤ code ∧ code ≤ 36 ∧ (m * code + 1).Prime)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 3001) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 3001 + (n - 3001) = n by omega] at h
  exact ⟨_, h⟩

-- The uniform bound is sharp. No positive smaller multiplier works for 3167.
private theorem sharpMultiplier (k : ℕ) (hlt : k < 36) :
    ¬ (3167 * k + 1).Prime := by
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have small : (List.range 36).all (fun j => decide (¬ (3167*j + 1).Prime)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp small k (List.mem_range.mpr hlt))

theorem OMA.solution : OMA.R_oeis_a171751_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ lo hi
  obtain ⟨k, hk, h36, hp⟩ := smallMultiplier n lo hi
  exact ⟨k, hk, by omega, hp⟩
