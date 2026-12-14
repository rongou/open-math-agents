import OMAReductions.R_oeis_a196660_R1_H2_R1_H2_R1

-- Step oeis-a196660.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a196660.R1.H2.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 2 ≤ n → 1001 < n → 3000 < n → n ≤ 3500 → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n + (n - 1))

-- The least witness is at most 39 on this whole interval. The bound is sharp.
private theorem smallWitness (n : ℕ) (lo : 3001 ≤ n) (hi : n ≤ 3500) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 39 ∧ (x * n + (n - 1)).Prime := by
  let codes : List ℕ := [
    7, 3, 3, 1, 15, 1, 5, 5, 7, 2, 3, 8, 5, 2, 1, 8,
    9, 3, 1, 2, 11, 1, 17, 1, 5, 9, 1, 4, 15, 3, 7, 5,
    13, 1, 17, 3, 1, 14, 5, 1, 3, 5, 5, 11, 1, 1, 9, 5,
    7, 8, 1, 4, 3, 2, 5, 6, 1, 2, 5, 3, 1, 5, 3, 4,
    9, 1, 1, 2, 5, 2, 39, 1, 17, 2, 11, 1, 5, 7, 7, 2,
    3, 1, 9, 5, 11, 2, 1, 4, 21, 5, 19, 8, 17, 2, 3, 7,
    31, 2, 1, 1, 17, 1, 5, 2, 17, 1, 9, 2, 1, 12, 1, 4,
    3, 2, 1, 9, 5, 7, 5, 3, 7, 3, 3, 1, 5, 2, 13, 3,
    1, 4, 11, 1, 5, 5, 1, 1, 3, 2, 1, 2, 7, 8, 15, 1,
    5, 2, 9, 4, 9, 1, 1, 5, 3, 2, 3, 1, 23, 2, 1, 2,
    17, 1, 7, 2, 1, 2, 5, 3, 1, 6, 7, 1, 5, 2, 13, 3,
    1, 2, 5, 1, 1, 6, 7, 1, 3, 3, 1, 12, 21, 1, 3, 4,
    5, 5, 1, 2, 5, 3, 1, 3, 9, 5, 9, 11, 7, 3, 9, 2,
    9, 2, 1, 6, 7, 1, 5, 6, 5, 8, 9, 5, 11, 15, 13, 6,
    1, 1, 3, 3, 5, 2, 3, 5, 17, 5, 1, 6, 1, 4, 5, 2,
    1, 3, 5, 5, 3, 1, 25, 2, 17, 2, 3, 3, 13, 6, 13, 2,
    5, 9, 5, 5, 1, 5, 5, 2, 1, 3, 13, 2, 11, 4, 11, 9,
    7, 1, 3, 1, 1, 2, 9, 2, 11, 1, 5, 2, 1, 1, 3, 3,
    1, 3, 1, 5, 3, 5, 19, 2, 3, 10, 5, 1, 7, 8, 7, 1,
    3, 4, 5, 2, 5, 1, 27, 9, 13, 2, 3, 11, 3, 9, 1, 5,
    21, 10, 3, 4, 5, 12, 1, 10, 5, 1, 1, 3, 3, 26, 3, 2,
    1, 14, 7, 1, 9, 3, 23, 5, 1, 1, 9, 7, 29, 3, 1, 1,
    3, 2, 1, 2, 9, 5, 9, 1, 17, 9, 3, 2, 27, 3, 1, 2,
    1, 5, 21, 3, 13, 9, 3, 4, 5, 2, 7, 2, 1, 1, 5, 2,
    13, 12, 13, 2, 5, 1, 1, 3, 5, 2, 5, 1, 1, 2, 5, 5,
    21, 1, 17, 2, 3, 4, 3, 2, 7, 6, 19, 1, 5, 1, 1, 2,
    1, 2, 21, 2, 1, 3, 3, 2, 5, 6, 13, 3, 1, 2, 3, 1,
    19, 2, 1, 1, 9, 2, 25, 3, 3, 1, 9, 2, 19, 2, 5, 2,
    5, 1, 11, 3, 5, 1, 9, 1, 13, 3, 1, 4, 17, 5, 13, 2,
    3, 8, 11, 5, 7, 3, 3, 4, 9, 1, 1, 2, 3, 2, 5, 1,
    1, 6, 3, 1, 9, 1, 5, 2, 1, 4, 3, 1, 7, 5, 9, 1,
    5, 4, 1, 2]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 500).all (fun i =>
      let m := 3001 + i
      let code := codes.getD i 0
      let x := code
      decide (0 < x ∧ x ≤ 39 ∧ (x * m + (m - 1)).Prime)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 3001) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 3001 + (n - 3001) = n by omega] at h
  exact ⟨_, h⟩

-- The maximum of the least admissible witnesses is attained at 3071.
private theorem sharpBound (x : ℕ) (h : 0 < x) (hu : x < 39) :
    ¬ ((x * 3071 + (3071 - 1)).Prime) := by
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have none : (List.range 39).all (fun x => decide (x = 0 ∨ ¬ ((x * 3071 + (3071 - 1)).Prime))) = true := by
    decide +kernel
  have no := List.all_eq_true.mp none x (List.mem_range.mpr hu)
  exact (of_decide_eq_true no).resolve_left (by omega)

theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ lo hi
  obtain ⟨x, hx, hmax, hp⟩ := smallWitness n lo hi
  exact ⟨x, hx, by omega, hp⟩
