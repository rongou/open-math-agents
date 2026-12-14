import OMAReductions.R_oeis_a220431_R1_H2_R1

-- Step oeis-a220431.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a220431.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 3 < n → 1003 < n → n ≤ 1503 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 1).Prime ∧ (3 * x + 1).Prime ∧ (x * y - 1).Prime

-- The least witness is at most 190 on this whole interval. The bound is sharp.
private theorem smallWitness (n : ℕ) (lo : 1004 ≤ n) (hi : n ≤ 1503) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 190 ∧ (3 * x - 1).Prime ∧ (3 * x + 1).Prime ∧ (x * (n-x) - 1).Prime := by
  let codes : List ℕ := [
    2, 4, 4, 14, 2, 4, 24, 2, 60, 36, 6, 6, 2, 2, 10, 20,
    10, 6, 2, 6, 4, 6, 10, 4, 6, 2, 6, 20, 4, 60, 2, 6,
    4, 2, 20, 4, 6, 24, 64, 2, 2, 46, 2, 2, 46, 6, 6, 6,
    2, 10, 6, 36, 6, 4, 2, 2, 6, 6, 4, 10, 14, 4, 6, 2,
    2, 4, 14, 2, 4, 2, 2, 4, 14, 20, 36, 2, 14, 6, 14, 2,
    10, 6, 4, 34, 6, 4, 10, 14, 2, 6, 24, 4, 10, 14, 6, 10,
    6, 6, 4, 6, 2, 10, 2, 20, 10, 2, 4, 36, 20, 2, 76, 6,
    4, 4, 66, 66, 4, 2, 2, 6, 2, 4, 6, 14, 2, 6, 36, 4,
    24, 6, 4, 4, 2, 2, 6, 2, 6, 4, 14, 2, 6, 6, 2, 10,
    36, 2, 4, 2, 4, 60, 14, 4, 6, 2, 2, 6, 80, 14, 10, 20,
    4, 4, 6, 4, 6, 2, 4, 24, 2, 2, 4, 6, 2, 4, 2, 10,
    4, 2, 10, 46, 20, 4, 6, 14, 2, 10, 6, 2, 4, 2, 2, 60,
    14, 2, 6, 2, 4, 4, 2, 50, 4, 6, 10, 10, 2, 14, 24, 2,
    4, 46, 2, 6, 24, 24, 66, 34, 6, 2, 4, 2, 6, 10, 2, 14,
    6, 20, 4, 6, 2, 46, 4, 14, 2, 4, 20, 2, 4, 2, 4, 10,
    36, 6, 4, 174, 6, 6, 24, 4, 34, 6, 2, 4, 6, 4, 10, 6,
    4, 6, 14, 2, 4, 66, 6, 4, 2, 4, 6, 6, 2, 36, 2, 34,
    4, 2, 2, 4, 6, 2, 64, 60, 4, 6, 14, 20, 6, 50, 6, 4,
    2, 10, 6, 60, 4, 4, 2, 2, 10, 50, 10, 76, 14, 6, 10, 2,
    10, 6, 6, 2, 4, 2, 14, 6, 20, 20, 46, 2, 6, 10, 14, 6,
    4, 14, 2, 24, 36, 6, 4, 2, 2, 10, 2, 4, 10, 14, 2, 66,
    20, 2, 4, 20, 2, 36, 2, 2, 60, 2, 10, 4, 2, 6, 4, 6,
    2, 10, 2, 2, 6, 36, 2, 60, 6, 4, 46, 2, 2, 34, 24, 24,
    4, 2, 4, 4, 6, 2, 6, 2, 4, 4, 20, 10, 4, 6, 2, 4,
    6, 6, 10, 2, 24, 10, 14, 4, 10, 2, 2, 24, 6, 2, 4, 2,
    2, 190, 140, 14, 36, 20, 4, 6, 2, 10, 4, 60, 4, 4, 50, 2,
    24, 2, 140, 6, 2, 4, 10, 140, 2, 6, 6, 2, 4, 2, 20, 6,
    20, 24, 76, 6, 4, 6, 2, 36, 6, 20, 2, 10, 20, 4, 4, 2,
    4, 6, 2, 6, 4, 2, 10, 10, 36, 2, 10, 6, 4, 4, 2, 4,
    36, 14, 6, 4, 2, 10, 4, 36, 6, 10, 6, 2, 4, 2, 14, 6,
    2, 4, 4, 2, 2, 4, 14, 34, 154, 80, 14, 6, 14, 10, 6, 14,
    6, 4, 2, 2]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 500).all (fun i =>
      let m := 1004 + i
      let code := codes.getD i 0
      let x := code
      decide (0 < x ∧ x ≤ 190 ∧ (3 * x - 1).Prime ∧ (3 * x + 1).Prime ∧ (x * (m-x) - 1).Prime)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 1004) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 1004 + (n - 1004) = n by omega] at h
  exact ⟨_, h⟩

-- The maximum of the least admissible witnesses is attained at 1405.
private theorem sharpBound (x : ℕ) (h : 0 < x) (hu : x < 190) :
    ¬ ((3 * x - 1).Prime ∧ (3 * x + 1).Prime ∧ (x * (1405-x) - 1).Prime) := by
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have none : (List.range 190).all (fun x => decide (x = 0 ∨ ¬ ((3 * x - 1).Prime ∧ (3 * x + 1).Prime ∧ (x * (1405-x) - 1).Prime))) = true := by
    decide +kernel
  have no := List.all_eq_true.mp none x (List.mem_range.mpr hu)
  exact (of_decide_eq_true no).resolve_left (by omega)

theorem OMA.solution : OMA.R_oeis_a220431_R1_H2_R1.H1 := by
  intro n _ lo hi
  obtain ⟨x, hx, hmax, hp⟩ := smallWitness n lo hi
  exact ⟨x, n-x, hx, by omega, by omega, hp⟩
