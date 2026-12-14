import OMAReductions.R_oeis_a220455_R1_H2_R1

-- Step oeis-a220455.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a220455.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 7 < n → 1007 < n → n ≤ 1507 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime

-- The least witness is at most 323 on this whole interval. The bound is sharp.
private theorem smallWitness (n : ℕ) (lo : 1008 ≤ n) (hi : n ≤ 1507) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 323 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * (n-x) + 1).Prime := by
  let codes : List ℕ := [
    35, 3, 3, 5, 7, 23, 3, 3, 3, 75, 3, 5, 5, 7, 15, 3,
    15, 3, 5, 7, 3, 13, 3, 27, 5, 55, 23, 5, 3, 5, 3, 3,
    33, 3, 55, 15, 3, 7, 15, 7, 3, 3, 15, 15, 27, 3, 13, 5,
    15, 27, 5, 3, 3, 27, 7, 3, 3, 3, 3, 65, 5, 3, 5, 7,
    27, 3, 3, 75, 5, 27, 3, 27, 13, 3, 5, 3, 13, 147, 7, 7,
    5, 7, 15, 3, 155, 13, 3, 3, 27, 27, 3, 3, 27, 13, 7, 23,
    3, 7, 3, 7, 33, 3, 7, 13, 5, 3, 13, 3, 3, 7, 3, 7,
    3, 3, 5, 33, 23, 3, 7, 35, 15, 13, 3, 5, 27, 3, 13, 3,
    5, 5, 13, 15, 3, 3, 15, 3, 7, 23, 5, 15, 3, 13, 3, 35,
    5, 13, 3, 7, 7, 15, 43, 27, 5, 3, 27, 3, 3, 15, 23, 5,
    3, 3, 15, 13, 77, 5, 3, 5, 3, 7, 5, 3, 33, 3, 7, 43,
    23, 5, 33, 5, 5, 13, 15, 3, 15, 33, 7, 7, 3, 7, 15, 3,
    7, 27, 5, 5, 3, 3, 3, 247, 33, 3, 3, 77, 5, 43, 23, 5,
    7, 15, 35, 3, 15, 3, 7, 3, 33, 3, 5, 75, 3, 5, 5, 3,
    27, 5, 15, 3, 7, 37, 3, 3, 117, 15, 7, 13, 5, 5, 3, 5,
    33, 3, 5, 3, 7, 155, 3, 15, 5, 37, 13, 3, 13, 3, 105, 3,
    7, 3, 5, 15, 3, 5, 3, 65, 5, 3, 27, 23, 3, 5, 23, 13,
    15, 3, 7, 3, 3, 13, 3, 5, 13, 3, 3, 7, 27, 3, 15, 3,
    3, 7, 35, 5, 27, 3, 7, 93, 15, 5, 13, 35, 15, 7, 15, 7,
    37, 23, 3, 3, 3, 5, 13, 23, 5, 7, 5, 13, 3, 3, 35, 7,
    3, 5, 3, 23, 15, 15, 5, 3, 15, 35, 3, 3, 33, 27, 7, 5,
    7, 3, 3, 5, 55, 5, 5, 3, 15, 3, 7, 27, 13, 27, 323, 33,
    13, 33, 27, 3, 3, 7, 3, 35, 3, 7, 147, 3, 225, 3, 5, 3,
    5, 5, 13, 27, 3, 3, 15, 5, 3, 3, 15, 15, 3, 3, 13, 3,
    7, 15, 23, 3, 7, 5, 5, 3, 27, 3, 7, 15, 7, 27, 3, 15,
    3, 35, 3, 55, 5, 3, 3, 23, 7, 15, 23, 23, 13, 15, 127, 3,
    3, 7, 3, 5, 13, 27, 3, 7, 37, 3, 7, 7, 3, 5, 43, 5,
    3, 3, 35, 3, 3, 5, 5, 7, 5, 3, 13, 3, 7, 13, 3, 3,
    3, 15, 3, 3, 5, 5, 15, 3, 5, 33, 3, 5, 13, 33, 3, 27,
    15, 3, 13, 15, 3, 27, 5, 5, 3, 27, 5, 15, 3, 3, 7, 5,
    5, 7, 3, 3, 27, 3, 5, 27, 23, 37, 3, 33, 5, 75, 75, 3,
    3, 3, 23, 7]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 500).all (fun i =>
      let m := 1008 + i
      let code := codes.getD i 0
      let x := code
      decide (0 < x ∧ x ≤ 323 ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * (m-x) + 1).Prime)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 1008) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 1008 + (n - 1008) = n by omega] at h
  exact ⟨_, h⟩

-- The maximum of the least admissible witnesses is attained at 1358.
private theorem sharpBound (x : ℕ) (h : 0 < x) (hu : x < 323) :
    ¬ ((3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * (1358-x) + 1).Prime) := by
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have none : (List.range 323).all (fun x => decide (x = 0 ∨ ¬ ((3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * (1358-x) + 1).Prime))) = true := by
    decide +kernel
  have no := List.all_eq_true.mp none x (List.mem_range.mpr hu)
  exact (of_decide_eq_true no).resolve_left (by omega)

theorem OMA.solution : OMA.R_oeis_a220455_R1_H2_R1.H1 := by
  intro n _ lo hi
  obtain ⟨x, hx, hmax, hp⟩ := smallWitness n lo hi
  exact ⟨x, n-x, hx, by omega, by omega, hp⟩
