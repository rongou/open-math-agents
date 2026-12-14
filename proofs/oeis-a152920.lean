import OMAStatements.S_oeis_a152920

open Finset Polynomial OMA.S_oeis_a152920

lemma s (p n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), ((p + k).choose p : ℚ) * (2 ^ k * (((n : ℚ) + 1) - (k : ℚ) / 2))
      = ((n : ℚ) + p + 2) * ∑ i ∈ range (n + 1), ((p + i).choose p : ℚ) * 2 ^ i := by
  induction n with
  | zero =>
    have h1 : (p + 1).choose p = p + 1 := Nat.choose_succ_self_right p
    simp only [zero_add, sum_range_succ, sum_range_zero, add_zero, Nat.choose_self, h1]
    push_cast
    ring
  | succ n ih =>
    have h : ((p + (n + 1)).choose p : ℚ) * ((p : ℚ) + ((n : ℚ) + 2))
        = ((p + (n + 2)).choose p : ℚ) * ((n : ℚ) + 2) := by
      have h := Nat.choose_mul_succ_eq (p + (n + 1)) p
      rw [show p + (n + 1) + 1 - p = n + 2 by omega, show p + (n + 1) + 1 = p + (n + 2) by ring] at h
      exact_mod_cast h
    have eT : ∑ i ∈ range (n + 1 + 1), ((p + i).choose p : ℚ) * 2 ^ i
        = ∑ i ∈ range (n + 1), ((p + i).choose p : ℚ) * 2 ^ i + ((p + (n + 1)).choose p : ℚ) * 2 ^ (n + 1) :=
      sum_range_succ _ _
    have eS : ∑ k ∈ range (n + 1 + 1 + 1),
          ((p + k).choose p : ℚ) * (2 ^ k * ((((n + 1 : ℕ) : ℚ) + 1) - (k : ℚ) / 2))
        = ∑ k ∈ range (n + 1 + 1),
            ((p + k).choose p : ℚ) * (2 ^ k * ((((n + 1 : ℕ) : ℚ) + 1) - (k : ℚ) / 2))
          + ((p + (n + 1 + 1)).choose p : ℚ)
            * (2 ^ (n + 1 + 1) * ((((n + 1 : ℕ) : ℚ) + 1) - ((n + 1 + 1 : ℕ) : ℚ) / 2)) :=
      sum_range_succ _ _
    have hs : ∑ k ∈ range (n + 1 + 1),
          ((p + k).choose p : ℚ) * (2 ^ k * ((((n + 1 : ℕ) : ℚ) + 1) - (k : ℚ) / 2))
        = ∑ k ∈ range (n + 1 + 1), ((p + k).choose p : ℚ) * (2 ^ k * (((n : ℚ) + 1) - (k : ℚ) / 2))
          + ∑ k ∈ range (n + 1 + 1), ((p + k).choose p : ℚ) * 2 ^ k := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      push_cast
      ring
    rw [eS, hs, ih, eT]
    push_cast
    linear_combination (-(2 : ℚ) ^ (n + 1)) * h

theorem OMA.solution : type_of% @OMA.S_oeis_a152920.main := by
  intro n p
  have r : rectangular n p = ∑ i ∈ range (n + 1), ((p + i).choose p : ℚ) * 2 ^ i := by
    rw [rectangular, finsetSum_coeff, show n + p + 1 = p + (n + 1) by ring, sum_range_add,
      sum_eq_zero fun j hj => by simp [coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (mem_range.1 hj)]]
    simp [coeff_X_add_C_pow, mul_comm]
  rw [r, weighted, div_eq_iff (by positivity)]
  simp only [triangle]
  push_cast
  rw [s]
  ring
