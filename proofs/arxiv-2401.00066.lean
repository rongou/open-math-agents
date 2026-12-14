import OMAStatements.S_arxiv_2401_00066

open Finset

private theorem stirling_sum (e n : ℕ) :
    (∑ k ∈ range (n + 1), e ^ k * Nat.stirlingFirst (n + 1) (k + 1)) =
      (e + 1).ascFactorial n := by
  induction n with
  | zero => simp [Nat.stirlingFirst_self]
  | succ n ih =>
    change (∑ k ∈ range (n + 1 + 1), e ^ k * Nat.stirlingFirst (n + 1 + 1) (k + 1)) =
      (e + 1).ascFactorial (n + 1)
    have h₁ :
        (∑ k ∈ range (n + 1 + 1), e ^ k * Nat.stirlingFirst (n + 1) (k + 1)) =
        (e + 1).ascFactorial n := by
      rw [sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (n+1)), mul_zero, add_zero, ih]
    have h₂ :
        (∑ k ∈ range (n + 1 + 1), e ^ k * Nat.stirlingFirst (n + 1) k) =
          e * (e + 1).ascFactorial n := by
      rw [sum_range_succ']
      simp only [Nat.stirlingFirst_succ_zero, mul_zero, add_zero]
      rw [← ih, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [pow_succ]
      ring
    calc
      _ = (∑ k ∈ range (n + 1 + 1),
          ((n + 1) * (e ^ k * Nat.stirlingFirst (n + 1) (k + 1)) +
          e ^ k * Nat.stirlingFirst (n + 1) k)) := by
            apply sum_congr rfl
            intro k hk
            rw [Nat.stirlingFirst_succ_succ]
            ring
      _ = (n + 1) * (e + 1).ascFactorial n + e * (e + 1).ascFactorial n := by
        rw [sum_add_distrib, ← mul_sum, h₁, h₂]
      _ = _ := by rw [Nat.ascFactorial_succ]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066.main := by
  intro b e hb he
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = n + 1 := ⟨b - 1, by omega⟩
  rw [stirling_sum, Nat.ascFactorial_eq_factorial_mul_choose]
  have h : n + 1 + e - 1 = e + n := by omega
  rw [h, Nat.add_sub_cancel, Nat.choose_symm_add]
