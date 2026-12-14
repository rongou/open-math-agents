import OMAStatements.S_oeis_a000232

-- First proof: @SSmurf (#41926). Lean statement: @luciusacarr (#36126).
open OMA.S_oeis_a000232 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000232.main := by
  intro h n p
  -- Taking differences switches the parity of the whole tail just once.
  have q (m k : ℕ) (b : 1 ≤ k) : Odd (T m k) ↔ (k = 1 ↔ m ≠ 0) := by
    induction m generalizing k with
    | zero =>
      by_cases c : k = 1
      · subst k
        simp [T, Nat.nth_prime_zero_eq_two]
      · have d := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < k - 1 by omega)
        rw [Nat.nth_prime_zero_eq_two] at d
        have e := (Nat.prime_nth_prime (k - 1)).odd_of_ne_two (ne_of_gt d)
        simpa [c, T] using e
    | succ m f =>
      rw [T, odd_abs, Int.odd_sub, ← Int.not_odd_iff_even, f (k+1) (by omega), f k b]
      simp only [show k + 1 ≠ 1 by omega, false_iff]
      tauto
  have g := (q n 1 le_rfl).2 (by simp [show n ≠ 0 by omega])
  have i : T n 1 ≤ 2 := by
    by_contra! j
    have k : 1 ∈ {k : ℕ | 1 ≤ k ∧ 2 < T n k} := ⟨le_rfl, j⟩
    have l := Nat.sInf_le k
    have m := h n p
    unfold a at m
    omega
  have o : 0 ≤ T n 1 := by
    cases n with
    | zero => omega
    | succ n => exact abs_nonneg _
  obtain ⟨c, o⟩ := g
  omega

