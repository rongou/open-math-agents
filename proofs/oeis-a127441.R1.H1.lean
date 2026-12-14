import OMAReductions.R_oeis_a127441_R1

/-!
# Proof of `oeis-a127441.R1.H1`: integer square bound to real square-root prime gap

Given a prime `p > n` with `(p - n) ^ 2 ≤ n` in `ℕ`, casting to `ℝ` gives `((p - n : ℕ) : ℝ) ^ 2 ≤ n`,
hence `p - n ≤ Real.sqrt n` by `Real.le_sqrt_of_sq_le`, and therefore `(p : ℝ) ≤ n + Real.sqrt n`.
-/

theorem OMA.solution : OMA.R_oeis_a127441_R1.H1 := by
  intro h n hn
  obtain ⟨p, hp, hnp, hsq⟩ := h n hn
  refine ⟨p, hp, hnp, ?_⟩
  have := Real.le_sqrt_of_sq_le (show ((p - n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) by exact_mod_cast hsq)
  rw [Nat.cast_sub hnp.le] at this
  linarith

