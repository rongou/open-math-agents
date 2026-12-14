import OMAStatements.S_oeis_a005251
open OMA.S_oeis_a005251
-- Golfed: (-1)^n * b n satisfies the same recurrence as a and c, is positive and increasing.
theorem k : ∀ n, a (n+1) + (-1)^n * b n = 2 * c (n+1) ∧ 0 < (-1)^n * b n ∧ (-1)^n * b n ≤ (-1)^(n+1) * b (n+1)
  | 0 | 1 | 2 => by decide
  | n+3 => by
    have := k n
    have := k (n+1)
    have := k (n+2)
    simp only [a, b, c, pow_succ] at *
    refine ⟨?_, ?_, ?_⟩ <;> linarith
theorem OMA.solution : type_of% @OMA.S_oeis_a005251.main := fun n => by
  obtain ⟨h, g, -⟩ := k n
  rwa [← abs_of_pos g, abs_mul, abs_neg_one_pow, one_mul] at h

