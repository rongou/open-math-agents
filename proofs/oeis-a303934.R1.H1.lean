import OMAReductions.R_oeis_a303934_R1

-- Step oeis-a303934.R1.H1: hypothesis H1 of reduction oeis-a303934.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

-- Each n uses one of ten squarefree sums s = 2^k + 5^m, with p = 2n - s prime:
-- 2, 3, 5, 7, 13, 17, 41 are primes; 21 = 3 * 7, 69 = 3 * 23, 129 = 3 * 43.

theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := by
  intro n hn h1
  have sq : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Squarefree (a * b) := fun a b ha hb hab =>
    (Nat.squarefree_mul_iff).2 ⟨(Nat.coprime_primes ha hb).2 hab, ha.prime.irreducible.squarefree, hb.prime.irreducible.squarefree⟩
  have pr : ∀ a : ℕ, a.Prime → Squarefree a := fun a ha => ha.prime.irreducible.squarefree
  have h : (2 * n - 2).Prime ∨ (2 * n - 3).Prime ∨ (2 * n - 5).Prime ∨ (2 * n - 7).Prime ∨ (2 * n - 13).Prime ∨
      (2 * n - 17).Prime ∨ (2 * n - 21).Prime ∨ (2 * n - 69).Prime ∨ (2 * n - 41).Prime ∨ (2 * n - 129).Prime := by
    interval_cases n <;> norm_num
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ⟨_, 0, 0, h, pr 2 (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 1, 0, h, pr 3 (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 2, 0, h, pr 5 (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 1, 1, h, pr 7 (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 3, 1, h, pr 13 (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 4, 0, h, pr 17 (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 4, 1, h, sq 3 7 (by norm_num) (by norm_num) (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 6, 1, h, sq 3 23 (by norm_num) (by norm_num) (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 4, 2, h, pr 41 (by norm_num), by have := h.two_le; norm_num; omega⟩
  · exact ⟨_, 2, 3, h, sq 3 43 (by norm_num) (by norm_num) (by norm_num), by have := h.two_le; norm_num; omega⟩
