import OMAStatements.S_mo_123703

-- Idea: G n lists every list of positive parts with sum at most n (structural recursion on n),
-- so every partition of n is in G n and a single kernel decide checks all n in 9..12 at once.


def G : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [] :: (G n).flatMap fun t => (List.range' 1 (n + 1 - t.sum)).map (· :: t)

theorem C l (h : ∀ x ∈ l, 0 < x) : ∀ n, l.sum ≤ n → l ∈ G n := by
  induction l <;> rintro (_|n) s <;> simp_all [G]
  exact ⟨by apply_assumption; omega, by omega⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_123703.main := by
  rintro n hn l ⟨a, b, c⟩
  have := C l a n c.le
  revert a b c
  revert n l
  decide +kernel
