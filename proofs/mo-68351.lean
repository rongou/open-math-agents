import OMAStatements.S_mo_68351

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-68351.lean#L7-L19 (via LTS Wiki)
-- Each integer in this interval of length 2 × 43 has a divisor between 2 and 43.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68351.main) := by
  intro h
  have c : ∀ i : ℕ, i < 86 → ∃ p : ℕ, p < 44 ∧ 2 ≤ p ∧ (14478292443584 + i) % p = 0 := by
    decide +kernel
  obtain ⟨i, u, v⟩ := h 43 (by decide) 14478292443584 (by decide)
  obtain ⟨p, hp, p2, m⟩ := c i u
  have := Nat.minFac_le_of_dvd p2 (Nat.dvd_of_mod_eq_zero m)
  omega
