import OMAStatements.S_oeis_a264155

open OMA.S_oeis_a264155

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264155.main) := by
  intro h
  obtain ⟨a, ha⟩ := h.1 2 (by norm_num)
  obtain ⟨_, hl⟩ := ha.1
  have h2 := hl.1.2
  have h1 : (1 : ℕ) ∈ {k : ℕ | 0 < k ∧ (∑ d ∈ a.divisors, d) ^ k ∣ a} := by
    refine ⟨by norm_num, ?_⟩
    rw [pow_one]
    exact dvd_trans (dvd_pow_self _ two_ne_zero) h2
  have := hl.2 h1
  omega
