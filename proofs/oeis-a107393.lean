import OMAStatements.S_oeis_a107393
open OMA.S_oeis_a107393
theorem OMA.solution : type_of% @OMA.S_oeis_a107393.main := fun g n hn => by
  unfold a
  split_ifs with hp h3 h2 <;> try decide
  intro
  have : n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 5 ∧ n ≠ 7 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hp
  rcases Nat.even_or_odd n with he | ⟨k, rfl⟩
  · exact h2 (g _ (by omega) he)
  obtain ⟨p, q, a, b, e⟩ := g (2 * k - 2) (by omega) ⟨k - 1, by omega⟩
  have := a.eq_two_or_odd
  have := b.eq_two_or_odd
  exact h3 ⟨3, p, q, Nat.prime_three, by decide, a, Nat.odd_iff.2 (by omega), b, Nat.odd_iff.2 (by omega), by omega⟩
