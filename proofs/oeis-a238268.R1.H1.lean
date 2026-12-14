import OMAReductions.R_oeis_a238268_R1

open OMA.S_oeis_a238268

lemma pp_of (m : ℕ) (h : m.Prime ∨ (2 ∣ m ∧ (m / 2).Prime)) : PP m := by
  rcases h with h | ⟨h2, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨m / 2, h, (Nat.mul_div_cancel' h2).symm⟩

set_option maxHeartbeats 10000000 in
lemma check : ∀ n < 301, 4 ≤ n → ∃ a < n + 1,
    (a.Prime ∨ (2 ∣ a ∧ (a / 2).Prime)) ∧ ((n - a).Prime ∨ (2 ∣ (n - a) ∧ ((n - a) / 2).Prime)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a238268_R1.H1 := by
  intro n hn h4
  obtain ⟨a, ha, h1, h2⟩ := check n (by omega) h4
  exact ⟨a, n - a, pp_of a h1, pp_of _ h2, by omega⟩
