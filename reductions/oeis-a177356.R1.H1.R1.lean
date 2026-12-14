import OMAReductions.R_oeis_a177356_R1

-- Reduction oeis-a177356.R1.H1.R1 of step oeis-a177356.R1.H1
-- Credit: @bobcy2015

namespace OMA.R_oeis_a177356_R1_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ (n z0 : ℕ), 1 ≤ n → n ≤ 54 → 1 ≤ z0 → z0 ≤ n →
    ∃ m : ℕ, m ≤ 12176 ∧ rumorSeq 2 n z0 m = 0

def H2 : Prop :=
  ∀ (n z0 : ℕ), 54 < n → 1 ≤ z0 → z0 ≤ n →
    ∃ m : ℕ, rumorSeq 2 n z0 m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1.H1 := by
  intro h1 h2 n z0 hz hzn
  by_cases hn : n ≤ 54
  · obtain ⟨m, _, hm⟩ := h1 n z0 (by omega) hn (by omega) hzn
    exact ⟨m, hm⟩
  · exact h2 n z0 (by omega) (by omega) hzn

end OMA.R_oeis_a177356_R1_H1_R1
