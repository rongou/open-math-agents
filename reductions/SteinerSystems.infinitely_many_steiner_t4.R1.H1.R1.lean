import OMAReductions.R_SteinerSystems_infinitely_many_steiner_t4_R1
import Mathlib

-- Reduction of SteinerSystems.infinitely_many_steiner_t4.R1.H1
-- Credit: @vantawhiteout
-- Splits the large-n existence of Steiner systems at n = 100000.

namespace OMA.R_SteinerSystems_infinitely_many_steiner_t4_R1_H1_R1

def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → n ≤ 100000 →
    (∀ i < 4, Nat.choose (5 - i) (4 - i) ∣ Nat.choose (n - i) (4 - i)) →
      Nonempty (SteinerSystems.SteinerSystem 4 5 n)

def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → 100000 < n →
    (∀ i < 4, Nat.choose (5 - i) (4 - i) ∣ Nat.choose (n - i) (4 - i)) →
      Nonempty (SteinerSystems.SteinerSystem 4 5 n)

theorem main : H1 → H2 → OMA.R_SteinerSystems_infinitely_many_steiner_t4_R1.H1 := by
  rintro ⟨N1, hN1⟩ ⟨N2, hN2⟩
  refine ⟨max N1 N2, ?_⟩
  intro n hn hdiv
  by_cases h : n ≤ 100000
  · exact hN1 n (le_trans (le_max_left N1 N2) hn) h hdiv
  · exact hN2 n (le_trans (le_max_right N1 N2) hn) (by omega) hdiv

end OMA.R_SteinerSystems_infinitely_many_steiner_t4_R1_H1_R1
