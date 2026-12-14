-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ b : ℕ, b % 24 = 13 →
    ∃ u s : ℕ, (u % 96 = 17 ∨ u % 96 = 49 ∨ u % 384 = 325) ∧
      s ≤ 5 ∧ collatzStep^[s] u = b

def H2 : Prop :=
  ∀ u : ℕ, (u % 96 = 17 ∨ u % 96 = 49 ∨ u % 384 = 325) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      X ≤ d * ((Finset.range X).filter
        (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = u)).card

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2.H2 := by
  intro h1 h2 b hb
  rcases h1 b hb with ⟨u, s, hu, _, hreach⟩
  rcases h2 u hu with ⟨d, N, hd, hden⟩
  refine ⟨d, N, hd, fun X hX => ?_⟩
  have hsub :
      (Finset.range X).filter (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = u) ⊆
        (Finset.range X).filter (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = b) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkX, t, ht⟩
    refine Finset.mem_filter.mpr ⟨hkX, s + t, ?_⟩
    rw [Function.iterate_add_apply, ht, hreach]
  exact le_trans (hden X hX) (Nat.mul_le_mul_left d (Finset.card_le_card hsub))

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1
