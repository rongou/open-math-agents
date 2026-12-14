import OMAStatements.S_oeis_a262669

namespace OMA.R_oeis_a262669_R2

open Finset OMA.S_oeis_a262669

/-- Finite certificate. During each update the gained long intervals cover the lost ones. -/
def H1 : Prop :=
  let long (n : ℕ) := (adjPairs n).filter fun p => avg n < p.2 - p.1
  ∀ q : ℕ, 1 ≤ q → q < 10^53 →
    ((long (q-1)) \ (long q)).card ≤ ((long q) \ (long (q-1))).card

/-- The strict large-order estimate leaves a positive margin at every step. -/
def H2 : Prop := ∀ q : ℕ, 10^53 ≤ q → a (q-1) < a q

/-- Finite upper certificate. Charging ties as long gives a sufficient integer bound. -/
def H3 : Prop := ∀ q : ℕ, 245 < q → q < 20000 →
  3 * (a q + e q) ≤ a q + e q + c q

/-- Uniform upper bound for the same charged count. -/
def H4 : Prop := ∀ q : ℕ, 20000 ≤ q →
  3 * (a q + e q) ≤ a q + e q + c q

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a262669.main := by
  intro finiteGrowth largeGrowth finiteSize largeSize
  dsimp only [H1] at finiteGrowth
  dsimp only [H2] at largeGrowth
  dsimp only [H3] at finiteSize
  dsimp only [H4] at largeSize
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    by_cases h : n+1 < 10^53
    · let X := (adjPairs n).filter fun p => avg n < p.2-p.1
      let Y := (adjPairs (n+1)).filter fun p => avg (n+1) < p.2-p.1
      have hz := finiteGrowth (n+1) (by omega) h
      simp only [Nat.add_sub_cancel] at hz
      change (X \ Y).card ≤ (Y \ X).card at hz
      have hx := card_sdiff_add_card_inter X Y
      have hy := card_sdiff_add_card_inter Y X
      rw [inter_comm Y X] at hy
      change X.card ≤ Y.card
      omega
    · have hs := largeGrowth (n+1) (by omega)
      simpa using hs.le
  · intro n hn
    by_cases h : n < 20000
    · have hs := finiteSize n hn h
      omega
    · have hs := largeSize n (by omega)
      omega
end OMA.R_oeis_a262669_R2
