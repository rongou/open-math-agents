import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1

open Filter Erdos142

/-- Supersaturation for three-term progressions at logarithmic density.
An endpoint pair is counted via its first and middle terms. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) →
    ε < (j : ℝ) * ((A.card : ℝ) / 4 ^ j) →
    4 ^ (2 * j) <
      2 ^ ((Nat.log2 (j + 1)) ^ 100) *
        ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card

/-- Extremal upper bound for the number of nonconstant three-term progressions
inside a set avoiding a fixed longer progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) →
    (A : Set ℕ).IsAPOfLengthFree k →
    2 ^ ((Nat.log2 (j + 1)) ^ 100) *
        ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card ≤
      4 ^ (2 * j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2.H1 := by
  intro hl hu k hk ε hε
  filter_upwards [hl ε hε, hu k hk] with j lower upper
  intro A hA hf hd
  exact ((lower A hA hd).not_ge (upper A hA hf)).elim

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1
