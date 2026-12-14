import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1

open Filter

/-- Supersaturation on a cycle. Above inverse-logarithmic density,
the number of ordered progressions exceeds the order of the group. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 5 ≤ 1 → ∀ η : ℝ, 0 < η →
    ∀ᶠ j : ℕ in atTop, ∀ T : Finset (Fin (4 * 2 ^ j)),
      η * (4 * (2 : ℝ) ^ j) < (j : ℝ) * T.card →
      ∃ P : Finset (Fin (4 * 2 ^ j) × Fin (4 * 2 ^ j)),
        4 * 2 ^ j < P.card ∧ ∀ p ∈ P, ∀ i : Fin k,
          (p.1 + i.val • p.2) ∈ T

/-- Rectification in a quarter-cycle preserves cardinality and leaves
at most one constant progression for each possible starting point. -/
def H2 : Prop :=
  ∀ k j : ℕ, 4 ≤ k → ∀ S : Finset ℕ,
    S ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) → (S : Set ℕ).IsAPOfLengthFree k →
    ∃ T : Finset (Fin (4 * 2 ^ j)), T.card = S.card ∧
      ∀ P : Finset (Fin (4 * 2 ^ j) × Fin (4 * 2 ^ j)),
        (∀ p ∈ P, ∀ i : Fin k, (p.1 + i.val • p.2) ∈ T) →
        P.card ≤ 4 * 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1.H1 := by
  intro count rectify k hk hmod δ hδ
  filter_upwards [count k hk hmod (δ / 4) (by positivity)] with j hj
  intro S hS hfree
  obtain ⟨T, hcard, hbound⟩ := rectify k j hk S hS hfree
  by_contra! h
  obtain ⟨P, hlarge, hprog⟩ := hj T (by rw [hcard]; linarith only [h])
  exact (Nat.not_lt_of_ge (hbound P hprog)) hlarge

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1
