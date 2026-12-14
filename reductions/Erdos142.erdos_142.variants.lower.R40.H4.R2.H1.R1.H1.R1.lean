import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1

open Filter

/-- A local Roth threshold. The Kelley–Meka bound allows the logarithm of
the interval length to grow as the twentieth power of the logarithm of j. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∃ (M : ℕ) (δ : ℝ), M ≤ 4 ^ j ∧
      M ^ 6 ≤ 2 ^ ((Nat.log2 (j + 1)) ^ 100) ∧
      100 ≤ δ * M ∧ (j : ℝ) * (8 * δ) ≤ ε ∧
      ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → δ * M < B.card →
        ∃ x ∈ B, ∃ y ∈ B, x < y ∧ 2 * y - x ∈ B

/-- Finite Varnavides averaging over length M progressions, with a
polynomial loss for multiplicities and for discarding sparse samples. -/
def H2 : Prop :=
  ∀ (M N : ℕ) (δ : ℝ), M ≤ N → 100 ≤ δ * M →
    (∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → δ * M < B.card →
      ∃ x ∈ B, ∃ y ∈ B, x < y ∧ 2 * y - x ∈ B) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → 8 * δ < (A.card : ℝ) / N →
      N ^ 2 < M ^ 6 *
        ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1.H1 := by
  intro hRoth hCount ε hε
  filter_upwards [hRoth ε hε] with j hj
  obtain ⟨M, δ, hMN, hcost, hsize, hscale, hlocal⟩ := hj
  intro A hA hd
  have hden : 8 * δ < (A.card : ℝ) / 4 ^ j := by
    by_contra! h
    exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j)) hscale)) hd
  have hc := hCount M (4 ^ j) δ hMN hsize hlocal A hA (by exact_mod_cast hden)
  rw [Nat.mul_comm 2 j, pow_mul]
  exact lt_of_lt_of_le hc (Nat.mul_le_mul_right _ hcost)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1
