import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1

open Filter Real

/-- A quantitative density threshold for progressions of fixed length. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ A.card * (log (N : ℝ)) ^ 4 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Pigeonholing the product palette yields a class of inverse fourth-log density. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    ∀ c : ℕ → Fin ⌈8 * log (N : ℝ)⌉₊ × Fin ⌈2 * log (N : ℝ) ^ (1 + (1 : ℝ))⌉₊,
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (N : ℝ) ≤ A.card * (log (N : ℝ)) ^ 4 ∧
        ∀ x ∈ A, ∀ y ∈ A, c x = c y

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2.H2 := by
  intro density palette
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk
  filter_upwards [density k hk, palette] with N hN hpalette
  intro c
  obtain ⟨A, hA, hsize, hmono⟩ := hpalette c
  obtain ⟨a, d, hd, hprog⟩ := hN A hA hsize
  have ha : a ∈ A := by simpa using hprog 0 hk
  exact ⟨a, d, hd, fun i hi => ⟨hA (hprog i hi), hmono _ (hprog i hi) _ ha⟩⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1
