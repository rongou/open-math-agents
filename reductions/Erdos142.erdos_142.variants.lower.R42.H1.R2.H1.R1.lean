import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

/-- A logarithm-squared saving for finite progression-free sets at dyadic scales. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ j : ℕ,
    (r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2

/-- Dyadic counting bounds with a square-summable density imply finite reciprocal mass. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (C : ℝ),
    (∀ (j : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2 ^ j) → (S : Set ℕ) ⊆ A →
      (S.card : ℝ) ≤ C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) →
    Summable (A.indicator (fun x : ℕ => (x : ℝ)⁻¹))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2.H1 := by
  intro hfinite hsum k hk hodd A hA
  obtain ⟨C, hC⟩ := hfinite k hk hodd
  apply hsum A C
  intro j S hI hsub
  have hf : (S : Set ℕ).IsAPOfLengthFree k := fun T hT => hA T (hT.trans hsub)
  have hc := card_le_r hI hf
  exact le_trans (by exact_mod_cast hc) (hC j)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1
