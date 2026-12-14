import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1

open Erdos142 Filter Real

/-- A triple-rich set admits a dense interval model of growing size.
The last clause records progression lifting from the model. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A.card ≤ N →
    (N : ℝ) ^ 2 / exp ((log (log N)) ^ 16) <
      ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card →
    ∃ (M : ℕ) (B : Finset ℕ), N ≤ M * M ∧ B ⊆ Finset.Icc 1 M ∧
      (M : ℝ) / exp ((log (log M)) ^ 17) < B.card ∧
      ∀ k : ℕ, 4 ≤ k → (A : Set ℕ).IsAPOfLengthFree k →
        (B : Set ℕ).IsAPOfLengthFree k

/-- Quantitative interval extremal estimate at the model density. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) →
    ∀ᶠ M : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M →
      (B : Set ℕ).IsAPOfLengthFree k →
      (B.card : ℝ) ≤ (M : ℝ) / exp ((log (log M)) ^ 17)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3.H2 := by
  intro model interval k hk hmod
  obtain ⟨L, hL⟩ := eventually_atTop.1 (interval k hk hmod)
  filter_upwards [model, eventually_ge_atTop (L * L)] with N hmodel hN
  intro A hA hfree
  apply le_of_not_gt
  intro hrich
  obtain ⟨M, B, hM, hB, hdense, hlift⟩ := hmodel A hA hrich
  have hLM : L ≤ M := by
    by_contra! h
    exact (Nat.mul_self_lt_mul_self h).not_ge (hN.trans hM)
  exact hdense.not_ge (hL M hLM B hB (hlift k hk hfree))

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1
