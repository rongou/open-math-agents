import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1

open Filter

/-- Quantitative extremal estimate on one dyadic interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 5 ≤ 1 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ j : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) → (S : Set ℕ).IsAPOfLengthFree k →
      (j : ℝ) * S.card ≤ δ * (2 : ℝ) ^ j

/-- Dyadic counting estimates transfer to harmonic mass on square windows. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) [DecidablePred (· ∈ A)],
    (∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
      (j : ℝ) * ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)).card ≤
        δ * (2 : ℝ) ^ j) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (∑ x ∈ Finset.Icc X (X ^ 2), A.indicator (fun t : ℕ => (t : ℝ)⁻¹) x) ≤ ε

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3.H2 := by
  classical
  intro extremal transfer k hk hmod A hA
  apply transfer A
  intro δ hδ
  filter_upwards [extremal k hk hmod δ hδ] with j hj
  apply hj _ (Finset.filter_subset _ _)
  exact fun P hP hlen => hA P (fun x hx => (Finset.mem_filter.mp (hP hx)).2) hlen

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1
