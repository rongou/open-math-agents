import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2

open Filter Real
open scoped Pointwise

/-- Many triples give large additive energy and hence a large subset with
small doubling by the Balog–Szemerédi–Gowers theorem. -/
def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∀ t : ℝ, 2 ≤ t →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (N : ℝ)^2 / t < (((A ×ˢ Finset.Icc 1 N).filter fun p =>
        p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ) →
      ∃ B ⊆ A, (N : ℝ) / t^C ≤ (B.card : ℝ) ∧
        ((B + B).card : ℝ) ≤ t^C * B.card

/-- Progression forcing in large integer sets of controlled doubling. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∀ C : ℕ, 1 ≤ C →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      let t := exp (log (N : ℝ) ^ γ)
      ∀ B : Finset ℕ, (N : ℝ) / t^C ≤ (B.card : ℝ) →
        ((B + B).card : ℝ) ≤ t^C * B.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2.H2 := by
  intro extract force k hk hdiv
  obtain ⟨C, hC, he⟩ := extract
  obtain ⟨γ, hγ, hf⟩ := force k hk hdiv C hC
  refine ⟨γ, hγ, ?_⟩
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hf, hl] with N hforce hlog
  intro A hA hfree
  by_contra! hmany
  have ht : 2 ≤ exp (log (N : ℝ) ^ γ) := by
    have hu : 1 ≤ log (N : ℝ) ^ γ := Real.one_le_rpow hlog hγ.le
    linarith [Real.add_one_le_exp (log (N : ℝ) ^ γ)]
  obtain ⟨B, hBA, hsize, hdbl⟩ := he N _ ht A hA hmany
  obtain ⟨a, d, hd, hi⟩ := hforce B hsize hdbl
  exact hfree ⟨a, d, hd, fun i hik => hBA (hi i hik)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2
