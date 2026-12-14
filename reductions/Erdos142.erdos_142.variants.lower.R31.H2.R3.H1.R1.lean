import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1

open Erdos142 Filter
open scoped Topology

/- Density Hales–Jewett, with a nonempty set of variable coordinates. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
    ∀ A : Finset (Fin n → Fin k), δ * (k : ℝ) ^ n ≤ A.card →
      ∃ (S : Finset (Fin n)) (w : Fin n → Fin k), S.Nonempty ∧
        ∀ a : Fin k, (fun i => if i ∈ S then a else w i) ∈ A

/- Average the preimages of an extremal set under translated digit sums.
A line in a preimage gives a progression with common difference S.card. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
    ∀ᶠ j : ℕ in atTop, ε ≤ (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j →
      ∃ A : Finset (Fin n → Fin k), ε / 2 * (k : ℝ) ^ n ≤ A.card ∧
        ∀ (S : Finset (Fin n)) (w : Fin n → Fin k), S.Nonempty →
          ∃ a : Fin k, (fun i => if i ∈ S then a else w i) ∉ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3.H1 := by
  intro lines transfer k hk _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := lines k hk (ε / 2) (by positivity)
  filter_upwards [transfer k hk ε hε n] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_contra! hd
  obtain ⟨A, hA, hfree⟩ := hj hd
  obtain ⟨S, w, hS, hw⟩ := hn A hA
  obtain ⟨a, ha⟩ := hfree S w hS
  exact ha (hw a)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H1_R1
