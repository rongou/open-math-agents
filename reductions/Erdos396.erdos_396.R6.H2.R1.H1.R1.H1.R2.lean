import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2

open Finset Nat
open scoped Classical

/-- Positive density of smooth integers coprime to a fixed modulus in the lower half interval. -/
def H1 : Prop :=
  ∀ M s : ℕ, 0 < M → 2 ≤ s → ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ T ≥ B,
    c * T ≤ (((range (T / 2)).filter fun n =>
      n.Coprime M ∧ n ∈ smoothNumbers (nthRoot s T + 1)).card : ℝ)

/-- A bounded multiplier sends each unit residue to the desired residue.
At most M inputs can give the same translated value, one per multiplier. -/
def H2 : Prop :=
  ∀ M k s : ℕ, 0 < M → 2 ≤ s → ∃ B : ℕ, ∀ T ≥ B, ∀ i ≤ k, ∀ A : Finset ℕ,
    (∀ n ∈ A, n < T / 2 ∧ n.Coprime M ∧ n ∈ smoothNumbers (nthRoot s T + 1)) →
    A.card ≤ M * ((range T).filter fun t =>
      M * (t + 1) - 1 - i ∈ smoothNumbers (nthRoot s T + 1)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1.H1 := by
  classical
  intro density transfer M k s hM hs
  obtain ⟨c, hc, B, hB⟩ := density M s hM hs
  obtain ⟨D, hD⟩ := transfer M k s hM hs
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨c / M, div_pos hc hMr, max B D, fun T hT i hi => ?_⟩
  let A := (range (T / 2)).filter fun n =>
    n.Coprime M ∧ n ∈ smoothNumbers (nthRoot s T + 1)
  have hd : c * T ≤ (A.card : ℝ) := hB T (by omega)
  have ht := hD T (by omega) i hi A (by
    intro n hn
    obtain ⟨hr, hp⟩ := mem_filter.mp hn
    exact ⟨mem_range.mp hr, hp⟩)
  simp only [mem_smoothNumbers', Nat.lt_succ_iff] at ht
  rw [div_mul_eq_mul_div, div_le_iff₀ hMr, mul_comm _ (M : ℝ)]
  exact hd.trans (by exact_mod_cast ht)

end OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2
