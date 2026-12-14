import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3

/-! Reciprocal sums from extremal densities at doubly exponential scales. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R1

open Erdos142

/-- Condensed extremal densities at the doubly exponential scales. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ j *
      ((r k (2 ^ (2 ^ j)) : ℝ) / (2 : ℝ) ^ (2 ^ j : ℕ)))

/-- On [M,M²), tile each dyadic shell by intervals of length M.
Each shell contributes at most r k M / M to the reciprocal sum. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k →
    ∃ n : ℕ, ∑ x ∈ S, (x : ℝ)⁻¹ ≤ 1 + ∑ j ∈ Finset.range n,
      (2 : ℝ) ^ j * ((r k (2 ^ (2 ^ j)) : ℝ) / (2 : ℝ) ^ (2 ^ j : ℕ))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3.H1 := by
  intro hd hb k hk ho A hA
  let d := fun j : ℕ ↦ (2 : ℝ) ^ j *
    ((r k (2 ^ (2 ^ j)) : ℝ) / (2 : ℝ) ^ (2 ^ j : ℕ))
  have hs : Summable d := hd k hk ho
  refine ⟨1 + ∑' j, d j, fun S hS ↦ ?_⟩
  obtain ⟨n, hn⟩ := hb k hk S (fun t ht hap ↦ hA t (ht.trans hS) hap)
  exact hn.trans (add_le_add_right (hs.sum_le_tsum (Finset.range n)
    (fun j _ ↦ by dsimp [d]; positivity)) 1)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R1
