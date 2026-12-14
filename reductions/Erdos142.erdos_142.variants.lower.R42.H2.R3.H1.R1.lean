import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3

/-! Partial summation reduces reciprocal mass bounds to weighted extremal counts. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1

open Erdos142
open scoped BigOperators

/-- Summability of the extremal counts against the discrete derivative of the reciprocal. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 →
    Summable (fun n : ℕ => (r k (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2)))

/-- Finite partial summation with an arbitrary majorant of the positive prefix counts.
The endpoint contribution is at most one. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (b : ℕ → ℕ),
    (∀ m, (S ∩ Finset.Icc 1 m).card ≤ b m) →
    ∃ N : ℕ, (∑ x ∈ S, (x : ℝ)⁻¹) ≤
      1 + ∑ n ∈ Finset.range N, (b (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3.H1 := by
  intro hs hp k hk he
  let f := fun n : ℕ => (r k (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2))
  refine ⟨1 + ∑' n, f n, fun S hS => ?_⟩
  obtain ⟨N, hN⟩ := hp S (r k) (fun m =>
    OMA.R_Erdos142_erdos_142_variants_lower_R42.card_le_r Finset.inter_subset_right
      (fun T hT hAP => hS T (fun x hx => (Finset.mem_inter.mp (hT hx)).1) hAP))
  apply hN.trans
  apply add_le_add_right
  exact (hs k hk he).sum_le_tsum _ (fun n _ => by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1
