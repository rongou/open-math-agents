import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1

open Finset
open scoped Classical

/-- Discard an initial segment and bound the remaining residue classes prime by prime. -/
def H1 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let x := M * T
  let P := (range (x + 1)).filter (fun p => Nat.Prime p ∧ x < 100 * p ^ 2 ∧ p ^ 4 ≤ x ^ 3)
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ p ^ 4 ≤ (n t) ^ 3
  ((range T).filter E).card ≤ T / 100 + ∑ p ∈ P, (T / p + 1)

/-- The reciprocal-prime sum on a fixed power interval, including rounding costs. -/
def H2 : Prop := ∀ M : ℕ, 0 < M → ∃ N : ℕ, ∀ T ≥ N,
  let x := M * T
  let P := (range (x + 1)).filter (fun p => Nat.Prime p ∧ x < 100 * p ^ 2 ∧ p ^ 4 ≤ x ^ 3)
  100 * (∑ p ∈ P, (T / p + 1)) ≤ 43 * T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2.H1 := by
  intro hf hp k M hM
  obtain ⟨A, ha⟩ := hf k M hM
  obtain ⟨B, hb⟩ := hp M (by omega)
  refine ⟨max A B, fun T ht => ?_⟩
  have h := ha T (by omega)
  have g := hb T (by omega)
  dsimp only at h g ⊢
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1
