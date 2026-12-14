import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1

/-! Separate the marginal prime-divisor count from its correlation with smooth prefixes. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- The marginal middle-range frequency is eventually at most nine twentieths. -/
def H1 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ p ^ 4 ≤ (n t) ^ 3
  20 * ((range T).filter E).card ≤ 9 * T

/-- Conditioning on a smooth prefix inflates the marginal frequency by at most ten ninths. -/
def H2 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ p ^ 4 ≤ (n t) ^ 3
  let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime →
    p ∣ n t - i → p * p ≤ 2 * n t)
  9 * (S.filter E).card * T ≤ 10 * S.card * ((range T).filter E).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1.H1 := by
  intro hm hc k M hM
  obtain ⟨A, ha⟩ := hm k M hM
  obtain ⟨B, hb⟩ := hc k M hM
  refine ⟨max A B + 1, fun T ht => ?_⟩
  have hA : A ≤ T := by omega
  have hB : B ≤ T := by omega
  have marginal := ha T hA
  have correlation := hb T hB
  dsimp only at marginal correlation ⊢
  have combine (s e j : ℕ) (hmarg : 20 * e ≤ 9 * T)
      (hcorr : 9 * j * T ≤ 10 * s * e) : 2 * j ≤ s := by
    have scaled := Nat.mul_le_mul_left s hmarg
    have bound : (2 * j) * (9 * T) ≤ s * (9 * T) := by
      nlinarith only [scaled, hcorr]
    exact Nat.le_of_mul_le_mul_right bound (by omega)
  exact combine _ _ _ marginal correlation

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R1
