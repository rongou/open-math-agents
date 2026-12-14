import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H2_R1

open Finset
open scoped Classical

/-- Lower count for the middle prime range on the whole progression. -/
def H1 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ p ^ 4 ≤ (n t) ^ 3
  2 * T ≤ 5 * ((range T).filter E).card

/-- Upper count for the middle prime range among smooth prefixes. -/
def H2 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ p ^ 4 ≤ (n t) ^ 3
  let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime →
    p ∣ n t - i → p * p ≤ 2 * n t)
  9 * (S.filter E).card ≤ 4 * S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2.H2 := by
  intro h₁ h₂ k M hM
  obtain ⟨A, ha⟩ := h₁ k M hM
  obtain ⟨B, hb⟩ := h₂ k M hM
  refine ⟨max A B, fun T ht => ?_⟩
  have hm := ha T (le_trans (le_max_left _ _) ht)
  have hc := hb T (le_trans (le_max_right _ _) ht)
  dsimp only at hm hc ⊢
  have combine (s e j : ℕ) (h : 2 * T ≤ 5 * e) (g : 9 * j ≤ 4 * s) :
      9 * j * T ≤ 10 * s * e := by
    nlinarith only [Nat.mul_le_mul_right T g, Nat.mul_le_mul_left (2 * s) h]
  exact combine _ _ _ hm hc

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H2_R1
