import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Upper density estimate for the exceptional prime along the full progression. -/
def H1 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ (n t) ^ 3 < p ^ 4
  10 * ((range T).filter E).card ≤ 3 * T

/-- One-sided correlation estimate between prefix smoothness and the exceptional prime. -/
def H2 : Prop := ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime →
    p ∣ n t - i → p * p ≤ 2 * n t)
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ (n t) ^ 3 < p ^ 4
  30 * T * (S.filter E).card ≤
    30 * S.card * ((range T).filter E).card + T * S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1.H2 := by
  classical
  intro hm hc k M hM
  obtain ⟨A, ha⟩ := hm k M hM
  obtain ⟨B, hb⟩ := hc k M hM
  refine ⟨max 1 (max A B), fun T ht => ?_⟩
  have hT : 0 < T := by omega
  have h₁ := ha T (by omega)
  have h₂ := hb T (by omega)
  let n := fun t : ℕ => M * (t + 1) - 1
  let S := (range T).filter (fun t => ∀ i ≤ k, ∀ p : ℕ, p.Prime →
    p ∣ n t - i → p * p ≤ 2 * n t)
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ (n t) ^ 3 < p ^ 4
  let U := ((range T).filter E).card
  let J := (S.filter E).card
  change 10 * U ≤ 3 * T at h₁
  change 30 * T * J ≤ 30 * S.card * U + T * S.card at h₂
  change 3 * J ≤ S.card
  have hm' := Nat.mul_le_mul_left (3 * S.card) h₁
  by_contra! h
  have hs := Nat.mul_lt_mul_of_pos_left h (show 0 < 10 * T by omega)
  nlinarith only [hm', h₂, hs]

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H2_R1
