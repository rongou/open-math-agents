import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H2_R1

open Nat Finset
open scoped Classical

/-- Retain the smooth windows with carries for primes above the cube root. -/
def H1 : Prop := ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M → ∀ s : ℕ, ∃ T₀ : ℕ,
  ∀ T, T₀ ≤ T → ((range T).filter (fun t => let n := M * (t + 1) - 1
      (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → p * p ≤ 2 * n))).card ≤
    D * ((range T).filter (fun t => let n := M * (t + 1) - 1
      (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → p * p ≤ 2 * n) ∧ (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → 2 * n < p ^ 3 → p ∣ n.centralBinom))).card

/-- Among the retained windows, bound exceptions from smaller primes by the survivors. -/
def H2 : Prop := ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M → ∀ s : ℕ, ∃ T₀ : ℕ,
  ∀ T, T₀ ≤ T → ((range T).filter (fun t => let n := M * (t + 1) - 1
      ((∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → p * p ≤ 2 * n) ∧ (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → 2 * n < p ^ 3 → p ∣ n.centralBinom)) ∧ ¬ (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → p ^ 3 ≤ 2 * n → p ∣ n.centralBinom))).card ≤
    D * ((range T).filter (fun t => let n := M * (t + 1) - 1
      ((∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → p * p ≤ 2 * n) ∧ (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → 2 * n < p ^ 3 → p ∣ n.centralBinom)) ∧ (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ n - i → p ^ 3 ≤ 2 * n → p ∣ n.centralBinom))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3.H2 := by
  classical
  intro h₁ h₂ k
  obtain ⟨a, ha, hA⟩ := h₁ k
  obtain ⟨b, hb, hB⟩ := h₂ k
  refine ⟨a * (b + 1), by positivity, ?_⟩
  intro M hM s
  obtain ⟨u, hu⟩ := hA M hM s
  obtain ⟨v, hv⟩ := hB M hM s
  refine ⟨max u v, ?_⟩
  intro T hT
  let n := fun t : ℕ => M * (t + 1) - 1
  let S := fun t : ℕ => (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ (n t) - i → p * p ≤ 2 * (n t))
  let A := fun t : ℕ => (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ (n t) - i → 2 * (n t) < p ^ 3 → p ∣ (n t).centralBinom)
  let B := fun t : ℕ => (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 ^ s < p → p ∣ (n t) - i → p ^ 3 ≤ 2 * (n t) → p ∣ (n t).centralBinom)
  let W := (range T).filter (fun t => S t ∧ A t)
  have h₃ : ((range T).filter S).card ≤ a * W.card := hu T (by omega)
  have h₄ := hv T (show v ≤ T by omega)
  have he : (W.filter (fun t => ¬ B t)).card ≤ b * (W.filter B).card := by
    simpa only [W, filter_filter, S, A, B, n] using h₄
  have hsplit := Finset.card_filter_add_card_filter_not (s := W) B
  have hw : W.card ≤ (b + 1) * (W.filter B).card := by
    rw [add_mul, one_mul]
    omega
  apply h₃.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply hw.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  obtain ⟨⟨hr, hs, hl⟩, hsmall⟩ := by simpa only [W, mem_filter] using ht
  apply mem_filter.mpr
  refine ⟨hr, hs, ?_⟩
  intro i hi p hp hps hd _
  by_cases hc : p ^ 3 ≤ 2 * n t
  · exact hsmall i hi p hp hps hd hc
  · exact hl i hi p hp hps hd (lt_of_not_ge hc)

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H2_R1
