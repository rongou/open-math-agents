import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1

/-! A logarithmically weighted divisor bound for carry-free incidences. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1

open Finset Nat
open scoped BigOperators Classical

/-- Averaged digit estimate for each offset. The weight discounts small primes,
for which more base-p digits must avoid a carry. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ s : ℕ, 2 ≤ s ∧ ∀ r : ℕ, 0 < r → ∃ L : ℕ, ∀ T ≥ L,
    let M := (k + 1).factorial * primorial (k + 2)
    let n := fun t : ℕ => M * (t + 1) - 1
    let S := (range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n t - i → p ≤ nthRoot s T
    let P := (Ioc (nthRoot r T) (nthRoot s T)).filter Nat.Prime
    ∀ i ≤ k, (4 * (k + 1) * log 2 T) * (∑ p ∈ P, (S.filter fun t => p ∣ n t - i ∧
        ∀ j ∈ Icc 1 (log p (2 * n t)), 2 * (n t % p ^ j) < p ^ j).card) ≤ (∑ p ∈ P, log 2 p * (S.filter fun t => p ∣ n t - i).card)

/-- Logarithmic divisor budget per offset. The product of the distinct prime
divisors divides the offset value, which is at most M times T. -/
def H2 : Prop :=
  ∀ k s r : ℕ, 2 ≤ s → 0 < r → ∃ L : ℕ, ∀ T ≥ L,
    let M := (k + 1).factorial * primorial (k + 2)
    let n := fun t : ℕ => M * (t + 1) - 1
    let S := (range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n t - i → p ≤ nthRoot s T
    let P := (Ioc (nthRoot r T) (nthRoot s T)).filter Nat.Prime
    ∀ i ≤ k, (∑ p ∈ P, log 2 p * (S.filter fun t => p ∣ n t - i).card) ≤ (2 * log 2 T) * S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R1.H2 := by
  classical
  intro digits budget k
  obtain ⟨s, hs, hd⟩ := digits k
  refine ⟨s, hs, ?_⟩
  intro r hr
  obtain ⟨A, ha⟩ := hd r hr
  obtain ⟨B, hb⟩ := budget k s r hs hr
  refine ⟨max 2 (max A B), ?_⟩
  intro T hT
  let M := (k + 1).factorial * primorial (k + 2)
  let n := fun t : ℕ => M * (t + 1) - 1
  let S := (range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n t - i → p ≤ nthRoot s T
  let P := (Ioc (nthRoot r T) (nthRoot s T)).filter Nat.Prime
  let count := fun i : ℕ => (∑ p ∈ P, (S.filter fun t => p ∣ n t - i ∧
        ∀ j ∈ Icc 1 (log p (2 * n t)), 2 * (n t % p ^ j) < p ^ j).card)
  have each (i : ℕ) (hi : i ∈ range (k + 1)) :
      (4 * (k + 1) * log 2 T) * count i ≤ (2 * log 2 T) * S.card :=
    (ha T (by omega) i (by simpa using hi)).trans (hb T (by omega) i (by simpa using hi))
  have total := sum_le_sum each
  rw [← mul_sum] at total
  simp only [sum_const, card_range, nsmul_eq_mul] at total
  change 4 * (k + 1) * log 2 T * (∑ i ∈ range (k + 1), count i) ≤
    (k + 1) * (2 * log 2 T * S.card) at total
  have poslog : 0 < log 2 T := Nat.log_pos (by decide) (by omega)
  change 2 * (∑ i ∈ range (k + 1), count i) ≤ S.card
  apply Nat.le_of_mul_le_mul_left (c := 2 * (k + 1) * log 2 T) _ (by positivity)
  convert total using 1 <;> ring

end OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1
