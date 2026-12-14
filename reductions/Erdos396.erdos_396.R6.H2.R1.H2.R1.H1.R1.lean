import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H2_R1

/-! Reduction to a truncated digit count and a logarithm comparison. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1_H1_R1

open Finset Nat
open scoped BigOperators Classical

/-- Quadratic decay in the digit depth among smooth divisor incidences.
Only the lower half of the available digit positions are tested. -/
def H1 : Prop :=
  ∀ k b : ℕ, ∃ s : ℕ, max 2 b ≤ s ∧ ∀ r : ℕ, 0 < r → ∃ L : ℕ, ∀ T ≥ L,
    let M := (k + 1).factorial * primorial (k + 2)
    let n := fun t : ℕ => M * (t + 1) - 1
    let S := (range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n t - i → p ≤ nthRoot s T
    let P := (Ioc (nthRoot r T) (nthRoot s T)).filter Nat.Prime
    ∀ i ≤ k, ∀ p ∈ P,
      (log p T) ^ 2 * (S.filter fun t => p ∣ n t - i ∧
        ∀ j ∈ Icc 1 (min (log p T / 2) (log p (2 * n t))),
          2 * (n t % p ^ j) < p ^ j).card ≤ (S.filter fun t => p ∣ n t - i).card

/-- Uniform conversion from digit depth to binary logarithmic weight. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ b : ℕ, ∀ s ≥ b, ∀ T p : ℕ, 2 ≤ p → p ≤ nthRoot s T →
    c * log 2 T ≤ log 2 p * (log p T) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1.H1 := by
  intro decay weights k
  obtain ⟨b, hb⟩ := weights (4 * (k + 1))
  obtain ⟨s, hs, h⟩ := decay k b
  refine ⟨s, le_trans (le_max_left ..) hs, ?_⟩
  intro r hr
  obtain ⟨L, hL⟩ := h r hr
  refine ⟨L, ?_⟩
  intro T hT
  intro M n S P i hi
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  change p ∈ P at hp
  have pm := mem_filter.mp hp
  have hw := hb s (le_trans (le_max_right ..) hs) T p pm.2.two_le (mem_Ioc.mp pm.1).2
  have hd := hL T hT i hi p hp
  let A := S.filter fun t => p ∣ n t - i ∧
    ∀ j ∈ Icc 1 (log p (2 * n t)), 2 * (n t % p ^ j) < p ^ j
  let B := S.filter fun t => p ∣ n t - i ∧
    ∀ j ∈ Icc 1 (min (log p T / 2) (log p (2 * n t))), 2 * (n t % p ^ j) < p ^ j
  have sub : A ⊆ B := by
    unfold A B
    intro t ht
    simp only [mem_filter] at ht ⊢
    obtain ⟨ht, hdiv, hall⟩ := ht
    refine ⟨ht, hdiv, ?_⟩
    intro j hj
    obtain ⟨lo, up⟩ := mem_Icc.mp hj
    exact hall j (mem_Icc.mpr ⟨lo, up.trans (min_le_right ..)⟩)
  calc
    _ ≤ (log 2 p * (log p T) ^ 2) * B.card :=
      Nat.mul_le_mul hw (card_le_card sub)
    _ = log 2 p * ((log p T) ^ 2 * B.card) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ hd

end OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1_H1_R1
