import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R3

/-! A per-prime digit count and a weighted prime sum bound the exceptional set. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H2_R1

open Finset

/-- Counting deficient multiples of one prime by their base-p digits gives
decay in the number of digits. A quadratic saving suffices here. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ N p : ℕ, p.Prime → p ≤ N →
    ((Icc 1 N).filter (fun m => m.centralBinom.factorization p < m.factorization p)).card
      ≤ C * N / (p * (Nat.log p N) ^ 2)

/-- The reciprocal prime sum weighted by the inverse square of the digit
length has a vanishing tail as the minimum digit length increases. -/
def H2 : Prop :=
  ∀ D C : ℕ, ∃ u : ℕ, 0 < u ∧ ∃ M : ℕ, ∀ N ≥ M,
    D * (∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p ^ u ≤ N),
      C * N / (p * (Nat.log p N) ^ 2)) ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3.H2 := by
  rintro ⟨C, localBound⟩ tail D
  obtain ⟨u, hu, M, bound⟩ := tail D C
  refine ⟨u, hu, M, fun N hN => ?_⟩
  let P := (Icc 1 N).filter (fun p => p.Prime ∧ p ^ u ≤ N)
  let bad := fun p : ℕ => (Icc 1 N).filter
    (fun m => m.centralBinom.factorization p < m.factorization p)
  refine ⟨P.biUnion bad, ?_, ?_⟩
  · apply le_trans (Nat.mul_le_mul_left D (card_biUnion_le))
    apply le_trans _ (bound N hN)
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro p hp
    obtain ⟨hin, prime, _⟩ := mem_filter.mp hp
    exact localBound N p prime (mem_Icc.mp hin).2
  · intro m hm hmn clean p prime cut
    by_contra! fail
    apply clean
    apply mem_biUnion.mpr
    have hle : p ≤ p ^ u := Nat.le_pow hu
    exact ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.one_le, hle.trans cut⟩, prime, cut⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hm, hmn⟩, fail⟩⟩

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H2_R1
