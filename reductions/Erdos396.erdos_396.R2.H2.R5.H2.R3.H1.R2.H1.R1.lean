import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2

/-! Bound the exceptional indices by summing their large prime divisors. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2_H1_R1

open Finset
open scoped Classical

/-- For positive M the prime reciprocal sum in this window tends to log 2. Rounding each
term up costs at most the number of primes up to M*T, which is o(T) for fixed M. -/
def H1 : Prop := ∀ M : ℕ, ∃ N : ℕ, ∀ T ≥ N,
  4 * (∑ p ∈ ((range (M * T + 1)).filter (fun p => p.Prime ∧ T / 8 < p * p)),
    (T / p + 1)) ≤ 3 * T

/-- A prime larger than the slope selects at most one index per complete
block of p consecutive indices, and at most one in the final block. -/
def H2 : Prop := ∀ M b p T : ℕ, b < M → 0 < M → M < p → p.Prime →
  ((range T).filter (fun t => p ∣ M * t + b)).card ≤ T / p + 1

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2.H1 := by
  classical
  intro mass residue i
  refine ⟨8, by decide, ?_⟩
  intro M hM
  obtain ⟨N, hN⟩ := mass M
  refine ⟨N + 8 * (M * M), ?_⟩
  intro T hT
  let primes := (range (M * T + 1)).filter (fun p => p.Prime ∧ T / 8 < p * p)
  let fiber := fun p : ℕ => (range T).filter (fun t => p ∣ M * t + (M - 1 - i))
  let good := (range T).filter (fun t => ∀ p : ℕ, p.Prime →
    p ∣ M * (t + 1) - 1 - i → p * p ≤ 2 * (M * (t + 1) - 1))
  have cover : range T ⊆ (good ∪ range (T / 8)) ∪ primes.biUnion fiber := by
    intro t ht
    by_cases hg : t ∈ good
    · exact mem_union_left _ (mem_union_left _ hg)
    by_cases he : t < T / 8
    · exact mem_union_left _ (mem_union_right _ (mem_range.mpr he))
    have fail : ¬ ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i →
        p * p ≤ 2 * (M * (t + 1) - 1) := fun h => hg (mem_filter.mpr ⟨ht, h⟩)
    push Not at fail
    obtain ⟨p, hp, hd, hlarge⟩ := fail
    have hex : M * (t + 1) = M * t + M := by ring
    have hpos : 0 < M * (t + 1) - 1 - i := by omega
    have htop := Nat.mul_le_mul_left M (show t + 1 ≤ T from mem_range.mp ht)
    have hpTop := Nat.le_of_dvd hpos hd
    have htlow : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by omega⟩, ?_⟩
    exact mem_filter.mpr ⟨ht, by rwa [show M * t + (M - 1 - i) = M * (t + 1) - 1 - i by omega]⟩
  have single (p) (hp : p ∈ primes) : (fiber p).card ≤ T / p + 1 := by
    obtain ⟨_, hprime, hsq⟩ := mem_filter.mp hp
    apply residue M _ p T (by omega) (by omega) _ hprime
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have bound := (card_biUnion_le : (primes.biUnion fiber).card ≤ ∑ p ∈ primes, (fiber p).card)
  have hsum := bound.trans (sum_le_sum single)
  have hcount := (card_le_card cover).trans (card_union_le _ _)
  have hpart := card_union_le good (range (T / 8))
  simp only [card_range] at hcount hpart
  have hm : 4 * (∑ p ∈ primes, (T / p + 1)) ≤ 3 * T := hN T (by omega)
  change T ≤ 8 * good.card
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2_H1_R1
