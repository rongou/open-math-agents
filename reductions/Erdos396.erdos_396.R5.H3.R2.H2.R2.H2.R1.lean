import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R2

namespace OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R2_H2_R1

open Finset

/-- A lower density bound for smooth runs, for each fixed progression. -/
def H1 : Prop :=
  ∀ k u : ℕ, ∀ B : ℕ, 2 ≤ B → k < B → ∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∀ T ≥ N,
    T ≤ D * ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      (∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i)).card

/-- Unconditional upper density of carry-free witnesses from very small primes
can be made arbitrarily small by increasing the cofactor length cutoff. -/
def H2 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → k < B → ∀ D : ℕ, ∃ v : ℕ, ∃ N : ℕ, ∀ T ≥ N,
    4 * D * ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      ∃ i ∈ range (k + 1), ∃ p ∈ (n - i).primeFactors, B < p ∧ p ^ v ≤ n - i ∧
      ∀ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p))),
        2 * (((n - i) / p) % p ^ j) < p ^ j).card ≤ T

/-- On smooth runs, control witnesses in a fixed finite range of exponents
between the smoothness exponent and the second cutoff. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ u : ℕ, ∀ B : ℕ, 2 ≤ B → k < B → ∀ v : ℕ, ∃ N : ℕ, ∀ T ≥ N,
    4 * ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      (∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i) ∧
      ∃ i ∈ range (k + 1), ∃ p ∈ (n - i).primeFactors, B < p ∧ n - i < p ^ v ∧
      ∀ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p))),
        2 * (((n - i) / p) % p ^ j) < p ^ j).card ≤ ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      (∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R2.H2 := by
  intro density small medium k
  obtain ⟨u, hu⟩ := medium k
  refine ⟨u, ?_⟩
  intro B hB hk
  obtain ⟨D, hD, A, hA⟩ := density k u B hB hk
  obtain ⟨v, C, hC⟩ := small k B hB hk D
  obtain ⟨E, hE⟩ := hu B hB hk v
  refine ⟨max A (max C E), ?_⟩
  intro T hT
  have ha := hA T (by omega)
  have hc := hC T (by omega)
  have he := hE T (by omega)
  let S := ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      (∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i))
  let L := ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      ∃ i ∈ range (k + 1), ∃ p ∈ (n - i).primeFactors, B < p ∧ p ^ v ≤ n - i ∧
      ∀ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p))),
        2 * (((n - i) / p) % p ^ j) < p ^ j)
  let M := ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      (∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i) ∧
      ∃ i ∈ range (k + 1), ∃ p ∈ (n - i).primeFactors, B < p ∧ n - i < p ^ v ∧
      ∀ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p))),
        2 * (((n - i) / p) % p ^ j) < p ^ j)
  let F := ((range T).filter fun t =>
      let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
      (∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, B < p → p ^ u ≤ n - i) ∧
      ∃ i ∈ range (k + 1), ∃ p ∈ (n - i).primeFactors, B < p ∧ ∀ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p))),
        2 * (((n - i) / p) % p ^ j) < p ^ j)
  change T ≤ D * S.card at ha
  change 4 * D * L.card ≤ T at hc
  change 4 * M.card ≤ S.card at he
  change 2 * F.card ≤ S.card
  have sub : F ⊆ L ∪ M := by
    intro t ht
    obtain ⟨ht, hs, i, hi, p, hp, hBp, hd⟩ := mem_filter.mp ht
    by_cases h : p ^ v ≤ B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1 - i
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, i, hi, p, hp, hBp, h, hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, hs, i, hi, p, hp, hBp, lt_of_not_ge h, hd⟩)
  have hf := (card_le_card sub).trans (card_union_le L M)
  have hl : 4 * L.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc D * (4 * L.card) = 4 * D * L.card := by ring
         _ ≤ D * S.card := hc.trans ha
  omega

end OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R2_H2_R1
