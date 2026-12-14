import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2

/-! Split the exceptional indices at a logarithmic prime cutoff. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1

open Finset

-- The restricted-digit cofactors for small odd primes occupy density zero.
-- Even if all residue classes modulo M are counted, M is fixed as T grows.
def H1 : Prop :=
  ∀ k M D : ℕ, k + 1 < M → ∃ N : ℕ, ∀ T ≥ N,
    ∃ F : Finset ℕ, D * F.card ≤ T ∧
      ∀ t < T, ∀ i ≤ k, ∀ p q : ℕ, p.Prime → 2 < p → p ≤ Nat.log 2 T →
        M * (t + 1) = p * q + i + 1 →
        (∀ s : ℕ, 2 * ((q / p ^ s) % p) ≤ p) → t ∈ F

-- Positive upper density of simultaneous survivors of the large-prime sieve.
-- Divisibility of the central binomial coefficient encodes a doubling carry.
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M → ∀ N : ℕ,
    ∃ T ≥ N, ∃ G : Finset ℕ, G ⊆ range T ∧ T < D * G.card ∧
      ∀ t ∈ G, ∀ i ≤ k, ∀ p q : ℕ, p.Prime → Nat.log 2 T < p →
        M * (t + 1) = p * q + i + 1 → p ∣ q.centralBinom

-- An odd prime dividing the central binomial coefficient forces a large digit.
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → 2 < p → p ∣ q.centralBinom →
    ∃ s : ℕ, p < 2 * ((q / p ^ s) % p)

-- The boundary and division errors fit inside a prescribed density budget.
def H4 : Prop :=
  ∀ k D : ℕ, 0 < D → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ,
    ∃ N : ℕ, ∀ T ≥ N, (2*D) * ((k+1)*(T/B + Nat.sqrt (M*T) + 1)) ≤ T

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2.H2 := by
  intro small large carry budget k
  obtain ⟨D, hD, hlarge⟩ := large k
  obtain ⟨B, hB, hkB, hbudget⟩ := budget k D hD
  refine ⟨B, hB, hkB, ?_⟩
  intro M hM _
  obtain ⟨A, hA⟩ := small k M (2*D) hM
  obtain ⟨C, hC⟩ := hbudget M
  obtain ⟨T, hT, G, hG, hsize, hgood⟩ := hlarge M hM (max A C)
  obtain ⟨F, hF, hbad⟩ := hA T ((le_max_left _ _).trans hT)
  have hb := hC T ((le_max_right _ _).trans hT)
  let E := (range T \ G) ∪ (F ∩ range T)
  refine ⟨T, E, union_subset sdiff_subset inter_subset_right, ?_, ?_⟩
  · have he := card_union_le (range T \ G) (F ∩ range T)
    have hf : (F ∩ range T).card ≤ F.card := card_le_card inter_subset_left
    rw [card_sdiff_of_subset hG, card_range] at he
    have hg : G.card ≤ T := by simpa using card_le_card hG
    have hs : F.card + (k+1)*(T/B + Nat.sqrt (M*T) + 1) < G.card := by
      by_contra! hn
      have hm := Nat.mul_le_mul_left (2*D) hn
      rw [Nat.mul_add, Nat.mul_assoc 2 D G.card] at hm
      omega
    dsimp [E]
    omega
  · intro t ht i hi p q hp hBp heq _ hdigits
    by_cases hs : p ≤ Nat.log 2 T
    · exact mem_union_right _ (mem_inter.mpr
        ⟨hbad t ht i hi p q hp (by omega) hs heq hdigits, mem_range.mpr ht⟩)
    · apply mem_union_left
      apply mem_sdiff.mpr
      refine ⟨mem_range.mpr ht, ?_⟩
      intro htG
      obtain ⟨s, h⟩ := carry p q hp (by omega) (hgood t htG i hi p q hp (by omega) heq)
      exact (Nat.not_lt_of_ge (hdigits s)) h

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1
