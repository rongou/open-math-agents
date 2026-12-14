import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2_H1_R1

open Finset
open scoped Classical

/-- For each fixed digit depth, the primes with fewer than that many digits
of ambient range leave a positive proportion of terminal blocks available.
The denominator C of the spare proportion is uniform in the depth. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∃ C : ℕ, 0 < C ∧
    ∀ d a : ℕ, ∃ s T : ℕ, a ≤ s ∧ B ≤ 2 ^ s ∧ (2 ^ s) ^ (4 * s + 1) ≤ T ∧
      let hits := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ M * T < p ^ d ∧
          (2 ^ s) ^ 2 < p ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
      (hits.image (fun x => x / M)).card + T / C + (k + 2) * (T / B) + T / (2 ^ s) < T

/-- Carry-free multiples of primes with many available digits have
arbitrarily small density, even before restriction to terminal residues. -/
def H2 : Prop :=
  ∀ M C : ℕ, 0 < C → ∃ d a : ℕ, ∀ s T : ℕ, a ≤ s → (2 ^ s) ^ (4 * s + 1) ≤ T →
    ((range (M * T)).filter fun x => ∃ p q : ℕ, p.Prime ∧ (2 ^ s) ^ 2 < p ∧
      p ^ d ≤ M * T ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j).card ≤ T / C

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2.H1 := by
  classical
  intro hshort hlong k
  obtain ⟨B, hB, hk, h⟩ := hshort k
  refine ⟨B, hB, hk, fun M hM hsm a => ?_⟩
  obtain ⟨C, hC, hw⟩ := h M hM hsm
  obtain ⟨d, b, hd⟩ := hlong M C hC
  obtain ⟨s, T, hs, hQ, hT, hcount⟩ := hw d (max a b)
  refine ⟨s, T, by omega, hQ, hT, ?_⟩
  let block := fun x : ℕ => x / M
  let full := (range (M * T)).filter fun x =>
    M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ (2 ^ s) ^ 2 < p ∧
      x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  let short := (range (M * T)).filter fun x =>
    M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ M * T < p ^ d ∧
      (2 ^ s) ^ 2 < p ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  let long := (range (M * T)).filter fun x => ∃ p q : ℕ, p.Prime ∧ (2 ^ s) ^ 2 < p ∧
    p ^ d ≤ M * T ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  have hsub : full.image block ⊆ short.image block ∪ long.image block := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨hr, hend, p, q, hp, hcut, heq, hcarry⟩ := mem_filter.mp hx
    by_cases hpow : p ^ d ≤ M * T
    · exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr
        ⟨hr, p, q, hp, hcut, hpow, heq, hcarry⟩, rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr
        ⟨hr, hend, p, q, hp, by omega, hcut, heq, hcarry⟩, rfl⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hl : long.card ≤ T / C := hd s T (by omega) hT
  have hi : (long.image block).card ≤ long.card := card_image_le
  change (short.image block).card + T / C + (k + 2) * (T / B) + T / (2 ^ s) < T at hcount
  change (full.image block).card + (k + 2) * (T / B) + T / (2 ^ s) < T
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2_H1_R1
