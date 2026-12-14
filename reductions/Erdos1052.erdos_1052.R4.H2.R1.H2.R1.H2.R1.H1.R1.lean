import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1

/-- The odd exponents on the selected prime powers use boundedly many prime divisors. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q % 3 = 1 ∧
      3 ≤ n.factorization q ∧ Odd (n.factorization q))
    (S.biUnion (fun q => (n.factorization q).primeFactors)).card ≤ K

/-- Bound the primes in the progression one modulo a fixed exponent prime
that divide the corresponding shifted prime powers. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ l : ℕ, l.Prime →
    let S := n.primeFactors.filter (fun q => q % 3 = 1 ∧
      3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ l ∣ n.factorization q)
    ((S.biUnion (fun q => (1 + q ^ n.factorization q).primeFactors)).filter
      (fun r => l ∣ r - 1)).card ≤ B

/-- A prime of the alternating quotient either divides the exponent or admits
a nontrivial order of minus the base modulo that prime. -/
def H3 : Prop :=
  ∀ q e r : ℕ, q.Prime → 3 ≤ e → Odd e → r.Prime →
    r ∣ (1 + q ^ e) / (1 + q) →
    ∃ l ∈ e.primeFactors, r = l ∨ l ∣ r - 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩ ⟨B, hB⟩ horder
  refine ⟨K * (B + 1), fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => q % 3 = 1 ∧
    3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let L := S.biUnion (fun q => (n.factorization q).primeFactors)
  let T := fun l : ℕ => n.primeFactors.filter (fun q => q % 3 = 1 ∧
    3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ l ∣ n.factorization q)
  let P := fun l : ℕ => (((T l).biUnion
    (fun q => (1 + q ^ n.factorization q).primeFactors)).filter (fun r => l ∣ r - 1))
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / (1 + q)).minFac
  change (S.image f).card ≤ _
  have cover : S.image f ⊆ L.biUnion (fun l => insert l (P l)) := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hqf, hm, he, ho⟩ := Finset.mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors hqf
    obtain ⟨hrp, _, hd⟩ :=
      OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1.quotient_prime hp (by omega) he ho
    obtain ⟨l, hl, hcase⟩ := horder q _ (f q) hp he ho hrp (Nat.minFac_dvd _)
    refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_biUnion.mpr ⟨q, hq, hl⟩, ?_⟩
    rcases hcase with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q, ?_, ?_⟩, h⟩
      · exact Finset.mem_filter.mpr ⟨hqf, hm, he, ho, Nat.dvd_of_mem_primeFactors hl⟩
      · exact Nat.mem_primeFactors.mpr ⟨hrp, hd, by omega⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ L, (B + 1) := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨q, _, hd⟩ := Finset.mem_biUnion.mp hl
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (hB n hn l (Nat.prime_of_mem_primeFactors hd)) 1)
    _ = L.card * (B + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hK n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1
