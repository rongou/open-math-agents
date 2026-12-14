import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1_H3_R1

/-- Bound the number of residues represented by non-denominator roots. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ,
    p.Prime → p ≠ 2 → 2 ≤ n.factorization p →
    let T := n.primeFactors.filter (fun q =>
      q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      p ∣ 1 + q ^ n.factorization q ∧ ¬ p ∣ 1 + q)
    (T.image (fun q => q % p)).card ≤ K

/-- Bound the multiplicity in any one represented residue class. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ,
    p.Prime → p ≠ 2 → 2 ≤ n.factorization p →
    let T := n.primeFactors.filter (fun q =>
      q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      p ∣ 1 + q ^ n.factorization q ∧ ¬ p ∣ 1 + q)
    ∀ a : ℕ, (T.filter (fun q => q % p = a)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, fun n hn p hp hp2 hre => ?_⟩
  let T := n.primeFactors.filter (fun q =>
      q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      p ∣ 1 + q ^ n.factorization q ∧ ¬ p ∣ 1 + q)
  have hcard : T.card ≤ B * (T.image (fun q => q % p)).card := by
    apply Finset.card_le_mul_card_image
    intro a _
    exact hB n hn p hp hp2 hre a
  apply le_trans (Finset.card_le_card (t := T) ?_)
    (hcard.trans (Nat.mul_le_mul_left B (hA n hn p hp hp2 hre)))
  intro q hq
  obtain ⟨hf, hden⟩ := Finset.mem_filter.mp hq
  obtain ⟨hs, hmin⟩ := Finset.mem_filter.mp hf
  obtain ⟨hm, htwo, he, ho⟩ := Finset.mem_filter.mp hs
  have hd := (OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2.quotient_prime
    (Nat.prime_of_mem_primeFactors hm) htwo he ho).2.2
  rw [hmin] at hd
  exact Finset.mem_filter.mpr ⟨hm, htwo, he, ho, hd, hden⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1_H3_R1
