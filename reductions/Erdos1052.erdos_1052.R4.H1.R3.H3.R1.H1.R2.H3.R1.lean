import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1

-- Cancel the contribution from the simple partner in the unitary product.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    2 ≤ n.factorization q → n.factorization (2 * q - 1) = 1 →
    ∃ r ∈ n.primeFactors, r ≠ 2 * q - 1 ∧ q ∣ r ^ n.factorization r + 1

-- A second simple source gives a prime r congruent to minus one modulo q.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 1 ∧ n.factorization (2 * q - 1) = 1 ∧
      ∃ r ∈ n.primeFactors, r ≠ 2 * q - 1 ∧ n.factorization r = 1 ∧ q ∣ r + 1)).card ≤ B

-- For a repeated source the congruence involves its full prime power.
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 1 ∧ n.factorization (2 * q - 1) = 1 ∧
      ∃ r ∈ n.primeFactors, 2 ≤ n.factorization r ∧ q ∣ r ^ n.factorization r + 1)).card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2.H3 := by
  rintro h ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, fun n hn => ?_⟩
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add (hB n hn) (hC n hn)))
  · intro q hq
    obtain ⟨hqn, he, hm, hp⟩ := Finset.mem_filter.mp hq
    obtain ⟨r, hr, hne, hd⟩ := h n hn q hqn he hp
    have hrpos : n.factorization r ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hr)
    apply Finset.mem_union.mpr
    by_cases hs : n.factorization r = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hqn, hm, hp, r, hr, hne, hs, by simpa [hs] using hd⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hqn, hm, hp, r, hr, by omega, hd⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1
