import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1

/-! Group quadratic shifted divisors by their part coprime to five. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Bound the number of distinct cofactors represented among the shifted divisors.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (((2 * n).divisors.filter fun d => 5 ∣ d ∧
      ∃ q ∈ n.primeFactors, d = q ^ 2 + 1).image
        (fun d => d / 5 ^ d.factorization 5)).card ≤ A

-- Uniform multiplicity for the exponential Diophantine equation at fixed cofactor.
def H2 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, ¬ 5 ∣ m → ∀ S : Finset ℕ,
    (∀ q ∈ S, Nat.Prime q ∧ ∃ a : ℕ, q ^ 2 + 1 = m * 5 ^ a) → S.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn => ?_⟩
  let S := n.primeFactors.filter fun q => 5 ∣ q ^ 2 + 1 ∧ q ^ 2 + 1 ∣ 2 * n
  let D := (2 * n).divisors.filter fun d => 5 ∣ d ∧ ∃ q ∈ n.primeFactors, d = q ^ 2 + 1
  let c := fun d : ℕ => d / 5 ^ d.factorization 5
  let fiber := fun m : ℕ => S.filter fun q => c (q ^ 2 + 1) = m
  have hp : Nat.Prime 5 := by decide
  have hmem (q : ℕ) (hq : q ∈ S) : q ^ 2 + 1 ∈ D := by
    obtain ⟨hq, h5, hd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by have := hn.2; positivity⟩,
      h5, q, hq, rfl⟩
  have hcover : S ⊆ (D.image c).biUnion fiber := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem c (hmem q hq),
      Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  apply (Finset.card_le_card hcover).trans
  apply (Finset.card_biUnion_le_card_mul _ _ B ?_).trans (Nat.mul_le_mul_right B (hA n hn))
  intro m hm
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
  have hd0 : d ≠ 0 := by
    obtain ⟨q, _, hq⟩ := (Finset.mem_filter.mp hd).2.2
    omega
  apply hB (c d) (Nat.not_dvd_ordCompl hp hd0)
  intro q hq
  obtain ⟨hqS, heq⟩ := Finset.mem_filter.mp hq
  refine ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1, (q ^ 2 + 1).factorization 5, ?_⟩
  change c (q ^ 2 + 1) = c d at heq
  rw [← heq]
  exact (Nat.div_mul_cancel (Nat.ordProj_dvd _ _)).symm

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
