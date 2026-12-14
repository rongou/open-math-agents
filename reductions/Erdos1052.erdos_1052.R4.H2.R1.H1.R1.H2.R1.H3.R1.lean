import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (p : ℕ),
    p ^ (S.filter (fun q => p ∣ f q)).card ∣ ∏ q ∈ S, f q

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 8 = 1 →
      ¬ p ^ (B + 1) ∣ ∏ q ∈ n.primeFactors.filter
        (fun q => q ≠ 2 ∧ q ≠ 5 ∧ 4 ∣ n.factorization q), (1 + q ^ n.factorization q)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1.H3 := by
  rintro hcount ⟨B, hB⟩
  refine ⟨B, fun n hn p hp hmod => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ 5 ∧ 4 ∣ n.factorization q)
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hd := hcount S f p
  have he : S.filter (fun q => p ∣ f q) = n.primeFactors.filter
      (fun q => q ≠ 2 ∧ q ≠ 5 ∧ 4 ∣ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q) := by
    ext q
    simp [S, f, and_assoc]
  rw [← he]
  by_contra! h
  exact hB n hn p hp hmod ((pow_dvd_pow p h).trans hd)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1
