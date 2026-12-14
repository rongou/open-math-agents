import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    let a := n.factorization 2
    let P := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
    let D := ((P.image (fun p => orderOf (2 : ZMod p))).filter
      (fun d => d ∣ 2 * a ∧ ¬ d ∣ a))
    ∃ q : ℕ, q.Prime ∧ ∀ d ∈ D, ∃ b ≤ K, ∃ e : ℕ, d = b * q ^ e

def H2 : Prop :=
  ∀ (q K : ℕ) (S : Finset ℕ),
    (∀ d ∈ S, ∃ b ≤ K, ∃ e : ℕ, d = b * q ^ e) →
    (S : Set ℕ).Pairwise (fun x y => ¬ x ∣ y) → S.card ≤ K + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨K, hK⟩ count
  refine ⟨K + 1, fun n hn ha he S hS hanti => ?_⟩
  obtain ⟨q, _, hq⟩ := hK n hn ha he
  exact count q K S (fun d hd => hq d (hS hd)) hanti

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
