import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2

/-! Separate changes in the exponent of three from divisibility within a single level. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    let a := n.factorization 2
    let P := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
    let D := ((P.image (fun p => orderOf (2 : ZMod p))).filter
      (fun d => d ∣ 2 * a ∧ ¬ d ∣ a))
    ∀ S ⊆ D, (S : Set ℕ).Pairwise (fun x y => x ∣ y ∨ y ∣ x) →
      (S.image (fun d => d.factorization 3)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    let a := n.factorization 2
    let P := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
    let D := ((P.image (fun p => orderOf (2 : ZMod p))).filter
      (fun d => d ∣ 2 * a ∧ ¬ d ∣ a))
    ∀ S ⊆ D, (S : Set ℕ).Pairwise (fun x y => x ∣ y ∨ y ∣ x) →
      ∀ j : ℕ, (∀ d ∈ S, d.factorization 3 = j) → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  classical
  rintro ⟨levels, hlevels⟩ ⟨perLevel, hperLevel⟩
  refine ⟨perLevel * levels, ?_⟩
  intro n hn ha he a P D S hS hchain
  let v := fun d : ℕ => d.factorization 3
  apply le_trans _ (Nat.mul_le_mul_left perLevel (hlevels n hn ha he S hS hchain))
  apply Finset.card_le_mul_card_image_of_maps_to (f := v)
  · intro d hd
    exact Finset.mem_image_of_mem v hd
  · intro j _
    let T := S.filter (fun d => v d = j)
    have hTS : T ⊆ S := Finset.filter_subset _ _
    apply hperLevel n hn ha he T (hTS.trans hS) (hchain.mono hTS) j
    intro d hd
    exact (Finset.mem_filter.mp hd).2

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1
