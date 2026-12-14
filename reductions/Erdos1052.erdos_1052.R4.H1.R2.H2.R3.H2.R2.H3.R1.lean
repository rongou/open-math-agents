import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2_H3_R1

/-- Collisions between two linear factors retained in their component numerators. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let L := fun q : ℕ => Nat.gcd (1 + q) (1 + q ^ n.factorization q)
    ((n.primeFactors.filter (fun p => ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors,
      q ≠ r ∧ p ∣ L q ∧ p ∣ L r)).image Nat.log2).card ≤ A

/-- Residual factors with a prime also occurring in a different component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let F := fun q : ℕ => 1 + q ^ n.factorization q
    ((n.primeFactors.filter (fun p => ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors,
      q ≠ r ∧ p ∣ F q / Nat.gcd (1 + q) (F q) ∧ p ∣ F r)).image Nat.log2).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2.H3 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, fun n hn => ?_⟩
  classical
  let S := n.primeFactors
  let F := fun q : ℕ => 1 + q ^ n.factorization q
  let L := fun q : ℕ => Nat.gcd (1 + q) (F q)
  let U := S.filter (fun p => ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ p ∣ L q ∧ p ∣ L r)
  let V := S.filter (fun p => ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ p ∣ F q / L q ∧ p ∣ F r)
  have cover : S.filter (fun p => ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ p ∣ Nat.gcd (F q) (F r))
      ⊆ U ∪ V := by
    intro p hp
    obtain ⟨pm, q, hq, r, hr, ne, hd⟩ := Finset.mem_filter.mp hp
    have dq := hd.trans (Nat.gcd_dvd_left _ _)
    have dr := hd.trans (Nat.gcd_dvd_right _ _)
    have splitFactor (s : ℕ) (h : p ∣ F s) : p ∣ F s / L s ∨ p ∣ L s := by
      apply (Nat.prime_of_mem_primeFactors pm).dvd_mul.mp
      rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    rcases splitFactor q dq with a | a
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,q,hq,r,hr,ne,a,dr⟩)
    rcases splitFactor r dr with b | b
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,r,hr,q,hq,ne.symm,b,dq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pm,q,hq,r,hr,ne,a,b⟩)
  have bound := Finset.card_le_card (Finset.image_subset_image (f := Nat.log2) cover)
  rw [Finset.image_union] at bound
  exact bound.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (ha n hn) (hb n hn)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2_H3_R1
