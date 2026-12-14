import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2

/-- A square in a product comes from a square in one factor or a prime
shared by two different factors. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (p : ℕ), p.Prime → p^2 ∣ ∏ q ∈ S, f q →
    (∃ q ∈ S, p^2 ∣ f q) ∨
    ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ p ∣ f q ∧ p ∣ f r

/-- Bands receiving a square from one component numerator. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => ∃ q ∈ n.primeFactors,
      p^2 ∣ 1 + q^n.factorization q)).image Nat.log2).card ≤ A

/-- Bands receiving a prime from the gcd of two component numerators. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors,
      q ≠ r ∧ p ∣ Nat.gcd (1 + q^n.factorization q) (1 + r^n.factorization r))).image Nat.log2).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.H2 := by
  rintro splitSquare ⟨A, single⟩ ⟨B, shared⟩
  refine ⟨A+B, fun n hn => ?_⟩
  classical
  let S := n.primeFactors
  let f := fun q : ℕ => 1 + q^n.factorization q
  let U := S.filter (fun p => ∃ q ∈ S, p^2 ∣ f q)
  let V := S.filter (fun p => ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ p ∣ Nat.gcd (f q) (f r))
  have cover : S.filter (fun p => n.factorization p ≠ 1) ⊆ U ∪ V := by
    intro p hp
    obtain ⟨pm, rep⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr, dv, nz⟩ := Nat.mem_primeFactors.mp pm
    have pos := pr.factorization_pos_of_dvd nz dv
    have square : p^2 ∣ n := (pr.pow_dvd_iff_le_factorization nz).mpr (by omega)
    have incoming : p^2 ∣ ∏ q ∈ S, f q := by
      rw [show (∏ q ∈ S, f q) = 2*n from OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact dvd_mul_of_dvd_right square 2
    rcases splitSquare S f p pr incoming with one | ⟨q,hq,r,hr,ne,dq,dr⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pm,one⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,q,hq,r,hr,ne,Nat.dvd_gcd dq dr⟩)
  have bound := Finset.card_le_card (Finset.image_subset_image (f := Nat.log2) cover)
  rw [Finset.image_union] at bound
  exact bound.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (single n hn) (shared n hn)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2
