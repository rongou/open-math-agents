import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H1_R1

open Finset

/-- Only finitely many repeated primes congruent to one modulo four can divide
an individual even-exponent shift in this family. -/
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 → p % 4 = 1 →
    ∀ q ∈ n.primeFactors, Even (n.factorization q) →
    p ∣ 1 + q ^ n.factorization q → p ∈ S

/-- For each fixed repeated prime, bound its powers that the even shifts
collectively supply and that the perfect number absorbs. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 → p % 4 = 1 →
    ∀ k : ℕ, p ^ k ∣ n →
    p ^ k ∣ ∏ q ∈ n.primeFactors.filter (fun q => Even (n.factorization q)),
      (1 + q ^ n.factorization q) → p ^ k ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3.H1 := by
  rintro ⟨S, hS⟩ h
  choose b hb using h
  refine ⟨∏ p ∈ S, (b p + 1), ?_⟩
  intro n hn hs
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
  let C := ∏ p ∈ T, p ^ n.factorization p
  let U := n.primeFactors.filter (fun q => Even (n.factorization q))
  let E := ∏ q ∈ U, (1 + q ^ n.factorization q)
  let g := Nat.gcd C E
  change g ≤ _
  have hT : T ⊆ n.primeFactors := filter_subset _ _
  have hc : C ≠ 0 := OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero hT
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)
  have hgc : g ∣ C := Nat.gcd_dvd_left _ _
  have hge : g ∣ E := Nat.gcd_dvd_right _ _
  have ht : g.primeFactors ⊆ T := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart hT]
    exact Nat.primeFactors_mono hgc hc
  have hgn : g ∣ n := hgc.trans (by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn.2.ne']
    exact prod_dvd_prod_of_subset _ _ _ hT)
  have hsub : g.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hpT, htwo, he, hm⟩ := mem_filter.mp (ht hp)
    have hd := (Nat.dvd_of_mem_primeFactors hp).trans hge
    obtain ⟨q, hq, hdq⟩ := ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff
      (fun q => 1 + q ^ n.factorization q)).mp hd
    exact hS n hn hs p hpT htwo he hm q (mem_filter.mp hq).1 (mem_filter.mp hq).2 hdq
  calc
    g = ∏ p ∈ g.primeFactors, p ^ g.factorization p :=
      (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hg.ne').symm
    _ ≤ ∏ p ∈ g.primeFactors, (b p + 1) := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨hpn, htwo, he, hm⟩ := mem_filter.mp (ht hp)
      have hd := Nat.ordProj_dvd g p
      exact (hb p n hn hs hpn htwo he hm _ (hd.trans hgn) (hd.trans hge)).trans
        (Nat.le_succ _)
    _ ≤ _ := prod_le_prod_of_subset_of_one_le' hsub (by intros; omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H1_R1
