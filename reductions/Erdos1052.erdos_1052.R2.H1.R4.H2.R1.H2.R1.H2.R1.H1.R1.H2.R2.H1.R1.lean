import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1

open scoped BigOperators

-- The total valuation of the linear factors at repeated odd exponents.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    (∑ q ∈ R_odd, (1 + q).factorization 2) ≤ K

-- The contribution from prime powers outside the repeated odd-exponent set.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    (∑ p ∈ n.primeFactors \ R_odd, (1 + p ^ n.factorization p).factorization 2) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn S R c hs h3 h2 hd hv ha
  have hlin := hA n hn hs h3 h2 hd hv ha
  have hrest := hB n hn hs h3 h2 hd hv ha
  let f (p : ℕ) := (1 + p ^ n.factorization p).factorization 2
  change (∑ p ∈ n.primeFactors \ R, f p) ≤ B at hrest
  have hval (T : Finset ℕ) :
      (∏ p ∈ T, (1 + p ^ n.factorization p)).factorization 2 = ∑ p ∈ T, f p := by
    rw [Nat.factorization_prod_apply (fun _ _ => by positivity)]
  rw [hval] at hv
  have hr : (∑ p ∈ R, f p) ≤ A := hv.trans_le hlin
  have hsub : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hbound := Nat.add_le_add hrest hr
  rw [Finset.sum_sdiff hsub] at hbound
  have hn0 := hn.2.ne'
  have hprod := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0).symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  rw [← hval, hprod, Nat.factorization_mul (by decide) hn0, Finsupp.add_apply] at hbound
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1
