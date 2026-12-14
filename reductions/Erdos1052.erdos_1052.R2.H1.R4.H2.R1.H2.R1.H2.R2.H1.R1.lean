import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R2_H1_R1

open scoped BigOperators

-- Uniform bound on the number of repeated odd-exponent bases.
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
    R_odd.card ≤ K

-- At each fixed rank in the increasing list of bases, the base is bounded.
def H2 : Prop :=
  ∀ i : ℕ, ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    ∀ q ∈ R_odd, (R_odd.filter (fun r => r < q)).card = i → q ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro hcount hrank
  obtain ⟨K, hK⟩ := hcount
  choose b hb using hrank
  refine ⟨Finset.Iic ((Finset.range (K + 1)).sup b), ?_⟩
  intro n hn S R c hs hthree htwo hd hv ha q hq
  let i := (R.filter (fun r => r < q)).card
  have hi : i ≤ K := (Finset.card_filter_le R (fun r => r < q)).trans
    (hK n hn hs hthree htwo hd hv ha)
  have hqbound : q ≤ b i := hb i n hn hs hthree htwo hd hv ha q hq rfl
  exact Finset.mem_Iic.mpr (hqbound.trans (Finset.le_sup
    (f := b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R2_H1_R1
