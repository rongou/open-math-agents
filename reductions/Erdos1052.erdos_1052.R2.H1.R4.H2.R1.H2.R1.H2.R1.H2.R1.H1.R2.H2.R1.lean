import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

open scoped BigOperators

-- A finite set of exponents covers the contributing powers in this residue class.
def H1 : Prop :=
  ∀ q r : ℕ, r < q → ∃ E : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    q ∈ R_odd →
    let d := orderOf (r : ZMod q)
    ∀ p ∈ n.primeFactors, p % q = r → d ∣ 2 * n.factorization p →
      ¬ d ∣ n.factorization p → n.factorization p ∈ E

-- At a fixed exponent the relevant primes solve a single polynomial congruence.
def H2 : Prop :=
  ∀ q a : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    q ∈ R_odd →
    (n.primeFactors.filter (fun p => n.factorization p = a ∧
      q ∣ 1 + p ^ a)).card ≤ B

-- Convert the order obstruction into divisibility of the local unitary sum.
def H3 : Prop :=
  ∀ q r p a : ℕ, q.Prime → p % q = r →
    orderOf (r : ZMod q) ∣ 2 * a → ¬ orderOf (r : ZMod q) ∣ a → q ∣ 1 + p ^ a

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro hexponents hfibers hroot q r hr
  obtain ⟨E, hE⟩ := hexponents q r hr
  let B (a : ℕ) := (hfibers q a).choose
  refine ⟨∑ a ∈ E, B a, ?_⟩
  intro n hn S R c hs hthree htwo hdiv hval hratio hq
  let F (a : ℕ) := n.primeFactors.filter (fun p => n.factorization p = a ∧ q ∣ 1 + p ^ a)
  have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  calc
    _ ≤ (E.biUnion F).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpn, hres, hdouble, hsingle⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_biUnion.mpr ⟨n.factorization p, ?_, ?_⟩
      · exact hE n hn hs hthree htwo hdiv hval hratio hq p hpn hres hdouble hsingle
      · exact Finset.mem_filter.mpr ⟨hpn, rfl, hroot q r p _ hprime hres hdouble hsingle⟩
    _ ≤ ∑ a ∈ E, (F a).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun a _ =>
      (hfibers q a).choose_spec n hn hs hthree htwo hdiv hval hratio hq

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1
