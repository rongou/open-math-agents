import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

-- A prime divisor of a power plus one forces an exact obstruction on the order.
def H1 : Prop :=
  ∀ q p a : ℕ, q.Prime → q ≠ 2 → 0 < (1 + p ^ a).factorization q →
    let d := orderOf ((p % q : ℕ) : ZMod q)
    d ∣ 2 * a ∧ ¬ d ∣ a

-- Count primes in one residue class whose exponents meet the order constraint.
def H2 : Prop :=
  ∀ q r : ℕ, r < q → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    (n.primeFactors.filter (fun p => p % q = r ∧
      d ∣ 2 * n.factorization p ∧ ¬ d ∣ n.factorization p)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro horder hcount q
  let B (r : ℕ) := if hr : r < q then (hcount q r hr).choose else 0
  refine ⟨∑ r ∈ Finset.range q, B r, ?_⟩
  intro n hn S R c hs hthree htwo hdiv hval hratio hq
  have hmem := Finset.mem_filter.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hmem.1
  let T (r : ℕ) := n.primeFactors.filter (fun p => p % q = r ∧
    orderOf (r : ZMod q) ∣ 2 * n.factorization p ∧
    ¬ orderOf (r : ZMod q) ∣ n.factorization p)
  calc
    _ ≤ ((Finset.range q).biUnion T).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpn, hv⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨p % q, Finset.mem_range.mpr (Nat.mod_lt _ hprime.pos),
        Finset.mem_filter.mpr ⟨hpn, rfl, horder q p _ hprime hmem.2.1 hv⟩⟩
    _ ≤ ∑ r ∈ Finset.range q, (T r).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      have hlt := Finset.mem_range.mp hr
      simpa only [B, dif_pos hlt] using
        (hcount q r hlt).choose_spec n hn hs hthree htwo hdiv hval hratio hq

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
