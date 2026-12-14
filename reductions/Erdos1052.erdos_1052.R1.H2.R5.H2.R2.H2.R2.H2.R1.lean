import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1

/-- Uniform branching bound for the prime divisors of each component sum. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n p c r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → p ∈ n.primeFactors → 7 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c → 3 ≤ c → Odd c → c ≤ a →
    4 ∣ a → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    r ∈ n.primeFactors → p < r → r % 3 = 2 →
    2 ^ (padicValNat 2 a + 1) ∣ r - 1 →
    Odd ((1 + 2 ^ a).factorization r) → Even (n.factorization r) →
    s ∈ n.primeFactors → p < s → s ≠ r → r ∣ 1 + s ^ n.factorization s →
    ∀ q ∈ n.primeFactors, (1 + q ^ n.factorization q).primeFactors.card ≤ B

/-- Uniform depth at which expanding the component sums from two stabilizes. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n p c r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → p ∈ n.primeFactors → 7 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c → 3 ≤ c → Odd c → c ≤ a →
    4 ∣ a → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    r ∈ n.primeFactors → p < r → r % 3 = 2 →
    2 ^ (padicValNat 2 a + 1) ∣ r - 1 →
    Odd ((1 + 2 ^ a).factorization r) → Even (n.factorization r) →
    s ∈ n.primeFactors → p < s → s ≠ r → r ∣ 1 + s ^ n.factorization s →
    let F := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (1 + q ^ n.factorization q).primeFactors)
    F (F^[D] {2}) = F^[D] {2}

/-- A closed set containing two captures every prime of a unitary perfect number.
The omitted prime powers would otherwise divide their own component product,
whose ratio to those powers lies strictly between one and two. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ, 2 ∈ S →
    (∀ q ∈ S, (1 + q ^ n.factorization q).primeFactors ⊆ S) →
    n.primeFactors ⊆ S

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2.H2 := by
  rintro ⟨B, hB⟩ ⟨D, hD⟩ hclosed
  refine ⟨(1 + B) ^ D, ?_⟩
  intro n p c r s hn a hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv
  specialize hB n p c r s hn hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv
  specialize hD n p c r s hn hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv
  let f := fun q : ℕ => (1 + q ^ n.factorization q).primeFactors
  let F := fun S : Finset ℕ => S ∪ S.biUnion f
  change F (F^[D] {2}) = F^[D] {2} at hD
  have hb (q : ℕ) : (f q).card ≤ B := by
    by_cases h : q ∈ n.primeFactors
    · exact hB q h
    · have hz : n.factorization q = 0 := by
        simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using h
      have hone : 1 ≤ B := by
        have hh := hB p hp
        have ht : 2 ∈ (1 + p ^ n.factorization p).primeFactors := by
          rw [he, pow_one, add_comm, hc]
          simp [show c ≠ 0 by omega, Nat.prime_two]
        exact (Finset.card_pos.mpr ⟨2, ht⟩).trans_le hh
      simpa [f, hz] using hone
  have hg (S : Finset ℕ) : (F S).card ≤ S.card * (1 + B) := by
    calc
      _ ≤ S.card + (S.biUnion f).card := Finset.card_union_le _ _
      _ ≤ S.card + ∑ q ∈ S, (f q).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ S.card + ∑ _q ∈ S, B := Nat.add_le_add_left (Finset.sum_le_sum fun q _ => hb q) _
      _ = _ := by simp [Nat.mul_add]
  have hi (k : ℕ) : 2 ∈ F^[k] {2} ∧ (F^[k] {2}).card ≤ (1 + B) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      exact ⟨Finset.mem_union_left _ ih.1, (hg _).trans (Nat.mul_le_mul_right _ ih.2)⟩
  apply le_trans (Finset.card_le_card (hclosed n hn _ (hi D).1 ?_)) (hi D).2
  intro q hq t ht
  rw [← hD]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, ht⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1
