import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3

/-! Bounds on branching and depth of prime divisor chains imply a component bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H2_R1

/-- Uniform bound on the number of distinct primes supplied by one component. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) →
    Even (n.primeFactors.erase 2).card →
    ∀ p ∈ n.primeFactors, (p ^ n.factorization p + 1).primeFactors.card ≤ C

/-- Uniform depth at which all odd prime factors are reached starting from two. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) →
    Even (n.primeFactors.erase 2).card →
    let grow := fun S : Finset ℕ =>
      S ∪ S.biUnion (fun p => (p ^ n.factorization p + 1).primeFactors)
    n.primeFactors.erase 2 ⊆ grow^[D] {2}

lemma layer_bound (n C : ℕ)
    (h : ∀ p ∈ n.primeFactors, (p ^ n.factorization p + 1).primeFactors.card ≤ C)
    (outside : 1 ≤ C) (d : ℕ) :
    let grow := fun S : Finset ℕ =>
      S ∪ S.biUnion (fun p => (p ^ n.factorization p + 1).primeFactors)
    (grow^[d] {2}).card ≤ (1 + C) ^ d := by
  intro grow
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    let S := grow^[d] ({2} : Finset ℕ)
    change (S ∪ S.biUnion _).card ≤ _
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add_left (Finset.card_biUnion_le) _).trans
    have each (p : ℕ) : (p ^ n.factorization p + 1).primeFactors.card ≤ C := by
      by_cases hp : p ∈ n.primeFactors
      · exact h p hp
      · have hz : n.factorization p = 0 := by
          exact Finsupp.notMem_support_iff.mp hp
        simpa [hz] using outside
    have hs : ∑ p ∈ S, (p ^ n.factorization p + 1).primeFactors.card ≤ S.card * C := by
      simpa using Finset.sum_le_sum (s := S) (fun p _ => each p)
    calc
      _ ≤ S.card + S.card * C := Nat.add_le_add_left hs _
      _ = S.card * (1 + C) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3.H2 := by
  rintro ⟨C, hc⟩ ⟨D, hd⟩
  refine ⟨(1 + (C + 1)) ^ D, ?_⟩
  intro n hn he
  exact (Finset.card_le_card (hd n hn he)).trans
    (layer_bound n (C + 1) (fun p hp => (hc n hn he p hp).trans (by omega)) (by omega) D)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H2_R1
