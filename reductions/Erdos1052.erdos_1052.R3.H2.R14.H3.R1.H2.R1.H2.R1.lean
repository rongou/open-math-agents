import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R1

-- Bound the number of primes with no larger exponent-one supplier.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P → Odd (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → ¬ P ∣ 1 + r →
    (n.primeFactors.filter (fun p => ¬ ∃ q ∈ n.primeFactors,
      n.factorization q = 1 ∧ p < q ∧ p ∣ q + 1)).card ≤ A

-- Bound the number of distinct primes reached by descending supplier chains
-- from any one prime, including the starting prime.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P → Odd (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → ¬ P ∣ 1 + r →
    ∀ t ∈ n.primeFactors, ∃ S : Finset ℕ, S.card ≤ B ∧
      ∀ p ∈ n.primeFactors, Relation.ReflTransGen
        (fun q p : ℕ => q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ p < q ∧ p ∣ q + 1) t p → p ∈ S

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n P r hn hP hm hr hr3 hlt he
  dsimp only
  intro horder hdiv _
  have hp := orderOf_dvd_iff_pow_eq_one.mp hdiv
  rw [he.neg_pow] at hp
  have hd : P ∣ 1 + r ^ n.factorization r := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    linear_combination -hp
  have hne : ¬ P ∣ 1 + r := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at hz
    have hone : -(r : ZMod P) = 1 := by linear_combination -hz
    simp [hone] at horder
  let E := fun q p : ℕ => q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ p < q ∧ p ∣ q + 1
  let roots := n.primeFactors.filter (fun p => ¬ ∃ q ∈ n.primeFactors,
    n.factorization q = 1 ∧ p < q ∧ p ∣ q + 1)
  have ha : roots.card ≤ A := hA n P r hn hP hm hr hr3 hlt he hd hne
  let rec cover (p : ℕ) (h : p ∈ n.primeFactors) :
      ∃ t ∈ roots, Relation.ReflTransGen E t p := by
    by_cases hs : ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧ p < q ∧ p ∣ q + 1
    · obtain ⟨q, hq, heq, hpq, hdq⟩ := hs
      have hbound := hm q hq
      obtain ⟨t, ht, hpath⟩ := cover q hq
      exact ⟨t, ht, hpath.tail ⟨hq, heq, hpq, hdq⟩⟩
    · exact ⟨p, Finset.mem_filter.mpr ⟨h, hs⟩, .refl⟩
  termination_by P - p
  decreasing_by omega
  have blocks (t : ℕ) (ht : t ∈ roots) : ∃ S : Finset ℕ, S.card ≤ B ∧ ∀ p ∈ n.primeFactors, Relation.ReflTransGen E t p → p ∈ S :=
    hB n P r hn hP hm hr hr3 hlt he hd hne t (Finset.mem_filter.mp ht).1
  choose S hsize hmem using blocks
  have hsub : n.primeFactors ⊆ roots.attach.biUnion (fun t => S t.val t.property) := by
    intro p hp'
    obtain ⟨t, ht, hpath⟩ := cover p hp'
    exact Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, hmem t ht p hp' hpath⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ roots.attach, B := Finset.sum_le_sum fun t _ => hsize t.val t.property
    _ = roots.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R1
