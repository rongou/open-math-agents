import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1

/-! Count shifted primes by covering their odd prime divisors and bounding each fiber. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2

/-- A bounded number of odd primes suffice to meet all shifts having
an odd prime divisor. Their sizes may depend on the solution. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let z := 2^a*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      Even a → (c=3^7*139^2 → 4∣a) → a%12≠6 → 5≤a →
      4≤S.card → S⊆Finset.Icc 3 U → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
      U*(∏ p ∈ S, (1+p))=(2*z)*∏ p ∈ S, p → ∃ T : Finset ℕ, T.card ≤ B ∧
        (∀ r ∈ T, r.Prime ∧ Odd r) ∧
        ∀ p ∈ S, (∃ r ∈ (1+p).primeFactors, Odd r) →
          ∃ r ∈ T, r ∣ 1+p

/-- Bound the exceptional primes whose successor is a power of two. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let z := 2^a*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      Even a → (c=3^7*139^2 → 4∣a) → a%12≠6 → 5≤a →
      4≤S.card → S⊆Finset.Icc 3 U → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
      U*(∏ p ∈ S, (1+p))=(2*z)*∏ p ∈ S, p → (S.filter (fun p => ¬ ∃ r ∈ (1+p).primeFactors, Odd r)).card ≤ B

/-- An odd prime has bounded multiplicity in the shifted factors:
on the right it can occur in the core and at most once in S. -/
def H3 : Prop :=
  ∀ (c a U : ℕ) (S : Finset ℕ), 0<c → 0<U →
    (∀ p ∈ S, p.Prime) →
    U*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p →
    ∀ r : ℕ, r.Prime → Odd r → (S.filter (fun p => r ∣ 1+p)).card ≤ c+1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1.H1 := by
  classical
  intro cover exceptional multiplicity c oc hc
  obtain ⟨K, hK⟩ := cover c oc hc
  obtain ⟨M, hM⟩ := exceptional c oc hc
  refine ⟨M + K*(c+1), ?_⟩
  intro a S z U even special cls ha size sub primes eq
  obtain ⟨T, hT, good, hits⟩ := hK a S even special cls ha size sub primes eq
  have small := hM a S even special cls ha size sub primes eq
  let E := S.filter (fun p => ¬ ∃ r ∈ (1+p).primeFactors, Odd r)
  let F := fun r : ℕ => S.filter (fun p => r ∣ 1+p)
  have incl : S ⊆ E ∪ T.biUnion F := by
    intro p hp
    by_cases h : ∃ r ∈ (1+p).primeFactors, Odd r
    · obtain ⟨r, hr, hd⟩ := hits p hp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hp, hd⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  have pos : 0 < U := Finset.prod_pos fun q _ => by positivity
  calc
    S.card ≤ (E ∪ T.biUnion F).card := Finset.card_le_card incl
    _ ≤ E.card + (T.biUnion F).card := Finset.card_union_le _ _
    _ ≤ M + ∑ r ∈ T, (F r).card := Nat.add_le_add small Finset.card_biUnion_le
    _ ≤ M + ∑ _r ∈ T, (c+1) := by
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum fun r hr => multiplicity c a U S oc.pos pos
        (fun p hp => (primes p hp).1) eq r (good r hr).1 (good r hr).2
    _ ≤ M + K*(c+1) := by simpa using Nat.add_le_add_left (Nat.mul_le_mul_right (c+1) hT) M

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2
