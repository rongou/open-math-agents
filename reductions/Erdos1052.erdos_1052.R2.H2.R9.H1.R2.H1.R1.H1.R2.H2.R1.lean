import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2

/-! Count exceptional primes by the factors that supply them. -/

open scoped Classical

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H2_R1

/-- Count exceptional divisors supplied by the core product. For a Mersenne
prime of odd exponent, two has odd order, excluding the factor two to the
binary exponent plus one. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let z := 2^a*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      Even a → (c=3^7*139^2 → 4∣a) → a%12≠6 → 5≤a →
      4≤S.card → S⊆Finset.Icc 3 U → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
      U*(∏ p ∈ S, (1+p))=(2*z)*∏ p ∈ S, p →
      (S.filter (fun p => p ∣ U ∧ ¬ ∃ r ∈ (1+p).primeFactors, Odd r)).card ≤ B

/-- A bounded set of shifts witnesses all divisors outside the core whose
successor has no odd prime factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let z := 2^a*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      Even a → (c=3^7*139^2 → 4∣a) → a%12≠6 → 5≤a →
      4≤S.card → S⊆Finset.Icc 3 U → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
      U*(∏ p ∈ S, (1+p))=(2*z)*∏ p ∈ S, p →
      ∃ T ⊆ S, T.card ≤ B ∧ ∀ p ∈ S, ¬ p ∣ U →
        (¬ ∃ r ∈ (1+p).primeFactors, Odd r) → (∃ q ∈ S, p ∣ 1+q) →
        ∃ q ∈ T, p ∣ 1+q

/-- Bound the number of distinct exceptional prime divisors of one shift
in a solution, uniformly in its binary exponent. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let z := 2^a*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      Even a → (c=3^7*139^2 → 4∣a) → a%12≠6 → 5≤a →
      4≤S.card → S⊆Finset.Icc 3 U → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
      U*(∏ p ∈ S, (1+p))=(2*z)*∏ p ∈ S, p → ∀ q ∈ S,
      (S.filter (fun p => p ∣ 1+q ∧ ¬ ∃ r ∈ (1+p).primeFactors, Odd r)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2.H2 := by
  classical
  intro core hosts fibers c oc hc
  obtain ⟨B, hb⟩ := core c oc hc
  obtain ⟨K, hk⟩ := hosts c oc hc
  obtain ⟨L, hl⟩ := fibers c oc hc
  refine ⟨B + K*L, ?_⟩
  intro a S z U ev spec cls ha sz sub pr eq
  specialize hb a S ev spec cls ha sz sub pr eq
  obtain ⟨T, ts, tk, hit⟩ := hk a S ev spec cls ha sz sub pr eq
  specialize hl a S ev spec cls ha sz sub pr eq
  let E := fun p : ℕ => ¬ ∃ r ∈ (1+p).primeFactors, Odd r
  let C := S.filter (fun p => p ∣ U ∧ E p)
  let F := fun q : ℕ => S.filter (fun p => p ∣ 1+q ∧ E p)
  have cover : S.filter E ⊆ C ∪ T.biUnion F := by
    intro p hp
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
    by_cases hd : p ∣ U
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,hd,he⟩)
    have d : p ∣ U*(∏ q ∈ S, (1+q)) := by
      rw [eq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hs) _
    have dp := ((pr p hs).1.dvd_mul.mp d).resolve_left hd
    obtain ⟨q, hq, hdiv⟩ := ((Nat.prime_iff.mp (pr p hs).1).dvd_finsetProd_iff _).mp dp
    obtain ⟨v, hv, hpd⟩ := hit p hs hd he ⟨q,hq,hdiv⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v,hv,Finset.mem_filter.mpr ⟨hs,hpd,he⟩⟩)
  have coreBound : C.card ≤ B := by
    convert hb using 2 <;> ext p <;> simp [C,E,U,z]
  have fiberBound (q : ℕ) (hq : q ∈ T) : (F q).card ≤ L := by
    convert hl q (ts hq) using 2 <;> ext p <;> simp [F,E]
  calc
    (S.filter E).card ≤ (C ∪ T.biUnion F).card := Finset.card_le_card cover
    _ ≤ C.card + (T.biUnion F).card := Finset.card_union_le _ _
    _ ≤ B + ∑ q ∈ T, (F q).card := Nat.add_le_add coreBound Finset.card_biUnion_le
    _ ≤ B + ∑ _q ∈ T, L := Nat.add_le_add_left
      (Finset.sum_le_sum fiberBound) B
    _ ≤ B + K*L := by simpa using Nat.add_le_add_left (Nat.mul_le_mul_right L tk) B

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H2_R1
