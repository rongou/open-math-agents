import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R2_H2_R1

-- A bounded rank that decreases along every supplier edge.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P → Odd (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → ¬ P ∣ 1 + r →
    ∃ rank : ℕ → ℕ, (∀ q ∈ n.primeFactors, rank q ≤ B) ∧
      ∀ q ∈ n.primeFactors, n.factorization q = 1 →
        ∀ p ∈ n.primeFactors, p < q → p ∣ q + 1 → rank p < rank q

-- Bound the distinct prime divisors of a supplier successor that also divide n.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P → Odd (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → ¬ P ∣ 1 + r →
    ∀ q ∈ n.primeFactors, n.factorization q = 1 →
      (n.primeFactors.filter (fun p => p < q ∧ p ∣ q + 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨D, hD⟩ ⟨K, hK⟩
  refine ⟨(K + 1) ^ D, ?_⟩
  intro n P r hn hP hm hr hr3 hlt he hd hne
  obtain ⟨rank, htop, hdown⟩ := hD n P r hn hP hm hr hr3 hlt he hd hne
  let E := fun q p : ℕ => q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ p < q ∧ p ∣ q + 1
  have cover (d : ℕ) : ∀ t ∈ n.primeFactors, rank t ≤ d →
      ∃ S : Finset ℕ, S.card ≤ (K + 1) ^ d ∧
        ∀ p ∈ n.primeFactors, Relation.ReflTransGen E t p → p ∈ S := by
    induction d with
    | zero =>
      intro t ht hzero
      refine ⟨{t}, by simp, ?_⟩
      intro p hp path
      rcases path.cases_head with h | ⟨q, edge, rest⟩
      · simp [h]
      · have hq : q ∈ n.primeFactors := by
          rcases rest.cases_head with h | ⟨a, e, _⟩
          · simpa [h] using hp
          · exact e.1
        have := hdown t ht edge.2.1 q hq edge.2.2.1 edge.2.2.2
        omega
    | succ d ih =>
      intro t ht hlevel
      by_cases ht1 : n.factorization t = 1
      · let C := n.primeFactors.filter (fun p => p < t ∧ p ∣ t + 1)
        have hc := hK n P r hn hP hm hr hr3 hlt he hd hne t ht ht1
        have sub (q : ℕ) (hq : q ∈ C) := by
          obtain ⟨hq', hlt', hdiv⟩ := Finset.mem_filter.mp hq
          have := hdown t ht ht1 q hq' hlt' hdiv
          exact ih q hq' (by omega)
        choose S hsize hmem using sub
        let U := C.attach.biUnion (fun q => S q.val q.property)
        refine ⟨insert t U, ?_, ?_⟩
        · have hu : U.card ≤ K * (K + 1) ^ d := calc
            _ ≤ _ := Finset.card_biUnion_le
            _ ≤ ∑ _q ∈ C.attach, (K + 1) ^ d :=
              Finset.sum_le_sum fun q _ => hsize q.val q.property
            _ = C.card * (K + 1) ^ d := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ hc
          have hi := Finset.card_insert_le t U
          have hpos : 0 < (K + 1) ^ d := by positivity
          rw [pow_succ, Nat.mul_add, Nat.mul_comm _ K, Nat.mul_one]
          omega
        · intro p hp path
          rcases path.cases_head with h | ⟨q, edge, rest⟩
          · simp [h]
          · have hq : q ∈ n.primeFactors := by
              rcases rest.cases_head with h | ⟨a, e, _⟩
              · simpa [h] using hp
              · exact e.1
            have hC : q ∈ C := Finset.mem_filter.mpr ⟨hq, edge.2.2⟩
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨⟨q, hC⟩, Finset.mem_attach _ _, hmem q hC p hp rest⟩)
      · refine ⟨{t}, ?_, ?_⟩
        · simp only [Finset.card_singleton]
          exact Nat.succ_le_of_lt (by positivity)
        · intro p hp path
          rcases path.cases_head with h | ⟨q, edge, _⟩
          · simp [h]
          · exact (ht1 edge.2.1).elim
  exact fun t ht => cover D t ht (htop t ht)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R2_H2_R1
