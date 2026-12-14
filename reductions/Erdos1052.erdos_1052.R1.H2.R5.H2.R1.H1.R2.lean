import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H1_R2

/-- The primitive divisor theorem at index twice an odd exponent.
The exceptional index six is excluded, and at index two the witness is three. -/
def H1 : Prop :=
  ∀ a : ℕ, Odd a → ¬ 3 ∣ a →
    ∃ q : ℕ, q.Prime ∧ q ∣ 1 + 2 ^ a ∧ 2 * a < q ∧ orderOf (2 : ZMod q) = 2 * a

/-- Uniform bound on the primitive prime suppliers in this branch. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    Odd (n.factorization 2) → ¬ 3 ∣ n.factorization 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r) →
    q ∈ n.primeFactors → orderOf (2 : ZMod q) = 2 * n.factorization 2 →
    q ≤ K

/-- Each odd prime component contributes at least one factor of two to
the unitary divisor product. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ n.factorization 2 + 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1.H1 := by
  rintro hprim ⟨K, hK⟩ hrank
  refine ⟨K + 2, ?_⟩
  intro n hn hsq h3 ha hc hr
  obtain ⟨q, hq, hd, hlarge, ho⟩ := hprim _ ha hc
  have ha0 : n.factorization 2 ≠ 0 := by
    rintro h
    simp [h] at ha
  have ht : 2 ∈ n.primeFactors :=
    Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr ha0
  have hprod := hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) ht)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  have hqn : q ∣ n := by
    rcases hq.dvd_mul.mp hprod with h | h
    · exact h.trans (Nat.dvd_of_mem_primeFactors ht)
    · exact h
  have hm := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hb := hK n q hn hsq h3 ha hc hr hm ho
  have := hrank n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H1_R2
