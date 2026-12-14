import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    q ∈ R_even → ∀ r ∈ (q ^ n.factorization q + 1).primeFactors, r ≤ P

def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → 2 ≤ e → Even e →
    ∃ r ∈ (q ^ e + 1).primeFactors, 2 * e < r

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2.H2 := by
  intro hs hp q
  obtain ⟨P, hP⟩ := hs q
  refine ⟨P / 2, ?_⟩
  intro n hn S R c hS h3 ha hsq hv hc hr hq
  obtain ⟨hqf, _, he, hev⟩ := Finset.mem_filter.mp hq
  obtain ⟨r, hrf, hlarge⟩ :=
    hp q (n.factorization q) (Nat.prime_of_mem_primeFactors hqf) he hev
  have hbound := hP n hn hS h3 ha hsq hv hc hr hq r hrf
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H2_R1
