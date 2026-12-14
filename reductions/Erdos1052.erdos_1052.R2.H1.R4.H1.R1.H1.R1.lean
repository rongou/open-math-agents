import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1

def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → R_even.Nonempty → 3 ∉ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    7 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 8 * c_even →
    ∀ q ∈ R_even, q ^ n.factorization q ≤ B₁

def H2 : Prop :=
  ∀ (M : ℕ) (E : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ E, Nat.Prime q) → (∀ q ∈ E, q ^ e q ≤ M) →
    (∏ q ∈ E, q ^ e q) ∣ M.factorial

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1.H1 := by
  rintro ⟨M, hM⟩ hfac
  refine ⟨M.factorial, ?_⟩
  intro n hn S E c hS hE h3 ha hs hv hc hr
  apply Nat.le_of_dvd (Nat.factorial_pos M)
  apply hfac M E n.factorization
  · intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  · exact hM n hn hS hE h3 ha hs hv hc hr

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1
