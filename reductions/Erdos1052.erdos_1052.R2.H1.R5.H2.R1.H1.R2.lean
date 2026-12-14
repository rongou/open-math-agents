import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.factorization 3 ≤ 1 → 3 ≤ n.factorization 2 →
    ∀ p ∈ n.primeFactors, p ≠ 2 → 2 ≤ n.factorization p → p ^ n.factorization p ≤ K

def H2 : Prop :=
  ∀ (K : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ s, p.Prime ∧ p ^ e p ≤ K) →
    (∏ p ∈ s, p ^ e p) ∣ K.factorial

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1.H1 := by
  rintro ⟨K, hK⟩ hprod
  refine ⟨K.factorial, K.factorial, fun n hn hS _ h3 h2 _ _ _ _ _ => ?_⟩
  have bound (r : ℕ) :
      (∏ p ∈ n.primeFactors.filter
        (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = r),
        p ^ n.factorization p) ≤ K.factorial := by
    apply Nat.le_of_dvd (Nat.factorial_pos K)
    apply hprod
    intro p hp
    obtain ⟨hm, hp2, he, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, hK n hn hS h3 h2 p hm hp2
      (OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1.two_le_val_of_mem_primeFactors_ne_one hm he)⟩
  exact ⟨bound 1, bound 3⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R2
