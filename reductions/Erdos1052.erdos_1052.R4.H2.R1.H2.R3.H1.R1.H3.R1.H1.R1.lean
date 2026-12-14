import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1

/-! Odd valuation in the balance product requires odd valuation in some factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H1_R1

-- Prime divisors occurring to odd order in the contribution from the base two.
def H1 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ∈ n.primeFactors →
    ∀ q : ℕ, q.Prime → Odd ((1 + 2 ^ n.factorization 2).factorization q) →
      ¬ 3 ^ a ∣ q + 1

-- Prime divisors occurring to odd order in a single odd-base contribution.
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → ∀ q : ℕ, q.Prime →
      Odd ((1 + p ^ n.factorization p).factorization q) → ¬ 3 ^ b ∣ q + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1.H1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  let k := max 2 (max a b)
  refine ⟨k, ?_⟩
  intro n hn q hq ho hd
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ (3 : ℕ) ^ 2 ∣ 2 + 1)
      ((pow_dvd_pow 3 (le_max_left 2 (max a b))).trans hd)
  have he := congrArg (fun m : ℕ => m.factorization q)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)), zero_add] at he
  have hall : ∀ p ∈ n.primeFactors, Even ((1 + p ^ n.factorization p).factorization q) := by
    intro p hmem
    apply Nat.not_odd_iff_even.mp
    intro hodd
    by_cases e : p = 2
    · subst p
      exact ha n hn hmem q hp hodd ((pow_dvd_pow 3
        ((le_max_left a b).trans (le_max_right 2 (max a b)))).trans hd)
    · exact hb n hn p hmem e q hp hodd ((pow_dvd_pow 3
        ((le_max_right a b).trans (le_max_right 2 (max a b)))).trans hd)
  rw [← he] at ho
  exact (Nat.not_odd_iff_even.mpr (Finset.even_sum _ hall)) ho

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H1_R1
