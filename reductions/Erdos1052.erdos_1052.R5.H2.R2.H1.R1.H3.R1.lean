import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1

/-- Fermat reduction of the exponent followed by odd-prime valuation lifting.
The linear divisor is prime to q for odd primes p at most q. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → p ≤ q → Odd e →
    ((1 + p ^ e) / (p + 1)).factorization q =
      (1 + p ^ Nat.gcd e (q - 1)).factorization q +
        (if q ∣ 1 + p ^ Nat.gcd e (q - 1) then e.factorization q else 0)

/-- Parity of the contributions at exponents dividing the group order. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    q ∈ n.primeFactors → Odd (n.factorization q) → 2 * padicValNat 2 n < q →
    (∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≤ q) →
    Even (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => Odd (n.factorization p)),
      (1 + p ^ Nat.gcd (n.factorization p) (q - 1)).factorization q)

/-- Parity of the contributions from q dividing the original exponents
at bases where the reduced power is minus one modulo q. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    q ∈ n.primeFactors → Odd (n.factorization q) → 2 * padicValNat 2 n < q →
    (∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≤ q) →
    Even (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => Odd (n.factorization p)),
      if q ∣ (1 + p ^ Nat.gcd (n.factorization p) (q - 1)) then (n.factorization p).factorization q else 0)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1.H3 := by
  rintro hLift ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n q hn hlarge hq he hbound hmax
  have hq2 : q ≠ 2 := by
    have := OMA.R_Erdos1052_erdos_1052_R5.one_le_padicValNat_two hn
    omega
  have hbase := ha n q hn ((le_max_left A B).trans_lt hlarge) hq he hbound hmax
  have hextra := hb n q hn ((le_max_right A B).trans_lt hlarge) hq he hbound hmax
  have hsum := hbase.add hextra
  rw [← Finset.sum_add_distrib] at hsum
  refine (congrArg (Even : ℕ → Prop) ?_).mpr hsum
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hmem, hodd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp hmem
  exact hLift p q _ (Nat.prime_of_mem_primeFactors hp') hp2
    (Nat.prime_of_mem_primeFactors hq) hq2 (hmax p hp' hodd) hodd

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1
