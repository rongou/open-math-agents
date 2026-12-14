import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1

/-! Bound the number of occupied orders using the divisor count of twice the binary exponent. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R1

/-- Bound the number of distinct primes dividing twice the odd binary exponent. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    (2 * n.factorization 2).primeFactors.card ≤ K

/-- Bound the multiplicity of each such prime independently of the prime and of n. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    ∀ q ∈ (2 * n.factorization 2).primeFactors, (2 * n.factorization 2).factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1.H1 := by
  classical
  rintro ⟨K, hk⟩ ⟨E, he⟩
  refine ⟨(E + 1) ^ K, fun n hn ha => ?_⟩
  let m := 2 * n.factorization 2
  have hm : m ≠ 0 := by dsimp [m]; have := ha.pos; omega
  apply (Finset.card_filter_le ..).trans
  change m.divisors.card ≤ (E + 1) ^ K
  rw [Nat.card_divisors hm]
  calc
    _ ≤ ∏ _q ∈ m.primeFactors, (E + 1) :=
      Finset.prod_le_prod' fun q hq => Nat.add_le_add_right (he n hn ha q hq) 1
    _ = (E + 1) ^ m.primeFactors.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (hk n hn ha)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R1
