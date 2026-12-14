import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H2_R1

open scoped BigOperators

/-- Only bounded odd primes can occur with multiplicity at least two. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → q ≤ A

/-- Each fixed odd prime has bounded multiplicity across unitary perfect numbers. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ E : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3.H2 := by
  rintro ⟨A, hA⟩ hE
  classical
  let bound (q : ℕ) := if h : q.Prime ∧ q ≠ 2 then (hE q h.1 h.2).choose else 0
  refine ⟨∑ r ∈ Finset.range (A + 1), (1 + r ^ bound r), ?_⟩
  intro n hn _ p _ _ _ q hq hodd hrep hd
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hbase := hA n hn q hq hodd hrep
  have hexp : n.factorization q ≤ bound q := by
    simpa [bound, hprime, hodd] using (hE q hprime hodd).choose_spec n hn
  calc
    p ≤ 1 + q ^ n.factorization q := Nat.le_of_dvd (by positivity) hd
    _ ≤ 1 + q ^ bound q := Nat.add_le_add_left (Nat.pow_le_pow_right hprime.pos hexp) 1
    _ ≤ _ := Finset.single_le_sum (f := fun r => 1 + r ^ bound r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : q < A + 1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H2_R1
