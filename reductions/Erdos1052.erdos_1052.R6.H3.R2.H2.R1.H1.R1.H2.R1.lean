import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1

-- Only finitely many odd primes can occur with multiplicity at least two.
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → 2 ≤ n.factorization p → p ∈ S

-- For each fixed odd prime the possible multiplicities are bounded.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ e : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n → n.factorization p ≤ e

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨S, hS⟩ he
  let e (p : ℕ) := if h : p.Prime ∧ p ≠ 2 then (he p h.1 h.2).choose else 0
  refine ⟨1 + S.sup (fun p => p ^ e p), ?_⟩
  intro n hn ha hr hm h25 h41 p hp hodd hrep q _ _ hdiv
  have prime := Nat.prime_of_mem_primeFactors hp
  have mem := hS n hn ha hr hm h25 h41 p hp hodd hrep
  have hexp : n.factorization p ≤ e p := by
    simpa [e, prime, hodd] using (he p prime hodd).choose_spec n hn ha hr hm h25 h41
  apply (Nat.le_of_dvd (by positivity) hdiv).trans
  exact Nat.add_le_add_left
    ((Nat.pow_le_pow_right prime.pos hexp).trans (Finset.le_sup (f := fun r => r ^ e r) mem)) 1

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1
