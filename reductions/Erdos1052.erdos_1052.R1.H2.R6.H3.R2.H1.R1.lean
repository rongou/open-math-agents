import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R1

/-- All primes occurring in the residual cofactor belong to a fixed finite set. -/
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n q b k : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    0 < k → ¬ q ∣ b → padicValNat 2 n = q ^ k * b → q ∣ 2 ^ b + 1 →
    b.primeFactors ⊆ S

/-- Each fixed residual prime has uniformly bounded multiplicity. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ e : ℕ, ∀ n q b k : ℕ, Erdos1052.IsUnitaryPerfect n →
    q.Prime → q ≠ 2 → 0 < k → ¬ q ∣ b → padicValNat 2 n = q ^ k * b →
    q ∣ 2 ^ b + 1 → b.factorization p ≤ e

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2.H1 := by
  classical
  rintro ⟨S, hS⟩ hlocal
  let E (p : ℕ) := if hp : p.Prime then (hlocal p hp).choose else 0
  let bound (T : Finset ℕ) := ∏ p ∈ T, p ^ E p
  refine ⟨S.powerset.sup bound, ?_⟩
  intro n q b k hn hq hne hk hf ha hd
  have hb : b ≠ 0 := fun h => hf (h ▸ dvd_zero q)
  calc
    b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
      (Nat.prod_factorization_pow_eq_self hb).symm
    _ ≤ bound b.primeFactors := by
      apply Finset.prod_le_prod'
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      apply Nat.pow_le_pow_right hprime.pos
      simpa [E, hprime] using (hlocal p hprime).choose_spec n q b k hn hq hne hk hf ha hd
    _ ≤ _ := Finset.le_sup (f := bound)
      (Finset.mem_powerset.mpr (hS n q b k hn hq hne hk hf ha hd))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R1
