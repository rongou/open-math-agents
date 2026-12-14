import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2_H2_R1

-- Bound the prime bases occurring in the overlap.
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ a →
    ∀ q ∈ R, q ∣ 2 ^ a + 1 → q ≤ P

-- At each fixed prime, bound the depth of simultaneous divisibility.
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ a →
    q ∈ R → ∀ k ≤ n.factorization q, q ^ k ∣ 2 ^ a + 1 → k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2.H2 := by
  classical
  rintro ⟨P, hP⟩ hK
  let bound (q : ℕ) := if hp : q.Prime then (hK q hp).choose else 0
  refine ⟨(Finset.range (P + 1)).sup (fun q => q ^ bound q), ?_⟩
  intro n hn S R a hS hR ha q hq hd
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  obtain ⟨k, hkn, heq⟩ := (Nat.dvd_prime_pow hp).mp
    (Nat.gcd_dvd_left (q ^ n.factorization q) (2 ^ a + 1))
  have hkdiv := Nat.gcd_dvd_right (q ^ n.factorization q) (2 ^ a + 1)
  rw [heq] at hkdiv ⊢
  have hk : k ≤ bound q := by
    simpa [bound, hp] using (hK q hp).choose_spec n hn hS hR ha hq k hkn hkdiv
  have hmem : q ∈ Finset.range (P + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hP n hn hS hR ha q hq hd))
  exact (Nat.pow_le_pow_right hp.pos hk).trans
    (Finset.le_sup (f := fun r => r ^ bound r) hmem)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2_H2_R1
