import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H2_R2

/-- Count the primes in the seed and its cofactor separately. For even positive
a, every prime of the seed divides a square plus one and is one modulo four.
Its unitary sum therefore contributes a nontrivial odd factor to the cofactor. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let q := n / 2 ^ a / (2 ^ a + 1)
    Even a → 0 < a →
    (n.primeFactors.erase 2).card ≤ 2 * q.primeFactorsList.length

/-- Bound the total prime multiplicity left after the seed is removed from
the odd part in the repeated-witness family. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let q := n / 2 ^ a / (2 ^ a + 1)
    Even a → 50 ≤ a →
    (∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 6 = 1) →
    (∃ r ∈ n.primeFactors.erase 2, r % 3 = 2 ∧ r ∣ 2 ^ a + 1 ∧ r ∣ q) →
    q.primeFactorsList.length ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3.H2 := by
  rintro count ⟨C, mass⟩
  refine ⟨2 * C, ?_⟩
  rintro n ⟨hp, he, ha, _, _, _, _, hm, r, hr, hmod, _, hs, hd⟩ _
  let M := 2 ^ padicValNat 2 n + 1
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨t, ht⟩ := hd
  have hq : r ∣ n / 2 ^ padicValNat 2 n / M := by
    refine ⟨t, Nat.div_eq_of_eq_mul_left hM ?_⟩
    change n / 2 ^ padicValNat 2 n = r * M * t at ht
    rw [ht]
    ring
  exact (count n hp he (by omega)).trans
    (Nat.mul_le_mul_left 2 (mass n hp he ha (fun p h => (hm p h).2)
      ⟨r, hr, hmod, hs, hq⟩))

end OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H2_R2
