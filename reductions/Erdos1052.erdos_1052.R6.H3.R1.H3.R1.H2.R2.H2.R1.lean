import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2

/-! A missing multiplicative order bounds the corresponding prime exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H2_R1

-- A primitive prime divisor at level j has the full prescribed order.
-- Starting at level two avoids the exceptional exponent six.
def H1 : Prop :=
  ∀ t q j : ℕ, q.Prime → q ≠ 2 → 2 ≤ j →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ (2 ^ t * q ^ j) + 1 ∧
      orderOf (2 : ZMod p) = 2 ^ (t + 1) * q ^ j

-- One order in each tower is absent from the prime divisors of all
-- three-free unitary perfect numbers with the specified two-adic index.
def H2 : Prop :=
  ∀ t q : ℕ, q.Prime → q ≠ 2 → ∃ j : ℕ, 2 ≤ j ∧
    ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
      (∃ v : ℕ, Odd v ∧ padicValNat 2 n = 2 ^ t * v) →
      p.Prime → p ∣ n → orderOf (2 : ZMod p) ≠ 2 ^ (t + 1) * q ^ j

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2.H2 := by
  intro hprim hgap t q hq
  by_cases htwo : q = 2
  · subst q
    exact ⟨0, fun n u _ _ hu _ => by
      simp [Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat]⟩
  obtain ⟨j, hj, hmiss⟩ := hgap t q hq htwo
  refine ⟨j - 1, ?_⟩
  intro n u hn h3 hu ha
  by_contra! hlarge
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨w, hw⟩ := (hq.pow_dvd_iff_le_factorization hu0).mpr (by omega : j ≤ u.factorization q)
  have hwodd := (Nat.odd_mul.mp (hw ▸ hu)).2
  obtain ⟨p, hp, hp2, hpd, hord⟩ := hprim t q j hq htwo hj
  have hlevel : 2 ^ (2 ^ t * q ^ j) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, hw, ← Nat.mul_assoc, pow_mul 2 (2 ^ t * q ^ j) w]
    simpa using hwodd.nat_add_dvd_pow_add_pow (x := 2 ^ (2 ^ t * q ^ j)) (y := 1)
  have hpos : 0 < padicValNat 2 n := by rw [ha]; positivity
  have hmem : 2 ∈ n.primeFactors := by
    rw [← Nat.factorization_def n Nat.prime_two] at hpos
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos hpos.ne', hn.2.ne'⟩
  have hd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1.prod_eq_two_mul hn,
      ← Nat.factorization_def n Nat.prime_two, Nat.add_comm]
    exact Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r) hmem
  have hpn := (hp.dvd_mul.mp (hpd.trans (hlevel.trans hd))).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  exact hmiss n p hn h3 ⟨u, hu, ha⟩ hp hpn hord

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H2_R1
