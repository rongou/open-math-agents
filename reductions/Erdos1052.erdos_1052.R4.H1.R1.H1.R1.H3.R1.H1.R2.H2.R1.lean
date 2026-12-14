import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1

/-- Primitive divisors at odd prime-power levels beyond the exceptional order six. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    ∀ q j : ℕ, q.Prime → q ≠ 2 → 2 ≤ j → q ^ j ∣ n.factorization 2 →
      ∃ p ∈ n.primeFactors, orderOf (2 : ZMod p) = 2 * q ^ j

/-- Every odd-prime tower has a missing order within uniformly many initial levels. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ j : ℕ, 2 ≤ j ∧ j ≤ B ∧
      ∀ p ∈ n.primeFactors, orderOf (2 : ZMod p) ≠ 2 * q ^ j

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2.H2 := by
  rintro hforce ⟨B, hgap⟩
  refine ⟨B + 1, fun n hn ha q hq => ?_⟩
  have hp := Nat.prime_of_mem_primeFactors hq
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) ha.pos.ne', Finsupp.add_apply]
  by_cases he : q = 2
  · subst q
    have hnd : ¬ 2 ∣ n.factorization 2 := by
      obtain ⟨k, hk⟩ := ha
      omega
    simp [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.Prime.factorization_self Nat.prime_two]
  · have hnd : ¬ q ∣ 2 := fun h => he ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
    obtain ⟨j, hj, hjB, hmiss⟩ := hgap n hn ha q hp he
    by_contra! hlarge
    have hd : q ^ j ∣ n.factorization 2 :=
      (pow_dvd_pow q (by omega : j ≤ (n.factorization 2).factorization q)).trans
        (Nat.ordProj_dvd _ _)
    obtain ⟨p, hpn, hord⟩ := hforce n hn ha q j hp he hj hd
    exact hmiss p hpn hord

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1
