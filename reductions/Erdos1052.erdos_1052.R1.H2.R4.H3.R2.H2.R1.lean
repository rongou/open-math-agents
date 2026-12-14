import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2

/-! A square divisor gives either exponent divisibility or a Wieferich congruence,
by considering the multiplicative order of the base modulo the prime square. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H2_R1

/-- Bound the levels for primes occurring in the exponent of a contributing prime power. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    ∀ p ∈ n.primeFactors, q ∣ 1 + p ^ n.factorization p →
    q ∣ n.factorization p → (1 + q).factorization 2 ≤ B

/-- Bound the levels for contributing bases satisfying the Wieferich congruence. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    ∀ p ∈ n.primeFactors, q ∣ 1 + p ^ n.factorization p →
    p ^ (q - 1) ≡ 1 [MOD q ^ 2] → (1 + q).factorization 2 ≤ B

private lemma exponent_or_wieferich {p q e : ℕ} (hq : q.Prime)
    (hne : q ≠ 2) (he : 0 < e) (hs : q ^ 2 ∣ 1 + p ^ e) :
    q ∣ e ∨ p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hd : q ∣ 1 + p ^ e := dvd_trans (by simp [pow_two]) hs
  have hqp : ¬ q ∣ p := by
    intro h
    have hpow := h.trans (dvd_pow_self p he.ne')
    exact hq.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  let x : ZMod (q ^ 2) := p
  have hx : x ^ e = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hs
    push_cast at hz
    change 1 + x ^ e = 0 at hz
    linear_combination hz
  have ho : orderOf x ∣ e * 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hx]; norm_num)
  by_cases h : q ∣ orderOf x
  · exact Or.inl ((hq.dvd_mul.mp (h.trans ho)).resolve_right
      (fun htwo => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp htwo)))
  right
  have hcop := (hq.coprime_iff_not_dvd.mpr hqp).symm.pow_right 2
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hcop)
  push_cast at hz
  have ht : orderOf x ∣ q * (q - 1) := by
    have hφ := orderOf_dvd_of_pow_eq_one hz
    simpa [Nat.totient_prime_pow_succ hq 1, x] using hφ
  have hsmall := (hq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left ht
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  push_cast
  exact orderOf_dvd_iff_pow_eq_one.mp hsmall

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  rintro n hn hns q hq hne hodd ⟨p, hp, hs⟩
  have hd : q ∣ 1 + p ^ n.factorization p := dvd_trans (by simp [pow_two]) hs
  rcases exponent_or_wieferich
      (Nat.prime_of_mem_primeFactors hq) hne 
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors hp)) hs with h | h
  · exact (ha n hn hns q hq hne hodd p hp hd h).trans (le_max_left _ _)
  · exact (hb n hn hns q hq hne hodd p hp hd h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H2_R1
