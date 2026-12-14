import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1

/-! Lifting the exponent separates the 5-adic valuation into a base term and an exponent term. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2

-- Control approximation of fourth roots of unity by contributing prime bases.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      padicValNat 5 (p ^ 4 - 1) ≤ A

-- Control powers of five in the multiplicities of contributing primes.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      padicValNat 5 (n.factorization p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A+B, ?_⟩
  intro n hn p hp hd
  let e := n.factorization p
  have he : e ≠ 0 := ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)).ne'
  have h5 : 5 ∣ 1 + p ^ e := (dvd_pow_self 5 (Nat.succ_ne_zero _)).trans hd
  have prime : Nat.Prime 5 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨prime⟩
  have hnd : ¬ 5 ∣ p := by
    intro h
    have h' := h.trans (dvd_pow_self p he)
    omega
  have hbase : 5 ∣ p^4 - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card prime (prime.coprime_iff_not_dvd.mpr hnd).symm)
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  have h4 : 1 < p^4 := one_lt_pow₀ hp1 (by decide)
  have hx : 0 < p^e := pow_pos (by omega) _
  have fac (x : ℕ) (h : 0 < x) : 1+x ∣ x^4-1 := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    refine ⟨y * ((y+1)^2 + 1), ?_⟩
    apply Nat.sub_eq_of_eq_add
    simp only [Nat.succ_eq_add_one]
    ring
  have ht := hd.trans (fac (p^e) hx)
  rw [← pow_mul, Nat.mul_comm e 4, pow_mul] at ht
  have hpos : 1 < (p^4)^e := one_lt_pow₀ h4 he
  have hl := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hpos)).mp ht
  have lift := padicValNat.pow_sub_pow (p := 5) (by decide : Odd 5) h4 hbase
    (fun h => hnd (prime.dvd_of_dvd_pow h)) he
  simp only [one_pow] at lift
  have ha := hA n hn p hp h5
  have hb := hB n hn p hp h5
  change padicValNat 5 e ≤ B at hb
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2
