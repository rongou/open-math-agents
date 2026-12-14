import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1

/-! Split odd-exponent contributions between the linear factor and its cofactor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 5 →
    padicValNat 2 (p - 1) = 2 →
      (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧
        p ∣ q + 1)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 5 →
    padicValNat 2 (p - 1) = 2 →
      (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧
        p ∣ (q ^ n.factorization q + 1) / (q + 1))).card ≤ K

private lemma lift_exponent :
  ∀ p q e : ℕ, p.Prime → q.Prime → q ≠ p →
    p ∣ 1 + q ^ (e % (p - 1)) → p ∣ 1 + q ^ e := by
  intro p q e hp hq hne hd
  have hperiod := Nat.ModEq.pow_totient ((Nat.coprime_primes hq hp).mpr hne)
  rw [Nat.totient_prime hp] at hperiod
  have hpow : Nat.ModEq p (q ^ e) (q ^ (e % (p - 1))) := by
    conv_lhs => rw [← Nat.mod_add_div e (p - 1), pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (q ^ (e % (p - 1)))).mul (hperiod.pow (e / (p - 1)))
  exact ((hpow.add_left 1).dvd_iff (dvd_refl p)).mpr hd

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn hc p hp hne hmod hv
  specialize hA n hn hc p hp hne hmod hv
  specialize hB n hn hc p hp hne hmod hv
  apply le_trans _ (Nat.add_le_add hA hB)
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hm, ho, hqp, hd⟩ := Finset.mem_filter.mp hq
  have hodd : Odd (n.factorization q) := Nat.odd_iff.mpr ho
  have hlin : q + 1 ∣ q ^ n.factorization q + 1 := by
    simpa using hodd.nat_add_dvd_pow_add_pow (x := q) (y := 1)
  have hfull : p ∣ q ^ n.factorization q + 1 := by
    simpa only [Nat.add_comm 1] using
      lift_exponent p q _ hp (Nat.prime_of_mem_primeFactors hm) hqp hd
  rw [← Nat.div_mul_cancel hlin] at hfull
  apply Finset.mem_union.mpr
  rcases hp.dvd_mul.mp hfull with h | h
  · exact Or.inr (Finset.mem_filter.mpr ⟨hm, ho, h⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hm, ho, h⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1
