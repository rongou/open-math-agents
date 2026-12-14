import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1

/-! Bound a fiber by the exponent available in the unitary divisor sum. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime →
    ∀ T : Finset ℕ, T ⊆ n.primeFactors →
    (∀ q ∈ T, r ∣ 1 + q ^ n.factorization q) →
    T.card ≤ (2 * n).factorization r

def H2 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q ∈ n.primeFactors →
    q % 12 = 7 → 3 ≤ n.factorization q → Odd (n.factorization q) →
    (2 * n).factorization (((1 + q ^ n.factorization q) / (1 + q)).minFac) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1.H3 := by
  rintro hcount ⟨B, hB⟩
  refine ⟨B, ?_⟩
  intro n hn r hr
  dsimp only
  let T := (n.primeFactors.filter (fun q => q % 12 = 7 ∧ 7 ≤ q ∧
    3 ≤ n.factorization q ∧ Odd (n.factorization q))).filter (fun q =>
      ((1 + q ^ n.factorization q) / (1 + q)).minFac = r)
  change T.card ≤ B
  by_cases h : T.Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨hps, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hmod, _, he, ho⟩ := Finset.mem_filter.mp hps
    have hb := hB n p hn hpn hmod he ho
    rw [hpr] at hb
    apply le_trans (hcount n r hn (Nat.prime_of_mem_primeFactors hr) T ?_ ?_) hb
    · intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · intro q hq
      obtain ⟨hqs, hqr⟩ := Finset.mem_filter.mp hq
      have hoq := (Finset.mem_filter.mp hqs).2.2.2.2
      have hd : 1 + q ∣ 1 + q ^ n.factorization q := by
        simpa [add_comm] using hoq.nat_add_dvd_pow_add_pow q 1
      rw [← hqr]
      exact (Nat.minFac_dvd _).trans (by
        exact ⟨1 + q, by rw [Nat.div_mul_cancel hd]⟩)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H3_R1
