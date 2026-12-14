import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R1

-- Step Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H3.R1.H3.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H3.R1.H3.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H3.R1.H3.R2.H1.lean

/-! Count selected prime powers in the unitary divisor product. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro n p hn hp hpgt S hS hdata
  let g := fun q : ℕ => 1 + q ^ n.factorization q
  have each : ∀ q ∈ S, p ∣ g q := by
    intro q hq
    obtain ⟨he, hd⟩ := hdata q hq
    have hprime := Nat.prime_of_mem_primeFactors (hS hq)
    rcases hprime.eq_two_or_odd with rfl | hodd
    · norm_num at hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · have even : (q ^ 2 + 1) % 2 = 0 := by
        simp [Nat.add_mod, Nat.pow_mod q 2 2, hodd]
      have hfull : p ∣ q ^ 2 + 1 := by
        have h := dvd_mul_of_dvd_left hd 2
        rwa [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero even)] at h
      have oddExp : Odd (n.factorization q / 2) :=
        ⟨n.factorization q / 4, by omega⟩
      have hexp : 2 * (n.factorization q / 2) = n.factorization q := by omega
      apply hfull.trans
      change q ^ 2 + 1 ∣ 1 + q ^ n.factorization q
      rw [← hexp, pow_mul, Nat.add_comm 1]
      simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (q ^ 2) 1
  have hd := Finset.prod_dvd_prod_of_subset _ _ g hS
  have bal : ∏ q ∈ n.primeFactors, g q = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  rw [bal] at hd
  have power : p ^ S.card ∣ 2 * n := by
    simpa using (Finset.prod_dvd_prod_of_dvd (fun _ => p) g each).trans hd
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
    (mul_ne_zero (by decide) hn.2.ne')).mpr power p
  have hp2 : p ≠ 2 := by omega
  simpa [hp.factorization_pow, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Nat.prime_two.factorization, hp2] using hv
