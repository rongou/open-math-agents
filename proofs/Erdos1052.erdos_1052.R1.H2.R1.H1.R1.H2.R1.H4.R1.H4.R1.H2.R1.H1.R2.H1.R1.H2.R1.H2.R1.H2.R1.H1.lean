import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
The case where the exponent of 11 is 512 modulo 1024 in the reduction of Erdős problem 1052.

Credit: @asieke
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
  (ud_pow_add_one_dvd ledger3_kill)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS he _ _ ha _ _ _ _
  exfalso
  have ha4 : padicValNat 2 n % 4 = 2 := by omega
  have h11sq : 11 ^ 2 ∣ n := ((hS 11).mpr rfl).2.2
  have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 11 (by decide : 2 ≠ 0)).trans h11sq, hn.2.ne'⟩
  have hpow : 11 ^ 512 + 1 ∣ 2 * n := ud_pow_add_one_dvd hn h11 he
  have hcert : 1578535964835518545627495431146947018052208210150401 ∣ 11 ^ 512 + 1 :=
    Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact ledger3_kill hn hS (by decide) (by decide) ha4 (hcert.trans hpow)
    (by decide) (by decide) (by decide) (by decide)

