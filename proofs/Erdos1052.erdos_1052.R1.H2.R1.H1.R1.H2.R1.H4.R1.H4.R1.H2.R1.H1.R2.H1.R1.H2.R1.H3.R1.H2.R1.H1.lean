import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H2_R1

/-! The unitary perfect case where the exponent of 11 is 512 modulo 1024. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H2.R1
-- Credit: @asieke
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →     n.factorization 11 % 1024 = 512 →     padicValNat 2 n % 20 ≠ 10 →     padicValNat 2 n % 28 ≠ 14 →     padicValNat 2 n % 12 = 10 →     7 ∣ n →     ¬ 13 ∣ n →     31 ∣ n →     127 ∣ n →     (∃ C ∈ ([{7, 31, 43, 61, 127, 223, 241}, {7, 31, 43, 61, 127, 241, 307}, {7, 31, 43, 61, 127, 241, 967}] : List (Finset ℕ)), ∀ p ∈ C, p ∣ n) →     padicValNat 2 n ≤ A  -- the case 1024 | v_11(n).

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H2_R1
  (ledger3_kill ud_pow_add_one_dvd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS he _ _ ha12
  have ha4 : padicValNat 2 n % 4 = 2 := by omega
  have h11 : 11 ∣ n := (dvd_pow_self 11 two_ne_zero).trans ((hS 11).mpr rfl).2.2
  have h11mem : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hn.2.ne'⟩
  have hpow : 11 ^ 512 + 1 ∣ 2 * n := ud_pow_add_one_dvd hn h11mem he
  have hdiv : 1578535964835518545627495431146947018052208210150401 ∣ 11 ^ 512 + 1 :=
    Nat.dvd_of_mod_eq_zero (by decide +kernel)
  -- The odd divisor contributes a second source of 3 alongside the factor from 5.
  exact False.elim (ledger3_kill hn hS (by decide) (by decide) ha4 (hdiv.trans hpow)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

