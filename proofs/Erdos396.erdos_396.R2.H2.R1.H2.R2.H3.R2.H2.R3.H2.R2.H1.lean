import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R3.H2.R2.H1
-- Credit: @mjsechrest2

namespace OMA.P_Erdos396_Kummer

private lemma not_dvd_centralBinom_of_small_digits {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, (∀ r : ℕ, 2 * ((n / p ^ r) % p) < p) → ¬ p ∣ Nat.centralBinom n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hdig
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.centralBinom, hp.not_dvd_one]
    · have h0 : 2 * (n % p) < p := by simpa using hdig 0
      have hmod : (2 * n) % p = 2 * (n % p) := by
        have h1 := Nat.div_add_mod n p
        have h2 : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by linarith
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
      have hdiv : (2 * n) / p = 2 * (n / p) := by
        have h1 := Nat.div_add_mod n p
        have h2 : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by linarith
        rw [h2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h0, add_zero]
      have hlucas : (2 * n).choose n ≡
          ((2 * n) % p).choose (n % p) * ((2 * n) / p).choose (n / p) [MOD p] := by
        have : Fact p.Prime := ⟨hp⟩
        exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
      rw [hmod, hdiv] at hlucas
      have hndvd1 : ¬ p ∣ (2 * (n % p)).choose (n % p) := by
        intro hd
        have hfac_dvd : (2 * (n % p)).choose (n % p) ∣ (2 * (n % p)).factorial := by
          refine ⟨(n % p).factorial * (2 * (n % p) - n % p).factorial, ?_⟩
          rw [← mul_assoc]; exact (Nat.choose_mul_factorial_mul_factorial (show n % p ≤ 2 * (n % p) by omega)).symm
        have hp_fac : p ∣ (2 * (n % p)).factorial := dvd_trans hd hfac_dvd
        have hle : p ≤ 2 * (n % p) := hp.dvd_factorial.mp hp_fac
        omega
      have hndvd2 : ¬ p ∣ Nat.centralBinom (n / p) := by
        apply ih (n / p) (Nat.div_lt_self hn hp.one_lt)
        intro r
        have hpow : (n / p) / p ^ r = n / p ^ (r + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        rw [hpow]
        exact hdig (r + 1)
      intro hdvd
      rw [Nat.centralBinom_eq_two_mul_choose] at hdvd
      have hdvd_rhs : p ∣ (2 * (n % p)).choose (n % p) * (2 * (n / p)).choose (n / p) :=
        (Nat.ModEq.dvd_iff hlucas (dvd_refl p)).mp hdvd
      rcases hp.dvd_mul.mp hdvd_rhs with h1 | h2
      · exact hndvd1 h1
      · rw [← Nat.centralBinom_eq_two_mul_choose] at h2
        exact hndvd2 h2

end OMA.P_Erdos396_Kummer

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2.H1 := by
  intro p n hp hdvd
  by_contra h
  push Not at h
  exact OMA.P_Erdos396_Kummer.not_dvd_centralBinom_of_small_digits hp n h hdvd
