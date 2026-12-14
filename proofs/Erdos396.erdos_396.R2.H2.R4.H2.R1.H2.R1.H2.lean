import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1.H2 := by
  intro p q hp
  have := Fact.mk hp
  induction q using Nat.strong_induction_on with | _ q ih => ?_
  intro hd h
  rcases q.eq_zero_or_pos with rfl | hq
  · exact hp.ne_one (Nat.dvd_one.1 h)
  rw [Nat.digits_def' hp.one_lt hq] at hd
  have h0 := hd _ List.mem_cons_self
  have e : 2 * q = 2 * (q % p) + p * (2 * (q / p)) := by nlinarith [Nat.mod_add_div q p]
  rw [Nat.centralBinom_eq_two_mul_choose,
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * q) (k := q)).dvd_iff dvd_rfl, e,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp.pos, Nat.mod_eq_of_lt h0,
    Nat.div_eq_of_lt h0, zero_add] at h
  rcases hp.dvd_mul.1 h with h | h
  · have := (hp.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne').1 h
    rw [Nat.factorization_choose_eq_zero_of_lt h0] at this
    omega
  · exact ih _ (Nat.div_lt_self hq hp.one_lt) (fun d h => hd d (List.mem_cons_of_mem _ h))
      (by rwa [Nat.centralBinom_eq_two_mul_choose])
