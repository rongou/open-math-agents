import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro p n hp
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  have hj_icc := Finset.mem_Icc.mp hj.1
  have hj_lt : j < 2 * n + 1 :=
    lt_of_le_of_lt (hj_icc.2.trans (Nat.log_le_self p (2 * n))) (Nat.lt_succ_self _)
  refine ⟨Finset.mem_Ico.mpr ⟨hj_icc.1, hj_lt⟩, ?_⟩
  have hj1 : 1 ≤ j := hj_icc.1
  have hdig := hj.2
  have hpow : p ^ j = p ^ (j - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hj1]
  have hr_pos : 0 < p ^ (j - 1) := pow_pos hp.pos (j - 1)
  have h1 : n = p ^ j * ((n / p ^ (j - 1)) / p) + (p ^ (j - 1) * ((n / p ^ (j - 1)) % p) + n % p ^ (j - 1)) := by
    calc n = p ^ (j - 1) * (n / p ^ (j - 1)) + n % p ^ (j - 1) := (Nat.div_add_mod n (p ^ (j - 1))).symm
      _ = p ^ (j - 1) * (p * ((n / p ^ (j - 1)) / p) + (n / p ^ (j - 1)) % p) + n % p ^ (j - 1) := by
          rw [Nat.div_add_mod (n / p ^ (j - 1)) p]
      _ = _ := by rw [hpow]; ring
  have hlt : p ^ (j - 1) * ((n / p ^ (j - 1)) % p) + n % p ^ (j - 1) < p ^ j := by
    have ha := Nat.mod_lt n hr_pos
    have hb : (n / p ^ (j - 1)) % p + 1 ≤ p := Nat.mod_lt (n / p ^ (j - 1)) hp.pos
    have hmul := Nat.mul_le_mul_left (p ^ (j - 1)) hb
    rw [Nat.mul_add, mul_one] at hmul
    rw [hpow]; omega
  have hmod_eq : n % p ^ j = p ^ (j - 1) * ((n / p ^ (j - 1)) % p) + n % p ^ (j - 1) := by
    conv_lhs => rw [h1]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hcarry : p ^ j ≤ 2 * (n % p ^ j) :=
    calc p ^ j = p ^ (j - 1) * p := hpow
      _ ≤ p ^ (j - 1) * (2 * ((n / p ^ (j - 1)) % p)) := Nat.mul_le_mul_left (p ^ (j - 1)) hdig
      _ = 2 * (p ^ (j - 1) * ((n / p ^ (j - 1)) % p)) := by ring
      _ ≤ 2 * (p ^ (j - 1) * ((n / p ^ (j - 1)) % p) + n % p ^ (j - 1)) :=
          Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
      _ = 2 * (n % p ^ j) := by rw [hmod_eq]
  exact hcarry
