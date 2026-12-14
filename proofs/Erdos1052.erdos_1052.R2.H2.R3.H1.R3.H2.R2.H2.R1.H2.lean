import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2.R1.H2
-- Credit: @quenzburn

open Finset

namespace T3

open Finset

theorem mers_eq (q : ℕ) (h : ordCompl[2] (1 + q) = 1) :
    2 ^ ((1 + q).factorization 2) = 1 + q := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [h, mul_one] at this
  exact this

theorem mers1 (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (h : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) := by
  have he := mers_eq q h
  set k := (1 + q).factorization 2
  have hk3 : 3 ≤ k := by
    by_contra hc
    push Not at hc
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hk3, ?_⟩
  have hq' : (2 ^ k - 1).Prime := by
    have : 2 ^ k - 1 = q := by omega
    rw [this]; exact hq
  exact (Nat.prime_of_pow_sub_one_prime (by omega) hq').2

theorem mod12 (j : ℕ) (hj : 1 ≤ j) : 4 ^ j % 12 = 4 := by
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · rw [pow_succ, Nat.mul_mod, ih hn]

theorem mers2 (q a : ℕ) (hq : q.Prime) (h3 : 3 < q) (h : ordCompl[2] (1 + q) = 1) :
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 := by
  obtain ⟨hk3, hkp⟩ := mers1 q hq h3 h
  have he := mers_eq q h
  set k := (1 + q).factorization 2
  have hodd : Odd k := hkp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hodd
  have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
  refine ⟨by omega, ?_, ?_⟩
  · have hm := mod12 j (by omega)
    have : 2 ^ k = 2 * 4 ^ j := by
      rw [hj, pow_succ, mul_comm, pow_mul]; norm_num
    omega
  · intro hd
    have hmod : 2 ^ k ≡ 1 [MOD q] := by
      have : 2 ^ k = q + 1 := by omega
      rw [this]; exact (Nat.add_modEq_left)
    have h2a : 2 ^ a ≡ 2 ^ (a % k) [MOD q] := by
      conv_lhs => rw [← Nat.div_add_mod a k, pow_add, pow_mul]
      have := (hmod.pow (a / k)).mul_right (2 ^ (a % k))
      simpa using this
    have hd2 : q ∣ 2 ^ (a % k) + 1 := by
      exact (Nat.ModEq.dvd_iff (h2a.add_right 1) (dvd_refl q)).mp hd
    have hlt : a % k < k := Nat.mod_lt _ (by omega)
    have hle : 2 ^ (a % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : 4 ≤ 2 ^ (k - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have := Nat.le_of_dvd (by positivity) hd2
    omega

end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H2
  exact T3.mers2
