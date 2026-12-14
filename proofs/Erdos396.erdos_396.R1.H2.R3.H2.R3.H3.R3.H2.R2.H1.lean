import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R2
import Mathlib

/-!
Proof of `H1` of the reduction `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R2`
(reduction by mattdorman, PR 76277).

Put `v = padicValNat p (n - i)` and `L = Nat.log p (2 * n)`. Since `p ∣ n - i > 0`, `1 ≤ v`, and
`p ^ v ≤ n - i < 2 * n` gives `v ≤ L`, so the sum over `Icc 1 L` splits at `v`. For `1 ≤ j ≤ v`,
`p ^ j ∣ n - i` and `i < p ≤ p ^ j`, so with `n = p ^ j * m + i` the carry term is `(2 * i) / p ^ j`.
That is `(2 * i) / p` at `j = 1` and `0` for `j ≥ 2`, because `2 * i < 2 * p ≤ p ^ 2 ≤ p ^ j`.
-/

open Finset
/-- When `p ^ j` divides `n - i` and `i < p ^ j`, the Legendre carry term at `j` is `(2 * i) / p ^ j`. -/
theorem desk2_carry_term (p j n i : ℕ) (hpos : 0 < p ^ j) (hi : i < p ^ j) (hin : i ≤ n)
    (hd : p ^ j ∣ n - i) : (2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * i) / p ^ j := by
  obtain ⟨m, hm⟩ := hd
  have hn : n = p ^ j * m + i := by omega
  have h1 : n / p ^ j = m := by
    rw [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, add_zero]
  have h2 : (2 * n) / p ^ j = 2 * m + (2 * i) / p ^ j := by
    rw [show 2 * n = p ^ j * (2 * m) + 2 * i by rw [hn]; ring, Nat.mul_add_div hpos]
  rw [h1, h2, Nat.add_sub_cancel_left]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R2.H1 := by
  intro p k n i hp hkp hik hkn hdvd
  have := Fact.mk hp
  have hp2 : 2 ≤ p := hp.two_le
  have hni : 0 < n - i := by omega
  have hv1 : 1 ≤ padicValNat p (n - i) := one_le_padicValNat_of_dvd hni.ne' hdvd
  have hpv : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
  have hvL : padicValNat p (n - i) ≤ Nat.log p (2 * n) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    calc p ^ padicValNat p (n - i) ≤ n - i := Nat.le_of_dvd hni hpv
      _ ≤ 2 * n := by omega
  set v := padicValNat p (n - i) with hv
  set L := Nat.log p (2 * n) with hL
  set f : ℕ → ℕ := fun j => (2 * n) / p ^ j - 2 * (n / p ^ j) with hf
  have hsplit : ∑ j ∈ Icc 1 L, f j = ∑ j ∈ Icc 1 v, f j + ∑ j ∈ Icc (v + 1) L, f j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have hlow : ∑ j ∈ Icc 1 v, f j = (2 * i) / p := by
    rw [Finset.sum_eq_single_of_mem 1 (by simp; omega)]
    · have := desk2_carry_term p 1 n i (by positivity) (by rw [pow_one]; omega) (by omega)
        (by rw [pow_one]; exact hdvd)
      simpa [hf] using this
    · intro j hj hj1
      rw [Finset.mem_Icc] at hj
      have hpj : 0 < p ^ j := by positivity
      have hpp : p ≤ p ^ j := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj.1
      have hdj : p ^ j ∣ n - i := (pow_dvd_pow p hj.2).trans hpv
      have hc := desk2_carry_term p j n i hpj (by omega) (by omega) hdj
      simp only [hf]
      rw [hc]
      apply Nat.div_eq_of_lt
      have hp2j : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 * p ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hp2
      omega
  show ∑ j ∈ Icc 1 L, f j = (2 * i) / p + ∑ j ∈ Icc (v + 1) L, f j
  rw [hsplit, hlow]

