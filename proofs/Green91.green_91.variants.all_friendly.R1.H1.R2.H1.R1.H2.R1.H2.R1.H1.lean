import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

open Finset Filter

namespace Green91H1Proof

private lemma choose_le_pow (m j : ℕ) (hj : j ≤ m / 100) :
    (m.choose j : ℝ) ≤ ((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ (m / 100) := by
  have hjm : j ≤ m := le_trans hj (Nat.div_le_self m 100)
  have hterm : ((1 : ℝ) / 100) ^ j * (m.choose j : ℝ) ≤ ((101 : ℝ) / 100) ^ m := by
    have hbin : ((1 : ℝ) / 100 + 1) ^ m =
        ∑ i ∈ range (m + 1), ((1 : ℝ) / 100) ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ) :=
      add_pow ((1 : ℝ) / 100) 1 m
    have hmem : j ∈ range (m + 1) := mem_range.mpr (Nat.lt_succ_of_le hjm)
    have hle := single_le_sum
      (f := fun i => ((1 : ℝ) / 100) ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ))
      (fun i _ => by positivity) hmem
    rw [← hbin] at hle
    have h101 : ((1 : ℝ) / 100 + 1) = (101 : ℝ) / 100 := by norm_num
    rw [h101, one_pow, mul_one] at hle
    exact hle
  have h100j : (m.choose j : ℝ) ≤ ((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ j := by
    have hmul := mul_le_mul_of_nonneg_right hterm (by positivity : (0 : ℝ) ≤ (100 : ℝ) ^ j)
    have hcancel : ((1 : ℝ) / 100) ^ j * (m.choose j : ℝ) * (100 : ℝ) ^ j = (m.choose j : ℝ) := by
      calc ((1 : ℝ) / 100) ^ j * (m.choose j : ℝ) * (100 : ℝ) ^ j
          = (((1 : ℝ) / 100) * 100) ^ j * (m.choose j : ℝ) := by rw [mul_pow]; ring
        _ = (m.choose j : ℝ) := by norm_num
    rwa [hcancel] at hmul
  have hpow : (100 : ℝ) ^ j ≤ (100 : ℝ) ^ (m / 100) :=
    pow_le_pow_right₀ (by norm_num) hj
  exact le_trans h100j (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma tail_sq_le (m : ℕ) :
    (((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ (m / 100)) ^ 2 ≤ ((7 : ℝ) / 6) ^ m := by
  set t := m / 100
  set r := m % 100
  have hm : m = 100 * t + r := (Nat.div_add_mod m 100).symm
  have hbase : (((101 : ℝ) / 100) ^ 100 * 100) ^ 2 ≤ ((7 : ℝ) / 6) ^ 100 := by norm_num
  have hrem : ((101 : ℝ) / 100) ^ 2 ≤ (7 : ℝ) / 6 := by norm_num
  have h1 : (((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ t) ^ 2 =
      ((((101 : ℝ) / 100) ^ 100 * 100) ^ 2) ^ t * (((101 : ℝ) / 100) ^ 2) ^ r := by
    rw [hm, pow_add, pow_mul]
    have ha : ((((101 : ℝ) / 100) ^ 100) ^ t) ^ 2 = ((((101 : ℝ) / 100) ^ 100) ^ 2) ^ t := by
      rw [← pow_mul, mul_comm t 2, pow_mul]
    have hb : (((101 : ℝ) / 100) ^ r) ^ 2 = (((101 : ℝ) / 100) ^ 2) ^ r := by
      rw [← pow_mul, mul_comm r 2, pow_mul]
    have hc : ((100 : ℝ) ^ t) ^ 2 = ((100 : ℝ) ^ 2) ^ t := by
      rw [← pow_mul, mul_comm t 2, pow_mul]
    rw [mul_pow, mul_pow, ha, hb, hc, mul_pow, mul_pow]
    ring
  rw [h1]
  have h2 : (((((101 : ℝ) / 100) ^ 100 * 100) ^ 2) ^ t) ≤ (((7 : ℝ) / 6) ^ 100) ^ t :=
    pow_le_pow_left₀ (by positivity) hbase t
  have h3 : ((((101 : ℝ) / 100) ^ 2) ^ r) ≤ ((7 : ℝ) / 6) ^ r :=
    pow_le_pow_left₀ (by positivity) hrem r
  calc ((((101 : ℝ) / 100) ^ 100 * 100) ^ 2) ^ t * (((101 : ℝ) / 100) ^ 2) ^ r
      ≤ (((7 : ℝ) / 6) ^ 100) ^ t * ((7 : ℝ) / 6) ^ r :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = ((7 : ℝ) / 6) ^ (100 * t + r) := by rw [pow_add, pow_mul]
    _ = ((7 : ℝ) / 6) ^ m := by rw [← hm]

private lemma linear_le_exp (m : ℕ) (hm : 200 ≤ m) :
    (m + 1 : ℝ) ≤ ((36 : ℝ) / 35) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_real : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k + 1 : ℕ) + 1 : ℝ) ≤ ((36 : ℝ) / 35) * ((k : ℝ) + 1) := by
      push_cast
      linarith
    calc ((k + 1 : ℕ) + 1 : ℝ)
        ≤ ((36 : ℝ) / 35) * ((k : ℝ) + 1) := hstep
      _ ≤ ((36 : ℝ) / 35) * ((36 : ℝ) / 35) ^ k :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((36 : ℝ) / 35) ^ (k + 1) := by rw [pow_succ']

end Green91H1Proof

theorem OMA.solution :
    OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  rw [OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1]
  rw [Filter.eventually_atTop]
  refine ⟨200, fun m hm => ?_⟩
  let S := (range (m + 1)).filter (fun k : ℕ => k < m / 100 ∨ m - m / 100 < k)
  have hterm : ∀ k ∈ S, (m.choose k : ℝ) ^ 2 ≤ ((7 : ℝ) / 6) ^ m := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    have hcond : k < m / 100 ∨ m - m / 100 < k := (mem_filter.mp hk).2
    have hch : (m.choose k : ℝ) ≤ ((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ (m / 100) := by
      rcases hcond with hlt | hgt
      · exact Green91H1Proof.choose_le_pow m k (le_of_lt hlt)
      · rw [← Nat.choose_symm hkm]
        exact Green91H1Proof.choose_le_pow m (m - k) (by omega)
    calc (m.choose k : ℝ) ^ 2
        ≤ (((101 : ℝ) / 100) ^ m * (100 : ℝ) ^ (m / 100)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hch 2
      _ ≤ ((7 : ℝ) / 6) ^ m := Green91H1Proof.tail_sq_le m
  have hsum : ∑ k ∈ S, (m.choose k : ℝ) ^ 2 ≤ (S.card : ℝ) * ((7 : ℝ) / 6) ^ m := by
    calc ∑ k ∈ S, (m.choose k : ℝ) ^ 2
        ≤ ∑ _k ∈ S, ((7 : ℝ) / 6) ^ m := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * ((7 : ℝ) / 6) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≤ (m + 1 : ℝ) := by
    have hle : S.card ≤ (range (m + 1)).card := Finset.card_filter_le _ _
    rw [Finset.card_range] at hle
    exact_mod_cast hle
  calc ∑ k ∈ S, (m.choose k : ℝ) ^ 2
      ≤ (S.card : ℝ) * ((7 : ℝ) / 6) ^ m := hsum
    _ ≤ (m + 1 : ℝ) * ((7 : ℝ) / 6) ^ m :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ((36 : ℝ) / 35) ^ m * ((7 : ℝ) / 6) ^ m :=
        mul_le_mul_of_nonneg_right (Green91H1Proof.linear_le_exp m hm) (by positivity)
    _ = ((6 : ℝ) / 5) ^ m := by rw [← mul_pow]; norm_num
