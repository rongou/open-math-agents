import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1
import Mathlib

/-!
Reduction `oeis-a006093.R2.H2.R1.H1.R1.H1.R1` of step `H1` of `oeis-a006093.R2.H2.R1.H1.R1`:
non-collision of `intervalSum 1 m i j` and `intervalSum 1 m s t` for `m ≥ 2` and `i ≤ j < s ≤ t`.

1. Eliminates all cases with `t - s ≤ j - i` (including all `s = t` singletons) via termwise
   comparison of `1 / (p_{k-1} + 1)^m`.
2. Proves `2 * k + 1 ≤ Nat.nth Nat.Prime k` for `k ≥ 1` and telescoping tail bounds for
   `∑ 1 / (2 * l)^m`, eliminating `i = 1` completely for all `m ≥ 3` and eliminating `i = 1, s ≥ 3`
   for `m = 2`.
3. Splits remaining collisions into:
   * `H1`: `i = 1, m = 2, j = 1, s = 2` (`(1 / 9 : ℚ) ≠ intervalSum 1 2 2 t` for `3 ≤ t`)
   * `H2`: `m = 2, 2 ≤ i, j - i < t - s`
   * `H3`: `3 ≤ m, 2 ≤ i, j - i < t - s`.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1

open scoped BigOperators
open Finset OMA.S_oeis_a006093

/-- Singleton-start quadratic case (`i = 1, j = 1, s = 2, m = 2`): `1 / 9 ≠ intervalSum 1 2 2 t`. -/
def H1 : Prop :=
  ∀ t : ℕ, 3 ≤ t → (1 / 9 : ℚ) ≠ intervalSum 1 2 2 t

/-- Remaining quadratic case (`m = 2`): `2 ≤ i` and strictly longer second interval `j - i < t - s`. -/
def H2 : Prop :=
  ∀ i j s t : ℕ, 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

/-- Higher-exponent case (`3 ≤ m`): `2 ≤ i` and strictly longer second interval `j - i < t - s`. -/
def H3 : Prop :=
  ∀ m i j s t : ℕ, 3 ≤ m → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 m i j ≠ intervalSum 1 m s t

section Helpers

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_zero]
    · exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
    · exact ⟨2, Nat.prime_two⟩
  rw [← hc]
  exact Nat.nth_count Nat.prime_two

private lemma nth_prime_lower : ∀ k : ℕ, 1 ≤ k → 2 * k + 1 ≤ Nat.nth Nat.Prime k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime 1 :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    rw [nth_prime_zero] at hlt
    omega
  | succ k hk ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hpk : Nat.Prime (Nat.nth Nat.Prime k) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    have hpk1 : Nat.Prime (Nat.nth Nat.Prime (k + 1)) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)
    have hodd1 : Odd (Nat.nth Nat.Prime k) := hpk.odd_of_ne_two (by omega)
    have hodd2 : Odd (Nat.nth Nat.Prime (k + 1)) := hpk1.odd_of_ne_two (by omega)
    obtain ⟨a, ha⟩ := hodd1
    obtain ⟨b, hb⟩ := hodd2
    omega

private lemma len_elim {m i j s t : ℕ} (hm : 0 < m) (hi : 0 < i) (hij : i ≤ j)
    (hjs : j < s) (hst : s ≤ t) (hlen : t - s ≤ j - i) :
    intervalSum 1 m s t < intervalSum 1 m i j := by
  let term (k : ℕ) : ℚ := 1 / ((Nat.nth Nat.Prime (k - 1) : ℚ) + 1) ^ m
  have hterm_pos : ∀ k, 0 < term k := fun k => by
    dsimp [term]
    positivity
  have hsum_st : intervalSum 1 m s t = ∑ r ∈ Finset.range (t - s + 1), term (s + r) := by
    unfold intervalSum
    symm
    refine Finset.sum_bij (fun r _ => s + r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _
      dsimp [term]
  have hsum_part : (∑ r ∈ Finset.range (t - s + 1), term (i + r)) ≤ intervalSum 1 m i j := by
    unfold intervalSum
    have hinj : ∀ r₁ ∈ Finset.range (t - s + 1), ∀ r₂ ∈ Finset.range (t - s + 1),
        i + r₁ = i + r₂ → r₁ = r₂ := fun _ _ _ _ h => by omega
    rw [← Finset.sum_image (f := term) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => (hterm_pos k).le)
    · intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hlt : (∑ r ∈ Finset.range (t - s + 1), term (s + r)) <
      ∑ r ∈ Finset.range (t - s + 1), term (i + r) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ ?_
    intro r _
    dsimp [term]
    apply one_div_lt_one_div_of_lt
    · positivity
    · apply pow_lt_pow_left₀ _ (by positivity) hm.ne'
      have hplt : Nat.nth Nat.Prime (i + r - 1) < Nat.nth Nat.Prime (s + r - 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have hpltQ : (Nat.nth Nat.Prime (i + r - 1) : ℚ) < Nat.nth Nat.Prime (s + r - 1) := by
        exact_mod_cast hplt
      linarith
  linarith [hsum_st, hsum_part, hlt]

private lemma sum_telescope {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ l ∈ Finset.Icc a b, (1 : ℚ) / ((l : ℚ) * ((l : ℚ) - 1))) =
      1 / ((a : ℚ) - 1) - 1 / (b : ℚ) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have ha1 : (a : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < a := by exact_mod_cast (by omega : 1 < a)
    linarith
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    field_simp
    ring
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (b : ℚ) + 1 - 1 = (b : ℚ) by ring]
    field_simp [hb0, hb1, ha1]
    ring

private lemma intervalSum_term_le {m l : ℕ} (hl : 2 ≤ l) :
    1 / ((Nat.nth Nat.Prime (l - 1) : ℚ) + 1) ^ m ≤ 1 / (2 * (l : ℚ)) ^ m := by
  have hp := nth_prime_lower (l - 1) (by omega)
  have hp2 : 2 * l ≤ Nat.nth Nat.Prime (l - 1) + 1 := by omega
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast hp2

private lemma tail_bound_m2 {s t : ℕ} (hs : 3 ≤ s) (_hst : s ≤ t) :
    intervalSum 1 2 s t < 1 / 9 := by
  let upper (l : ℕ) : ℚ := 1 / (2 * (l : ℚ)) ^ 2
  have hle_sum : intervalSum 1 2 s t ≤ ∑ l ∈ Finset.Icc s t, upper l := by
    unfold intervalSum
    exact Finset.sum_le_sum (fun l hl => intervalSum_term_le ((Finset.mem_Icc.mp hl).1.trans' (by omega)))
  have hsub : Finset.Icc s t ⊆ Finset.Icc 3 (max t 5) :=
    Finset.Icc_subset_Icc hs (le_max_left _ _)
  have hle_big : (∑ l ∈ Finset.Icc s t, upper l) ≤ ∑ l ∈ Finset.Icc 3 (max t 5), upper l :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => by dsimp [upper]; positivity)
  set N := max t 5
  have hN : 6 ≤ N + 1 := by omega
  have hsplit : (∑ l ∈ Finset.Icc 3 N, upper l) =
      upper 3 + upper 4 + upper 5 + ∑ l ∈ Finset.Icc 6 N, upper l := by
    have h3 : Finset.Icc 3 N = insert 3 (Finset.Icc 4 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h4 : Finset.Icc 4 N = insert 4 (Finset.Icc 5 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h5 : Finset.Icc 5 N = insert 5 (Finset.Icc 6 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h3, Finset.sum_insert (by simp), h4, Finset.sum_insert (by simp),
      h5, Finset.sum_insert (by simp)]
    ring
  have htail : (∑ l ∈ Finset.Icc 6 N, upper l) ≤ 1 / 20 := by
    have hcomp : ∀ l ∈ Finset.Icc 6 N,
        upper l ≤ (1 / 4 : ℚ) * (1 / ((l : ℚ) * ((l : ℚ) - 1))) := by
      intro l hl
      have hl6 : 6 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlQ : (6 : ℚ) ≤ l := by exact_mod_cast hl6
      have hl1 : (0 : ℚ) < (l : ℚ) - 1 := by linarith
      dsimp [upper]
      rw [mul_pow, one_div_mul_one_div, show (2 : ℚ) ^ 2 = 4 by norm_num]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    rcases lt_or_ge N 6 with hN6 | hN6
    · have hempty : Finset.Icc 6 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      norm_num
    · have htel := sum_telescope (a := 6) (b := N) (by omega) hN6
      push_cast at htel
      calc (∑ l ∈ Finset.Icc 6 N, upper l)
          ≤ ∑ l ∈ Finset.Icc 6 N, (1 / 4 : ℚ) * (1 / ((l : ℚ) * ((l : ℚ) - 1))) :=
            Finset.sum_le_sum hcomp
        _ = (1 / 4 : ℚ) * ∑ l ∈ Finset.Icc 6 N, (1 : ℚ) / ((l : ℚ) * ((l : ℚ) - 1)) := by
            rw [← Finset.mul_sum]
        _ = (1 / 4 : ℚ) * (1 / (6 - 1) - 1 / (N : ℚ)) := by rw [htel]
        _ ≤ (1 / 4 : ℚ) * (1 / 5) := by
            have hNpos : (0 : ℚ) < 1 / (N : ℚ) := by
              have : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
              positivity
            linarith
        _ = 1 / 20 := by norm_num
  have hu3 : upper 3 = 1 / 36 := by dsimp [upper]; norm_num
  have hu4 : upper 4 = 1 / 64 := by dsimp [upper]; norm_num
  have hu5 : upper 5 = 1 / 100 := by dsimp [upper]; norm_num
  calc intervalSum 1 2 s t
      ≤ ∑ l ∈ Finset.Icc s t, upper l := hle_sum
    _ ≤ ∑ l ∈ Finset.Icc 3 N, upper l := hle_big
    _ = upper 3 + upper 4 + upper 5 + ∑ l ∈ Finset.Icc 6 N, upper l := hsplit
    _ ≤ 1 / 36 + 1 / 64 + 1 / 100 + 1 / 20 := by linarith [htail, hu3, hu4, hu5]
    _ < 1 / 9 := by norm_num

private lemma tail_bound_m3 {m s t : ℕ} (hm : 3 ≤ m) (hs : 2 ≤ s) (_hst : s ≤ t) :
    intervalSum 1 m s t < 1 / 3 ^ m := by
  let upper (l : ℕ) : ℚ := 1 / (2 * (l : ℚ)) ^ m
  have hle_sum : intervalSum 1 m s t ≤ ∑ l ∈ Finset.Icc s t, upper l := by
    unfold intervalSum
    exact Finset.sum_le_sum (fun l hl => intervalSum_term_le ((Finset.mem_Icc.mp hl).1.trans' hs))
  have hsub : Finset.Icc s t ⊆ Finset.Icc 2 (max t 3) :=
    Finset.Icc_subset_Icc hs (le_max_left _ _)
  have hle_big : (∑ l ∈ Finset.Icc s t, upper l) ≤ ∑ l ∈ Finset.Icc 2 (max t 3), upper l :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => by dsimp [upper]; positivity)
  set N := max t 3
  have hN : 4 ≤ N + 1 := by omega
  have hsplit : (∑ l ∈ Finset.Icc 2 N, upper l) =
      upper 2 + upper 3 + ∑ l ∈ Finset.Icc 4 N, upper l := by
    have h2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h3 : Finset.Icc 3 N = insert 3 (Finset.Icc 4 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp), h3, Finset.sum_insert (by simp)]
    ring
  have htail : (∑ l ∈ Finset.Icc 4 N, upper l) ≤
      1 / ((3 : ℚ) * (2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2)) := by
    have hcomp : ∀ l ∈ Finset.Icc 4 N,
        upper l ≤ (1 / ((2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2))) *
          (1 / ((l : ℚ) * ((l : ℚ) - 1))) := by
      intro l hl
      have hl4 : 4 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlQ : (4 : ℚ) ≤ l := by exact_mod_cast hl4
      have hl1 : (0 : ℚ) < (l : ℚ) - 1 := by linarith
      dsimp [upper]
      rw [mul_pow, one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hpow_l : (4 : ℚ) ^ (m - 2) * (l : ℚ) ^ 2 ≤ (l : ℚ) ^ m := by
        have h1 : (4 : ℚ) ^ (m - 2) ≤ (l : ℚ) ^ (m - 2) := pow_le_pow_left₀ (by norm_num) hlQ (m - 2)
        have h2 : (l : ℚ) ^ (m - 2) * (l : ℚ) ^ 2 = (l : ℚ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [← h2]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hsq : (l : ℚ) * ((l : ℚ) - 1) ≤ (l : ℚ) ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hpow_l
    rcases lt_or_ge N 4 with hN4 | hN4
    · have hempty : Finset.Icc 4 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
    · have htel := sum_telescope (a := 4) (b := N) (by omega) hN4
      push_cast at htel
      calc (∑ l ∈ Finset.Icc 4 N, upper l)
          ≤ ∑ l ∈ Finset.Icc 4 N, (1 / ((2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2))) *
              (1 / ((l : ℚ) * ((l : ℚ) - 1))) := Finset.sum_le_sum hcomp
        _ = (1 / ((2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2))) *
              ∑ l ∈ Finset.Icc 4 N, (1 : ℚ) / ((l : ℚ) * ((l : ℚ) - 1)) := by
            rw [← Finset.mul_sum]
        _ = (1 / ((2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2))) * (1 / (4 - 1) - 1 / (N : ℚ)) := by
            rw [htel]
        _ ≤ (1 / ((2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2))) * (1 / 3) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hNpos : (0 : ℚ) < 1 / (N : ℚ) := by
              have : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
              positivity
            linarith
        _ = 1 / ((3 : ℚ) * (2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2)) := by ring
  -- Multiply by 3^m and bound each of the 3 pieces at m >= 3
  have h1 : (3 : ℚ) ^ m * upper 2 ≤ 27 / 64 := by
    dsimp [upper]
    rw [show (2 * (2 : ℚ)) = 4 by norm_num, mul_one_div, ← div_pow]
    have hpow : (3 / 4 : ℚ) ^ m ≤ (3 / 4 : ℚ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith [hpow, show (3 / 4 : ℚ) ^ 3 = 27 / 64 by norm_num]
  have h2 : (3 : ℚ) ^ m * upper 3 ≤ 1 / 8 := by
    dsimp [upper]
    rw [show (2 * (3 : ℚ)) = 6 by norm_num, mul_one_div, ← div_pow, show (3 / 6 : ℚ) = 1 / 2 by norm_num]
    have hpow : (1 / 2 : ℚ) ^ m ≤ (1 / 2 : ℚ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith [hpow, show (1 / 2 : ℚ) ^ 3 = 1 / 8 by norm_num]
  have h3 : (3 : ℚ) ^ m * (1 / ((3 : ℚ) * (2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2))) ≤ 9 / 32 := by
    have h4pow : (4 : ℚ) ^ m = (4 : ℚ) ^ (m - 2) * (4 : ℚ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h8pow : (8 : ℚ) ^ m = (2 : ℚ) ^ m * (4 : ℚ) ^ m := by rw [← mul_pow]; norm_num
    have hid : (3 : ℚ) ^ m * (1 / ((3 : ℚ) * (2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2))) =
        (16 / 3 : ℚ) * (3 / 8 : ℚ) ^ m := by
      rw [div_pow, show (8 : ℚ) ^ m = (2 : ℚ) ^ m * ((4 : ℚ) ^ (m - 2) * (4 : ℚ) ^ 2) by rw [h8pow, h4pow]]
      field_simp
      ring
    rw [hid]
    have hpow : (3 / 8 : ℚ) ^ m ≤ (3 / 8 : ℚ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith [hpow, show (16 / 3 : ℚ) * (3 / 8 : ℚ) ^ 3 = 9 / 32 by norm_num]
  have hmul : (3 : ℚ) ^ m * intervalSum 1 m s t < 1 := by
    have hsum_bd : intervalSum 1 m s t ≤
        upper 2 + upper 3 + 1 / ((3 : ℚ) * (2 : ℚ) ^ m * (4 : ℚ) ^ (m - 2)) := by
      linarith [hle_sum, hle_big, hsplit, htail]
    have hmul_le := mul_le_mul_of_nonneg_left hsum_bd (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ m)
    linarith [hmul_le, h1, h2, h3]
  exact (lt_div_iff₀ (by positivity : (0 : ℚ) < (3 : ℚ) ^ m)).mpr (by
    rw [mul_comm]
    exact hmul)

private lemma intervalSum_one_lower {m j : ℕ} (hj : 1 ≤ j) :
    1 / (3 : ℚ) ^ m ≤ intervalSum 1 m 1 j := by
  unfold intervalSum
  have hmem : 1 ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_rfl, hj⟩
  have hsingle := Finset.single_le_sum (f := fun k => 1 / ((Nat.nth Nat.Prime (k - 1) : ℚ) + 1) ^ m)
    (fun k _ => by positivity) hmem
  simpa [nth_prime_zero, show (2 : ℚ) + 1 = 3 by norm_num] using hsingle

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006093_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 m i j s t hm hi hij hjs hst hcol
  by_cases hlen : t - s ≤ j - i
  · exact (len_elim (by omega) hi hij hjs hst hlen).ne' hcol
  have hlen' : j - i < t - s := Nat.lt_of_not_ge hlen
  by_cases hi1 : i = 1
  · subst hi1
    rcases eq_or_lt_of_le (show 2 ≤ m from hm) with rfl | hm3
    · by_cases hs2 : s = 2
      · subst hs2
        have hj1 : j = 1 := by omega
        subst hj1
        have h3t : 3 ≤ t := by omega
        have h9 : intervalSum 1 2 1 1 = 1 / 9 := by
          unfold intervalSum
          rw [Finset.Icc_self, Finset.sum_singleton, show (1 - 1 : ℕ) = 0 by rfl, nth_prime_zero]
          norm_num
        rw [h9] at hcol
        exact h1 t h3t hcol
      · have hs3 : 3 ≤ s := by omega
        have hlo : (1 / 9 : ℚ) ≤ intervalSum 1 2 1 j := by
          have h := intervalSum_one_lower (m := 2) hij
          norm_num at h
          exact h
        have hhi : intervalSum 1 2 s t < 1 / 9 := tail_bound_m2 hs3 hst
        linarith
    · have hlo : 1 / (3 : ℚ) ^ m ≤ intervalSum 1 m 1 j := intervalSum_one_lower hij
      have hhi : intervalSum 1 m s t < 1 / (3 : ℚ) ^ m := tail_bound_m3 hm3 (by omega) hst
      linarith
  · have hi2 : 2 ≤ i := by omega
    rcases eq_or_lt_of_le (show 2 ≤ m from hm) with rfl | hm3
    · exact h2 i j s t hi2 hij hjs hlen' hcol
    · exact h3 m i j s t hm3 hi2 hij hjs hlen' hcol

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1
