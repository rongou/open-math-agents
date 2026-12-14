import OMAReductions.R_oeis_a267815_R1
import Mathlib

namespace A267815Proof

open OMA.S_oeis_a267815

lemma state_eq_ne_neg_one : ∀ t : ℕ, 1 ≤ t → ∀ i : ℤ, state t i = decide (i ≠ -1) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    intro i
    cases t with
    | zero =>
      simp only [state]
      by_cases h1 : i = -1
      · subst h1; decide
      · by_cases h0 : i = 0
        · subst h0; decide
        · by_cases h2 : i = 1
          · subst h2; decide
          · have ha : i - 1 ≠ 0 := by omega
            have hc : i + 1 ≠ 0 := by omega
            simp [ha, h0, hc, h1, eca]
    | succ t =>
      have ih' := ih (by omega)
      change eca 221 (state (t + 1) (i - 1)) (state (t + 1) i) (state (t + 1) (i + 1)) =
        decide (i ≠ -1)
      rw [ih', ih', ih']
      by_cases h1 : i = -1
      · subst h1; decide
      · by_cases h2 : i = -2
        · subst h2; decide
        · by_cases h0 : i = 0
          · subst h0; decide
          · have ha : i - 1 ≠ -1 := by omega
            have hc : i + 1 ≠ -1 := by omega
            simp [ha, h1, hc, eca]; decide

lemma nine_mul_a {n : ℕ} (hn : 1 ≤ n) :
    9 * (a n : ℤ) = 10 ^ (2 * n + 1) - 9 * 10 ^ (n + 1) - 1 := by
  have hsum : (a n : ℤ) + 10 ^ (n + 1) = ∑ k ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ (2 * n - k) := by
    unfold a
    push_cast
    have hmem : n - 1 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
    have hterm : ∀ k ∈ Finset.range (2 * n + 1),
        (if state n ((k : ℤ) - (n : ℤ)) then (10 : ℤ) ^ (2 * n - k) else 0) =
          if k = n - 1 then 0 else (10 : ℤ) ^ (2 * n - k) := by
      intro k _
      rw [state_eq_ne_neg_one n hn]
      by_cases hkn : k = n - 1
      · have heq : (k : ℤ) - (n : ℤ) = -1 := by omega
        rw [heq]; simp [hkn]
      · have hne : (k : ℤ) - (n : ℤ) ≠ -1 := by omega
        simp [hkn, hne]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [ite_true, zero_add]
    have hsub : 2 * n - (n - 1) = n + 1 := by omega
    rw [← hsub]
    have hrest : ∑ x ∈ (Finset.range (2 * n + 1)).erase (n - 1),
        (if x = n - 1 then (0 : ℤ) else (10 : ℤ) ^ (2 * n - x)) =
        ∑ x ∈ (Finset.range (2 * n + 1)).erase (n - 1), (10 : ℤ) ^ (2 * n - x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg (Finset.ne_of_mem_erase hx)]
    rw [hrest, add_comm, Finset.add_sum_erase _ (fun k => (10 : ℤ) ^ (2 * n - k)) hmem]
  have hgeom : 9 * ∑ k ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ (2 * n - k) = 10 ^ (2 * n + 1) - 1 := by
    have hrev : ∑ k ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ (2 * n - k) =
        ∑ k ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ k := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have : 2 * n - (2 * n + 1 - 1 - k) = k := by omega
      rw [this]
    rw [hrev]
    have hg := geom_sum_mul (10 : ℤ) (2 * n + 1)
    linarith
  linarith

lemma a_zero : (a 0 : ℤ) = 1 := by decide
lemma a_one : (a 1 : ℤ) = 11 := by decide
lemma a_two : (a 2 : ℤ) = 10111 := by decide
lemma a_three : (a 3 : ℤ) = 1101111 := by decide

lemma recurrence {n : ℕ} (hn : 3 < n) :
    (a n : ℤ) = 111 * a (n - 1) - 1110 * a (n - 2) + 1000 * a (n - 3) := by
  have h0 := nine_mul_a (n := n) (by omega)
  have h1 := nine_mul_a (n := n - 1) (by omega)
  have h2 := nine_mul_a (n := n - 2) (by omega)
  have h3 := nine_mul_a (n := n - 3) (by omega)
  set P : ℤ := (10 : ℤ) ^ (2 * (n - 3) + 1)
  set Q : ℤ := (10 : ℤ) ^ ((n - 3) + 1)
  have hp0 : (10 : ℤ) ^ (2 * n + 1) = P * 1000000 := by
    dsimp only [P]; rw [show 2 * n + 1 = 2 * (n - 3) + 1 + 6 by omega, pow_add]; norm_num
  have hp1 : (10 : ℤ) ^ (2 * (n - 1) + 1) = P * 10000 := by
    dsimp only [P]; rw [show 2 * (n - 1) + 1 = 2 * (n - 3) + 1 + 4 by omega, pow_add]; norm_num
  have hp2 : (10 : ℤ) ^ (2 * (n - 2) + 1) = P * 100 := by
    dsimp only [P]; rw [show 2 * (n - 2) + 1 = 2 * (n - 3) + 1 + 2 by omega, pow_add]; norm_num
  have hq0 : (10 : ℤ) ^ (n + 1) = Q * 1000 := by
    dsimp only [Q]; rw [show n + 1 = (n - 3) + 1 + 3 by omega, pow_add]; norm_num
  have hq1 : (10 : ℤ) ^ ((n - 1) + 1) = Q * 100 := by
    dsimp only [Q]; rw [show (n - 1) + 1 = (n - 3) + 1 + 2 by omega, pow_add]; norm_num
  have hq2 : (10 : ℤ) ^ ((n - 2) + 1) = Q * 10 := by
    dsimp only [Q]; rw [show (n - 2) + 1 = (n - 3) + 1 + 1 by omega, pow_add]; norm_num
  rw [hp0, hq0] at h0
  rw [hp1, hq1] at h1
  rw [hp2, hq2] at h2
  linarith

end A267815Proof

theorem OMA.solution : OMA.R_oeis_a267815_R1.H2 := by
  open PowerSeries in
  unfold OMA.R_oeis_a267815_R1.H2
  have hden : ((1 - X) * (1 - 10 * X) * (1 - 100 * X) : PowerSeries ℤ) =
      1 - 111 * X + 1110 * X ^ 2 - 1000 * X ^ 3 := by ring
  rw [hden]
  ext n
  have hc : ∀ (f : PowerSeries ℤ) (k : ℕ),
      coeff k (f * (1 - 111 * X + 1110 * X ^ 2 - 1000 * X ^ 3)) =
      coeff k f - 111 * (if 1 ≤ k then coeff (k - 1) f else 0) +
      1110 * (if 2 ≤ k then coeff (k - 2) f else 0) -
      1000 * (if 3 ≤ k then coeff (k - 3) f else 0) := by
    intro f k
    have hmul : f * (1 - 111 * X + 1110 * X ^ 2 - 1000 * X ^ 3) =
        f - C (111 : ℤ) * (X * f) + C (1110 : ℤ) * (X ^ 2 * f) - C (1000 : ℤ) * (X ^ 3 * f) := by
      simp only [map_ofNat]
      ring
    rw [hmul]
    simp only [map_sub, map_add, coeff_C_mul]
    have h1 : coeff k (X * f) = if 1 ≤ k then coeff (k - 1) f else 0 := by
      cases k with
      | zero => simp [coeff_zero_X_mul]
      | succ m => simp [coeff_succ_X_mul]
    have h2 : coeff k (X ^ 2 * f) = if 2 ≤ k then coeff (k - 2) f else 0 := by
      rcases k with _ | _ | m
      · simp [pow_succ, mul_assoc, coeff_zero_X_mul]
      · simp [pow_succ, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
      · simp [pow_succ, mul_assoc, coeff_succ_X_mul]
    have h3 : coeff k (X ^ 3 * f) = if 3 ≤ k then coeff (k - 3) f else 0 := by
      rcases k with _ | _ | _ | m
      · simp [pow_succ, mul_assoc, coeff_zero_X_mul]
      · simp [pow_succ, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
      · simp [pow_succ, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
      · simp [pow_succ, mul_assoc, coeff_succ_X_mul]
    rw [h1, h2, h3]
  have hrhs_eq : (1 - 100 * X + 10000 * X ^ 2 - 10000 * X ^ 3 : PowerSeries ℤ) =
      C 1 - C 100 * X + C 10000 * X ^ 2 - C 10000 * X ^ 3 := by simp
  rw [hc, hrhs_eq]
  simp only [coeff_mk, map_sub, map_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | _ | m
  · simp [A267815Proof.a_zero]
  · simp [A267815Proof.a_zero, A267815Proof.a_one]
  · simp [A267815Proof.a_zero, A267815Proof.a_one, A267815Proof.a_two]
  · simp [A267815Proof.a_zero, A267815Proof.a_one, A267815Proof.a_two, A267815Proof.a_three]
  · have hr := A267815Proof.recurrence (n := m + 4) (by omega)
    simp only [show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
      show m + 4 ≠ 3 by omega, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega,
      show 3 ≤ m + 4 by omega, ite_false, ite_true, mul_zero, sub_zero, add_zero]
    linarith
