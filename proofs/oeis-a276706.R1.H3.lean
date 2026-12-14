-- oeis-a276706.R1: for m >= 8, m is a record of lcm(m+3, |m-3|) iff m = 2, 4 (mod 6) (then gcd = 1 and L m = m^2 - 9;
-- otherwise L m <= (m^2-9)/2). Counting records gives the closed form; the g.f. coefficients follow (small n by decide).
import OMAReductions.R_oeis_a276706_R1
import Mathlib

open OMA.S_oeis_a276706

namespace OMA.P_a276706

theorem Lval (m : ℕ) (h : 3 ≤ m) : L m = Nat.lcm (m + 3) (m - 3) := by
  unfold L; congr 1; omega

theorem Lle (j : ℕ) : L j ≤ (j + 3) * ((j : ℤ) - 3).natAbs := by
  unfold L
  have h1 := Nat.gcd_mul_lcm (j + 3) ((j : ℤ) - 3).natAbs
  have h2 := Nat.gcd_pos_of_pos_left ((j : ℤ) - 3).natAbs (show 0 < j + 3 by omega)
  nlinarith

theorem Lcop (m : ℕ) (h : 3 ≤ m) (hr : m % 6 = 2 ∨ m % 6 = 4) : L m = (m + 3) * (m - 3) := by
  rw [Lval m h]
  apply Nat.Coprime.lcm_eq_mul
  set g := Nat.gcd (m + 3) (m - 3) with hg
  have h1 : g ∣ m + 3 := Nat.gcd_dvd_left _ _
  have h2 : g ∣ m - 3 := Nat.gcd_dvd_right _ _
  have h6 : g ∣ 6 := by
    have := Nat.dvd_sub h1 h2
    rwa [show m + 3 - (m - 3) = 6 by omega] at this
  have hpos : 0 < g := Nat.pos_of_dvd_of_pos h6 (by norm_num)
  have hle : g ≤ 6 := Nat.le_of_dvd (by norm_num) h6
  show g = 1
  interval_cases g <;> omega

theorem Lnc (m : ℕ) (h : 3 ≤ m) (hr : ¬ (m % 6 = 2 ∨ m % 6 = 4)) : 2 * L m ≤ (m + 3) * (m - 3) := by
  rw [Lval m h]
  have h1 := Nat.gcd_mul_lcm (m + 3) (m - 3)
  have h2 : 2 ≤ Nat.gcd (m + 3) (m - 3) := by
    have hp : 0 < Nat.gcd (m + 3) (m - 3) := Nat.gcd_pos_of_pos_left _ (by omega)
    by_cases h2 : 2 ∣ m + 3
    · exact Nat.le_of_dvd hp (Nat.dvd_gcd h2 (by omega))
    · have h3 : 3 ∣ m + 3 := by omega
      have := Nat.le_of_dvd hp (Nat.dvd_gcd h3 (by omega))
      omega
  nlinarith

theorem big (m j : ℕ) (hm : 12 ≤ m) (hj : m - 3 ≤ j) (hj' : j < m) :
    (m + 3) * (m - 3) ≤ 2 * ((j + 3) * (j - 3)) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 12 := ⟨m - 12, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 9 := ⟨j - 9, by omega⟩
  rw [show a + 12 - 3 = a + 9 by omega, show b + 9 - 3 = b + 6 by omega]
  have : a ≤ b := by omega
  nlinarith

theorem charac (m : ℕ) (hm : 8 ≤ m) : IsRecord m ↔ (m % 6 = 2 ∨ m % 6 = 4) := by
  rcases (show m < 12 ∨ 12 ≤ m by omega) with h | h
  · interval_cases m <;> decide
  constructor
  · intro hr
    by_contra hres
    have hLm := Lnc m (by omega) hres
    obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j, m - 3 ≤ j ∧ j < m ∧ (j % 6 = 2 ∨ j % 6 = 4) := by
      rcases (show m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 3 ∨ m % 6 = 5 by omega) with h6 | h6 | h6 | h6
      · exact ⟨m - 2, by omega, by omega, by omega⟩
      · exact ⟨m - 3, by omega, by omega, by omega⟩
      · exact ⟨m - 1, by omega, by omega, by omega⟩
      · exact ⟨m - 1, by omega, by omega, by omega⟩
    have hlt := hr.2.2 j hj2 (by omega)
    rw [Lcop j (by omega) hj3] at hlt
    have := big m j h hj1 hj2
    omega
  · intro hres
    have hLm := Lcop m (by omega) hres
    refine ⟨by omega, ?_, ?_⟩
    · rw [hLm]; exact Nat.mul_pos (by omega) (by omega)
    · intro j hj hj1
      rw [hLm]
      have hk : ((j : ℤ) - 3).natAbs < m - 3 := by omega
      calc L j ≤ (j + 3) * ((j : ℤ) - 3).natAbs := Lle j
        _ < (m + 3) * (m - 3) := Nat.mul_lt_mul'' (by omega) hk

theorem cnt (t : ℕ) : Nat.count IsRecord (6 * t + 8) = 2 * t + 6 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have r0 : IsRecord (6 * t + 8) := (charac _ (by omega)).2 (by omega)
    have r1 : ¬ IsRecord (6 * t + 8 + 1) := fun h => by have := (charac _ (by omega)).1 h; omega
    have r2 : IsRecord (6 * t + 8 + 1 + 1) := (charac _ (by omega)).2 (by omega)
    have r3 : ¬ IsRecord (6 * t + 8 + 1 + 1 + 1) := fun h => by have := (charac _ (by omega)).1 h; omega
    have r4 : ¬ IsRecord (6 * t + 8 + 1 + 1 + 1 + 1) := fun h => by have := (charac _ (by omega)).1 h; omega
    have r5 : ¬ IsRecord (6 * t + 8 + 1 + 1 + 1 + 1 + 1) := fun h => by
      have := (charac _ (by omega)).1 h; omega
    rw [show 6 * (t + 1) + 8 = 6 * t + 8 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih,
      if_pos r0, if_neg r1, if_pos r2, if_neg r3, if_neg r4, if_neg r5]
    ring

theorem cnt2 (t : ℕ) : Nat.count IsRecord (6 * t + 10) = 2 * t + 7 := by
  have r0 : IsRecord (6 * t + 8) := (charac _ (by omega)).2 (by omega)
  have r1 : ¬ IsRecord (6 * t + 8 + 1) := fun h => by have := (charac _ (by omega)).1 h; omega
  rw [show 6 * t + 10 = 6 * t + 8 + 1 + 1 by ring]
  rw [Nat.count_succ, Nat.count_succ, cnt, if_pos r0, if_neg r1]

theorem a_odd (t : ℕ) : a (2 * t + 7) = 6 * t + 8 := by
  unfold a
  rw [show 2 * t + 7 - 1 = 2 * t + 6 by omega, ← cnt t]
  exact Nat.nth_count ((charac _ (by omega)).2 (by omega))

theorem a_even (t : ℕ) : a (2 * t + 8) = 6 * t + 10 := by
  unfold a
  rw [show 2 * t + 8 - 1 = 2 * t + 7 by omega, ← cnt2 t]
  exact Nat.nth_count ((charac _ (by omega)).2 (by omega))

theorem closed (n : ℕ) (hn : 6 < n) : 2 * (a n : ℤ) = 6 * n - 27 - (-1) ^ n := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 7 ∨ n = 2 * t + 8 := ⟨(n - 7) / 2, by omega⟩
  · rw [a_odd, Odd.neg_one_pow ⟨t + 3, by ring⟩]
    push_cast; ring
  · rw [a_even, Even.neg_one_pow ⟨t + 4, by ring⟩]
    push_cast; ring

theorem small (n k : ℕ) (hr : IsRecord n) (hc : Nat.count IsRecord n = k) : a (k + 1) = n := by
  unfold a
  rw [show k + 1 - 1 = k by omega, ← hc]
  exact Nat.nth_count hr

end OMA.P_a276706

open OMA.P_a276706 PowerSeries in
theorem OMA.solution : OMA.R_oeis_a276706_R1.H3 := by
  have v1 : (a 1 : ℤ) = 1 := by rw [small 1 0 (by decide) (by decide)]; rfl
  have v2 : (a 2 : ℤ) = 2 := by rw [small 2 1 (by decide) (by decide)]; rfl
  have v3 : (a 3 : ℤ) = 4 := by rw [small 4 2 (by decide) (by decide)]; rfl
  have v4 : (a 4 : ℤ) = 5 := by rw [small 5 3 (by decide) (by decide)]; rfl
  have v5 : (a 5 : ℤ) = 6 := by rw [small 6 4 (by decide) (by decide)]; rfl
  have v6 : (a 6 : ℤ) = 7 := by rw [small 7 5 (by decide) (by decide)]; rfl
  have v7 : (a 7 : ℤ) = 8 := by have := a_odd 0; norm_num at this; rw [this]; rfl
  have v8 : (a 8 : ℤ) = 10 := by have := a_even 0; norm_num at this; rw [this]; rfl
  have v9 : (a 9 : ℤ) = 14 := by have := a_odd 1; norm_num at this; rw [this]; rfl
  have hL : ((1 : ℤ⟦X⟧) - X) ^ 2 * (1 + X) = 1 - X ^ 1 * C (1 : ℤ) - X ^ 2 * C (1 : ℤ) + X ^ 3 * C (1 : ℤ) := by
    simp only [map_one]; ring
  have hR : (X : ℤ⟦X⟧) * (1 + X + X ^ 2 - X ^ 4 + X ^ 7 + 3 * X ^ 8) =
      X ^ 1 * C (1 : ℤ) + X ^ 2 * C (1 : ℤ) + X ^ 3 * C (1 : ℤ) - X ^ 5 * C (1 : ℤ) + X ^ 8 * C (1 : ℤ) +
        X ^ 9 * C (3 : ℤ) := by
    simp only [map_one, map_ofNat]; ring
  unfold OMA.R_oeis_a276706_R1.H3
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 9 ∨ 10 ≤ n by omega) with h | h
  · interval_cases n <;> simp [v1, v2, v3, v4, v5, v6, v7, v8, v9]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    simp only [if_pos (show 1 ≤ m + 10 by omega), if_pos (show 2 ≤ m + 10 by omega),
      if_pos (show 3 ≤ m + 10 by omega),
      if_neg (show m + 10 ≠ 1 by omega), if_neg (show m + 10 ≠ 2 by omega), if_neg (show m + 10 ≠ 3 by omega),
      if_neg (show m + 10 ≠ 5 by omega), if_neg (show m + 10 ≠ 8 by omega), if_neg (show m + 10 ≠ 9 by omega),
      if_neg (show m + 10 ≠ 0 by omega), if_neg (show m + 10 - 1 ≠ 0 by omega),
      if_neg (show m + 10 - 2 ≠ 0 by omega), if_neg (show m + 10 - 3 ≠ 0 by omega)]
    rw [show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega]
    have e0 := closed (m + 10) (by omega)
    have e1 := closed (m + 9) (by omega)
    have e2 := closed (m + 8) (by omega)
    have e3 := closed (m + 7) (by omega)
    have p1 : (-1 : ℤ) ^ (m + 8) = -(-1) ^ (m + 7) := by rw [show m + 8 = m + 7 + 1 by ring, pow_succ]; ring
    have p2 : (-1 : ℤ) ^ (m + 9) = (-1) ^ (m + 7) := by rw [show m + 9 = m + 7 + 1 + 1 by ring, pow_succ, pow_succ]; ring
    have p3 : (-1 : ℤ) ^ (m + 10) = -(-1) ^ (m + 7) := by
      rw [show m + 10 = m + 7 + 1 + 1 + 1 by ring, pow_succ, pow_succ, pow_succ]; ring
    push_cast at e0 e1 e2 e3
    simp only [zero_mul, sub_zero, add_zero]
    linarith
