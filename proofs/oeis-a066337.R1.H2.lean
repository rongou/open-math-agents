import OMAReductions.R_oeis_a066337_R1
import Mathlib

-- Step oeis-a066337.R1.H2: hypothesis H2 of reduction oeis-a066337.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a066337


namespace OMA.AuxStep

open OMA.S_oeis_a066337 PowerSeries

lemma low_bounds (r : ℕ) (hr : r < 16) : -1 ≤ low r ∧ low r ≤ 10 := by
  interval_cases r <;> norm_num [low]

lemma value_bounds (m : ℕ) :
    16 * (m / 16 : ℕ) - (1 : ℤ) ≤ value m ∧
      value m ≤ 16 * (m / 16 : ℕ) + (10 : ℤ) := by
  have h := low_bounds (m % 16) (Nat.mod_lt _ (by decide))
  unfold value
  constructor <;> omega

lemma value_shift (m : ℕ) : value (m + 16) = value m + 16 := by
  have hdiv : (m + 16) / 16 = m / 16 + 1 := by omega
  have hmod : (m + 16) % 16 = m % 16 := by omega
  simp [value, hdiv, hmod]
  ring

lemma preimage_large {n m : ℕ} (h : value m = ((n + 16 : ℕ) : ℤ)) :
    16 ≤ m := by
  have hb := (value_bounds m).2
  by_contra! hm
  have hd : m / 16 = 0 := by omega
  omega

lemma a_of_min {n m : ℕ} (h : value m = (n : ℤ))
    (hm : ∀ k < m, value k ≠ (n : ℤ)) : a n = (m : ℤ) := by
  classical
  unfold a
  rw [dif_pos ⟨m, h⟩]
  rw [(Nat.find_eq_iff _).2 ⟨h, hm⟩]

lemma a_shift (n : ℕ) :
    a (n + 16) = a n + (if a n = -1 then 0 else 16) := by
  classical
  by_cases h : ∃ m, value m = (n : ℤ)
  · have hs : value (Nat.find h + 16) = ((n + 16 : ℕ) : ℤ) := by
      rw [value_shift, Nat.find_spec h]
      push_cast
      rfl
    have ha : a n = (Nat.find h : ℕ) := by
      unfold a
      rw [dif_pos h]
    have ha' : a (n + 16) = (Nat.find h + 16 : ℕ) := by
      apply a_of_min hs
      intro k hk he
      have hlarge := preimage_large he
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 16 := ⟨k - 16, by omega⟩
      rw [value_shift] at he
      exact Nat.find_min h (by omega : l < Nat.find h) (by omega)
    rw [ha, ha']
    have hn : (Nat.find h : ℤ) ≠ -1 := by omega
    simp [hn]
  · have hn : ¬ ∃ m, value m = ((n + 16 : ℕ) : ℤ) := by
      rintro ⟨m, hm⟩
      have hlarge := preimage_large hm
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 16 := ⟨m - 16, by omega⟩
      rw [value_shift] at hm
      exact h ⟨l, by omega⟩
    have ha : a n = -1 := by unfold a; rw [dif_neg h]
    have ha' : a (n + 16) = -1 := by unfold a; rw [dif_neg hn]
    rw [ha, ha']
    norm_num

lemma a_second (n : ℕ) : a (n + 32) - 2 * a (n + 16) + a n = 0 := by
  have h := a_shift n
  have hh := a_shift (n + 16)
  rw [show n + 16 + 16 = n + 32 by omega] at hh
  by_cases he : a n = -1
  · simp [he] at h
    simp [he, h] at hh ⊢
    omega
  · have ha : 0 ≤ a n := by
      classical
      unfold a at he ⊢
      split_ifs at he ⊢ <;> omega
    have hn : a (n + 16) ≠ -1 := by simp [he] at h; omega
    simp [he, hn] at h hh
    omega


lemma a_gap (n : ℕ) (hn : 11 ≤ n) (hn' : n ≤ 14) : a n = -1 := by
  classical
  unfold a
  rw [dif_neg]
  rintro ⟨m, hm⟩
  have hb := value_bounds m
  by_cases h : m < 16
  · have hd : m / 16 = 0 := by omega
    omega
  · have hd : 1 ≤ m / 16 := by omega
    omega

lemma a0 : a 0 = 0 := by
  apply a_of_min (m := 0)
  · decide
  · intro k hk
    omega

lemma a1 : a 1 = 2 := by
  apply a_of_min (m := 2)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a2 : a 2 = 5 := by
  apply a_of_min (m := 5)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a3 : a 3 = 4 := by
  apply a_of_min (m := 4)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a4 : a 4 = 6 := by
  apply a_of_min (m := 6)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a5 : a 5 = 9 := by
  apply a_of_min (m := 9)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a6 : a 6 = 8 := by
  apply a_of_min (m := 8)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a7 : a 7 = 10 := by
  apply a_of_min (m := 10)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a8 : a 8 = 13 := by
  apply a_of_min (m := 13)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a9 : a 9 = 12 := by
  apply a_of_min (m := 12)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a10 : a 10 = 14 := by
  apply a_of_min (m := 14)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a11 : a 11 = -1 := by
  exact a_gap 11 (by decide) (by decide)

lemma a12 : a 12 = -1 := by
  exact a_gap 12 (by decide) (by decide)

lemma a13 : a 13 = -1 := by
  exact a_gap 13 (by decide) (by decide)

lemma a14 : a 14 = -1 := by
  exact a_gap 14 (by decide) (by decide)

lemma a15 : a 15 = 17 := by
  apply a_of_min (m := 17)
  · decide
  · intro k hk
    interval_cases k <;> decide

lemma a16 : a 16 = 16 := by
  have h := a_shift 0
  norm_num [a0] at h
  exact h

lemma a17 : a 17 = 18 := by
  have h := a_shift 1
  norm_num [a1] at h
  exact h

lemma a18 : a 18 = 21 := by
  have h := a_shift 2
  norm_num [a2] at h
  exact h

lemma a19 : a 19 = 20 := by
  have h := a_shift 3
  norm_num [a3] at h
  exact h

lemma a20 : a 20 = 22 := by
  have h := a_shift 4
  norm_num [a4] at h
  exact h

lemma a21 : a 21 = 25 := by
  have h := a_shift 5
  norm_num [a5] at h
  exact h

lemma a22 : a 22 = 24 := by
  have h := a_shift 6
  norm_num [a6] at h
  exact h

lemma a23 : a 23 = 26 := by
  have h := a_shift 7
  norm_num [a7] at h
  exact h

lemma a24 : a 24 = 29 := by
  have h := a_shift 8
  norm_num [a8] at h
  exact h

lemma a25 : a 25 = 28 := by
  have h := a_shift 9
  norm_num [a9] at h
  exact h

lemma a26 : a 26 = 30 := by
  have h := a_shift 10
  norm_num [a10] at h
  exact h

lemma a27 : a 27 = -1 := by
  have h := a_shift 11
  norm_num [a11] at h
  exact h

lemma a28 : a 28 = -1 := by
  have h := a_shift 12
  norm_num [a12] at h
  exact h

lemma a29 : a 29 = -1 := by
  have h := a_shift 13
  norm_num [a13] at h
  exact h

lemma a30 : a 30 = -1 := by
  have h := a_shift 14
  norm_num [a14] at h
  exact h

lemma a31 : a 31 = 33 := by
  have h := a_shift 15
  norm_num [a15] at h
  exact h

noncomputable def poly : PowerSeries ℤ :=
  C (2 : ℤ) * X^1 + C (5 : ℤ) * X^2 + C (4 : ℤ) * X^3 + C (6 : ℤ) * X^4 +
  C (9 : ℤ) * X^5 + C (8 : ℤ) * X^6 + C (10 : ℤ) * X^7 + C (13 : ℤ) * X^8 + C (12 : ℤ) * X^9 +
  C (14 : ℤ) * X^10 + C (-1 : ℤ) * X^11 + C (-1 : ℤ) * X^12 + C (-1 : ℤ) * X^13 + C (-1 : ℤ) * X^14 +
  C (17 : ℤ) * X^15 + C (16 : ℤ) * X^16 + C (14 : ℤ) * X^17 + C (11 : ℤ) * X^18 + C (12 : ℤ) * X^19 +
  C (10 : ℤ) * X^20 + C (7 : ℤ) * X^21 + C (8 : ℤ) * X^22 + C (6 : ℤ) * X^23 + C (3 : ℤ) * X^24 +
  C (4 : ℤ) * X^25 + C (2 : ℤ) * X^26 + C (1 : ℤ) * X^27 + C (1 : ℤ) * X^28 + C (1 : ℤ) * X^29 +
  C (1 : ℤ) * X^30 + C (-1 : ℤ) * X^31

lemma scaled_series : (1 - (X : PowerSeries ℤ)^16)^2 * PowerSeries.mk a = poly := by
  rw [show (1 - (X : PowerSeries ℤ)^16)^2 = 1 - (X^16 + X^16) + X^32 by ring,
    add_mul, sub_mul, one_mul, add_mul]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_mk, poly, coeff_C_mul_X_pow]
  by_cases hn : n < 32
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21,
      a22, a23, a24, a25, a26, a27, a28, a29, a30, a31]
  · have h16 : 16 ≤ n := by omega
    have h32 : 32 ≤ n := by omega
    simp only [if_pos h16, if_pos h32,
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega), if_neg (show n ≠ 8 by omega),
      if_neg (show n ≠ 9 by omega), if_neg (show n ≠ 10 by omega), if_neg (show n ≠ 11 by omega), if_neg (show n ≠ 12 by omega),
      if_neg (show n ≠ 13 by omega), if_neg (show n ≠ 14 by omega), if_neg (show n ≠ 15 by omega), if_neg (show n ≠ 16 by omega),
      if_neg (show n ≠ 17 by omega), if_neg (show n ≠ 18 by omega), if_neg (show n ≠ 19 by omega), if_neg (show n ≠ 20 by omega),
      if_neg (show n ≠ 21 by omega), if_neg (show n ≠ 22 by omega), if_neg (show n ≠ 23 by omega), if_neg (show n ≠ 24 by omega),
      if_neg (show n ≠ 25 by omega), if_neg (show n ≠ 26 by omega), if_neg (show n ≠ 27 by omega), if_neg (show n ≠ 28 by omega),
      if_neg (show n ≠ 29 by omega), if_neg (show n ≠ 30 by omega), if_neg (show n ≠ 31 by omega), add_zero]
    have h := a_second (n - 32)
    rw [show n - 32 + 32 = n by omega, show n - 32 + 16 = n - 16 by omega] at h
    omega

lemma poly_eq : poly = ((X : PowerSeries ℤ) + 1) * (X^2 + 1) * numerator := by
  norm_num [poly, numerator]
  ring

lemma denom_mul : ((X : PowerSeries ℤ) + 1) * (X^2 + 1) * denominator =
    (1 - X^16)^2 := by
  unfold denominator
  ring

end OMA.AuxStep

open OMA.S_oeis_a066337 OMA.AuxStep PowerSeries in
theorem OMA.solution : OMA.R_oeis_a066337_R1.H2 := by
  unfold OMA.R_oeis_a066337_R1.H2 generatingFunction
  have h : ((X : PowerSeries ℤ) + 1) * (X^2 + 1) ≠ 0 := by
    intro he
    have hh := congrArg (constantCoeff (R := ℤ)) he
    simp at hh
  apply mul_left_cancel₀ h
  rw [← mul_assoc, denom_mul, scaled_series, poly_eq]
