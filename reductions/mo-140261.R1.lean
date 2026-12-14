import OMAStatements.S_mo_140261

-- Reduction mo-140261.R1 of Integer-valued power towers
-- Credit: @Ico-NLE

namespace OMA.R_mo_140261_R1

open OMA.S_mo_140261
open scoped BigOperators

private theorem two_rpow_lt_secant {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    (2 : ℝ) ^ x < 1 + x := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    hlog.ne (sub_pos.mpr hy) hx (sub_add_cancel 1 x)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_one] at h
  rw [mul_comm]
  linarith

theorem tower_zero_nat (n : ℕ) : ∃ b : ℕ, f n 0 = b := by
  induction n with
  | zero => exact ⟨0, by simp [f]⟩
  | succ n ih =>
    obtain ⟨b, h⟩ := ih
    exact ⟨2 ^ b, by rw [f, h, Real.rpow_natCast]; norm_cast⟩

theorem negative_tower_gap_pos (n : ℕ) (a : ℝ) : f n 0 < f (n + 1) a := by
  induction n with
  | zero => exact Real.rpow_pos_of_pos (by norm_num) _
  | succ n ih => exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ih

theorem negative_tower_gap_bound (n : ℕ) {a : ℝ} (ha : a < 0)
    (hs : a + ∑ i ∈ Finset.range n, f i 0 ≤ 0) :
    f (n + 1) a - f n 0 < 1 ∧
      f (n + 1) a - f n 0 ≤ (2 : ℝ) ^ (a + ∑ i ∈ Finset.range n, f i 0) := by
  induction n with
  | zero =>
    simp only [f, Finset.range_zero, Finset.sum_empty, add_zero, sub_zero]
    exact ⟨by simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ha,
      le_rfl⟩
  | succ n ih =>
    rw [Finset.sum_range_succ] at hs ⊢
    obtain ⟨b, hb⟩ := tower_zero_nat n
    have hb0 : 0 ≤ f n 0 := by rw [hb]; positivity
    have hs' : a + ∑ i ∈ Finset.range n, f i 0 ≤ 0 := by linarith
    obtain ⟨hd, hbound⟩ := ih hs'
    have hpos : 0 < f (n + 1) a - f n 0 := sub_pos.mpr (negative_tower_gap_pos n a)
    have hfactor :
        f (n + 1 + 1) a - f (n + 1) 0 =
          (2 : ℝ) ^ f n 0 * ((2 : ℝ) ^ (f (n + 1) a - f n 0) - 1) := by
      rw [mul_sub_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [add_sub_cancel]
      rfl
    have hstep :
        f (n + 1 + 1) a - f (n + 1) 0 <
          (2 : ℝ) ^ (a + (∑ i ∈ Finset.range n, f i 0) + f n 0) := by
      rw [hfactor, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm]
      apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos (by norm_num) _)
      exact (sub_lt_iff_lt_add.mpr (by simpa [add_comm] using two_rpow_lt_secant hpos hd)).trans_le
        hbound
    rw [← add_assoc]
    exact ⟨hstep.trans_le (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith : a + (∑ i ∈ Finset.range n, f i 0) + f n 0 ≤ 0)), hstep.le⟩

private theorem no_integer_between {x : ℝ} {b : ℤ} (hlo : (b : ℝ) < x)
    (hhi : x < (b : ℝ) + 1) : ¬ ∃ m : ℤ, x = (m : ℝ) := by
  rintro ⟨m, rfl⟩
  have h : b < m := by exact_mod_cast hlo
  have hm : m < b + 1 := by exact_mod_cast hhi
  omega

/-- At every height, all sufficiently negative top exponents give a tower strictly
between the integer tower one level shorter and its successor. -/
theorem nonintegral_of_negative_tail (n : ℕ) {a : ℝ} (ha : a < 0)
    (hs : a + ∑ i ∈ Finset.range n, f i 0 ≤ 0) :
    ¬ ∃ m : ℤ, f (n + 1) a = (m : ℝ) := by
  obtain ⟨b, hb⟩ := tower_zero_nat n
  apply no_integer_between (b := (b : ℤ))
  · rw [Int.cast_natCast, ← hb]
    exact negative_tower_gap_pos n a
  · rw [Int.cast_natCast, ← hb]
    exact sub_lt_iff_lt_add'.mp (negative_tower_gap_bound n ha hs).1

/-- Certify the finite list left at heights four through six. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : ℤ), 3 ≤ n → n ≤ 5 → a < 0 →
    0 < (a : ℝ) + ∑ i ∈ Finset.range n, f i 0 →
    ¬ ∃ m : ℤ, f (n + 1) (a : ℝ) = (m : ℝ)

/-- Rule out integer values in the remaining finite range at each larger height. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : ℤ), 6 ≤ n → a < 0 →
    0 < (a : ℝ) + ∑ i ∈ Finset.range n, f i 0 →
    ¬ ∃ m : ℤ, f (n + 1) (a : ℝ) = (m : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_140261.main := by
  intro hfinite hlarge n a hn ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have han : (a : ℝ) < 0 := by exact_mod_cast ha
  by_cases htail : (a : ℝ) + ∑ i ∈ Finset.range n, f i 0 ≤ 0
  · exact nonintegral_of_negative_tail n han htail
  have hshort : 0 < (a : ℝ) + ∑ i ∈ Finset.range n, f i 0 := lt_of_not_ge htail
  by_cases h6 : 6 ≤ n
  · exact hlarge n a h6 ha hshort
  by_cases h3 : 3 ≤ n
  · exact hfinite n a h3 (by omega) ha hshort
  have hn2 : n ≤ 2 := by omega
  interval_cases n <;>
    norm_num [Finset.sum_range_succ, f, Real.rpow_ofNat] at hshort
  · linarith
  · linarith
  · have ha' : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < (a : ℝ) by linarith)
    omega

end OMA.R_mo_140261_R1
