import OMAStatements.S_mo_181449
import Mathlib

theorem OMA.mo181449_id (d : ℕ) (f : Polynomial ℂ) (hf : f.natDegree ≤ d) :
    f.eval (-1) = ∑ k ∈ Finset.range (d + 1),
        ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := f) (n := d + 1)
    (Nat.lt_succ_of_le hf)) (-1)
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ'] at h
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (((-1 : ℤ) ^ (d + 1 - (j + 1)) * ((d + 1).choose (j + 1) : ℤ)) •
        f.eval (-1 + (j + 1) • (1 : ℂ))) =
      (-1 : ℂ) ^ d * (((d + 1).choose (j + 1) : ℂ) * (-1) ^ j * f.eval (j : ℂ)) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjd
    have e1 : j + m + 1 - (j + 1) = m := by omega
    have e2 : (-1 : ℂ) + ((j + 1 : ℕ) • (1 : ℂ)) = (j : ℂ) := by
      simp [nsmul_eq_mul]
    rw [e1, e2, zsmul_eq_mul]
    have h2 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    push_cast
    rw [pow_add]
    linear_combination (-(((j + m + 1).choose (j + 1) : ℂ)) * (-1) ^ m * f.eval (j : ℂ)) * h2
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h
  simp only [Nat.sub_zero, Nat.choose_zero_right, zero_smul, add_zero, Nat.cast_one,
    mul_one] at h
  rw [zsmul_eq_mul] at h
  push_cast at h
  simp only [Pi.zero_apply] at h
  have hne : ((-1 : ℂ) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
  have : ((-1 : ℂ) ^ d) * (∑ k ∈ Finset.range (d + 1),
        ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) - f.eval (-1)) = 0 := by
    rw [pow_succ] at h
    linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hne
  · exact (sub_eq_zero.mp h').symm

theorem OMA.solution : type_of% @OMA.S_mo_181449.main := by
  intro d f hf
  have hid := OMA.mo181449_id d f hf
  refine ⟨hid, fun M hM => ?_⟩
  have hsum : (∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ)) = 2 ^ (d + 1) - 1 := by
    have := Nat.sum_range_choose (d + 1)
    rw [Finset.sum_range_succ'] at this
    have h2 : (∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ)) + 1 = 2 ^ (d + 1) := by
      exact_mod_cast this
    linarith
  rw [hid, ← hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hM k hk') (Nat.cast_nonneg _)

