import OMAReductions.R_oeis_a225053_R1
import Mathlib

namespace OMA.P_oeis_a225053_R1_H1

open OMA.S_oeis_a225053

private theorem lower (x l : ℝ) (hx : 0 ≤ x)
    (hl : l < ∑ i ∈ Finset.range 16, x ^ i / i.factorial) :
    l < Real.exp x :=
  hl.trans_le (Real.sum_le_exp_of_nonneg hx 16)

private theorem upper (x u : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hu : (∑ i ∈ Finset.range 16, x ^ i / i.factorial) +
      x ^ 16 * 17 / ((16 : ℕ).factorial * 16) < u) :
    Real.exp x < u := by
  apply (Real.exp_bound' hx hx' (n := 16) (by decide)).trans_lt
  norm_num at hu ⊢
  exact hu

private theorem int_gap (v : ℝ) (k z : ℤ)
    (hl : (k : ℝ) < v) (hu : v < ((k + 1 : ℤ) : ℝ)) : v ≠ z := by
  intro h
  rw [h] at hl hu
  have h₁ : k < z := by exact_mod_cast hl
  have h₂ : z < k + 1 := by exact_mod_cast hu
  omega

private theorem two_bounds : 15.15426223 < tower 2 ∧ tower 2 < 15.15426225 := by
  change _ < Real.exp (Real.exp 1) ∧ Real.exp (Real.exp 1) < _
  have lo := lower (2.7182818283 / 4) 1.97303004908 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hi := upper (2.7182818286 / 4) 1.97303004924 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  constructor
  · calc
      _ < (1.97303004908 : ℝ)^4 := by norm_num
      _ < Real.exp (2.7182818283 / 4)^4 :=
        pow_lt_pow_left₀ lo (by norm_num) (by decide)
      _ = Real.exp 2.7182818283 := by rw [← Real.exp_nat_mul]; norm_num
      _ < _ := Real.exp_lt_exp.mpr Real.exp_one_gt_d9
  · calc
      _ < Real.exp 2.7182818286 := Real.exp_lt_exp.mpr Real.exp_one_lt_d9
      _ = Real.exp (2.7182818286 / 4)^4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (1.97303004924 : ℝ)^4 :=
        pow_lt_pow_left₀ hi (Real.exp_pos _).le (by decide)
      _ < _ := by norm_num

theorem result : OMA.R_oeis_a225053_R1.H1 := by
  intro z
  constructor
  · exact int_gap (tower 1) 2 z Real.exp_one_gt_two
      (by change Real.exp 1 < 3; exact Real.exp_one_lt_three)
  · exact int_gap (tower 2) 15 z
      ((by norm_num : (15 : ℝ) < 15.15426223).trans two_bounds.1)
      (two_bounds.2.trans (by norm_num))

end OMA.P_oeis_a225053_R1_H1

theorem OMA.solution : OMA.R_oeis_a225053_R1.H1 := OMA.P_oeis_a225053_R1_H1.result
