import OMAReductions.R_oeis_a225053_R1
import Mathlib

-- Step oeis-a225053.R1.H2: hypothesis H2 of reduction oeis-a225053.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a225053


namespace OMA.AuxStep

private lemma exp_small_lower (x a : ℝ) (hx : 0 ≤ x)
    (ha : a ≤ ∑ i ∈ Finset.range 16, x ^ i / (i.factorial : ℝ)) :
    a ≤ Real.exp x :=
  ha.trans (Real.sum_le_exp_of_nonneg hx 16)

private lemma exp_small_upper (x b : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hb : (∑ i ∈ Finset.range 16, x ^ i / (i.factorial : ℝ)) +
      x ^ 16 * ((16 : ℕ) + (1 : ℝ)) / ((Nat.factorial 16 : ℝ) * ((16 : ℕ) : ℝ)) ≤ b) :
    Real.exp x ≤ b :=
  (Real.exp_bound' hx hx' (n := 16) (by norm_num)).trans hb

private lemma exp_scaled_lower (x a : ℝ) (k : ℕ) (ha : 0 ≤ a)
    (h : a ≤ Real.exp (x / k)) (hk : k ≠ 0) :
    a ^ k ≤ Real.exp x := by
  have he : Real.exp x = Real.exp (x / k) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [he]
  exact pow_le_pow_left₀ ha h k

private lemma exp_scaled_upper (x b : ℝ) (k : ℕ)
    (h : Real.exp (x / k) ≤ b) (hk : k ≠ 0) :
    Real.exp x ≤ b ^ k := by
  have he : Real.exp x = Real.exp (x / k) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) h k

end OMA.AuxStep

open OMA.S_oeis_a225053 OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a225053_R1.H2 := by
  unfold OMA.R_oeis_a225053_R1.H2
  have h2l : (15.15426223 : ℝ) < Real.exp (Real.exp 1) := by
    have h := exp_scaled_lower (2.7182818283 : ℝ) (1.9730300490 : ℝ) 4
      (by norm_num) (by
        apply exp_small_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    calc
      _ < (1.9730300490 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.exp 2.7182818283 := h
      _ < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr Real.exp_one_gt_d9
  have h2u : Real.exp (Real.exp 1) < (15.15426225 : ℝ) := by
    have h := exp_scaled_upper (2.7182818286 : ℝ) (1.9730300493 : ℝ) 4
      (by
        apply exp_small_upper <;> norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    calc
      _ < Real.exp 2.7182818286 := Real.exp_lt_exp.mpr Real.exp_one_lt_d9
      _ ≤ (1.9730300493 : ℝ) ^ 4 := h
      _ < _ := by norm_num
  have h3l : (3814279 : ℝ) < Real.exp (Real.exp (Real.exp 1)) := by
    have h := exp_scaled_lower (15.15426223 : ℝ) (2.578328676 : ℝ) 16
      (by norm_num) (by
        apply exp_small_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    calc
      _ < (2.578328676 : ℝ) ^ 16 := by norm_num
      _ ≤ Real.exp 15.15426223 := h
      _ < _ := Real.exp_lt_exp.mpr h2l
  have h3u : Real.exp (Real.exp (Real.exp 1)) < (3814280 : ℝ) := by
    have h := exp_scaled_upper (15.15426225 : ℝ) (2.578328681 : ℝ) 16
      (by
        apply exp_small_upper <;> norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    calc
      _ < Real.exp 15.15426225 := Real.exp_lt_exp.mpr h2u
      _ ≤ (2.578328681 : ℝ) ^ 16 := h
      _ < _ := by norm_num
  intro z hz
  change Real.exp (Real.exp (Real.exp 1)) = (z : ℝ) at hz
  rw [hz] at h3l h3u
  have hl : (3814279 : ℤ) < z := by exact_mod_cast h3l
  have hu : z < (3814280 : ℤ) := by exact_mod_cast h3u
  omega
