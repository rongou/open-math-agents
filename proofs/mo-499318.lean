import OMAStatements.S_mo_499318
import Mathlib
open OMA.S_mo_499318
private def F (n : ℕ) : Tensor := fun i j k =>
  if i = 0 ∧ j = 0 ∧ k = 0 then n else if (i.val+j.val+k.val)%2 = 1 then 1 else 0
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_499318.main := by
  refine ⟨F, ?_, ?_⟩
  · intro n
    norm_num [disc,F] <;> nlinarith [sq_nonneg (↑n)]
  · intro n m U V W ⟨x,d⟩ ⟨y,g⟩ ⟨z,v⟩ l
    have h (i j k) := congrFun (congrFun (congrFun l i) j) k
    simp only [Matrix.det_fin_two, x, y, z, mul_zero, sub_zero, ne_eq, mul_eq_zero, not_or] at d g v
    have a := h 0 1 1
    have b := h 1 0 1
    have c := h 1 1 0
    norm_num [act, F, x, y, z, mul_eq_zero, d.2, g.2, v.2] at a b c
    have p := h 1 0 0
    have q := h 0 1 0
    have r := h 0 0 1
    have s := h 1 1 1
    have t := h 0 0 0
    norm_num [act, F, x, y, z, a,b,c] at p q r s t
    have e : (U 0 0 * V 0 0 * W 0 0)^2 = 1 := by
      calc
        _ = (U 0 0 * V 0 0 * W 0 0)^2 * (U 1 1 * V 1 1 * W 1 1) := by rw [s, mul_one]
        _ = (U 1 1 * V 0 0 * W 0 0)*(U 0 0 * V 1 1 * W 0 0)*(U 0 0 * V 0 0 * W 1 1) := by ring
        _ = 1 := by rw [p,q,r]; norm_num
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m, show (n : ℝ)^2 = (m : ℝ)^2 by rw [← t, mul_pow, e, one_mul]] : (n : ℝ) = m)
