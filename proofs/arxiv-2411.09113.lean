import OMAStatements.S_arxiv_2411_09113
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_09113.main := by
  intro a b c ha hb hc hmono h k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hsum : ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k, (b k + c * k) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_range] at hj
      have h1 := ih j hj
      have hbj := hmono hj.le
      have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj.le
      nlinarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h1 := h k
    have hbk := hb k
    have hak := ha k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq : a k ^ 2 ≤ (b k + c * k) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsum hc, mul_nonneg hc hk0, mul_nonneg (mul_nonneg hc hk0) hbk]
    have hB : 0 ≤ b k + c * k := by positivity
    nlinarith
