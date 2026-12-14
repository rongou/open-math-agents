import OMAStatements.S_arxiv_2306_09230
import Mathlib

open OMA.S_arxiv_2306_09230 in
lemma OMA.ystar_zero_aux (h : ℚ) (i0 k : ℕ) (hi : 1 ≤ i0) (hk : i0 ≤ k)
    (hz : (((i0 : ℚ) - 1) * (1 - (-6/h)) - 4) * (((i0 : ℚ) - 2) * (1 - (-6/h)) - 5) *
      (((i0 : ℚ) - 2) * (1 - (-6/h)) - 6) = 0) :
    dimYstar h k = 0 := by
  unfold dimYstar dimY
  rw [Finset.prod_eq_zero (i := i0) (by simp [hi, hk]) (by rw [hz, zero_div]), mul_zero]

open OMA.S_arxiv_2306_09230 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  refine ⟨?_, ?_, fun k hk => ⟨OMA.ystar_zero_aux 9 5 k (by norm_num) (by omega) (by norm_num),
    OMA.ystar_zero_aux 12 6 k (by norm_num) (by omega) (by norm_num),
    OMA.ystar_zero_aux 18 4 k (by norm_num) (by omega) (by norm_num),
    OMA.ystar_zero_aux 24 6 k (by norm_num) (by omega) (by norm_num),
    OMA.ystar_zero_aux 30 7 k (by norm_num) (by omega) (by norm_num)⟩, ?_, ?_⟩ <;>
  simp [dimYstar, dimY, Finset.prod_Icc_succ_top, Nat.factorial] <;> norm_num
