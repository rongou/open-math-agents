import OMAStatements.S_arxiv_2310_00209
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_00209.main := by
  intro pP pM rP rM hd he hr hf
  have h : pP = pM := funext he
  subst h
  have h0 : ∀ x, fderiv ℝ pP x = 0 := by
    intro x
    refine ContinuousLinearMap.ext fun v => ?_
    have := hf x v
    obtain ⟨a, b, c⟩ := hr x
    rw [div_eq_div_iff a.ne' b.ne'] at this
    have h2 : fderiv ℝ pP x v * (rM x - rP x) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · simpa using h
    · exact absurd (by linarith) c
  refine ⟨h0, pP 0, fun x => ⟨?_, ?_⟩⟩ <;>
    exact is_const_of_fderiv_eq_zero hd h0 x 0
