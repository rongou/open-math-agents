import OMAStatements.S_arxiv_2605_05010
import Mathlib

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro A B C D ω hD hω
  all_goals
    intro x y t h hx hy
    dsimp only at *
    apply HasDerivAt.congr_deriv
    · repeat' first | exact hx | exact hy | apply hasDerivAt_const | apply HasDerivAt.fun_pow | apply HasDerivAt.div | apply HasDerivAt.sub | apply HasDerivAt.add | apply HasDerivAt.neg | apply HasDerivAt.mul | assumption | apply pow_ne_zero | positivity
    · try apply (div_eq_zero_iff).2; left
      first | solve | ring | field_simp <;> ring
