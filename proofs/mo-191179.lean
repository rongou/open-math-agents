import OMAStatements.S_mo_191179
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  have hsq : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    intro x
    simpa using hasDerivAt_pow 2 x
  refine ⟨?_, ?_, ?_, by ring, ?_⟩
  · unfold OMA.S_mo_191179.u
    fun_prop
  · intro x y
    constructor
    · exact (((hsq x).const_mul C).sub_const (A*y^2)).congr_deriv (by ring)
    · exact (((hsq y).const_mul A).const_sub (C*x^2)).congr_deriv (by ring)
  · intro x y
    refine ⟨?_, hasDerivAt_const y (2*C*x), ?_⟩
    · exact ((hasDerivAt_id x).const_mul (2*C)).congr_deriv (mul_one _)
    · exact ((hasDerivAt_id y).const_mul (-2*A)).congr_deriv (mul_one _)
  · unfold OMA.S_mo_191179.u
    intro h
    apply hA
    norm_num at h
    linarith
