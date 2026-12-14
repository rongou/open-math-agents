import OMAStatements.S_mo_238861
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  refine ⟨?_, ?_⟩
  · intro x y
    rw [show f y*g x - f x*g y = -(f x*g y - f y*g x) by ring, show y - x = -(x-y) by ring,
      neg_div_neg_eq]
  · have h1 := hf.hasDerivAt.tendsto_slope
    have h2 := hg.hasDerivAt.tendsto_slope
    have := (h1.mul_const (g a)).sub (h2.const_mul (f a))
    refine this.congr ?_
    intro x
    simp only [slope_def_field]
    ring
