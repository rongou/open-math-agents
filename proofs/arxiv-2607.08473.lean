import OMAStatements.S_arxiv_2607_08473
import Mathlib
open OMA.S_arxiv_2607_08473
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have h1x : 1 - x ≠ 0 := by intro h; apply hx1'; linear_combination -h
  have h1y : 1 - y ≠ 0 := by intro h; apply hy1'; linear_combination -h
  have h1z : 1 - z ≠ 0 := by intro h; apply hz1'; linear_combination -h
  refine ⟨?_, ?_⟩
  · unfold m007EdgeEquations
    constructor
    · rintro ⟨e1, e2, e3⟩
      refine ⟨e1, ?_⟩
      field_simp at e3
      linear_combination e3
    · rintro ⟨e1, e3⟩
      refine ⟨e1, ?_, ?_⟩
      · field_simp
        linear_combination (-(x-1)*(z-1)*(1-y))*e3 - ((1-x)^2*(1-y)*(1-z)^2)*e1
      · field_simp
        linear_combination e3
  · intro h1 h2 a b ha hb hc
    have hb' : b = -(2*x*z*a) := by linear_combination hb
    subst hb'
    by_cases h : a = 0
    · subst h; simp
    · exfalso
      have e1 : y - 2*x*(z-1) = 0 := by
        have : a * z * (y - 2*x*(z-1)) = 0 := by linear_combination ha
        simpa [h, hz] using this
      have e2 : y - 2*z*(x-1) = 0 := by
        have : a * x * (y - 2*z*(x-1)) = 0 := by linear_combination hc
        simpa [h, hx] using this
      have hxz : x = z := by linear_combination (e1 - e2)/2
      rw [← hxz] at h1 h2 e1
      have h3 : x * (3*x - 4) = 0 := by linear_combination h2 - e1
      have h4 : x = 4/3 := by
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h hx
        · linear_combination h/3
      have h5 : y = 8/9 := by rw [h4] at e1; linear_combination e1
      rw [h4, h5] at h1
      norm_num at h1
