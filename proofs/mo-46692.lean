import OMAStatements.S_mo_46692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have h1 : ∀ z : ℝ, deriv (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) z = z := by
    intro z
    have hd := ((hasDerivAt_pow 2 z).add_const (y ^ 2)).div_const 2
    rw [hd.deriv]
    ring
  have h2 : ∀ z : ℝ, deriv (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) z = z := by
    intro z
    have hd := ((hasDerivAt_pow 2 z).const_add (x ^ 2)).div_const 2
    rw [hd.deriv]
    ring
  refine ⟨h1 x, h2 y, ?_, ?_⟩
  · simp [h1]
  · simp [h2]
