import Mathlib
/-! # What's the appropriate notion of a unitary representation of a Lie algebra?
https://mathoverflow.net/questions/184343
-/
namespace OMA.S_mo_184343
noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2
/-- Orbit derivative domain of a generator. -/
def dom (U : ℝ → H → H) (a : ℝ) : Set H := {v | DifferentiableAt ℝ (fun t : ℝ => U (t*a) v) 0}
/-- Already for the simply connected additive real line, the maximal generators
fail literal operator additivity: the domain of an operator sum is the intersection. -/
theorem main : ∃ U : ℝ → H →ₗᵢ[ℂ] H, (∀ v, U 0 v = v) ∧
    (∀ s t v, U (s+t) v = U s (U t v)) ∧ (∀ v, Continuous (fun t => U t v)) ∧
    dom (fun t => U t) (1 + (-1)) ≠ dom (fun t => U t) 1 ∩ dom (fun t => U t) (-1) := by sorry
end OMA.S_mo_184343
