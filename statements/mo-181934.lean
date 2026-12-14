import Mathlib

/-! # A distributional normal derivative for functions in H¹(Ω)
https://mathoverflow.net/questions/181934

Trace-space formulation: X is H¹(Ω), Y is H^(1/2)(Γ), T the trace,
D a continuous lifting and E the functional v ↦ ∫ ∇u · ∇v. On ker T
(the closure of interior test functions), the distributional Laplacian is -E.
The extensions to X are parametrized by the entire boundary dual. Thus the
interior distribution does not specify the proposed boundary pairing.
-/
namespace OMA.S_mo_181934

theorem main : ∀ (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (D : Y →L[ℝ] X), Function.RightInverse D T →
    ∀ E : X →L[ℝ] ℝ,
    (∀ L : X →L[ℝ] ℝ, (∀ v, T v = 0 → L v = -E v) →
      ∃! N : Y →L[ℝ] ℝ, ∀ v, N (T v) = L v + E v) ∧
    (∀ N : Y →L[ℝ] ℝ, ∃ L : X →L[ℝ] ℝ,
      (∀ v, T v = 0 → L v = -E v) ∧ ∀ ψ, L (D ψ) + E (D ψ) = N ψ) := by sorry

end OMA.S_mo_181934
