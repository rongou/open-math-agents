import Mathlib

/-! Criterion for triviality of monodromy in smooth families
https://mathoverflow.net/questions/384866 -/

namespace OMA.S_mo_384866

def disk : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < 1}
/-- Affine chart of `u² = a(z)v²` in the projective line; there are no points at infinity. -/
def fiber (a : ℂ → ℂ) (z : ℂ) := {w : ℂ // w ^ 2 = a z}
/-- Degree-zero cohomology on the discrete fiber. -/
abbrev H0 (a : ℂ → ℂ) (z : ℂ) := fiber a z → ℂ
def hodge (a : ℂ → ℂ) (z : ℂ) (p : ℤ) : Submodule ℂ (H0 a z) :=
  if p = 0 then ⊤ else ⊥
noncomputable def loop (r t : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

/-- Proposed implication specialized to the above projective families, with
smoothness given by the relative Jacobian criterion. The cotangent line is
trivialized by `dz`. Trivial transport on functions means evaluations agree
at the two ends of every lift of the generator. -/
theorem main :
    ∀ a : ℂ → ℂ, DifferentiableOn ℂ a disk →
    (∀ z ∈ disk, ∀ w : fiber a z, 2 * w.val ≠ 0) →
    (∀ z ∈ disk, ∀ p : ℕ,
      ∀ T : (hodge a z (p : ℤ)) →ₗ[ℂ] (hodge a z ((p : ℤ) - 1)), T = 0) →
    ∀ r : ℝ, 0 < r → r < 1 → ∀ w : ℝ → ℂ, Continuous w →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (w t)^2 = a (loop r t)) →
      ∀ f : H0 a (r : ℂ), ∀ h₀ : (w 0)^2 = a (r : ℂ),
        ∀ h₁ : (w 1)^2 = a (r : ℂ), f ⟨w 0, h₀⟩ = f ⟨w 1, h₁⟩ := by
  sorry

end OMA.S_mo_384866
