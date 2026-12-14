import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Analogue of Friedrichs extension for Hilbert C*-modules

Source: https://mathoverflow.net/questions/339396 (question body, first two paragraphs).
Credit: @yhay81

In the scalar case `A = ℂ`, the question considers a symmetric non-negative operator `T` on a
complex inner product space `H`, meaning `⟪T x, y⟫ = ⟪x, T y⟫` for all `x, y ∈ H` and
`0 ≤ Re ⟪x, T x⟫` for all `x ∈ H`. A foundational step in the Friedrichs extension construction
is the coercivity of `T + I`: for every `x ∈ H`, `‖x‖ ≤ ‖T x + x‖`, and in particular `T + I`
is injective. Here we state this coercivity and injectivity for a `ℂ`-linear operator
`T : H →ₗ[ℂ] H` on a complex `InnerProductSpace ℂ H`.

Not stated here: the existence of a self-adjoint Friedrichs extension for densely defined
operators on Hilbert spaces or the main question asking for an analogue over a general
`C*`-algebra `A`.
-/

namespace OMA.S_mo_339396

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ[ℂ] H),
      (∀ x y : H, inner ℂ (T x) y = inner ℂ x (T y)) →
      (∀ x : H, 0 ≤ (inner ℂ x (T x)).re) →
      (∀ x : H, ‖x‖ ≤ ‖T x + x‖) ∧
      Function.Injective (fun x : H => T x + x) := by
  sorry

end OMA.S_mo_339396
