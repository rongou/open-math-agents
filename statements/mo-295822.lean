import Mathlib

/-!
# A bilinear equation for conjugate vectors over a cyclic cubic field

Source: https://mathoverflow.net/questions/295822

Stanley Yao Xiao asks whether every cyclic cubic field `K/ℚ` has two conjugate
triples `x, y` with `2 x₂ y₀ - x₁ y₁ + 2 x₀ y₂ = 0`, neither proportional to a
rational tuple. The affirmative answer is `main`. A disproof would give a cyclic
cubic field with no such pair.

## Formalization notes

* A cyclic cubic field is a finite Galois extension of `ℚ` of degree three.
* The three coordinates displayed in the question determine the tuple space
  `Fin 3 → K`. Coordinates use the displayed subscripts, so the two end
  coordinates are crossed in the equation.
* A single nonidentity `ℚ`-automorphism takes each `y i` to `x i`. This is the
  conjugacy of the two vectors discussed in the earlier Mathematics Stack Exchange post.
* Proportionality allows any common scalar from `K` multiplying a rational tuple.
-/

namespace OMA.S_mo_295822

/-- The tuple lies on a line spanned by a tuple with rational coordinates. -/
def ProportionalToRational {K : Type*} [Field K] [Algebra ℚ K] (x : Fin 3 → K) : Prop :=
  ∃ c : K, ∃ r : Fin 3 → ℚ, ∀ i, x i = c * algebraMap ℚ K (r i)

theorem main : ∀ (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K],
    Module.finrank ℚ K = 3 →
      ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ ∃ x y : Fin 3 → K,
        (∀ i, x i = σ (y i)) ∧
        2 * x 2 * y 0 - x 1 * y 1 + 2 * x 0 * y 2 = 0 ∧
        ¬ ProportionalToRational x ∧ ¬ ProportionalToRational y := by
  sorry

end OMA.S_mo_295822
