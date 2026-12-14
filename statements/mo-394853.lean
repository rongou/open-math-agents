import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation

/-!
# Lorentz inner product and positive mass hyperboloid in ℝ⁴

Source: https://mathoverflow.net/questions/394853 (question body).

In setting up Klein–Gordon and Dirac field theory, the question introduces the Lorentz inner
product `p · x = p₀ x₀ - p₁ x₁ - p₂ x₂ - p₃ x₃` on `ℝ⁴` and the positive mass hyperboloid
`X_m^+ = {p ∈ ℝ⁴ | p · p = m² ∧ p₀ > 0}` with `ω_p = √(m² + p₁² + p₂² + p₃²)`.
We formalize that the Lorentz form is symmetric, nondegenerate, and indefinite, and that for
every `m > 0`, a point `p : Fin 4 → ℝ` lies on `X_m^+` if and only if
`p 0 = √(m² + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)`.

Credit: @yhay81

Not stated: the Segal quantization of Klein–Gordon and the analogous rigorous construction
of Dirac field theory.
-/

namespace OMA.S_mo_394853

/-- The Lorentz inner product on `ℝ⁴` with signature `(+, -, -, -)`. -/
def lorentz (p x : Fin 4 → ℝ) : ℝ :=
  p 0 * x 0 - p 1 * x 1 - p 2 * x 2 - p 3 * x 3

/-- The positive mass hyperboloid `X_m^+` in `ℝ⁴`. -/
def massHyperboloidPos (m : ℝ) : Set (Fin 4 → ℝ) :=
  {p | lorentz p p = m ^ 2 ∧ 0 < p 0}

/-- The Lorentz inner product on `ℝ⁴` is symmetric, nondegenerate, and indefinite, and for `m > 0`
the positive mass hyperboloid is the graph `p 0 = √(m² + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)`. -/
theorem main :
    (∀ p x, lorentz p x = lorentz x p) ∧
    (∀ p, (∀ x, lorentz p x = 0) → p = 0) ∧
    (∃ u v, 0 < lorentz u u ∧ lorentz v v < 0) ∧
    (∀ m : ℝ, 0 < m → ∀ p : Fin 4 → ℝ,
      p ∈ massHyperboloidPos m ↔ p 0 = Real.sqrt (m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) := by
  sorry

end OMA.S_mo_394853
