import Mathlib

/-!
# Stationary generalized random processes with independent values at every point

Source: https://mathoverflow.net/questions/159641
Credit: @Brean0

This is the finite-derivative representation conjecture in the question. The test
space is the real space of compactly supported smooth functions on the line, with
its usual test-function topology. By the Bochner–Minlos theorem for this nuclear
space, its normalized continuous positive-definite functionals are exactly the
characteristic functionals of probability laws on real distributions.

Translation invariance of the characteristic functional expresses stationarity.
Factorization for disjoint supports expresses independence, since it applies
also to all real multiples of the two tests. The question about which integrands
give positive-definite functionals is a separate converse question.
-/

namespace OMA.S_mo_159641

open scoped Distributions ComplexOrder

/-- The real test space on the entire real line. -/
abbrev Test := 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)

/-- The finite matrices of a positive-definite functional on the additive test space. -/
def PositiveDefinite (L : Test → ℂ) : Prop :=
  ∀ (k : ℕ) (φ : Fin k → Test),
    Matrix.PosSemidef (Matrix.of fun i j => L (φ i - φ j))

/-- All shifts of every test have the same characteristic functional value. -/
def Stationary (L : Test → ℂ) : Prop :=
  ∀ (a : ℝ) (φ ψ : Test), (∀ x : ℝ, ψ x = φ (x - a)) → L ψ = L φ

/-- Factorization of the joint characteristic function for tests with disjoint supports. -/
def IndependentValues (L : Test → ℂ) : Prop :=
  ∀ φ ψ : Test, Disjoint (tsupport (φ : ℝ → ℝ)) (tsupport (ψ : ℝ → ℝ)) →
    L (φ + ψ) = L φ * L ψ

/-- The value and ordinary derivatives up to and including order n, evaluated at x. -/
noncomputable def jet (n : ℕ) (φ : Test) (x : ℝ) : Fin (n + 1) → ℝ :=
  fun i => iteratedDeriv i.val (φ : ℝ → ℝ) x

theorem main : ∀ L : Test → ℂ, L 0 = 1 → Continuous L → PositiveDefinite L →
    Stationary L → IndependentValues L →
    ∃ (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℂ), Continuous f ∧ f 0 = 0 ∧
      ∀ φ : Test, L φ = Complex.exp (∫ x : ℝ, f (jet n φ x)) := by
  sorry

end OMA.S_mo_159641
