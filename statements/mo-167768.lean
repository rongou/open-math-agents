import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rényi collision entropy and Shannon entropy inequalities for finite probability distributions

Source: https://mathoverflow.net/questions/167768 (question body and second comment,
contrasting Rényi entropy and Shannon entropy).
Credit: @yhay81

The question and its second comment contrast Rényi entropy and Shannon entropy on spaces
of probability measures. Here we formalize the fundamental inequalities relating the
discrete Rényi collision entropy `H₂(p) = -log (∑ i, (p i)^2)` and Shannon entropy
`H₁(p) = -∑ i, p i * log (p i)` for any finite strictly positive probability distribution
`p : Fin n → ℝ` (`n ≥ 1`, `∀ i, 0 < p i`, `∑ i, p i = 1`):
1. `0 ≤ H₂(p)` and `H₂(p) ≤ Real.log n`.
2. Equality `H₂(p) = Real.log n` holds for the uniform distribution `p i = 1 / n`.
3. `H₂(p) ≤ H₁(p)`.

Not stated here: the main question's inquiry about obtaining topological results on
manifolds (such as Bonnet-Myers) from convexity of Rényi or Shannon entropy on `P^2(M)`
and scalar curvature bounds.
-/

namespace OMA.S_mo_167768

/-- Discrete Rényi entropy of order 2 (collision entropy) of a distribution on `Fin n`. -/
noncomputable def renyi2 {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -Real.log (∑ i : Fin n, (p i) ^ 2)

/-- Discrete Shannon entropy of a distribution on `Fin n`. -/
noncomputable def shannon {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, p i * Real.log (p i)

theorem main : ∀ (n : ℕ), 0 < n →
    (∀ (p : Fin n → ℝ), (∀ i, 0 < p i) → (∑ i : Fin n, p i) = 1 →
      0 ≤ renyi2 p ∧ renyi2 p ≤ Real.log n ∧ renyi2 p ≤ shannon p) ∧
    renyi2 (fun _ : Fin n => (1 : ℝ) / n) = Real.log n := by
  sorry

end OMA.S_mo_167768
