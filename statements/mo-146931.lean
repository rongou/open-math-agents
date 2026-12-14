import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Rat.Defs

/-!
# Divided difference operators and nilHecke / braid relations on MvPolynomial (Fin n) ℚ

Source: https://mathoverflow.net/questions/146931 (question body).

In introducing Schubert polynomials and quantum Schubert polynomials, the question defines the
symmetric group action `(w f)(x₁, …, xₙ) = f(x_{w⁻¹(1)}, …, x_{w⁻¹(n)})` and the divided
difference operators `∂_i f = (f - s_i f) / (x_i - x_{i+1})` for transpositions `s_i`.

This formalization states the existence and fundamental algebraic properties of divided difference
operators `∂ i j` on `MvPolynomial (Fin n) ℚ` for all distinct `i ≠ j : Fin n`:
1. `(X i - X j) * ∂ i j f = f - rename (Equiv.swap i j) f` (polynomial divisibility and definition),
2. `∂ i j (∂ i j f) = 0` (nilpotence),
3. `∂ i j (f * g) = ∂ i j f * g + rename (Equiv.swap i j) f * ∂ i j g` (twisted Leibniz rule),
4. `∂ i j (∂ j k (∂ i j f)) = ∂ j k (∂ i j (∂ j k f))` for pairwise distinct `i, j, k` (braid relation).

Credit: @yhay81

Not stated here: the main question on combinatorial formulas for quantum Schubert polynomials and
their structure constants.
-/

namespace OMA.S_mo_146931

open MvPolynomial

/-- Divided difference operators `∂ i j` exist on `MvPolynomial (Fin n) ℚ` for all distinct
`i ≠ j : Fin n` and satisfy the defining equation, nilpotence (`∂² = 0`), the twisted Leibniz
rule, and the braid relation. -/
theorem main :
    ∀ n : ℕ,
      ∃ D : Fin n → Fin n → MvPolynomial (Fin n) ℚ → MvPolynomial (Fin n) ℚ,
        (∀ i j : Fin n, i ≠ j → ∀ f : MvPolynomial (Fin n) ℚ,
          (X i - X j) * D i j f = f - rename (Equiv.swap i j) f) ∧
        (∀ i j : Fin n, i ≠ j → ∀ f : MvPolynomial (Fin n) ℚ,
          D i j (D i j f) = 0) ∧
        (∀ i j : Fin n, i ≠ j → ∀ f g : MvPolynomial (Fin n) ℚ,
          D i j (f * g) = D i j f * g + rename (Equiv.swap i j) f * D i j g) ∧
        (∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ∀ f : MvPolynomial (Fin n) ℚ,
          D i j (D j k (D i j f)) = D j k (D i j (D j k f))) := by
  sorry

end OMA.S_mo_146931
