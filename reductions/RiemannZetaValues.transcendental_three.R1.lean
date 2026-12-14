import FormalConjectures.Wikipedia.RiemannZetaValues

-- Reduction RiemannZetaValues.transcendental_three.R1 of Particular values of the Riemann zeta function — transcendental three
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Apery Irrationality plus Higher-Degree Polynomial Reduction (`RiemannZetaValues.transcendental_three`)

Separates Apéry's theorem (`ζ(3) ∉ ℚ`) and the real-series / `ℚ[X]`-to-`ℤ[X]` bridge from the
open degree `≥ 2` algebraic non-vanishing core:
- `H1` (provable): `riemannZeta 3` equals the real series `∑' n : ℕ, 1 / (n + 1)^3`, and any
  irrational real number annihilated by no nonzero `P : Polynomial ℤ` of degree `≥ 2` is
  transcendental as a complex number.
- `H2` (known theorem, Apéry 1978): `∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3` is irrational.
- `H3` (equivalent open core): no nonzero integer polynomial of degree `≥ 2` vanishes at `ζ(3)`.
-/

namespace OMA.R_RiemannZetaValues_transcendental_three_R1

def H1 : Prop :=
  ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) = riemannZeta 3 ∧
    ∀ (x : ℝ), Irrational x →
      (∀ (P : Polynomial ℤ), P ≠ 0 → 2 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) →
      Transcendental ℚ (x : ℂ)

def H2 : Prop :=
  Irrational (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3)

def H3 : Prop :=
  ∀ (P : Polynomial ℤ), P ≠ 0 → 2 ≤ P.natDegree →
    Polynomial.aeval (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3) P ≠ 0

theorem main : H1 → H2 → H3 → type_of% @RiemannZetaValues.transcendental_three := by
  rintro ⟨hzeta, htrans⟩ hapery hdeg
  change Transcendental ℚ (riemannZeta 3)
  rw [← hzeta]
  exact htrans _ hapery hdeg

end OMA.R_RiemannZetaValues_transcendental_three_R1
