import Mathlib

namespace OMA.S_mo_490690

/-- Explicit Poisson bivector matrix for the Heisenberg double `B_+ × B_- ⊂ SL(2, ℂ) × SL(2, ℂ)`
in coordinates `(x₀, x₁, x₂, x₃) = (a, b, α, γ)`. -/
noncomputable def piMat : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ
  | 0, 1 => MvPolynomial.X 0 * MvPolynomial.X 1
  | 1, 0 => -(MvPolynomial.X 0 * MvPolynomial.X 1)
  | 0, 3 => -(MvPolynomial.X 0 * MvPolynomial.X 3)
  | 3, 0 => MvPolynomial.X 0 * MvPolynomial.X 3
  | 1, 2 => MvPolynomial.X 1 * MvPolynomial.X 2
  | 2, 1 => -(MvPolynomial.X 1 * MvPolynomial.X 2)
  | 1, 3 => 2 * MvPolynomial.X 0 * MvPolynomial.X 2
  | 3, 1 => -(2 * MvPolynomial.X 0 * MvPolynomial.X 2)
  | 2, 3 => MvPolynomial.X 2 * MvPolynomial.X 3
  | 3, 2 => -(MvPolynomial.X 2 * MvPolynomial.X 3)
  | _, _ => 0

/-- The Heisenberg double Poisson bracket on `ℂ[a, b, α, γ]`. -/
noncomputable def heisenbergBracket (f g : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, piMat i j * MvPolynomial.pderiv i f * MvPolynomial.pderiv j g

/-- The explicit bracket on `B_+ × B_-` is a Poisson bracket (skew-symmetric, satisfies the
Leibniz rule and Jacobi identity) reproducing the Sklyanin brackets `{a, b} = a b`,
`{α, γ} = α γ`, and cross-bracket `{b, γ} = 2 a α`. -/
theorem main :
    (∀ f g : MvPolynomial (Fin 4) ℂ, heisenbergBracket f g = -heisenbergBracket g f) ∧
    (∀ f g h : MvPolynomial (Fin 4) ℂ,
      heisenbergBracket f (g * h) = heisenbergBracket f g * h + g * heisenbergBracket f h) ∧
    (∀ f g h : MvPolynomial (Fin 4) ℂ,
      heisenbergBracket f (heisenbergBracket g h) +
      heisenbergBracket g (heisenbergBracket h f) +
      heisenbergBracket h (heisenbergBracket f g) = 0) ∧
    heisenbergBracket (MvPolynomial.X 0) (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
    heisenbergBracket (MvPolynomial.X 2) (MvPolynomial.X 3) = MvPolynomial.X 2 * MvPolynomial.X 3 ∧
    heisenbergBracket (MvPolynomial.X 1) (MvPolynomial.X 3) = 2 * MvPolynomial.X 0 * MvPolynomial.X 2 := by
  sorry

end OMA.S_mo_490690
