import Mathlib

namespace OMA.S_mo_488827

open MvPolynomial

/-- The Sklyanin Poisson bracket on the coordinate ring `ℝ[a, b, c, d]` of `GL₂(ℝ)`. -/
noncomputable def sklyaninBracket (f g : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  let a := X (0 : Fin 4)
  let b := X (1 : Fin 4)
  let c := X (2 : Fin 4)
  let d := X (3 : Fin 4)
  let da := pderiv (0 : Fin 4)
  let db := pderiv (1 : Fin 4)
  let dc := pderiv (2 : Fin 4)
  let dd := pderiv (3 : Fin 4)
  (a * b) * (da f * db g - db f * da g) +
  (a * c) * (da f * dc g - dc f * da g) +
  (b * d) * (db f * dd g - dd f * db g) +
  (c * d) * (dc f * dd g - dd f * dc g) +
  (2 * b * c) * (da f * dd g - dd f * da g)

/-- The product Sklyanin Poisson bracket on `ℝ[a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]`. -/
noncomputable def prodSklyaninBracket (f g : MvPolynomial (Fin 8) ℝ) : MvPolynomial (Fin 8) ℝ :=
  let a1 := X (0 : Fin 8); let b1 := X (1 : Fin 8); let c1 := X (2 : Fin 8); let d1 := X (3 : Fin 8)
  let a2 := X (4 : Fin 8); let b2 := X (5 : Fin 8); let c2 := X (6 : Fin 8); let d2 := X (7 : Fin 8)
  let da1 := pderiv (0 : Fin 8); let db1 := pderiv (1 : Fin 8); let dc1 := pderiv (2 : Fin 8); let dd1 := pderiv (3 : Fin 8)
  let da2 := pderiv (4 : Fin 8); let db2 := pderiv (5 : Fin 8); let dc2 := pderiv (6 : Fin 8); let dd2 := pderiv (7 : Fin 8)
  (a1 * b1) * (da1 f * db1 g - db1 f * da1 g) +
  (a1 * c1) * (da1 f * dc1 g - dc1 f * da1 g) +
  (b1 * d1) * (db1 f * dd1 g - dd1 f * db1 g) +
  (c1 * d1) * (dc1 f * dd1 g - dd1 f * dc1 g) +
  (2 * b1 * c1) * (da1 f * dd1 g - dd1 f * da1 g) +
  (a2 * b2) * (da2 f * db2 g - db2 f * da2 g) +
  (a2 * c2) * (da2 f * dc2 g - dc2 f * da2 g) +
  (b2 * d2) * (db2 f * dd2 g - dd2 f * db2 g) +
  (c2 * d2) * (dc2 f * dd2 g - dd2 f * dc2 g) +
  (2 * b2 * c2) * (da2 f * dd2 g - dd2 f * da2 g)

/-- Matrix multiplication coordinates on `GL₂(ℝ) × GL₂(ℝ) → GL₂(ℝ)`. -/
noncomputable def matMulCoord : Fin 4 → MvPolynomial (Fin 8) ℝ
  | 0 => X 0 * X 4 + X 1 * X 6
  | 1 => X 0 * X 5 + X 1 * X 7
  | 2 => X 2 * X 4 + X 3 * X 6
  | 3 => X 2 * X 5 + X 3 * X 7

/-- Explicit realization of the Drinfeld double `D(b₊)` of the Borel Lie bialgebra `b₊ ⊂ sl₂`
as `gl₂(ℝ)` together with the multiplicative Sklyanin Poisson–Lie group structure on `GL₂(ℝ)`. -/
theorem main :
    (∃ H E h f : Matrix (Fin 2) (Fin 2) ℝ,
      LinearIndependent ℝ ![H, E, h, f] ∧
      H * E - E * H = (2 : ℝ) • E ∧
      h * f - f * h = -f ∧
      H * h - h * H = 0 ∧
      H * f - f * H = -(2 : ℝ) • f ∧
      E * h - h * E = -E ∧
      E * f - f * E = H + (2 : ℝ) • h) ∧
    (∀ f g : MvPolynomial (Fin 4) ℝ, sklyaninBracket f g = -sklyaninBracket g f) ∧
    (∀ f g h : MvPolynomial (Fin 4) ℝ,
      sklyaninBracket f (g * h) = sklyaninBracket f g * h + g * sklyaninBracket f h) ∧
    (∀ f g h : MvPolynomial (Fin 4) ℝ,
      sklyaninBracket f (sklyaninBracket g h) +
      sklyaninBracket g (sklyaninBracket h f) +
      sklyaninBracket h (sklyaninBracket f g) = 0) ∧
    (∀ i j : Fin 4,
      prodSklyaninBracket (matMulCoord i) (matMulCoord j) =
      (sklyaninBracket (X i) (X j)).bind₁ matMulCoord) := by
  sorry

end OMA.S_mo_488827
