import Mathlib

/-!
# MathOverflow 67057: Bounding the number of solutions of the Thue equation

Source: https://mathoverflow.net/questions/67057
Credit: Sudharsan Rajendiran

The question quotes the following conjecture of C. L. Stewart (On the number of solutions of
polynomial congruences and Thue equations, J. Amer. Math. Soc. 4 (1991), 793-835): there is an
absolute constant `c₀` such that for every binary form `F ∈ ℤ[x, y]` with non-zero discriminant and
degree at least three there is a number `C`, depending on `F`, such that for every integer
`h > C` the Thue equation `F(x, y) = h` has at most `c₀` solutions in coprime integers `x, y`.

Conventions: a binary form of degree `r` is a homogeneous `F : MvPolynomial (Fin 2) ℤ` of degree
`r` (variable `0` is `x`, variable `1` is `y`). For `r ≥ 2`, a binary form has non-zero
discriminant exactly when it has no repeated linear factor over `ℂ`, which (in characteristic
zero) is equivalent to `F` being squarefree in `ℚ[x, y]`; we use the latter formulation (it also
excludes `F = 0`). Coprime means `IsCoprime x y` in `ℤ`. At most `c₀` solutions is stated as
the solution set being finite with at most `c₀` elements.
-/

namespace OMA.S_mo_67057

/-- The primitive solutions `(x, y)`, `gcd(x, y) = 1`, of the Thue equation `F(x, y) = h`. -/
def primSols (F : MvPolynomial (Fin 2) ℤ) (h : ℤ) : Set (ℤ × ℤ) :=
  {p | IsCoprime p.1 p.2 ∧ MvPolynomial.eval ![p.1, p.2] F = h}

theorem main :
    ∃ c₀ : ℕ, ∀ (r : ℕ) (F : MvPolynomial (Fin 2) ℤ), 3 ≤ r → F.IsHomogeneous r →
      Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
      ∃ C : ℤ, ∀ h : ℤ, C < h → (primSols F h).Finite ∧ (primSols F h).ncard ≤ c₀ := by
  sorry

end OMA.S_mo_67057
