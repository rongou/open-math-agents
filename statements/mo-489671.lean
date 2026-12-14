import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Resolving Pois as a left module over Lie (2-Pois vs Pois reversible Leibniz)

Source: https://mathoverflow.net/questions/489671

In the 2-Poisson operad `Pois₂` over `ℚ` (commutative algebra with a symmetric
biderivation bracket `[a, b] = [b, a]`), the Leibniz relation is reversible:
`[x, y] z = -1/2 [xy, z] + 1/2 [xz, y] + 1/2 [yz, x]`, and the arity-4 syzygy
`[x₁x₂x₃, x₄] + [x₁x₂x₄, x₃] + [x₁x₃x₄, x₂] + [x₂x₃x₄, x₁] - [x₁x₂, x₃x₄] - [x₁x₃, x₂x₄] - [x₁x₄, x₂x₃] = 0`
holds identically. By contrast, in an ordinary (antisymmetric) Poisson algebra `Pois`
over `ℚ`, the Leibniz relation is not reversible in arity 3: there exists a Poisson
algebra `A` (satisfying antisymmetry, Leibniz, and Jacobi) and elements `x, y, z ∈ A`
such that `[x, y] z` is not in the `ℚ`-linear span of `[xy, z]`, `[xz, y]`, `[yz, x]`.

Credit: @yhay81
-/

namespace OMA.S_mo_489671

/-- Part 1 (`Pois₂`): in any commutative `ℚ`-algebra with a symmetric biderivation bracket,
the reversible Leibniz identity and the arity-4 syzygy hold identically.
Part 2 (`Pois`): there exists a commutative `ℚ`-algebra with an antisymmetric biderivation
bracket satisfying the Jacobi identity and elements `x, y, z` for which `[x, y] z` does not
lie in the `ℚ`-span of `[xy, z]`, `[xz, y]`, `[yz, x]`. -/
theorem main :
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (br : A → A → A),
      (∀ a b, br a b = br b a) →
      (∀ a b c, br a (b * c) = b * br a c + c * br a b) →
      (∀ x y z : A,
        br x y * z =
          (-(1 / 2 : ℚ)) • br (x * y) z + (1 / 2 : ℚ) • br (x * z) y + (1 / 2 : ℚ) • br (y * z) x) ∧
      (∀ x₁ x₂ x₃ x₄ : A,
        br (x₁ * x₂ * x₃) x₄ + br (x₁ * x₂ * x₄) x₃ + br (x₁ * x₃ * x₄) x₂ + br (x₂ * x₃ * x₄) x₁ -
          br (x₁ * x₂) (x₃ * x₄) - br (x₁ * x₃) (x₂ * x₄) - br (x₁ * x₄) (x₂ * x₃) = 0)) ∧
    (∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (br : A → A → A),
      (∀ a b, br a b = -br b a) ∧
      (∀ a b c, br a (b * c) = b * br a c + c * br a b) ∧
      (∀ a b c, br a (br b c) + br b (br c a) + br c (br a b) = 0) ∧
      ∃ x y z : A, ∀ (c₁ c₂ c₃ : ℚ),
        br x y * z ≠ c₁ • br (x * y) z + c₂ • br (x * z) y + c₃ • br (y * z) x) := by
  sorry

end OMA.S_mo_489671
