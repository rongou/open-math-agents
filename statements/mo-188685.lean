import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Matrix substitution action on homogeneous bivariate polynomials

Source: https://mathoverflow.net/questions/188685 (question body: "let
V_{k-2} ⊂ ℂ[X, Y] be the homogeneous polynomials of degree k - 2 ... If γ has
first row (a₁ b₁) and second row (a₂ b₂), then γ(P(X, Y)) := P(a₁ X + b₁ Y,
a₂ X + b₂ Y)").

For any commutative ring `R` and `2 × 2` matrix `M : Matrix (Fin 2) (Fin 2) R`,
define the `R`-algebra endomorphism `matSubst M` of `MvPolynomial (Fin 2) R`
substituting `X 0 ↦ M 0 0 * X 0 + M 0 1 * X 1` and
`X 1 ↦ M 1 0 * X 0 + M 1 1 * X 1`. We prove:
1. `matSubst M` preserves homogeneity of every degree `d : ℕ`:
   `P.IsHomogeneous d → (matSubst M P).IsHomogeneous d`;
2. `matSubst 1 P = P`;
3. `matSubst (M₁ * M₂) P = matSubst M₂ (matSubst M₁ P)` (so `M ↦ matSubst M`
   defines a right action of `Matrix (Fin 2) (Fin 2) R` — and in particular of
   `SL₂(ℤ)` — on the space of homogeneous bivariate polynomials of degree `d`).

Credit: @yhay81

Not stated: modular cusp forms `S_k(Γ)`, the Eichler-Shimura cocycle `c_f`,
or non-triviality of `c_f` in `H¹(Γ, V_{k-2})`.
-/

namespace OMA.S_mo_188685

/-- The `R`-algebra endomorphism of `R[X₀, X₁]` induced by linear substitution
with a `2 × 2` matrix `M`. -/
noncomputable def matSubst {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval
    ![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 0 1) * MvPolynomial.X 1,
      MvPolynomial.C (M 1 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1]

/-- Linear substitution by `2 × 2` matrices preserves homogeneity of every
degree `d` and satisfies the right-action laws `matSubst 1 = id` and
`matSubst (M₁ * M₂) = (matSubst M₂) ∘ (matSubst M₁)`. -/
theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ (M : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (P : MvPolynomial (Fin 2) R),
        P.IsHomogeneous d → (matSubst M P).IsHomogeneous d) ∧
      (∀ P : MvPolynomial (Fin 2) R, matSubst 1 P = P) ∧
      (∀ (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) (P : MvPolynomial (Fin 2) R),
        matSubst (M₁ * M₂) P = matSubst M₂ (matSubst M₁ P)) := by
  sorry

end OMA.S_mo_188685
