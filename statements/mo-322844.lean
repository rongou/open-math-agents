import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Automorphic kernel bi-invariance and Hermitian symmetry

Source: https://mathoverflow.net/questions/322844 (question body).

In the setup of the question, for a group `H`, a subgroup `Γ ≤ H`, and a function `f : H → ℂ`,
the automorphic kernel is defined by `K(x, y) = ∑ γ ∈ Γ, f(x⁻¹ * γ * y)`, which is well-defined
on `Γ \ H × Γ \ H` and gives a self-adjoint integral operator when `f(h⁻¹) = conj (f h)`.
Here we formalize the finite-sum case (`[Fintype Γ]`), stating that `K` is `Γ`-bi-invariant
(`K (γ₁ * x) (γ₂ * y) = K x y` for all `γ₁, γ₂ ∈ Γ`) and satisfies Hermitian symmetry
(`K y x = star (K x y)`) whenever `∀ h, f h⁻¹ = star (f h)`.

Credit: @yhay81

Not stated here: the analytic assumptions (`H` locally compact Hausdorff unimodular, `Γ` discrete
with compact quotient, `f ∈ C_c^∞(H)`), the integral unfolding `[R(f)φ](x) = ∫_H f(y)φ(xy) dy`,
compactness of `R(f)`, and the decomposition of `L²(Γ \ H)` into irreducible subrepresentations.
-/

namespace OMA.S_mo_322844

/-- The automorphic kernel `K(x, y) = ∑ γ ∈ Γ, f (x⁻¹ * γ * y)` for a finite subgroup `Γ ≤ H`. -/
def automorphicKernel {H : Type*} [Group H] (Γ : Subgroup H) [Fintype Γ]
    (f : H → ℂ) (x y : H) : ℂ :=
  ∑ γ : Γ, f (x⁻¹ * (γ : H) * y)

/-- The automorphic kernel is `Γ`-bi-invariant, and is Hermitian-symmetric whenever
`f (h⁻¹) = star (f h)` for all `h : H`. -/
theorem main :
    ∀ {H : Type*} [Group H] (Γ : Subgroup H) [Fintype Γ] (f : H → ℂ),
      (∀ (γ₁ γ₂ : Γ) (x y : H),
        automorphicKernel Γ f ((γ₁ : H) * x) ((γ₂ : H) * y) = automorphicKernel Γ f x y) ∧
      ((∀ h : H, f h⁻¹ = star (f h)) →
        ∀ x y : H, automorphicKernel Γ f y x = star (automorphicKernel Γ f x y)) := by
  sorry

end OMA.S_mo_322844
