import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-!
# Minimal polynomial of an algebraic integer is monic with integer coefficients

Source: https://mathoverflow.net/questions/334710 (question body of unanswered question).

Introducing monogenic rings $\mathbb{Z}[\theta]$, the question states that if $\theta$ is an
algebraic integer, then its minimal polynomial $f_\theta(x)$ over $\mathbb{Q}$ is necessarily a
monic polynomial with integer coefficients.

Here `K` is a field containing `ℚ` (`[Field K] [Algebra ℚ K]`) and `θ : K` is an algebraic
integer (`IsIntegral ℤ θ`). We state that `(minpoly ℚ θ).Monic`, `(minpoly ℤ θ).Monic`, and
`minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ)`, and moreover that an element `θ : K` is
integral over `ℤ` if and only if `minpoly ℚ θ` is the image of a monic integer polynomial.

Credit: @yhay81

Not stated here: discriminants of monogenic rings and the open question on the asymptotic
count $M_n(X)$ of monogenic rings of rank $n$ ordered by discriminant.
-/

namespace OMA.S_mo_334710

/-- For any field `K` over `ℚ` and `θ : K`, if `θ` is integral over `ℤ` then `minpoly ℚ θ` is
monic and equals `(minpoly ℤ θ).map (algebraMap ℤ ℚ)` (with `minpoly ℤ θ` monic); conversely,
`θ` is integral over `ℤ` if and only if `minpoly ℚ θ` is the image of a monic polynomial in
`Polynomial ℤ`. -/
theorem main :
    ∀ {K : Type*} [Field K] [Algebra ℚ K] (θ : K),
      (IsIntegral ℤ θ →
        (minpoly ℚ θ).Monic ∧ (minpoly ℤ θ).Monic ∧
          minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ)) ∧
      (IsIntegral ℤ θ ↔
        ∃ f : Polynomial ℤ, f.Monic ∧ f.map (algebraMap ℤ ℚ) = minpoly ℚ θ) := by
  sorry

end OMA.S_mo_334710
