import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Cyclic quotient C^3 / (Z/3Z) as the hypersurface xy = z^3 in C^4
Source: https://mathoverflow.net/questions/477903 (question body, n = 3 case)

The question asks whether the cyclic quotient `ℂ^n / G` for `G = ℤ/nℤ` acting
by cyclic coordinate shift admits a crepant resolution, and states that for
`n = 3` the quotient singularity is `Spec ℂ[x, y, z, w] / (xy - z^3)`.

We formalize the geometric quotient identification for `n = 3`: for any
primitive cube root of unity `ω : ℂ` (`ω^2 + ω + 1 = 0`), the invariant map
`F(z₁, z₂, z₃) = (u₁^3, u₂^3, u₁ u₂, u₀)` (where `u₀ = z₁ + z₂ + z₃`,
`u₁ = z₁ + ω z₂ + ω^2 z₃`, `u₂ = z₁ + ω^2 z₂ + ω z₃`) is invariant under the
cyclic shift `σ(z₁, z₂, z₃) = (z₂, z₃, z₁)`, has image equal to the
hypersurface `{(x, y, z, w) ∈ ℂ^4 | x * y = z^3}`, and has fibers equal to the
cyclic `σ`-orbits.

Credit: @yhay81

Not stated: the existence of a crepant resolution for `n = 3` or `n = 5`, or
the isomorphism of coordinate rings as `ℂ`-algebras.
-/
namespace OMA.S_mo_477903

def cycShift (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.2.1, p.2.2, p.1)

def quotientMap (ω : ℂ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  let u₀ := p.1 + p.2.1 + p.2.2
  let u₁ := p.1 + ω * p.2.1 + ω ^ 2 * p.2.2
  let u₂ := p.1 + ω ^ 2 * p.2.1 + ω * p.2.2
  (u₁ ^ 3, u₂ ^ 3, u₁ * u₂, u₀)

theorem main :
    ∀ (ω : ℂ), ω ^ 2 + ω + 1 = 0 →
      (∀ p : ℂ × ℂ × ℂ, quotientMap ω (cycShift p) = quotientMap ω p) ∧
      (∀ (x y z w : ℂ), (∃ p : ℂ × ℂ × ℂ, quotientMap ω p = (x, y, z, w)) ↔ x * y = z ^ 3) ∧
      (∀ (p q : ℂ × ℂ × ℂ),
        quotientMap ω p = quotientMap ω q ↔
          q = p ∨ q = cycShift p ∨ q = cycShift (cycShift p)) := by
  sorry

end OMA.S_mo_477903
