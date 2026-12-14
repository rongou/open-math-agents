import Mathlib.Algebra.Ring.Defs

/-!
# Geometric characterization of the Jacobi identity for the nonholonomic bracket

Source: https://mathoverflow.net/questions/84173
Credit: @yhay81

The question asks for a clean geometric proof of the theorem of van der Schaft and Maschke:
the almost-Poisson nonholonomic bracket `{·, ·}_nh` of a mechanical system with linear
velocity constraints satisfies the Jacobi identity if and only if the constraint distribution
is integrable (holonomic).

We formalize this criterion algebraically for a rank-2 constraint distribution spanned by
derivations `X₁, X₂` on a commutative ring `A` (representing functions on the reduced phase
space `D*`) with conjugate momentum derivations `P₁, P₂` commuting with `X₁, X₂, P₁, P₂`,
and the van der Schaft–Maschke bracket
`{f, g}_nh = X₁ f * P₁ g - P₁ f * X₁ g + X₂ f * P₂ g - P₂ f * X₂ g`:
1. `{·, ·}_nh` is always skew-symmetric and a derivation in each argument (almost-Poisson).
2. Its Jacobiator satisfies the exact identity
   `J(f, g, h) = [X₂, X₁](f) * (P₁ g * P₂ h - P₂ g * P₁ h)`
   `           + [X₂, X₁](g) * (P₁ h * P₂ f - P₂ h * P₁ f)`
   `           + [X₂, X₁](h) * (P₁ f * P₂ g - P₂ f * P₁ g)`.
3. Consequently, if `[X₁, X₂] = 0` (holonomic/integrable) then `{·, ·}_nh` satisfies the
   Jacobi identity; conversely, whenever conjugate momentum coordinates `p₁, p₂ ∈ A` exist
   (`Pᵢ pⱼ = δᵢⱼ`, `Xᵢ pⱼ = 0`), the Jacobi identity holds if and only if `[X₁, X₂] = 0`.
-/

namespace OMA.S_mo_84173

structure RingDeriv (A : Type) [CommRing A] where
  toFun : A → A
  map_add : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y : A, toFun (x * y) = toFun x * y + x * toFun y

def nhBracket {A : Type} [CommRing A] (X₁ X₂ P₁ P₂ : RingDeriv A) (f g : A) : A :=
  X₁.toFun f * P₁.toFun g - P₁.toFun f * X₁.toFun g +
    X₂.toFun f * P₂.toFun g - P₂.toFun f * X₂.toFun g

theorem main :
    ∀ {A : Type} [CommRing A] (X₁ X₂ P₁ P₂ : RingDeriv A),
      (∀ f : A, P₁.toFun (X₁.toFun f) = X₁.toFun (P₁.toFun f)) →
      (∀ f : A, P₁.toFun (X₂.toFun f) = X₂.toFun (P₁.toFun f)) →
      (∀ f : A, P₂.toFun (X₁.toFun f) = X₁.toFun (P₂.toFun f)) →
      (∀ f : A, P₂.toFun (X₂.toFun f) = X₂.toFun (P₂.toFun f)) →
      (∀ f : A, P₁.toFun (P₂.toFun f) = P₂.toFun (P₁.toFun f)) →
      (∀ f g : A, nhBracket X₁ X₂ P₁ P₂ f g = -nhBracket X₁ X₂ P₁ P₂ g f) ∧
      (∀ f g h : A,
        nhBracket X₁ X₂ P₁ P₂ f (g * h) =
          nhBracket X₁ X₂ P₁ P₂ f g * h + g * nhBracket X₁ X₂ P₁ P₂ f h) ∧
      (∀ f g h : A,
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ f g) h +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ g h) f +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ h f) g =
          (X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f)) *
            (P₁.toFun g * P₂.toFun h - P₂.toFun g * P₁.toFun h) +
          (X₂.toFun (X₁.toFun g) - X₁.toFun (X₂.toFun g)) *
            (P₁.toFun h * P₂.toFun f - P₂.toFun h * P₁.toFun f) +
          (X₂.toFun (X₁.toFun h) - X₁.toFun (X₂.toFun h)) *
            (P₁.toFun f * P₂.toFun g - P₂.toFun f * P₁.toFun g)) ∧
      (∀ p₁ p₂ : A,
        P₁.toFun p₁ = 1 → P₁.toFun p₂ = 0 → P₂.toFun p₁ = 0 → P₂.toFun p₂ = 1 →
        X₁.toFun p₁ = 0 → X₁.toFun p₂ = 0 → X₂.toFun p₁ = 0 → X₂.toFun p₂ = 0 →
        ((∀ f g h : A,
            nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ f g) h +
            nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ g h) f +
            nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ h f) g = 0) ↔
          (∀ f : A, X₁.toFun (X₂.toFun f) = X₂.toFun (X₁.toFun f)))) := by
  sorry

end OMA.S_mo_84173
