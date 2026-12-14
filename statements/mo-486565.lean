import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure

/-!
# Left regular unitary representation of a group with a left-invariant measure on `L²(G, μ; ℂ)`

Source: https://mathoverflow.net/questions/486565 (question body).
Credit: @yhay81

The question begins from the left regular unitary action `U : G → ℒ(L²(G))` defined by
`(U_g f)(x) = f(g⁻¹ x)`.

We formalize this for any measurable group `G` (`[Group G] [MeasurableSpace G] [MeasurableMul G]`)
equipped with a left-invariant measure `μ` (`[μ.IsMulLeftInvariant]`): defining `leftReg μ g`
via `Lp.compMeasurePreserving (g⁻¹ * ·) (measurePreserving_mul_left μ g⁻¹)` on `Lp ℂ 2 μ`,
we prove that `leftReg μ` is a group action by bijective `ℂ`-linear inner-product-preserving
(unitary) operators on `Lp ℂ 2 μ`.

Not stated here: compact groups, the `⋆`-algebra `𝒪(G)` of matrix coefficients, or the
characterization of non-selfadjoint equivariant Dirac operators asked in the question.
-/

namespace OMA.S_mo_486565

open MeasureTheory

/-- The left regular action `(U_g f)(x) = f(g⁻¹ * x)` on `Lp ℂ 2 μ`. -/
noncomputable def leftReg {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  Lp.compMeasurePreserving (fun x => g⁻¹ * x) (measurePreserving_mul_left μ g⁻¹) f

/-- For a measurable group `G` with a left-invariant measure `μ`, `leftReg μ` defines a unitary
representation of `G` on `Lp ℂ 2 μ`: unital, multiplicative, `ℂ`-linear, bijective, and
preserving the `L²` inner product (and norm). -/
theorem main :
    ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
      (μ : Measure G) [μ.IsMulLeftInvariant],
      (∀ f : Lp ℂ 2 μ, leftReg μ 1 f = f) ∧
      (∀ (g h : G) (f : Lp ℂ 2 μ), leftReg μ (g * h) f = leftReg μ g (leftReg μ h f)) ∧
      (∀ (g : G) (c : ℂ) (f : Lp ℂ 2 μ), leftReg μ g (c • f) = c • leftReg μ g f) ∧
      (∀ (g : G) (f₁ f₂ : Lp ℂ 2 μ), leftReg μ g (f₁ + f₂) = leftReg μ g f₁ + leftReg μ g f₂) ∧
      (∀ (g : G) (f₁ f₂ : Lp ℂ 2 μ),
        @inner ℂ (Lp ℂ 2 μ) _ (leftReg μ g f₁) (leftReg μ g f₂) =
        @inner ℂ (Lp ℂ 2 μ) _ f₁ f₂) ∧
      (∀ g : G, Function.Bijective (leftReg μ g)) := by
  sorry

end OMA.S_mo_486565
