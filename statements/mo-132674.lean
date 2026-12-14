import Mathlib
/-! # How to determine "genericness" of an element of a family of algebraic varieties?
Source: https://mathoverflow.net/questions/132674

A simultaneous local topological triviality criterion on complex points with
analytic topology. Local triviality of the pair outside a finite exceptional
set implies (A). Local triviality also near the specified parameter implies (B),
even when that parameter was initially included in the exceptional set.
-/
namespace OMA.S_mo_132674
/-- A local product chart preserving the divisor and projection. -/
def PairChart {X : Type*} [TopologicalSpace X] (f : X → ℂ) (D : Set X) (t : ℂ) : Prop :=
  ∃ (U : Set ℂ), IsOpen U ∧ t ∈ U ∧
    ∃ e : (f ⁻¹' U : Set X) ≃ₜ (U × (f ⁻¹' {t} : Set X)),
      (∀ x, ((e x).1 : ℂ) = f x.1) ∧
      ∀ x, x.1 ∈ D ↔ (e x).2.1 ∈ D
/-- Homeomorphism of fibers as pairs. -/
def SamePair {X : Type*} [TopologicalSpace X] (f : X → ℂ) (D : Set X) (s t : ℂ) : Prop :=
  ∃ e : (f ⁻¹' {s} : Set X) ≃ₜ (f ⁻¹' {t} : Set X),
    ∀ x, x.1 ∈ D ↔ (e x).1 ∈ D
theorem main : ∀ {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X)
    (E : Set ℂ), E.Finite → (∀ t ∉ E, PairChart f D t) →
    (∀ s ∉ E, ∀ t ∉ E, SamePair f D s t) ∧
    (∀ t₀, PairChart f D t₀ → ∀ t ∉ E, SamePair f D t₀ t) := by sorry
end OMA.S_mo_132674
