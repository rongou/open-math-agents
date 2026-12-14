import Mathlib.Algebra.Ring.Units

/-! # Infinitesimal deformations of units over dual numbers are units
Source: https://mathoverflow.net/questions/513055 (second comment on the question)

Let `A` be a ring and `ε : A` a square-zero element (`ε * ε = 0`) that commutes with
`u : Aˣ`, `(u⁻¹ : Aˣ)`, and `a : A`. Then the first-order deformation `(u : A) + a * ε`
is a unit in `A`, with explicit inverse `(u⁻¹ : Aˣ) - (u⁻¹ : Aˣ) * a * (u⁻¹ : Aˣ) * ε`;
in particular, `1 + a * ε` is a unit with inverse `1 - a * ε`.

Credit: @yhay81

This formalizes the remark in the second comment that any first-order deformation
(in particular `1 + αε` with `ε² = 0`) of an automorphism is an automorphism; it does
not address Lurie's Proposition 16.5.6.2 on loop spaces of deformation functors in
spectral algebraic geometry.
-/

namespace OMA.S_mo_513055

theorem main :
    ∀ (A : Type) [Ring A] (u : Aˣ) (a ε : A),
      ε * ε = 0 →
      (u : A) * ε = ε * (u : A) →
      (u⁻¹ : Aˣ).val * ε = ε * (u⁻¹ : Aˣ).val →
      a * ε = ε * a →
      (((u : A) + a * ε) * ((u⁻¹ : Aˣ).val - (u⁻¹ : Aˣ).val * a * (u⁻¹ : Aˣ).val * ε) = 1 ∧
       ((u⁻¹ : Aˣ).val - (u⁻¹ : Aˣ).val * a * (u⁻¹ : Aˣ).val * ε) * ((u : A) + a * ε) = 1 ∧
       IsUnit ((u : A) + a * ε)) ∧
      ((1 + a * ε) * (1 - a * ε) = 1 ∧ (1 - a * ε) * (1 + a * ε) = 1 ∧ IsUnit (1 + a * ε)) := by
  sorry

end OMA.S_mo_513055
