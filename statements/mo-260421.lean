import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Basic

/-!
# Alternating imaginary part of a Hermitian form

Source: https://mathoverflow.net/questions/260421 (question body: call E the alternating
form Im H, where H is a Hermitian form on a complex vector space V).

For any complex vector space `V` and any Hermitian sesquilinear form `H : V → V → ℂ`
(ℂ-linear in the first variable and conjugate-symmetric `H v u = star (H u v)`), the
real-valued form `E u v := (H u v).im` is ℝ-bilinear, alternating (`E u u = 0` and
`E v u = -E u v`), and uniquely recovers `H` via `H u v = E (I • u) v + I * E u v`.

Credit: @yhay81

Not stated here: nondegeneracy, lattice decompositions `Λ = Λ₁ ⊕ Λ₂`, or semi-characters
of line bundles on complex tori.
-/

namespace OMA.S_mo_260421

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H : V → V → ℂ),
      (∀ (a : ℂ) (u v : V), H (a • u) v = a * H u v) →
      (∀ (u₁ u₂ v : V), H (u₁ + u₂) v = H u₁ v + H u₂ v) →
      (∀ (u v : V), H v u = star (H u v)) →
      let E : V → V → ℝ := fun u v => (H u v).im
      (∀ u : V, E u u = 0) ∧
      (∀ u v : V, E v u = -E u v) ∧
      (∀ (r : ℝ) (u v : V), E ((r : ℂ) • u) v = r * E u v) ∧
      (∀ (u₁ u₂ v : V), E (u₁ + u₂) v = E u₁ v + E u₂ v) ∧
      (∀ (r : ℝ) (u v : V), E u ((r : ℂ) • v) = r * E u v) ∧
      (∀ (u v₁ v₂ : V), E u (v₁ + v₂) = E u v₁ + E u v₂) ∧
      (∀ u v : V, H u v = (E (Complex.I • u) v : ℂ) + Complex.I * (E u v : ℂ)) := by
  sorry

end OMA.S_mo_260421
