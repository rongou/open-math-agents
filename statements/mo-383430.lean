import Mathlib
/-! # Stabilizer groups of Yang–Mills connections
Source: https://mathoverflow.net/questions/383430

We use the covariant de Rham presentation of the infinitesimal gauge action.
`L` is the Lie algebra of real adjoint sections and `T` the space of real
adjoint one-forms. Adjoint two-forms are identified with `L` by the area form.
`D` and `E` are the covariant exterior derivatives in degrees zero and one,
`f` is the curvature in the area-form identification, `act` is the pointwise
adjoint action on one-forms, and `J` is the complex structure on one-forms.
The complex gauge algebra is written in real and imaginary coordinates. The
infinitesimal action on the induced holomorphic structure is `D u + J (D v)`.

The comparison without integration applies on arbitrary surfaces. The
curvature comparison uses the integrated metric and Stokes identity, as on a
closed surface. The curvature identity is `d_A² = ad(F_A)` and the Yang–Mills
equation in dimension two is `d_A (*F_A) = 0`. In the Stokes identity the
sign convention for `E` and `J` is chosen consistently.
-/
namespace OMA.S_mo_383430

structure CovariantData (L T : Type*) [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup T] [Module ℝ T] where
  D : L →ₗ[ℝ] T
  E : T →ₗ[ℝ] L
  J : T →ₗ[ℝ] T
  act : L →ₗ[ℝ] T →ₗ[ℝ] T
  f : L
  complex : ∀ a, J (J a) = -a
  curvature : ∀ u : L, E (D u) = ⁅f, u⁆
  leibniz : ∀ u v : L, D ⁅u, v⁆ = act u (D v) - act v (D u)
  equivariant : ∀ u a, act u (J a) = J (act u a)

def compactStab {L T : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup T]
    [Module ℝ T] (A : CovariantData L T) := A.D.ker

def holomorphicStab {L T : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup T]
    [Module ℝ T] (A : CovariantData L T) : Submodule ℝ (L × L) :=
  (A.D.comp (LinearMap.fst ℝ L L) + (A.J.comp A.D).comp (LinearMap.snd ℝ L L)).ker

theorem main : ∀ {L T : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup T]
    [Module ℝ T] (A : CovariantData L T), A.D A.f = 0 →
    (∀ p : L × L, p.1 ∈ compactStab A ∧ p.2 ∈ compactStab A ↔
      p ∈ holomorphicStab A ∧ (p.1, -p.2) ∈ holomorphicStab A) ∧
    (∀ (b₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (b₁ : T →ₗ[ℝ] T →ₗ[ℝ] ℝ),
      (∀ a, 0 ≤ b₁ a a) → (∀ a, b₁ a a = 0 → a = 0) →
      (∀ u a, b₁ (A.D u) (A.J a) = b₀ u (A.E a)) →
      (∀ p : L × L, p.1 ∈ compactStab A ∧ p.2 ∈ compactStab A ↔
        p ∈ holomorphicStab A ∧ ⁅A.f, p.1⁆ = 0 ∧ ⁅A.f, p.2⁆ = 0) ∧
      (∀ p ∈ holomorphicStab A,
        (-⁅A.f, p.2⁆, ⁅A.f, p.1⁆) ∈ holomorphicStab A ∧
        b₀ p.1 (-⁅A.f, p.2⁆) + b₀ p.2 ⁅A.f, p.1⁆ =
          b₁ (A.D p.1) (A.D p.1) + b₁ (A.D p.2) (A.D p.2))) := by sorry
end OMA.S_mo_383430
