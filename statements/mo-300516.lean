import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Symmetric nondegenerate bilinear form from a real structure and unitary structure J^2 = -1
Source: https://mathoverflow.net/questions/300516 (question body, prerequisites)

The question sets up a complex Hilbert space `V` with a real structure
(anti-unitary involution `α : V → V`), defines the complex bilinear form
`β(v, w) = ⟨v, α(w)⟩`, and on a decomposition `L ⊕ α(L)` defines the unitary
structure `J(v, w) = i(v, -w)`.

Following Mathlib's convention that `inner ℂ` is conjugate-linear in the first
argument and `ℂ`-linear in the second, we set `β v w := inner ℂ (α v) w` for an
anti-unitary involution `α` (`α (v + w) = α v + α w`,
`α (c • v) = star c • α v`, `α (α v) = v`,
`inner ℂ (α v) (α w) = inner ℂ w v`) and prove:
1. `β` is `ℂ`-bilinear (additive and `ℂ`-homogeneous in both arguments).
2. `β` is symmetric (`β v w = β w v`) and nondegenerate (`(∀ w, β v w = 0) → v = 0`).
3. On any product `V₁ × V₂` of `ℂ`-vector spaces, `J (v, w) = (I • v, -(I • w))`
   satisfies `J (J p) = -p`.

Credit: @yhay81

Not stated: Hilbert-Schmidt commutators, the restricted orthogonal group `O_J(V)`,
or Araki's proof of its simple connectedness.
-/
namespace OMA.S_mo_300516

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (α : V → V),
      (∀ v w : V, α (v + w) = α v + α w) →
      (∀ (c : ℂ) (v : V), α (c • v) = star c • α v) →
      (∀ v : V, α (α v) = v) →
      (∀ v w : V, inner ℂ (α v) (α w) = inner ℂ w v) →
      let β : V → V → ℂ := fun v w => inner ℂ (α v) w
      (∀ (c : ℂ) (v₁ v₂ w : V),
        β (v₁ + v₂) w = β v₁ w + β v₂ w ∧ β (c • v₁) w = c * β v₁ w) ∧
      (∀ (c : ℂ) (v w₁ w₂ : V),
        β v (w₁ + w₂) = β v w₁ + β v w₂ ∧ β v (c • w₁) = c * β v w₁) ∧
      (∀ v w : V, β v w = β w v) ∧
      (∀ v : V, (∀ w : V, β v w = 0) → v = 0) ∧
      (∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂],
        let J : V₁ × V₂ → V₁ × V₂ := fun p => (Complex.I • p.1, -(Complex.I • p.2))
        ∀ p : V₁ × V₂, J (J p) = -p) := by
  sorry

end OMA.S_mo_300516
