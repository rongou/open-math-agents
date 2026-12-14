import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Euler characteristic identities for exact six-term cyclic sequences

Source: https://mathoverflow.net/questions/56267 (question body).
The question considers six abelian groups and six group homomorphisms arranged in a cyclic
six-term sequence exact at all six entries (such as the six-term K-theory sequence of a pair,
or the example with all groups `ℤ/4` and all maps multiplication by `2` in the comments).

Conventions:
* We state the two fundamental finiteness invariants of any cyclic six-term exact sequence
  `A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → A₀` (exactness means `range f_i = ker f_{i+1}` at all six
  vertices):
  (1) For finite abelian groups (`[AddCommGroup] [Finite]`), the alternating product of orders
      balances: `|A₀| * |A₂| * |A₄| = |A₁| * |A₃| * |A₅|`.
  (2) For finite-dimensional vector spaces over a field `k`, the alternating sum of dimensions
      vanishes: `dim A₀ + dim A₂ + dim A₄ = dim A₁ + dim A₃ + dim A₅`.

Credit: @yhay81

Not stated here: realizability of arbitrary countable exact six-term sequences as the K-theory
of a locally compact Hausdorff pair `(X, A)` (the main question).
-/

namespace OMA.S_mo_56267

theorem main :
    (∀ (A₀ A₁ A₂ A₃ A₄ A₅ : Type)
      [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
      [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
      [Finite A₀] [Finite A₁] [Finite A₂] [Finite A₃] [Finite A₄] [Finite A₅]
      (f₀ : A₀ →+ A₁) (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ A₃)
      (f₃ : A₃ →+ A₄) (f₄ : A₄ →+ A₅) (f₅ : A₅ →+ A₀),
      f₀.range = f₁.ker → f₁.range = f₂.ker → f₂.range = f₃.ker →
      f₃.range = f₄.ker → f₄.range = f₅.ker → f₅.range = f₀.ker →
      Nat.card A₀ * Nat.card A₂ * Nat.card A₄ =
        Nat.card A₁ * Nat.card A₃ * Nat.card A₅) ∧
    (∀ (k : Type) [Field k] (V₀ V₁ V₂ V₃ V₄ V₅ : Type)
      [AddCommGroup V₀] [AddCommGroup V₁] [AddCommGroup V₂]
      [AddCommGroup V₃] [AddCommGroup V₄] [AddCommGroup V₅]
      [Module k V₀] [Module k V₁] [Module k V₂] [Module k V₃] [Module k V₄] [Module k V₅]
      [Module.Finite k V₀] [Module.Finite k V₁] [Module.Finite k V₂]
      [Module.Finite k V₃] [Module.Finite k V₄] [Module.Finite k V₅]
      (g₀ : V₀ →ₗ[k] V₁) (g₁ : V₁ →ₗ[k] V₂) (g₂ : V₂ →ₗ[k] V₃)
      (g₃ : V₃ →ₗ[k] V₄) (g₄ : V₄ →ₗ[k] V₅) (g₅ : V₅ →ₗ[k] V₀),
      LinearMap.range g₀ = LinearMap.ker g₁ →
      LinearMap.range g₁ = LinearMap.ker g₂ →
      LinearMap.range g₂ = LinearMap.ker g₃ →
      LinearMap.range g₃ = LinearMap.ker g₄ →
      LinearMap.range g₄ = LinearMap.ker g₅ →
      LinearMap.range g₅ = LinearMap.ker g₀ →
      Module.finrank k V₀ + Module.finrank k V₂ + Module.finrank k V₄ =
        Module.finrank k V₁ + Module.finrank k V₃ + Module.finrank k V₅) := by
  sorry

end OMA.S_mo_56267
