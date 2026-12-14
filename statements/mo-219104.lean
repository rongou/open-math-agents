import Mathlib.LinearAlgebra.Trace

/-!
# Class-function, additivity, and multiplicativity properties of representation characters

Source: https://mathoverflow.net/questions/219104 (question body: "there is a
homomorphism χ : K_0(Rep(G)) → Fun(G, ℂ), such that χ(V, ρ) = Tr(ρ(g))").

For any group `G`, field `k`, and finite-dimensional `k`-vector spaces `V, W`
carrying representations `ρ : G →* (V ≃ₗ[k] V)` and `σ : G →* (W ≃ₗ[k] W)`,
define the character `repChar ρ g := LinearMap.trace k V (ρ g : V →ₗ[k] V)`.
We prove that:
1. `repChar ρ` is a class function: `repChar ρ (h * g * h⁻¹) = repChar ρ g`;
2. `repChar` is additive on direct sums:
   `LinearMap.trace k (V × W) ((ρ g : V →ₗ[k] V).prodMap (σ g : W →ₗ[k] W)) = repChar ρ g + repChar σ g`;
3. `repChar` is multiplicative on tensor products:
   `LinearMap.trace k (TensorProduct k V W) (TensorProduct.map (ρ g : V →ₗ[k] V) (σ g : W →ₗ[k] W)) = repChar ρ g * repChar σ g`.

Credit: @yhay81

Not stated: geometrization on the quotient stack `[Spec(ℂ)/G]`, Euler
characteristics `∑ (-1)^i dim Ext^i`, or Riemann-Roch theorems.
-/

open scoped TensorProduct

namespace OMA.S_mo_219104

/-- The character `g ↦ Tr(ρ(g))` of a linear representation `ρ : G →* (V ≃ₗ[k] V)`. -/
noncomputable def repChar {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* (V ≃ₗ[k] V)) (g : G) : k :=
  LinearMap.trace k V (ρ g : V →ₗ[k] V)

/-- Characters of finite-dimensional representations are class functions,
additive on direct sums, and multiplicative on tensor products. -/
theorem main :
    ∀ (G k V W : Type) [Group G] [Field k]
      [AddCommGroup V] [Module k V] [Module.Finite k V]
      [AddCommGroup W] [Module k W] [Module.Finite k W]
      (ρ : G →* (V ≃ₗ[k] V)) (σ : G →* (W ≃ₗ[k] W)),
      (∀ g h : G, repChar ρ (h * g * h⁻¹) = repChar ρ g) ∧
      (∀ g : G,
        LinearMap.trace k (V × W) ((ρ g : V →ₗ[k] V).prodMap (σ g : W →ₗ[k] W)) =
          repChar ρ g + repChar σ g) ∧
      (∀ g : G,
        LinearMap.trace k (V ⊗[k] W)
          (TensorProduct.map (ρ g : V →ₗ[k] V) (σ g : W →ₗ[k] W)) =
          repChar ρ g * repChar σ g) := by
  sorry

end OMA.S_mo_219104
