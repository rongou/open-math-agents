import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Subgroup.Center

/-! # Flux group of surfaces with genus g ≥ 2 (Gottlieb's theorem & center obstruction)
Source: https://mathoverflow.net/questions/208235
Credit: @yhay81

For a closed oriented symplectic surface `(Σ_g, ω)` of genus `g ≥ 2`, the flux
group `Γ_ω ⊆ H¹(Σ_g; ℝ)` is trivial. The standard topological proof (Kędra,
Theorem B; Gottlieb's theorem) proceeds in two steps:
1. For any topological space `X`, basepoint `x₀ : X`, and loop of self-maps
   `H : unitInterval × X → X` based at `id` (`H (0, x) = x` and
   `H (1, x) = x` for all `x`), the evaluation loop `e(t) = H (t, x₀)` defines
   an element of the center `Subgroup.center (FundamentalGroup X x₀)`
   (the Gottlieb subgroup `G₁(X, x₀) ⊆ Z(π₁(X, x₀))`).
2. Whenever `π₁(X, x₀)` has trivial center `Subgroup.center (FundamentalGroup X x₀) = ⊥`
   (as holds for every closed oriented surface `Σ_g` with `g ≥ 2`), every such
   evaluation loop is nullhomotopic in `π₁(X, x₀)`, so the evaluation
   homomorphism `ev_* : π₁(Symp₀(X)) → π₁(X, x₀)` — and hence any flux
   homomorphism factoring through `ev_*` — is trivial.

We formalize Gottlieb's theorem on `FundamentalGroup X x₀` and its consequence
for spaces with centerless fundamental group.
-/

namespace OMA.S_mo_208235

open scoped unitInterval

/-- Evaluation loop `t ↦ H (t, x₀)` of a loop of self-maps `H : I × X → X`
based at `id`. -/
def evalLoop {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : C(I × X, X))
    (h0 : ∀ x : X, H (0, x) = x) (h1 : ∀ x : X, H (1, x) = x) :
    Path x₀ x₀ where
  toFun t := H (t, x₀)
  continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
  source' := h0 x₀
  target' := h1 x₀

theorem main :
    (∀ {X : Type*} [TopologicalSpace X] (x₀ : X)
      (H : C(I × X, X))
      (h0 : ∀ x : X, H (0, x) = x) (h1 : ∀ x : X, H (1, x) = x),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoop x₀ H h0 h1)) ∈
        Subgroup.center (FundamentalGroup X x₀)) ∧
    (∀ {X : Type*} [TopologicalSpace X] (x₀ : X),
      Subgroup.center (FundamentalGroup X x₀) = ⊥ →
      ∀ (H : C(I × X, X))
        (h0 : ∀ x : X, H (0, x) = x) (h1 : ∀ x : X, H (1, x) = x),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoop x₀ H h0 h1)) = 1) := by
  sorry

end OMA.S_mo_208235
