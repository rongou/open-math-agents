import Mathlib
/-! # Show that the manifold interior is invariant under this flow
https://mathoverflow.net/questions/372810

Negative answer to the implication asked in Question 1, even with closed boundary.
Use the properly embedded one-dimensional manifold with boundary parametrized by
u ↦ (u,0), u ≥ 0. Its manifold interior is the image of u > 0, and its boundary
is the singleton endpoint. Its interior tangent space is the range of the derivative
of the parametrization. Tangency at the zero-dimensional boundary means vanishing.
-/
namespace OMA.S_mo_372810
open Set
abbrev Plane := ℝ × ℝ
def chartInv (u : ℝ) : Plane := (u,0)
def rayInt : Set Plane := chartInv '' Ioi 0
noncomputable def rayTan (u : ℝ) : Submodule ℝ Plane := (fderiv ℝ chartInv u).range

theorem main : ∀ τ : ℝ, 0 < τ →
    ∃ (v T : ℝ → Plane → Plane),
    (∀ x, ContinuousOn (fun t => v t x) (Icc 0 τ)) ∧
    (∃ c : NNReal, ∀ t ∈ Icc 0 τ, LipschitzWith c (v t)) ∧
    (∀ x, T 0 x = x) ∧
    (∀ x t, t ∈ Icc 0 τ → HasDerivAt (fun s => T s x) (v t (T t x)) t) ∧
    (∀ t ∈ Icc 0 τ, v t (chartInv 0) = 0) ∧
    (∀ u > 0, ∀ t ∈ Icc 0 τ, v t (chartInv u) ∉ rayTan u) ∧
    (∀ u > 0, ∀ t ∈ Ioc 0 τ, T t (chartInv u) ∉ rayInt) := by sorry
end OMA.S_mo_372810
