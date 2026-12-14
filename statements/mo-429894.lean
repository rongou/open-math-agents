import Mathlib

/-!
# MathOverflow 429894: Regularity of center manifold

Source: https://mathoverflow.net/questions/429894
Credit: @YevhenDiachenko0

For a `C^r` vector field `f` on `ℝ^n` (`r ≥ 1`) with an equilibrium `xbar`, the post asks whether it
is the case that there are many center manifolds, but only one of them is `C^r`. We state this as:
for every such `f`, `xbar`, a `C^r` center manifold exists and any two `C^r` center manifolds agree
on some neighbourhood of `xbar` (uniqueness of the germ, the weakest form of uniqueness).

Conventions. `ℝ^n` is `Fin n → ℝ`. The center subspace of `A = Df(xbar)` is the set of `v` for which
the solution of `z' = A z`, `z 0 = v`, grows subexponentially as `|t| → ∞` (for each `ε > 0`,
`e^{-ε|t|} ‖z t‖ → 0`); this is the sum of the generalized eigenspaces for eigenvalues with zero real
part. A `C^r` center manifold at `xbar` is the image `W = φ '' D` of an open `D ⊆ ℝ^k` containing `0`
under a `C^r` injective immersion `φ` with continuous inverse on `W` (an embedded `C^r` submanifold),
with `φ 0 = xbar`, tangent to the center subspace at `xbar` (range of `Dφ(0)` equals it), and locally
invariant: for some neighbourhood `N` of `xbar`, every solution of `x' = f x` on an open interval
around `0` that stays in `N` and starts in `W` stays in `W`.
-/

namespace OMA.S_mo_429894

open Filter Topology

/-- The center subspace of a linear map `A` on `ℝ^n`: initial values whose solution of the linear
system `z' = A z` grows subexponentially in both time directions. -/
def centerSubspace (n : ℕ) (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {v | ∃ z : ℝ → (Fin n → ℝ), z 0 = v ∧ (∀ t, HasDerivAt z (A (z t)) t) ∧
    ∀ ε > 0, Tendsto (fun t => Real.exp (-(ε * |t|)) * ‖z t‖) (cocompact ℝ) (𝓝 0)}

/-- `W` is a `C^r` center manifold of the vector field `f` at the equilibrium `xbar`. -/
def IsCenterManifold (n r : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (xbar : Fin n → ℝ)
    (W : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (φ : (Fin k → ℝ) → (Fin n → ℝ)) (D : Set (Fin k → ℝ)),
    IsOpen D ∧ (0 : Fin k → ℝ) ∈ D ∧ W = φ '' D ∧
    ContDiffOn ℝ r φ D ∧ φ 0 = xbar ∧ Set.InjOn φ D ∧
    (∀ y ∈ D, Function.Injective (fderiv ℝ φ y)) ∧
    (∃ ψ : (Fin n → ℝ) → (Fin k → ℝ), ContinuousOn ψ W ∧ ∀ y ∈ D, ψ (φ y) = y) ∧
    Set.range (fderiv ℝ φ 0) = centerSubspace n (fderiv ℝ f xbar) ∧
    ∃ N ∈ 𝓝 xbar, ∀ (a b : ℝ) (x : ℝ → (Fin n → ℝ)), a < 0 → 0 < b →
      (∀ t ∈ Set.Ioo a b, HasDerivAt x (f (x t)) t ∧ x t ∈ N) → x 0 ∈ W →
      ∀ t ∈ Set.Ioo a b, x t ∈ W

theorem main : ∀ (n r : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (xbar : Fin n → ℝ),
    1 ≤ r → ContDiff ℝ r f → f xbar = 0 →
    (∃ W, IsCenterManifold n r f xbar W) ∧
    ∀ W₁ W₂, IsCenterManifold n r f xbar W₁ → IsCenterManifold n r f xbar W₂ →
      ∃ V ∈ 𝓝 xbar, W₁ ∩ V = W₂ ∩ V := by
  sorry

end OMA.S_mo_429894
