import Mathlib

/-!
# Injectivity of the div-curl operator on compactly supported tensor fields in flat space
Source: https://mathoverflow.net/questions/456927

The asker considers `L u = (div u, curl u)` on `p`-covariant tensor fields on a 3-manifold with
`u = 0` on the boundary, and asks whether `L` is injective. The asker explains the case of vector
fields in flat space. Here the flat case for tensors of arbitrary rank `p + 1` is settled:
a `C^2` tensor field on Euclidean `R^3` with compact support (this covers fields on a bounded
domain that vanish near the boundary, extended by zero) with `div u = 0` and `curl u = 0` is zero.
Divergence contracts the first index and curl acts on the first index (for symmetric tensors these
agree with the asker's conventions); no symmetry is assumed, so the statement is more general.
Components are `u I` for `I : Fin (p+1) → Fin 3`; `pd i f x` is the partial derivative of `f`
in direction `i`; the `k`-th curl component of a vector field `v` is `d_{k+1} v_{k+2} - d_{k+2} v_{k+1}`.
-/

namespace OMA.S_mo_456927

/-- Partial derivative in the `i`-th coordinate direction on `R^3`. -/
noncomputable def pd (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem main : ∀ (p : ℕ) (u : (Fin (p + 1) → Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ),
    (∀ I, ContDiff ℝ 2 (u I)) → (∀ I, HasCompactSupport (u I)) →
    (∀ (J : Fin p → Fin 3) x, ∑ a : Fin 3, pd a (u (Fin.cons a J)) x = 0) →
    (∀ (I : Fin (p + 1) → Fin 3) x,
      pd (I 0 + 1) (u (Function.update I 0 (I 0 + 2))) x
        - pd (I 0 + 2) (u (Function.update I 0 (I 0 + 1))) x = 0) →
    ∀ I x, u I x = 0 := by
  sorry

end OMA.S_mo_456927
