import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Canonical U(1)-action on the complex Stiefel manifold and the r = 1 sphere

Source: https://mathoverflow.net/questions/284277 (question body: "Let V(n,r)
denote the complex Stiefel manifold of orthonormal complex r-frames in ℂ^n.
Each V(n,r) admits a canonical U(1)-action ... In the case r=1, the Stiefel
manifold reduces to the odd dimensional sphere").

We model `V(n, r)` as `{v : Fin r → EuclideanSpace ℂ (Fin n) // Orthonormal ℂ v}`
and `U(1)` as `Circle`. We prove that:
1. Scalar multiplication `v ↦ fun i => (u : ℂ) • v i` preserves `Orthonormal ℂ`;
2. When `1 ≤ r`, this `Circle`-action on `V(n, r)` is free (`u • v = v → u = 1`);
3. When `r = 1`, `V(n, 1)` is in bijection with the unit sphere
   `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` (compatibly with the `Circle`
   action).

Credit: @yhay81

Not stated: Hermitian or Kähler metrics on projective Stiefel manifolds, or
Wang's theorem on covariant complex structures.
-/

namespace OMA.S_mo_284277

/-- The complex Stiefel manifold `V(n, r)` of orthonormal `r`-frames in `ℂⁿ`. -/
abbrev ComplexStiefel (n r : ℕ) :=
  {v : Fin r → EuclideanSpace ℂ (Fin n) // Orthonormal ℂ v}

/-- Scalar `U(1)`-invariance, freeness for `r ≥ 1`, and `U(1)`-equivariant
identification of `V(n, 1)` with the unit sphere in `ℂⁿ`. -/
theorem main :
    (∀ (n r : ℕ) (u : Circle) (v : ComplexStiefel n r),
      Orthonormal ℂ (fun i => (u : ℂ) • v.1 i)) ∧
    (∀ (n r : ℕ), 1 ≤ r → ∀ (u : Circle) (v : ComplexStiefel n r),
      (fun i => (u : ℂ) • v.1 i) = v.1 → u = 1) ∧
    (∀ n : ℕ, ∃ e : ComplexStiefel n 1 ≃ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ (u : Circle) (v : ComplexStiefel n 1),
        (e ⟨fun i => (u : ℂ) • v.1 i, by
          refine ⟨fun i => ?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩
          rw [norm_smul, Circle.norm_coe, one_mul, v.2.1 i]⟩).1 = (u : ℂ) • (e v).1) := by
  sorry

end OMA.S_mo_284277
