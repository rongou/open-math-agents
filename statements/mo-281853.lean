import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Can we "Curve" a manifold, as much as possible? (Gauss map pullback bundle `φ^*(TG(k,n))`)

Source: https://mathoverflow.net/questions/281853
Credit: @yhay81

For a `k`-dimensional manifold `M` embedded in `ℝ^n` with Gauss map `φ : M → G(k, n)`,
`φ(x) = T_x M`, the question asks:
1. Do the characteristic classes of the `k(n - k)`-dimensional pullback bundle
   `φ^*(TG(k, n))` depend on the particular embedding of `M` into `ℝ^n`?
2. In particular, is there a non-trivial knot `S^1 → ℝ^3` for which the corresponding
   plane bundle over `S^1` is trivial?

We formalize the answers to both questions:
1. **Canonical fiber isomorphism `Hom(L, ℝ^n / L) ≃ₗ[ℝ] Hom(L, L^⊥)` and rank `k(n - k)`:**
   For any `k`-dimensional subspace `L ≤ EuclideanSpace ℝ (Fin n)`, the quotient
   `ℝ^n / L` is canonically linearly isomorphic to `Lᗮ`, inducing
   `(L →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ⧸ L) ≃ₗ[ℝ] (L →ₗ[ℝ] Lᗮ)` of dimension `k * (n - k)`.
2. **Embedding-independence in K-theory / characteristic classes:** In any commutative
   ring `K` (such as `K(M)` or `H^*(M)`), if two embeddings into `ℝ^n` have normal classes
   `ν₁, ν₂` satisfying `τ + ν₁ = n` and `τ + ν₂ = n`, then `τ_dual * ν₁ = τ_dual * ν₂ = τ_dual * (n - τ)`,
   depending only on `TM` and `n` (not on the embedding); increasing `n` to `n + 1` adds
   `τ_dual`.
3. **Global trivialization of the knot plane bundle (`k = 1, n = 3`):** For any smooth knot
   in `ℝ^3` equipped with a unit tangent `T` and unit normal `N` (`⟪T, N⟫ = 0`, which
   exists globally on `S^1` for every knot), the binormal `B = T × N` completes an
   orthonormal frame `{N, B}` of `T^⊥`, yielding an explicit fiberwise linear isomorphism
   `(ℝ·T →ₗ[ℝ] T^⊥) ≃ₗ[ℝ] (Fin 2 → ℝ)` that depends smoothly/polynomially on `(T, N)`.
-/

namespace OMA.S_mo_281853

/-- Standard Euclidean dot product on `ℝ^3 = Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product `u × v` on `ℝ^3 = Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The normal plane `T^⊥ = {v ∈ ℝ^3 | dot3 T v = 0}` to a vector `T ∈ ℝ^3`. -/
def normalPlane (T : Fin 3 → ℝ) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v : Fin 3 → ℝ | dot3 T v = 0}
  add_mem' {u v} hu hv := by
    change dot3 T u = 0 at hu
    change dot3 T v = 0 at hv
    change dot3 T (u + v) = 0
    simp only [dot3, Pi.add_apply] at *
    linarith
  zero_mem' := by
    change dot3 T 0 = 0
    simp [dot3]
  smul_mem' c {v} hv := by
    change dot3 T v = 0 at hv
    change dot3 T (c • v) = 0
    simp only [dot3, Pi.smul_apply, smul_eq_mul] at *
    calc
      T 0 * (c * v 0) + T 1 * (c * v 1) + T 2 * (c * v 2)
        = c * (T 0 * v 0 + T 1 * v 1 + T 2 * v 2) := by ring
      _ = 0 := by rw [hv, mul_zero]

theorem main :
    (∀ (n k : ℕ) (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ L = k →
      Nonempty ((L →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) ⧸ L)) ≃ₗ[ℝ] (L →ₗ[ℝ] Lᗮ)) ∧
      Module.finrank ℝ (L →ₗ[ℝ] Lᗮ) = k * (n - k)) ∧
    (∀ (K : Type) [CommRing K] (n : ℕ) (τ τ_dual ν₁ ν₂ : K),
      τ + ν₁ = (n : K) →
      τ + ν₂ = (n : K) →
      τ_dual * ν₁ = τ_dual * ν₂ ∧
      τ_dual * ν₁ = τ_dual * ((n : K) - τ) ∧
      τ_dual * (((n + 1 : ℕ) : K) - τ) = τ_dual * ν₁ + τ_dual) ∧
    (∀ (T N : Fin 3 → ℝ),
      dot3 T T = 1 →
      dot3 N N = 1 →
      dot3 T N = 0 →
      let B := cross3 T N
      dot3 B B = 1 ∧ dot3 T B = 0 ∧ dot3 N B = 0 ∧
      (∀ v : Fin 3 → ℝ, dot3 T v = 0 → v = dot3 v N • N + dot3 v B • B) ∧
      Nonempty ((normalPlane T) ≃ₗ[ℝ] (Fin 2 → ℝ))) := by
  sorry

end OMA.S_mo_281853
