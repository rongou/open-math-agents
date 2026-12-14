import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Barycenter contraction preserves convex-hull inclusion, permutation invariance, and affine equivariance

Source: https://mathoverflow.net/questions/355946 (comment on the question by Jochen Glück)

A comment on the question notes that if a family of curves `f_x : S → E` indexed by
`n`-tuples of points `x = (x₁, ..., xₙ)` lies in the convex hull of `x`, is invariant
under permutations of `x`, and is equivariant under Euclidean (or more generally affine)
transformations of `x`, then the barycenter-contracted family
`f̃_x(s) = (1/2) • f_x(s) + (1/2) • x̄` (where `x̄ = (1/n) ∑ᵢ xᵢ` is the arithmetic mean)
also satisfies all three properties.

We formalize this for any real vector space `E`, any parameter space `S`, and any `n ≥ 1`.

Conventions: `convexHull ℝ (Set.range x)` is the convex hull of the tuple `x : Fin n → E`,
`Equiv.Perm (Fin n)` is the permutation group, and `E →ᵃ[ℝ] E` is `AffineMap ℝ E E`.

Credit: @yhay81

Not stated: real analyticity on configuration space `C_n(ℝ²) × S¹`, maximality properties
of the asker's Bezier-like curves, and approximation theory / publishability.
-/

namespace OMA.S_mo_355946

/-- The arithmetic mean `(1/n) ∑ᵢ xᵢ` of an `n`-tuple of points in a real vector space. -/
noncomputable def arithMean {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (x : Fin n → E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, x i

theorem main :
    ∀ (E S : Type) [AddCommGroup E] [Module ℝ E] (n : ℕ), 1 ≤ n →
      ∀ (f : (Fin n → E) → S → E),
        (∀ x s, f x s ∈ convexHull ℝ (Set.range x)) →
        (∀ (x : Fin n → E) (σ : Equiv.Perm (Fin n)) (s : S), f (x ∘ σ) s = f x s) →
        (∀ (x : Fin n → E) (T : E →ᵃ[ℝ] E) (s : S), f (T ∘ x) s = T (f x s)) →
        let fTilde : (Fin n → E) → S → E :=
          fun x s => (1 / 2 : ℝ) • f x s + (1 / 2 : ℝ) • arithMean x
        (∀ x s, fTilde x s ∈ convexHull ℝ (Set.range x)) ∧
        (∀ (x : Fin n → E) (σ : Equiv.Perm (Fin n)) (s : S), fTilde (x ∘ σ) s = fTilde x s) ∧
        (∀ (x : Fin n → E) (T : E →ᵃ[ℝ] E) (s : S), fTilde (T ∘ x) s = T (fTilde x s)) := by
  sorry

end OMA.S_mo_355946
