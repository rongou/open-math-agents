import Mathlib

namespace OMA.S_mo_428600

open Bundle Set
open scoped Bundle ContDiff ENNReal Manifold

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [EMetricSpace M] [ChartedSpace E M]
  [EMetricSpace N] [ChartedSpace F N]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)]

/-- At a submersion point this kernel is the tangent space to the fiber. -/
noncomputable def verticalSpace (f : M → N) (x : M) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).ker

/-- The two-sided differential bounds on vectors orthogonal to the fiber. -/
def hasHorizontalDistortion (f : M → N) (ε : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), v ∈ (verticalSpace (F := F) f x).orthogonal →
    (1 - ε) * ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v‖ ≤ ‖v‖ ∧
    ‖v‖ ≤ (1 + ε) * ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v‖

/-- The angle of a nonzero tangent vector with a subspace is in radians.
The distance to the subspace is the norm of the orthogonal component. -/
noncomputable def angleToSubspace {x : M} (v : TangentSpace 𝓘(ℝ, E) x)
    (V : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) : ℝ :=
  Real.arcsin (Metric.infDist v (V : Set (TangentSpace 𝓘(ℝ, E) x)) / ‖v‖)

/-- Source: https://mathoverflow.net/questions/428600, asked by asv.

For a given proper smooth ε-almost Riemannian submersion, is there a positive radius
δ such that every shortest path with both endpoints in the same fiber and with the
specified initial angle has a projected point outside the open δ-ball about the
common image of the endpoints?

The first sentence of the definition uses smooth Riemannian manifolds. We use the
ordinary finite-dimensional, second-countable manifolds without boundary and their
intrinsic extended distances. A smooth submersion has surjective differential, and
its fiber tangent space is the kernel of that differential. The definition gives
both horizontal norm inequalities and the range 0 ≤ ε < 1/100 verbatim.

The question refers to a shortest path on a closed interval and to its initial
derivative. The path is continuous on that interval, and its metric length is
finite and equals the distance between its endpoints. We take the one-sided
derivative there. The interval has positive length and the initial vector is
nonzero because its direction is needed to define the angle. The extension of the
path to ℝ serves only as a domain for within-interval operations. We use the
acute angle to the fiber tangent space, with angle π/2 when that space is zero.
We retain the strict angle inequality from the question, which has no qualifying
paths at ε = 0. The δ-neighborhood in the conclusion is the open metric ball.

Not stated here: the application-specific restriction on how δ can depend on the
geometry, the exact-submersion observation in remark (1), and the convex-boundary
variant in remark (2). The statement is the main existence question for a given map.

Controls: for a coordinate projection on a Euclidean product the angle formula
returned 0, π/2, and π/4 for vertical, horizontal, and diagonal unit vectors.
For the product of radial projection on the punctured plane with the identity
on ℝ, we sampled a local radial twist around each of three points at distances
1, 2, and 3 from the origin in the plane. The twist angle changed from π/2 to 0 via a smooth transition
over 2000 units of log radius. For ε = 0.005 the sampled twist singular values
lay between 0.99921 and 1.00079, inside the interval from 1/(1+ε) to 1/(1−ε).
The three chords of lengths 0.004, 0.0004, and 0.00004 had equal projected
endpoints and initial angular errors below ε. Their sampled image excursions
were approximately 2e-6, 1e-8, and 6.7e-11.
-/
theorem main :
    ∀ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
      [SecondCountableTopology M] [SecondCountableTopology N]
      [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)]
      [IsRiemannianManifold 𝓘(ℝ, E) M] [IsRiemannianManifold 𝓘(ℝ, F) N]
      (ε : ℝ), 0 ≤ ε → ε < 1 / 100 →
      ∀ (f : M → N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
        (∀ x, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) →
        IsProperMap f → hasHorizontalDistortion (E := E) (F := F) f ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (y : N) (a b : ℝ) (γ : ℝ → M), a < b →
            ContinuousOn γ (Icc a b) →
            eVariationOn γ (Icc a b) < ⊤ →
            eVariationOn γ (Icc a b) = edist (γ a) (γ b) →
            f (γ a) = y → f (γ b) = y →
            MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) a →
            let v := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) a 1
            v ≠ 0 →
            |angleToSubspace v (verticalSpace (F := F) f (γ a)) - Real.pi / 2| < ε →
            ∃ t ∈ Icc a b, ENNReal.ofReal δ ≤ edist (f (γ t)) y := by
  sorry

end

end OMA.S_mo_428600
