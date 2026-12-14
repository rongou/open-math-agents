import Mathlib

/-!
# Every surface of sufficiently large genus separates

Source: https://mathoverflow.net/questions/431055
Asked by Eduardo Longa.
Credit: @evnsnclr

For every smooth closed orientable 3-manifold M, is there a natural number g₀
such that every closed orientable embedded surface of genus at least g₀ has
zero integral homology class in M?

The description of M as smooth and closed uses the usual Hausdorff,
second-countable smooth manifold structure, with compactness and the
boundaryless Euclidean model. Its orientability is expressed by an atlas
whose transition maps have positive Jacobian determinant.

The question asks for a nonnegative integer threshold after fixing M, so
g₀ is a natural number quantified after the ambient manifold. Its embedded
surfaces are interpreted as smooth embeddings in the smooth manifold
setting. The phrase ‘surface of genus g’ uses the connected-surface
convention, and ‘closed’ again means compact and without boundary. For
such a surface, orientability and a choice of orientation are encoded by a
linear isomorphism from ℤ to its top integral homology. The isomorphism
sends 1 to the fundamental class, whose pushforward is the ambient class
in the question. Either generator gives the same vanishing condition.
Genus g is expressed by first integral homology being free of rank 2g.

Numerical controls used triangulations of the sphere and its first three
successive connected sums with a torus. Ranks of the simplicial boundary
matrices over 𝔽₂ gave Betti numbers (1, 2g, 1), and the Euler
characteristics agreed with 2 − 2g for g = 0, 1, 2, 3. The signed triangle
boundaries canceled in each case.

For the counterexample check, projection to S² is a left inverse to the
inclusion of a slice in S² × S¹. The slice therefore has nonzero integral
class, which persists under the handle additions in the question and
Andy Putman’s comment.
-/

namespace OMA.S_mo_431055

open CategoryTheory AlgebraicTopology Manifold
open scoped ContDiff

universe u

abbrev EuclideanModel (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A smooth orientable manifold admits a covering atlas of consistently
oriented charts from its maximal smooth atlas. -/
def SmoothOrientable (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanModel n) M] : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M (EuclideanModel n)),
    A ⊆ IsManifold.maximalAtlas (𝓘(ℝ, EuclideanModel n)) ∞ M ∧
    (∀ p : M, ∃ e ∈ A, p ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ (e.symm.trans e').source,
      0 < LinearMap.det (fderiv ℝ (e.symm.trans e') x).toLinearMap

/-- Singular homology with integral coefficients. -/
noncomputable abbrev integralHomologyFunctor (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))

noncomputable abbrev IntegralHomology (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{u} ℤ :=
  (integralHomologyFunctor n).obj (TopCat.of X)

def HasGenus (S : Type u) [TopologicalSpace S] (g : ℕ) : Prop :=
  Nonempty (IntegralHomology S 1 ≃ₗ[ℤ] (Fin (2 * g) → ℤ))

theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanModel 3) M]
      [IsManifold (𝓘(ℝ, EuclideanModel 3)) ∞ M] [CompactSpace M],
      SmoothOrientable 3 M → ∃ g₀ : ℕ,
        ∀ (S : Type u) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
          [ChartedSpace (EuclideanModel 2) S] [IsManifold (𝓘(ℝ, EuclideanModel 2)) ∞ S]
          [CompactSpace S] [ConnectedSpace S] (g : ℕ),
          g₀ ≤ g → HasGenus S g →
            ∀ (orientation : ℤ ≃ₗ[ℤ] IntegralHomology S 2) (f : S → M)
              (hf : IsSmoothEmbedding (𝓘(ℝ, EuclideanModel 2)) (𝓘(ℝ, EuclideanModel 3)) ∞ f),
              ((integralHomologyFunctor 2).map
                (TopCat.ofHom ⟨f, hf.contMDiff.continuous⟩)) (orientation 1) = 0 := by
  sorry

end OMA.S_mo_431055
