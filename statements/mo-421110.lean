import Mathlib

namespace OMA.S_mo_421110

open Bundle Filter Manifold Module
open scoped BigOperators ContDiff Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Orientations

variable {n : ℕ} {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [IsManifold I 1 M]

/-- An orientation of the tangent fibers that is locally constant in bundle coordinates. -/
structure ManifoldOrientation where
  fiber : (x : M) → Orientation ℝ (TangentSpace I x) (Fin n)
  locally_constant : ∀ x : M, ∃ o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n),
    ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ (trivializationAt _ (TangentSpace I) x).baseSet,
      Orientation.map (Fin n)
        ((trivializationAt _ (TangentSpace I) x).continuousLinearEquivAt ℝ y hy).toLinearEquiv
        (fiber y) = o

end Orientations

noncomputable def localSign {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (a : Basis ι ℝ V) (b : Basis ι ℝ W) (L : V →ₗ[ℝ] W) : ℤ :=
  if 0 < (LinearMap.toMatrix a b L).det then 1
  else if (LinearMap.toMatrix a b L).det < 0 then -1 else 0

noncomputable def orientedBasis {n : ℕ} [Nonempty (Fin n)]
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.adjustToOrientation o

section Surface

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace Plane S] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡∂ 4) ∞ X]

noncomputable def intersectionNumber
    (oS : ManifoldOrientation (M := S) (𝓡 2))
    (oX : ManifoldOrientation (M := X) (𝓡∂ 4)) (f g : S → X) : ℤ :=
  ∑ᶠ p : {p : S × S // f p.1 = g p.2},
    localSign
      (((orientedBasis (oS.fiber p.1.1)).prod (orientedBasis (oS.fiber p.1.2))).reindex
        finSumFinEquiv)
      (orientedBasis (oX.fiber (f p.1.1)))
      ((mfderiv (𝓡 2) (𝓡∂ 4) f p.1.1).toLinearMap.coprod
        (mfderiv (𝓡 2) (𝓡∂ 4) g p.1.2).toLinearMap)

variable {N : S → Type*} [∀ x, AddCommGroup (N x)] [∀ x, Module ℝ (N x)]
  [TopologicalSpace (TotalSpace Plane N)] [∀ x, TopologicalSpace (N x)]
  [FiberBundle Plane N] [VectorBundle ℝ Plane N]

noncomputable def sectionDerivative (s : (x : S) → N x) (x : S) :
    TangentSpace (𝓡 2) x →L[ℝ] Plane :=
  mfderiv (𝓡 2) (𝓡 2)
    (fun y ↦ ((trivializationAt Plane N x) (TotalSpace.mk' Plane y (s y))).2) x

noncomputable def normalChernNumber
    (oS : ManifoldOrientation (M := S) (𝓡 2))
    (oX : ManifoldOrientation (M := X) (𝓡∂ 4))
    (f : S → X) (tube : TotalSpace Plane N → X) (s : (x : S) → N x) : ℤ :=
  ∑ᶠ p : {x : S // s x = 0},
    let x := p.val
    let b := orientedBasis (oS.fiber x)
    let c := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let vertical := mfderiv (𝓡 2) (𝓡∂ 4)
      (fun v : Plane ↦ tube (TotalSpace.mk' Plane x
        ((trivializationAt Plane N x).symmL ℝ x v))) 0
    localSign ((b.prod c).reindex finSumFinEquiv) (orientedBasis (oX.fiber (f x)))
        ((mfderiv (𝓡 2) (𝓡∂ 4) f x).toLinearMap.coprod vertical.toLinearMap) *
      localSign b c (sectionDerivative s x).toLinearMap

/--
DLIN, https://mathoverflow.net/questions/421110

For a closed oriented surface smoothly embedded in the interior of a compact oriented
smooth four-manifold with boundary, its self-intersection number equals the first Chern
number of its normal bundle up to sign.

The opening sentence specifies the orientation and smooth dimension of the ambient manifold.
The question replaces closedness of the ambient manifold by compactness with boundary and
requires the embedding to miss that boundary. The half-space model permits arbitrary
boundary topology, including empty boundary. The absolute class [Σ] and integration over Σ
use a closed oriented surface. Chris Gerig explicitly identifies closedness of Σ in the
comment.

The normal bundle is presented by a smooth tubular identification along the zero section.
Its orientation is induced by the surface and ambient orientations in that order. For the
resulting complex line orientation, the first Chern number is the Euler number, computed
by the signed zeros of a transverse section. The first factor in each zero's sign compares
the chosen fiber coordinates with the induced normal orientation. For the absolute
intersection pairing [Σ] · [Σ], the second copy of Σ is represented by the push-off along
that section. The fiberwise paths from zero to the section stay in the tube, so the
push-off represents the same class as the original embedding.
The disjunction expresses the question's sign convention.

Not stated here: the request for references, which is separate from the formula.

Controls: compared the signed intersection determinant with the signed zero index
in eight local matrix tests. The fiber determinants were 3 and -2, with and without
tangential shear and in both ambient orientations. All eight signs agreed.
For the tangent disk bundle of the sphere, with boundary ℝP³, the push-off by the
height gradient had two positive intersections in a finite-difference check. The sampled
winding of the tangent clutching map was also 2.
-/
theorem main : ∀ [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ContMDiffVectorBundle ∞ Plane N (𝓡 2)]
    (oS : ManifoldOrientation (M := S) (𝓡 2))
    (oX : ManifoldOrientation (M := X) (𝓡∂ 4))
    (f : S → X) (hf : IsSmoothEmbedding (𝓡 2) (𝓡∂ 4) ∞ f)
    (hf_interior : Set.range f ⊆ (𝓡∂ 4).interior X)
    (tube : OpenPartialHomeomorph (TotalSpace Plane N) X)
    (htube_smooth : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ tube tube.source)
    (htube_inverse : ContMDiffOn (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ tube.symm tube.target)
    (htube_interior : tube.target ⊆ (𝓡∂ 4).interior X)
    (htube_zero : ∀ x, TotalSpace.mk' Plane x (0 : N x) ∈ tube.source ∧
      tube (TotalSpace.mk' Plane x (0 : N x)) = f x)
    (s : (x : S) → N x)
    (hs_smooth : ContMDiff (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun x ↦ TotalSpace.mk' Plane x (s x)))
    (hs_small : ∀ (x : S) (t : ℝ), t ∈ Set.Icc 0 1 →
      TotalSpace.mk' Plane x (t • s x) ∈ tube.source)
    (hs_transverse : ∀ x, s x = 0 → Function.Bijective (sectionDerivative s x)),
    let g := fun x ↦ tube (TotalSpace.mk' Plane x (s x))
    intersectionNumber oS oX f g = normalChernNumber oS oX f tube s ∨
      intersectionNumber oS oX f g = - normalChernNumber oS oX f tube s := by
  sorry

end Surface

end OMA.S_mo_421110
