import Mathlib

namespace OMA.S_mo_488315

open Set
open scoped Manifold ContDiff

variable {EB EE EF : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {B E F : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace E] [ChartedSpace EE E]
  [TopologicalSpace F] [ChartedSpace EF F]

def IsSmoothFiberBundle (p : E → B) : Prop :=
  Function.Surjective p ∧ Manifold.IsSubmersion 𝓘(ℝ, EE) 𝓘(ℝ, EB) ∞ p ∧
    ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
      ∃ φ : OpenPartialHomeomorph E (B × F),
        φ.source = p ⁻¹' (U : Set B) ∧ φ.target = (U : Set B) ×ˢ (univ : Set F) ∧
        ContMDiffOn 𝓘(ℝ, EE) (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EE) ∞ φ.symm φ.target ∧
        ∀ e ∈ φ.source, (φ e).1 = p e

variable [IsManifold 𝓘(ℝ, EE) ∞ E]

structure EhresmannConnection (p : E → B) where
  project : ∀ e : E, TangentSpace 𝓘(ℝ, EE) e →L[ℝ] TangentSpace 𝓘(ℝ, EE) e
  smooth : ContMDiff (𝓘(ℝ, EE).tangent) (𝓘(ℝ, EE).tangent) ∞
    (fun v : TangentBundle 𝓘(ℝ, EE) E => (⟨v.1, project v.1 v.2⟩ : TangentBundle 𝓘(ℝ, EE) E))
  idempotent : ∀ e v, project e (project e v) = project e v
  verticalKernel : ∀ e, (project e).ker = (mfderiv 𝓘(ℝ, EE) 𝓘(ℝ, EB) p e).ker

variable {p : E → B}

def IsHorizontalSection (H : EhresmannConnection (EB := EB) (EE := EE) p)
    (U : TopologicalSpace.Opens B)
    (σ : U → E) : Prop :=
  ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EE) ∞ σ ∧
    (∀ x, p (σ x) = x.val) ∧
    ∀ x v, H.project (σ x) (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EE) σ x v) =
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EE) σ x v

def SectionComplement (p : E → B) (U : TopologicalSpace.Opens B)
    {ι : Type*} (σ : ι → U → E) : Set E :=
  p ⁻¹' (U : Set B) \ ⋃ i, range (σ i)

def IsHorizontalLift (H : EhresmannConnection (EB := EB) (EE := EE) p) (γ : ℝ → B)
    (J : Set ℝ) (η : ℝ → E) : Prop :=
  ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EE) ∞ η J ∧
    (∀ t ∈ J, p (η t) = γ t) ∧
    ∀ t ∈ J, ∃ D : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, EE) (η t),
      HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, EE) η J t D ∧ H.project (η t) (D 1) = D 1

/--
Matthew, Complete connections on locally trivial fiber bundles.
https://mathoverflow.net/questions/488315
https://arxiv.org/abs/1512.03847

A partial horizontal lift of a smooth curve in an open set with a disconnecting family of
horizontal sections, starting off the section images, extends over the whole time interval.

The question starts with a locally trivial bundle given by a surjective submersion over a
connected base. Here the trivializations are smooth and respect the projection. All manifolds
are real, finite-dimensional, Hausdorff, second countable and without boundary, in the ordinary
smooth-manifold setting of the cited paper. In particular, the sentence in its introduction
asserting local horizontal lifts through an arbitrary point of the fiber presupposes local
solvability in both time directions at interior times. Euclidean model spaces implement the
boundaryless convention, including for the fiber. At a boundary point an outward horizontal
velocity could prevent continuation even if the lift stayed in a compact set up to that time.

The question defines horizontality of a section by its tangent image. A smooth idempotent
on the tangent bundle with kernel equal to the vertical tangent spaces encodes the smooth
horizontal complement, and horizontal derivatives are its fixed vectors. Disconnecting means
compact closure in the total space, as explicitly stated before Lemma 2.

The proof of Lemma 2 takes a smooth curve on a closed time interval and starts its lift at the
left endpoint. Smoothness and velocity at time endpoints are taken within the interval.
The partial lift is defined on a subinterval containing that initial time. An existential
within-derivative also handles a singleton subinterval, where zero is an admissible derivative.

Not stated here: the lift starting on an image is given by composing with the section, and the
open-cover argument assembles local lifts. The question asks about continuation off the images.

The numerical control used the product connection on the projection ℝ × ℝ → ℝ, with integer-height
sections over (0, 1). The sample γ(t) = 1/4 + t/2 and η(t) = (γ(t), 1/2) on [0, 1/2)
extend by the same formula to [0, 1]. At t = i/16 for i from 0 to 16, compared the first
coordinate to γ(t), the slope on consecutive samples to its horizontal projection, and both
coordinates to the bounds of the strip (0, 1) × (0, 1).
-/
theorem main :
    ∀ [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EE] [FiniteDimensional ℝ EF]
    [T2Space B] [T2Space E] [T2Space F]
    [SecondCountableTopology B] [SecondCountableTopology E] [SecondCountableTopology F]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EF) ∞ F]
    [ConnectedSpace B]
    (p : E → B) (_bundle : IsSmoothFiberBundle (EB := EB) (EE := EE) (EF := EF) (F := F) p)
    (H : EhresmannConnection (EB := EB) (EE := EE) p)
    (U : TopologicalSpace.Opens B) {ι : Type*} (σ : ι → U → E)
    (_horizontal : ∀ i, IsHorizontalSection (EB := EB) (EE := EE) H U (σ i))
    (_disconnecting : ∀ e ∈ SectionComplement p U σ,
      IsCompact (closure (connectedComponentIn (SectionComplement p U σ) e)))
    (a b : ℝ) (γ : ℝ → B)
    (_smooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EB) ∞ γ (Icc a b))
    (_inOpen : MapsTo γ (Icc a b) (U : Set B))
    (J : Set ℝ) (_interval : OrdConnected J) (_subinterval : J ⊆ Icc a b) (_start : a ∈ J)
    (η : ℝ → E) (_lift : IsHorizontalLift (EB := EB) (EE := EE) H γ J η)
    (_offSections : η a ∈ SectionComplement p U σ),
    ∃ ηFull : ℝ → E,
      IsHorizontalLift (EB := EB) (EE := EE) H γ (Icc a b) ηFull ∧ EqOn ηFull η J := by
  sorry

end OMA.S_mo_488315
