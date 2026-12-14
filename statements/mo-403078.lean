import Mathlib

/-!
# Composition of holomorphic maps and normal bundle

Source: https://mathoverflow.net/questions/403078
Asked by John Rached.
Credit: @evnsnclr

For two composable holomorphic embeddings, is the normal bundle of their
composition holomorphically isomorphic over X to the direct sum of the first
normal bundle and the pullback of the second normal bundle?

The opening sentence gives the composable embeddings f and g. The sentence
asking how far the displayed smooth formula extends to the holomorphic category
gives the universal isomorphism claim. Manifolds in that category are taken in
the usual finite-dimensional, Hausdorff, second-countable, boundaryless sense.
An embedding is a topological embedding with injective differential, and
complex manifold differentiability expresses holomorphicity.

The normal fibers mentioned in the opening paragraph are quotients of the
ambient tangent fibers by the images of the differentials. The pullback in the
displayed formula uses the fiber of the second normal bundle at f x.
Local holomorphic sections of each quotient are represented by local
holomorphic lifts to the pulled-back ambient tangent bundle. The isomorphism
in the displayed formula is an isomorphism over X, expressed by fiberwise
complex-linear equivalences preserving local holomorphic sections in both directions.

Not stated here: the follow-up on diagonals and their iterated compositions,
which asks about a particular family of embeddings.

The answer at https://mathoverflow.net/a/403092 refutes the general claim
using the exceptional curve of a blown-up surface embedded in projective space.

Control: for the coordinate inclusions of complex dimensions 1, 2 and 3,
checked 125 integer sample tangent vectors. The last two coordinates of each
vector represent the composite normal class and match the pair of normal
coordinates of the two inclusions. Checked invariance under adding sampled
vectors in the image of the composite differential.
-/

namespace OMA.S_mo_403078

open scoped Manifold ContDiff

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]
  [TopologicalSpace Z] [ChartedSpace G Z]

def HolomorphicEmbedding (f : X → Y) : Prop :=
  Topology.IsEmbedding f ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f ∧
    ∀ x, Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x)

noncomputable abbrev normalSubspace (f : X → Y) (x : X) :
    Submodule ℂ (TangentSpace 𝓘(ℂ, F) (f x)) :=
  LinearMap.range (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x).toLinearMap

noncomputable abbrev NormalFiber (f : X → Y) (x : X) :=
  TangentSpace 𝓘(ℂ, F) (f x) ⧸ normalSubspace (E := E) (F := F) f x

/-- Local holomorphicity of a section of the normal bundle of f pulled back along k. -/
def HolomorphicNormalSectionAt [IsManifold 𝓘(ℂ, F) ω Y]
    (f : X → Y) (k : Z → X)
    (s : ∀ z, NormalFiber (E := E) (F := F) f (k z)) (z₀ : Z) : Prop :=
  ∃ U : Set Z, IsOpen U ∧ z₀ ∈ U ∧
    ∃ v : ∀ z, TangentSpace 𝓘(ℂ, F) (f (k z)),
      MDifferentiableOn 𝓘(ℂ, G) 𝓘(ℂ, F).tangent
        (fun z ↦ (⟨f (k z), v z⟩ : TangentBundle 𝓘(ℂ, F) Y)) U ∧
      ∀ z ∈ U, (normalSubspace (E := E) (F := F) f (k z)).mkQ (v z) = s z

theorem main :
    ∀ [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℂ, F) ω Y]
    [T2Space Z] [SecondCountableTopology Z] [IsManifold 𝓘(ℂ, G) ω Z]
    (f : X → Y) (g : Y → Z)
    (_ : HolomorphicEmbedding (E := E) (F := F) f)
    (_ : HolomorphicEmbedding (E := F) (F := G) g),
    ∃ e : ∀ x, NormalFiber (E := E) (F := G) (g ∘ f) x ≃ₗ[ℂ]
        (NormalFiber (E := E) (F := F) f x × NormalFiber (E := F) (F := G) g (f x)),
      ∀ (s : ∀ x, NormalFiber (E := E) (F := G) (g ∘ f) x) (x : X),
        HolomorphicNormalSectionAt (E := E) (F := G) (G := E) (g ∘ f) id s x ↔
          HolomorphicNormalSectionAt (E := E) (F := F) (G := E)
            f id (fun y ↦ (e y (s y)).1) x ∧
          HolomorphicNormalSectionAt (E := F) (F := G) (G := E)
            g f (fun y ↦ (e y (s y)).2) x := by
  sorry

end OMA.S_mo_403078

