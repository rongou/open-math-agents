import Mathlib

/-!
# Does the existence of an almost complex structure solely depend on the topology of the manifold?

Source: https://mathoverflow.net/questions/448318
Credit: @myonlinecode1988

The source asks (verbatim): To be precise, let $M$ and $N$ be two 2n-dimensional smooth, closed
manifolds that are homeomorphic. If $M$ admits an almost complex structure, can we deduce that $N$
also admits an almost complex structure?

This is an open yes/no QUESTION of the source, not a claim or conjecture of its author. `main` states
the affirmative answer; a proof of `main` or a proof of its negation both settle the question.

Conventions.
* A smooth closed manifold of dimension `2 * n` is a Hausdorff, second countable, compact topological
  space with a `C^∞` atlas modelled on `EuclideanSpace ℝ (Fin (2 * n))` (model with corners `𝓡 (2 * n)`,
  which has no boundary). Connectedness and orientability are not assumed, as in the source.
  `n = 0` is allowed (the source puts no restriction on `n`).
* An almost complex structure is a smooth field `J` of endomorphisms of the tangent spaces with
  `J x (J x v) = -v`. Smoothness of the field is expressed as smoothness of the induced map of the
  tangent bundle `(x, v) ↦ (x, J x v)`, which is equivalent to smoothness of `J` as a section of the
  endomorphism bundle.
* Homeomorphic means there is a homeomorphism `M ≃ₜ N` of the underlying topological spaces (no
  compatibility with the smooth structures).
-/

namespace OMA.S_mo_448318

open scoped Manifold ContDiff

/-- `M` (a smooth manifold modelled on `EuclideanSpace ℝ (Fin d)`) admits an almost complex structure:
a smooth bundle endomorphism `J` of the tangent bundle with `J ∘ J = -id` on every tangent space. -/
def AdmitsAlmostComplexStructure (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] : Prop :=
  ∃ J : (x : M) → TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x,
    ContMDiff (𝓡 d).tangent (𝓡 d).tangent ∞
      (fun p : TangentBundle (𝓡 d) M => (⟨p.1, J p.1 p.2⟩ : TangentBundle (𝓡 d) M)) ∧
    ∀ (x : M) (v : TangentSpace (𝓡 d) x), J x (J x v) = -v

theorem main :
    ∀ (n : ℕ) (M N : Type)
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) N] [IsManifold (𝓡 (2 * n)) ∞ N],
      Nonempty (M ≃ₜ N) →
      AdmitsAlmostComplexStructure (2 * n) M →
      AdmitsAlmostComplexStructure (2 * n) N := by
  sorry

end OMA.S_mo_448318
