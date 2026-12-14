import Mathlib

/-!
# Are multiples of representable homology classes still representable by smooth submanifolds?

Source: https://mathoverflow.net/questions/425145 (Zhenhua Liu, 2022)
Credit: @myonlinecode1988

The question: let $M$ be a closed compact connected smooth manifold of dimension $d + c$, and let
$[N] \in H_d(M; \mathbb{Z})$ be the integral homology class of a compact closed smoothly
embedded orientable submanifold $N$ of dimension $d$. For $d \ge 3$, $c \ge 3$, is it true that
every multiple $n[N]$, $n \in \mathbb{Z}$, still has a smoothly embedded orientable
representative? Or can one find counterexamples?

This is an OPEN yes/no question; the source does not predict the answer. `main` states the
affirmative answer. A proof of `main` or a proof of its negation both settle the question.

Conventions.
* Homology is Mathlib's singular homology with coefficients in `ℤ`
  (`AlgebraicTopology.singularChainComplexFunctor`).
* Relative homology `H_d(X, A; ℤ)` is the homology of the quotient complex `C(X)/C(A)`.
* A fundamental class of a closed `d`-manifold `N` is, as in Hatcher (Section 3.3), a class
  `z ∈ H_d(N; ℤ)` whose image in `H_d(N, N ∖ {x}; ℤ)` is a generator for every `x ∈ N`.
  Such a class exists exactly when `N` is orientable, and the fundamental classes of `N` are the
  classes `[N]` of the orientations of `N`. So the classes induced by orientable closed
  submanifolds are the images `f_* z` of fundamental classes `z` under smooth embeddings `f`.
* Closed manifolds are compact Hausdorff smooth (`C^∞`) manifolds without boundary, modelled on
  `EuclideanSpace ℝ (Fin k)`. The submanifold `N` may be disconnected or empty.
* `M` is not assumed orientable, as in the source.
-/

namespace OMA.S_mo_425145

open CategoryTheory Limits
open scoped Manifold ContDiff

/-- The singular chain complex of `X` with integer coefficients. -/
noncomputable def chains (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj X

/-- The chain map induced by a continuous map. -/
noncomputable def chainMap {X Y : TopCat.{0}} (f : X ⟶ Y) : chains X ⟶ chains Y :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map f

/-- Singular homology `H_k(X; ℤ)` (definitionally Mathlib's `singularHomologyFunctor`). -/
noncomputable def H (k : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  (chains X).homology k

/-- The map `f_* : H_k(X; ℤ) → H_k(Y; ℤ)` induced by a continuous map `f`. -/
noncomputable def pushforward (k : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) : H k X ⟶ H k Y :=
  HomologicalComplex.homologyMap (chainMap f) k

/-- The inclusion of a subspace `A` into `X`, as a morphism of `TopCat`. -/
def incl (X : TopCat.{0}) (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The relative singular chain complex `C(X)/C(A)`. -/
noncomputable def relChains (X : TopCat.{0}) (A : Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  cokernel (chainMap (incl X A))

/-- Relative singular homology `H_k(X, A; ℤ)`. -/
noncomputable def relH (k : ℕ) (X : TopCat.{0}) (A : Set X) : ModuleCat.{0} ℤ :=
  (relChains X A).homology k

/-- The natural map `H_k(X; ℤ) → H_k(X, A; ℤ)`. -/
noncomputable def toRelH (k : ℕ) (X : TopCat.{0}) (A : Set X) : H k X ⟶ relH k X A :=
  HomologicalComplex.homologyMap (cokernel.π (chainMap (incl X A))) k

/-- Fundamental class (Hatcher, Section 3.3): `z ∈ H_d(N; ℤ)` maps to a generator of the
local homology group `H_d(N, N ∖ {x}; ℤ)` for every `x ∈ N`. -/
def IsFundamentalClass (d : ℕ) (N : TopCat.{0}) (z : H d N) : Prop :=
  ∀ x : N, Submodule.span ℤ {(toRelH d N {x}ᶜ).hom z} = ⊤

/-- `h ∈ H_d(M; ℤ)` is the class `f_* [N]` of a compact closed smoothly embedded orientable
`d`-dimensional submanifold `N` of `M`, for some orientation of `N`. -/
def IsEmbeddedRepresentable (d c : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + c))) M] (h : H d (TopCat.of M)) : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N) (_ : IsManifold (𝓡 d) ∞ N)
    (f : N → M) (hf : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 (d + c)) ∞ f)
    (z : H d (TopCat.of N)),
    IsFundamentalClass d (TopCat.of N) z ∧
      (pushforward d (TopCat.ofHom ⟨f, hf.isEmbedding.continuous⟩)).hom z = h

/-- Open question (affirmative form): for `d ≥ 3`, `c ≥ 3`, a closed connected smooth
`(d + c)`-manifold `M` and a class `h ∈ H_d(M; ℤ)` induced by a closed smoothly embedded
orientable `d`-submanifold, every multiple `n • h` (`n ∈ ℤ`) is again induced by a closed smoothly
embedded orientable `d`-submanifold. -/
theorem main :
    ∀ (d c : ℕ), 3 ≤ d → 3 ≤ c →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (d + c))) M] [IsManifold (𝓡 (d + c)) ∞ M]
      (h : H d (TopCat.of M)), IsEmbeddedRepresentable d c M h →
      ∀ n : ℤ, IsEmbeddedRepresentable d c M (n • h) := by
  sorry

end OMA.S_mo_425145
