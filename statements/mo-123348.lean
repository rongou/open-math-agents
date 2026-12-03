import Mathlib

/-!
# exactness on pullback of sheaves

Source: https://mathoverflow.net/questions/123348 (asked by john, 1 March 2013).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, as asked:

> Suppose `i : Y ⊂ X` is a closed subvariety of a variety `X`. Suppose there is an exact
> sequence of coherent sheaves on `X`: `0 → A → B → i_* C → 0`. Suppose `C` is locally free
> on `Y`. Pulling the above exact sequence on `Y`, does it still remain left exact? I want to
> check whether `Tor^1(i^{-1} i_* C, O_Y)` is zero or not. [...] Is this correct?

Pulling back is right exact, so the question asks whether `i^* A → i^* B` is still injective.

How the notions are read. This statement uses the affine (module) model:

* `X = Spec R` is an affine variety over an algebraically closed field `k`. So `R` is a
  finitely generated `k`-algebra and an integral domain.
* `Y = V(I) = Spec (R ⧸ I)` is a closed subvariety. So `I` is a prime ideal of `R`.
* Coherent sheaves on `X` are finitely generated `R`-modules (`A`, `B`). The sheaf `i_* C` is a
  finitely generated `R ⧸ I`-module `C`, viewed as an `R`-module by restriction of scalars
  (`IsScalarTower R (R ⧸ I) C`).
* `C` is locally free on `Y`. Over the noetherian ring `R ⧸ I`, a finitely generated module is
  locally free exactly when it is projective (`Module.Projective (R ⧸ I) C`).
* The exact sequence `0 → A → B → i_* C → 0` is `f : A → B` injective, `Function.Exact f g`
  and `g : B → C` surjective.
* The pullback `i^* M` is `M ⊗[R] (R ⧸ I)`, so `i^* A → i^* B` is `f.rTensor (R ⧸ I)`.

Why the affine model is enough. Whether a map of sheaves is injective is a local question.
Coherence and local freeness are preserved when we restrict to an open subset, and every
variety is covered by affine open subvarieties. So the general sheaf question has the same
answer as this statement. In particular, an affine counterexample answers the question.

`main` states the claim that the question proposes: the pulled-back sequence stays left exact.
-/

namespace OMA.S_mo_123348

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (R : Type) [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    (I : Ideal R) [I.IsPrime]
    (A B C : Type)
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module (R ⧸ I) C] [IsScalarTower R (R ⧸ I) C]
    [Module.Finite (R ⧸ I) C] [Module.Projective (R ⧸ I) C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C),
    Function.Injective f → Function.Exact f g → Function.Surjective g →
    Function.Injective (f.rTensor (R ⧸ I)) := by
  sorry

end OMA.S_mo_123348
