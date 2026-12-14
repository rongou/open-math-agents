import Mathlib

/-!
# Local freeness of F from the functor Dual_F (affine form)
Source: https://mathoverflow.net/questions/421756
For a coherent sheaf F on S, Dual_F sends T -> S to Hom_{O_T}(f^* F, O_T).
Over an affine base S = Spec A and affine T = Spec B, with F = M the finitely generated A-module,
this is B |-> Hom_A(M, B) on A-algebras B. The claim answers the asker's specific question
(characterise local freeness of F via Dual_F): for A noetherian and M finitely generated,
M is projective (equivalently locally free) if and only if this functor is representable
by a flat A-algebra R (i.e. by an affine scheme Spec R flat over Spec A),
via a bijection natural in B.
-/

namespace OMA.S_mo_421756

universe u

theorem main : ∀ (A : Type u) [CommRing A] [IsNoetherianRing A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
    Module.Projective A M ↔
      ∃ (R : Type u) (_ : CommRing R) (_ : Algebra A R), Module.Flat A R ∧
        ∃ φ : ∀ (B : Type u) (_ : CommRing B) (_ : Algebra A B), (M →ₗ[A] B) ≃ (R →ₐ[A] B),
          ∀ (B C : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : CommRing C) (_ : Algebra A C)
            (g : B →ₐ[A] C) (f : M →ₗ[A] B),
            φ C _ _ (g.toLinearMap ∘ₗ f) = g.comp (φ B _ _ f) := by
  sorry

end OMA.S_mo_421756
