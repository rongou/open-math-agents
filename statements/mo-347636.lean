import Mathlib.CategoryTheory.Monad.Basic

/-!
# Well-pointed endofunctors with invertible $\sigma F$ extend to idempotent monads

Source: https://mathoverflow.net/questions/347636 (question body and comment 0 on the question).
Credit: @yhay81

In 1-category theory, a well-pointed endofunctor on a category $C$ is an endofunctor
$F : C \to C$ equipped with a natural transformation $\sigma : \mathrm{Id}_C \to F$ such that
$\sigma F = F \sigma : F \to F^2$. Comment 0 remarks that $(F, \sigma)$ corresponds to an
idempotent monad precisely when $\sigma F = F \sigma$ is an isomorphism. Here we state that
every well-pointed endofunctor on a small category $C$ with $\sigma_{F(X)}$ an isomorphism for
all $X \in C$ extends to a monad $M$ on $C$ with underlying endofunctor $F$, unit $\sigma$,
and invertible multiplication $\mu$ (i.e., an idempotent monad).

Not stated here: the $\infty$-category generalization, the rectification hypothesis, and the
Smith ideals discussion in the answer.
-/

namespace OMA.S_mo_347636

theorem main :
    ∀ (C : Type) [CategoryTheory.SmallCategory C]
      (F : CategoryTheory.Functor C C)
      (σ : CategoryTheory.NatTrans (CategoryTheory.Functor.id C) F),
      (∀ X : C, σ.app (F.obj X) = F.map (σ.app X)) →
      (∀ X : C, CategoryTheory.IsIso (σ.app (F.obj X))) →
      ∃ (M : CategoryTheory.Monad C) (hF : M.toFunctor = F),
        (hF ▸ M.η = σ) ∧ CategoryTheory.IsIso M.μ := by
  sorry

end OMA.S_mo_347636
