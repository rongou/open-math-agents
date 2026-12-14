import Mathlib

/-!
# No injection on P(X) with pairwise intersections of size at most 1

Question URL: https://mathoverflow.net/questions/284782
Answer URL: https://mathoverflow.net/a/292526

For an infinite set `X`, there is no injective map `f : Set X → Set X` such that
`f a ∩ f b` has cardinality at most 1 (i.e., is a subsingleton) for all distinct
`a, b : Set X`.
-/

namespace OMA.S_mo_284782

theorem main :
    ¬ ∃ (X : Type) (_ : Infinite X) (f : Set X → Set X),
      Function.Injective f ∧
        ∀ a b : Set X, a ≠ b → (f a ∩ f b).Subsingleton := by
  sorry

end OMA.S_mo_284782
