import Mathlib.Logic.Equiv.Defs

/-!
# Is there a general way to translate well-founded and non-well founded models of theories?

Source: https://mathoverflow.net/questions/492844
Credit: @yhay81

The question asks about translating between well-founded and non-well-founded models
of set theory. Joel David Hamkins's Comments [1] and [0] point out a sharp rigidity
obstruction: well-founded extensional models are rigid (their only automorphism is
the identity), whereas non-well-founded extensional models — such as one with two
distinct Quine atoms `a = {a}` and `b = {b}` — admit nontrivial automorphisms
swapping the Quine atoms.

We formalize both halves of this dichotomy:
1. **Well-founded extensional rigidity**: for any type `M` with a well-founded,
   extensional membership relation `r : M → M → Prop`, every `r`-automorphism
   `f : M ≃ M` is the identity (`∀ x, f x = x`).
2. **Non-well-founded Quine-atom counterexample**: there exists an extensional
   structure `(M, r)` (with two distinct Quine atoms `a, b` satisfying
   `∀ z, r z a ↔ z = a` and `∀ z, r z b ↔ z = b`) that admits a nontrivial
   `r`-automorphism swapping `a` and `b`.
-/

namespace OMA.S_mo_492844

theorem main :
    (∀ (M : Type) (r : M → M → Prop),
        WellFounded r →
        (∀ x y : M, (∀ z : M, r z x ↔ r z y) → x = y) →
        ∀ f : M ≃ M, (∀ x y : M, r (f x) (f y) ↔ r x y) →
        ∀ x : M, f x = x) ∧
    (∃ (M : Type) (r : M → M → Prop),
        (∀ x y : M, (∀ z : M, r z x ↔ r z y) → x = y) ∧
        ¬ WellFounded r ∧
        ∃ (f : M ≃ M), (∀ x y : M, r (f x) (f y) ↔ r x y) ∧ ∃ x : M, f x ≠ x) := by
  sorry

end OMA.S_mo_492844
