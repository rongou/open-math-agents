import Mathlib

/-!
# A characterization of finite meet-semilattices

Source: https://arxiv.org/abs/1812.03714, Proposition (label `PropCaractMeetSemiLattice`) in the
subsection "The lattice property and interval structures" (Georges Neaime, "Interval Structures,
Hecke Algebras, and Krammer's Representations for the Complex Braid Groups B(e,e,n)", PhD
thesis)

Let `(S, ⪯)` be a finite poset. The proposition: `(S, ⪯)` is a meet-semilattice (`f ∧ g` exists
for all `f, g ∈ S`) if and only if for any `f, g ∈ S`, either `f ∨ g` exists, or `f` and `g` have
no common multiples (common upper bounds).

Conventions: `f ∧ g` exists means that `{f, g}` has a greatest lower bound (`IsGLB`), `f ∨ g`
exists means that `{f, g}` has a least upper bound (`IsLUB`), and "no common multiples" means
that the set of upper bounds of `{f, g}` is empty. The finite poset is any type with `Fintype`
and `PartialOrder`.

Credit: @yhay81

Not stated: the thesis' results on interval structures, Hecke algebras and Krammer's
representations.
-/

namespace OMA.S_arxiv_1812_03714

theorem main : ∀ (S : Type) [Fintype S] [PartialOrder S],
    (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
      (∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅) := by
  sorry

end OMA.S_arxiv_1812_03714
