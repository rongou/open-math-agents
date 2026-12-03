import Mathlib

/-!
# Two definitions of complete reducibility of a group representation

Source: https://mathoverflow.net/questions/428193
Credit: MathOverflow question 428193 ("Two equivalent definitions of semisimplicity of group
representations, proof by Zorn's lemma, a “counterexample” from the Fourier transform theory").

The question considers a representation `A : G → GL(𝕍)` of a group `G` on a complex vector space
`𝕍` and two definitions of (algebraic) complete reducibility:

* DEFINITION 1: `A` splits into a (finite or infinite) direct sum of irreducibles;
* DEFINITION 2: every subrepresentation has a complementary subrepresentation.

The asker states that in algebra the two definitions are equivalent, cites a proof of
DEF 1 ⟹ DEF 2, and proposes a Zorn's lemma proof of the converse "THEOREM: DEF 2 ⟹ DEF 1",
asking whether it is correct in view of an apparent counterexample (the translation action of
`ℝ` on `L²(ℝ)`, where only closed invariant subspaces are considered).

Formalization notes:
* A representation is Mathlib's `Representation ℂ G V` (a monoid hom `G →* (V →ₗ[ℂ] V)`), for
  an arbitrary group `G` and an arbitrary complex vector space `V` (no topology: the algebraic
  setting the asker's theorem is about).
* A subrepresentation is a `ℂ`-subspace `W` with `ρ g w ∈ W` for all `g` and `w ∈ W`
  (`IsInvariant` below). It is irreducible when it is nonzero and its only invariant subspaces
  are `⊥` and itself.
* DEFINITION 1 is: there is a family `W : ι → Submodule ℂ V` of irreducible subrepresentations
  with `V` the internal direct sum of the `W i` (`DirectSum.IsInternal W`); the index type is
  arbitrary (possibly empty or infinite).
* DEFINITION 2 is: for every subrepresentation `U` there is a subrepresentation `U'` with
  `U ⊓ U' = ⊥` and `U ⊔ U' = ⊤` (`IsCompl U U'`).

`main` is the asserted equivalence DEF 1 ⟺ DEF 2 for every group and every complex
representation; in particular it contains the asker's THEOREM DEF 2 ⟹ DEF 1.
-/

namespace OMA.S_mo_428193

/-- `W` is a subrepresentation (an invariant subspace) of `ρ`. -/
def IsInvariant {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (W : Submodule ℂ V) : Prop :=
  ∀ g : G, ∀ w ∈ W, ρ g w ∈ W

/-- `W` is an irreducible subrepresentation of `ρ`: a nonzero invariant subspace whose only
invariant subspaces are `⊥` and `W`. -/
def IsIrreducibleSub {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (W : Submodule ℂ V) : Prop :=
  IsInvariant ρ W ∧ W ≠ ⊥ ∧ ∀ U : Submodule ℂ V, IsInvariant ρ U → U ≤ W → U = ⊥ ∨ U = W

/-- DEFINITION 1: `ρ` is a direct sum of irreducible subrepresentations. -/
def Def1 {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ (ι : Type) (_ : DecidableEq ι) (W : ι → Submodule ℂ V),
    (∀ i, IsIrreducibleSub ρ (W i)) ∧ DirectSum.IsInternal W

/-- DEFINITION 2: every subrepresentation of `ρ` has a complementary subrepresentation. -/
def Def2 {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ U : Submodule ℂ V, IsInvariant ρ U → ∃ U' : Submodule ℂ V, IsInvariant ρ U' ∧ IsCompl U U'

/-- MathOverflow 428193: for every group `G` and every representation of `G` on a complex vector
space, the two definitions of complete reducibility are equivalent (in particular the asker's
THEOREM DEF 2 ⟹ DEF 1 holds). -/
theorem main : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V), Def1 ρ ↔ Def2 ρ := by
  sorry

end OMA.S_mo_428193
