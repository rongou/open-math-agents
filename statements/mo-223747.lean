import Mathlib

/-!
# Rank gradient in amalgamated free products

Source: https://mathoverflow.net/questions/223747
Credit: MathOverflow user Pablo

The question asks whether `A *_C B` has positive rank gradient when `A` and `B` are finitely
generated groups, `C` is a common finite subgroup, `[A : C] > 2`, and `[B : C] > 1`.

## Conventions

* The common subgroup is represented by injective group homomorphisms `fA : C →* A` and
  `fB : C →* B`. Thus the indices are the subgroup indices of their ranges.
* `Monoid.Coprod A B` is Mathlib's free product of groups. The amalgamated free product is its
  quotient by the normal closure of the relations identifying the two images of every `c : C`.
* `Subgroup.index` is the natural-number-valued index in Mathlib; it is `0` for infinite index.
  Since infinite index satisfies the cardinal inequalities in the source, each index hypothesis is
  written as a disjunction: either infinite index or the stated finite lower bound.
* For a finite-index subgroup `H`, `(d(H) - 1) / [G : H]` is evaluated as a real number, where
  `d(H)` is `Group.rank H`, the minimum number of generators. The rank-gradient definition uses
  the infimum of these ratios. Since rank is defined only for finitely generated groups, the
  indexing subtype explicitly contains a proof that `H` is finitely generated. For finite-index
  subgroups of a finitely generated group this is no additional restriction by Schreier's theorem.
-/

namespace OMA.S_mo_223747

/-- The relators identifying the two images of `C` in the free product `A * B`. -/
def amalgamationRelations {A B C : Type*} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : Set (Monoid.Coprod A B) :=
  Set.range fun c : C =>
    (Monoid.Coprod.inl (fA c) : Monoid.Coprod A B) *
      (Monoid.Coprod.inr (fB c) : Monoid.Coprod A B)⁻¹

/-- The amalgamated free product `A *_C B`, presented as a quotient of the free product. -/
def amalgamatedFreeProduct {A B C : Type*} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) :=
  Monoid.Coprod A B ⧸ Subgroup.normalClosure (amalgamationRelations fA fB)
deriving Group

/-- The rank gradient of a group, with subgroup ranks interpreted as real numbers. -/
noncomputable def rankGradient (G : Type*) [Group G] : ℝ :=
  sInf (Set.range fun H : {H : Subgroup G // H.FiniteIndex ∧ Group.FG H} =>
    letI := H.2.2
    (((Group.rank H.1 : ℝ) - 1) / (H.1.index : ℝ)))

/-- Positive rank gradient for every amalgamated free product satisfying the hypotheses of the
question. -/
def PositiveRankGradientAmalgamatedFreeProducts : Prop :=
  ∀ {A B C : Type*} [Group A] [Group B] [Group C]
    [Group.FG A] [Group.FG B] [Finite C]
    (fA : C →* A) (fB : C →* B),
    Function.Injective fA → Function.Injective fB →
      (fA.range.index = 0 ∨ 2 < fA.range.index) →
        (fB.range.index = 0 ∨ 1 < fB.range.index) →
          0 < rankGradient (amalgamatedFreeProduct fA fB)

/-- Does every such amalgamated free product `A *_C B` have positive rank gradient? -/
theorem main : PositiveRankGradientAmalgamatedFreeProducts := by
  sorry

end OMA.S_mo_223747
