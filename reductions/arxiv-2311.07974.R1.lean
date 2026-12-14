import OMAStatements.S_arxiv_2311_07974

/-!
# Reduction of arxiv-2311.07974 (equivariant Legendrian invariants of the knots 9_42 and 10_125)

The target has two independent parts, and the second part itself makes two different claims:

* H1: the maximal Thurston–Bennequin number of the strongly invertible 9_42 in the equivariant
  setting is attained and is strictly smaller than the ordinary maximal tb (both maxima exist).
* H2: every Legendrian mirror 10_125 with tb = -6 is Legendrian isotopic to its reversed mirror
  (an explicit sequence of Legendrian Reidemeister moves).
* H3: no such Legendrian knot is Legendrian isotopic to a strongly invertible one (an
  obstruction, proved by an equivariant invariant).

The main theorem assembles the three.
-/

namespace OMA.R_arxiv_2311_07974_R1

open OMA.S_arxiv_2311_07974
open scoped ContDiff

/-- The equivariant maximal tb of 9_42 exists and is strictly below the ordinary one. -/
def H1 : Prop :=
  ∃ equivariant usual : ℤ, IsGreatest equivariantTB942 equivariant ∧
    IsGreatest ordinaryTB942 usual ∧ equivariant < usual

/-- Legendrian mirror 10_125 knots with tb = -6 are isotopic to their reversed mirrors. -/
def H2 : Prop :=
  ∀ K : Curve, IsLegendrian K → IsMirror10125 K → HasTB K (-6) →
    LegendrianIsotopic K (reverseMirror K)

/-- Legendrian mirror 10_125 knots with tb = -6 are not Legendrian isotopic to any strongly
invertible Legendrian knot. -/
def H3 : Prop :=
  ∀ K : Curve, IsLegendrian K → IsMirror10125 K → HasTB K (-6) →
    ¬ ∃ J : Curve, IsStronglyInvertible J ∧ LegendrianIsotopic K J

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2311_07974.main := by
  intro h1 h2 h3
  exact ⟨h1, fun K hL hM hT => ⟨h2 K hL hM hT, h3 K hL hM hT⟩⟩

end OMA.R_arxiv_2311_07974_R1
