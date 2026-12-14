import Mathlib

/-!
# Variety of locally residually nilpotent groups

Source: https://mathoverflow.net/questions/287867
Credit: @meat-daemon-404

Does there exist a variety of groups in which all finitely generated groups are residually
nilpotent, and which contains some finitely generated group that is not nilpotent?
That is, can a variety be locally residually nilpotent but not locally nilpotent?
-/

namespace OMA.S_mo_287867

/-- A group `G` satisfies a set of group laws `W ⊆ FreeGroup ℕ` (i.e. belongs to the
variety defined by `W`) if every word in `W` evaluates to `1` under every assignment
`ℕ → G`. -/
def SatisfiesLaws (W : Set (FreeGroup ℕ)) (G : Type) [Group G] : Prop :=
  ∀ w ∈ W, ∀ φ : ℕ → G, FreeGroup.lift φ w = 1

/-- A group `G` is residually nilpotent if for every non-identity element `g ∈ G` there
exists a normal subgroup `N ⊴ G` with `G ⧸ N` nilpotent and `g ∉ N`. -/
def IsResiduallyNilpotent (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), Group.IsNilpotent (G ⧸ N) ∧ g ∉ N

theorem main :
    ∃ W : Set (FreeGroup ℕ),
      (∀ (G : Type) [Group G], SatisfiesLaws W G → Group.FG G → IsResiduallyNilpotent G) ∧
      (∃ (G : Type) (_ : Group G), SatisfiesLaws W G ∧ Group.FG G ∧ ¬ Group.IsNilpotent G) := by
  sorry

end OMA.S_mo_287867
