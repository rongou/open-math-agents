import Mathlib

/-!
# Canonical functions on κ and canonical stationary sets

MathOverflow question by Clement Yung
https://mathoverflow.net/questions/428942

In the successor step of Jech’s proof of Theorem 3.8, for every
κ ≤ ν < κ⁺ there is a club C in κ such that every member of M_ν ∩ C
is a regular cardinal, viewed as its initial ordinal.

The question asks about the last paragraph proving (3.13). The preceding
paragraph of the paper starts by taking κ ≤ ν < κ⁺. The standing assumption
of Section 2 is that κ is uncountable and regular. The question spells out
almost all in terms of the club C. Regular cardinal here includes ℵ₀,
as in the paper’s enumeration of regular cardinals in Section 3.
Jech’s paper is at https://drive.google.com/file/d/1VdcZ17N5uh7Vo4FnbkvQI-OiZf_lXq9n/view

The sets M_ν are given by (3.5). They start with the nonzero limit ordinals
and take traces at successors. The introduction restricts reflection to
ordinals of uncountable cofinality. At limits we take representatives of
the Boolean infimum described in Section 2, using ordinary intersections
below κ, the identity indexing at κ, and a diagonal intersection indexed
by an injection into κ at larger limits. The recursion includes thin stages.
All stages used here have indices below κ⁺, so each required injection exists.

Lean checks confirmed the zero and successor equations, the diagonal
equation at κ, and the emptiness of M₁ for κ = ω₁. For κ = ω₂, the
first trace agrees with the cofinality ω₁ set from Yung’s comment.
A club obtained from a continuous cofinal sequence of length ω₁ in an
ordinal below ω₂ of cofinality ω₁ avoids that set by taking limit points.
Thus M₂ is empty, as is M_κ by the diagonal intersection. The ω₂ check
uses ordinal cofinalities.

Not stated here: identity (3.13) itself, which provides the context for
the quoted regularity assertion.
-/

namespace OMA.S_mo_428942

open Cardinal Order Set

universe u

/-- Jech’s trace on the ordinals below κ. -/
def trace (κ : Cardinal.{u}) (S : Set (Iio κ.ord)) : Set (Iio κ.ord) :=
  {α | ℵ₀ < α.val.cof ∧
    IsStationary {β : Iio α.val |
      Set.inclusion (Iio_subset_Iio (show α.val ≤ κ.ord from le_of_lt α.property)) β ∈ S}}

/-- The infimum at a limit stage, represented by an intersection below κ
and a diagonal intersection at and above κ. -/
noncomputable def limitStage (κ : Cardinal.{u}) (η : Ordinal.{u})
    (previous : ∀ β < η, Set (Iio κ.ord)) : Set (Iio κ.ord) := by
  classical
  exact {α | IsSuccLimit α.val} ∩ (
    if η < κ.ord then
      {α | ∀ β (h : β < η), α ∈ previous β h}
    else if η = κ.ord then
      {α | ∀ β (h : β < η), β < α.val → α ∈ previous β h}
    else if h : Nonempty (Iio η ↪ Iio κ.ord) then
      {α | ∀ β : Iio η, Classical.choice h β < α → α ∈ previous β.val β.property}
    else ∅)

/-- Representatives of the iterated traces M_ν in (3.5). -/
noncomputable def mahloStage (κ : Cardinal.{u}) (ν : Ordinal.{u}) : Set (Iio κ.ord) :=
  Ordinal.limitRecOn (motive := fun _ => Set (Iio κ.ord)) ν
    {α | IsSuccLimit α.val}
    (fun _ S => trace κ S)
    (fun η _ previous => limitStage κ η previous)

theorem main :
    ∀ (κ : Cardinal.{u}), κ.IsRegular → ℵ₀ < κ →
      ∀ (ν : Ordinal.{u}), κ.ord ≤ ν → ν < (succ κ).ord →
        ∃ C : Set (Iio κ.ord), IsClub C ∧
          ∀ α ∈ mahloStage κ ν ∩ C, α.val = α.val.card.ord ∧ α.val.card.IsRegular := by
  sorry

end OMA.S_mo_428942
