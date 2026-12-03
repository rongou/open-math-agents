import Mathlib

/-!
# Connected checkerboards from two partitions

Source: https://mathoverflow.net/questions/492094
Credit: @marcusbuffett
-/

namespace OMA.S_mo_492094

open Set

/-- For any connected vertical space, two dense vertical colors suffice when
the horizontal colors are preconnected, and one horizontal color contains
an accumulation point of the other. In particular the two colors need
not have interval or half-line geometry in the horizontal space. -/
theorem main :
    ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y]
      (A B : Set X) (C D : Set Y),
      A ∪ B = univ → Disjoint A B → C ∪ D = univ → Disjoint C D →
      A.Nonempty → IsPreconnected A → IsPreconnected B → (B ∩ closure A).Nonempty →
      Dense C → Dense D →
      IsConnected ((A ×ˢ C) ∪ (B ×ˢ D)) ∧ IsConnected ((A ×ˢ D) ∪ (B ×ˢ C)) := by
  sorry

end OMA.S_mo_492094
