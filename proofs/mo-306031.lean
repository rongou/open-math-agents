import OMAStatements.S_mo_306031
import Mathlib

namespace OMA.P_mo_306031

/-- A list of booleans that is fixed by negating every entry is empty. -/
theorem swap_fixed (l : List Bool) (h : l = l.map not) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [List.map_cons, List.cons.injEq] at h
    cases a <;> simp at h

end OMA.P_mo_306031

/-- No monad morphism from the bag monad to the list monad exists. The bag with the two
elements true and false is fixed by the swap of Bool, so by naturality its image is a list
fixed by negation, hence empty. Pushing forward along true to the singleton bag of true and
false to the empty bag, the image of a bag of two bags is empty as well; but its join is the
singleton bag of true, whose image is the one-element list by the unit law, contradicting the
multiplication law. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306031.main) := by
  rintro ⟨θ, hnat, hunit, hmul⟩
  let m : Multiset Bool := {true, false}
  have h1 : θ Bool m = [] := by
    apply OMA.P_mo_306031.swap_fixed
    rw [← hnat Bool Bool not m]
    congr 1
    simp [m]
    exact Multiset.cons_swap _ _ _
  let f : Bool → Multiset Bool := fun b => if b then {true} else 0
  have h2 : θ (Multiset Bool) (m.map f) = [] := by
    rw [hnat, h1]; rfl
  have h3 := hmul Bool (m.map f)
  rw [h2] at h3
  simp [m, f, hunit] at h3
