import OMAStatements.S_mo_488756
import Mathlib

open OMA.S_mo_488756 in
theorem OMA.solution : type_of% @OMA.S_mo_488756.main := by
  intro α β _ _ w _ s a n h
  have k : ∀ t, Fragmented w t → ∀ s ⊆ t, Fragmented w s := by
    intro t u
    induction u with
    | empty => intro s p; exact Finset.subset_empty.1 p ▸ .empty
    | @delete t v d _ ih =>
      intro s p
      by_cases q : v ∈ s
      · have y := Finset.erase_subset_erase v p
        exact .delete ⟨q, fun x i a j b l => d.2 x (y i) a (y j) b (y l)⟩ (ih _ y)
      · exact ih s (Finset.subset_erase.2 ⟨p, q⟩)
  exact n (k _ h s (Finset.subset_insert a s))
