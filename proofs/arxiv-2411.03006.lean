import OMAStatements.S_arxiv_2411_03006
import Mathlib
open scoped Pointwise
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_03006.main := fun d P Q R _ _ _ hs c xR hxR hm hu => by
  subst hs
  obtain ⟨xP, hxP, xQ, hxQ, rfl⟩ := Set.mem_add.1 hxR
  have mP : IsMaxOn c P xP := fun z hz => by have : c (z + xQ) ≤ c (xP + xQ) := hm (Set.add_mem_add hz hxQ); simp at this ⊢; linarith
  have mQ : IsMaxOn c Q xQ := fun z hz => by have : c (xP + z) ≤ c (xP + xQ) := hm (Set.add_mem_add hxP hz); simp at this ⊢; linarith
  refine ⟨xP, hxP, xQ, hxQ, mP, mQ, fun z hz h => add_right_cancel (hu _ (Set.add_mem_add hz hxQ) fun w hw => ?_), fun z hz h => add_left_cancel (hu _ (Set.add_mem_add hxP hz) fun w hw => ?_), by abel⟩ <;>
  · have : c w ≤ c (xP + xQ) := hm hw
    first | have : c xP ≤ c z := h hxP | have : c xQ ≤ c z := h hxQ
    simp at *; linarith
