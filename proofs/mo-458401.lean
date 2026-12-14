import OMAStatements.S_mo_458401
import Mathlib

open OMA.S_mo_458401

theorem OMA.solution : type_of% @OMA.S_mo_458401.main := by
  intro n _ G
  have every (p : Equiv.Perm (Fin n)) : p ∈ orders n :=
    mem_permsOfList_of_mem fun x _ => by simp
  refine ⟨by simp [orders, length_permsOfList], ?_, ?_, ?_⟩
  · exact Finset.disjoint_sdiff
  · intro e he
    by_cases hg : e ∈ G
    · exact Finset.mem_union_left _ hg
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hg⟩)
  · rintro H ⟨p, hp⟩
    let cost := fun q : Equiv.Perm (Fin n) => (tour q \ G).card
    have hs : (orders n).argmin cost ≠ none := by
      intro h
      have hn := List.argmin_eq_none.mp h
      have := every p
      simp [hn] at this
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hs
    have hbest : bestOrder G = q := by
      change ((orders n).argmin cost).getD 1 = q
      simp [hq]
    change cost (bestOrder G) ≤ H.card
    rw [hbest]
    exact (List.le_of_mem_argmin (every p) (by simp [hq])).trans (Finset.card_le_card fun e he => (Finset.mem_union.mp (hp (Finset.mem_sdiff.mp he).1)).resolve_left (Finset.mem_sdiff.mp he).2)

