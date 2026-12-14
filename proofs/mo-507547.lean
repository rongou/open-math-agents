import OMAStatements.S_mo_507547
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507547.main := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (refine ⟨190, ?_⟩; norm_num; done) | (refine ⟨395, ?_⟩; norm_num; done) | (refine ⟨430, ?_⟩; norm_num; done)
      | (refine ⟨878, ?_⟩; norm_num; done) | (refine ⟨421, ?_⟩; norm_num; done) | (refine ⟨454, ?_⟩; norm_num; done)
      | (refine ⟨890, ?_⟩; norm_num; done) | (refine ⟨571, ?_⟩; norm_num; done) | (refine ⟨955, ?_⟩; norm_num; done)
      | (refine ⟨970, ?_⟩; norm_num; done)
  · intro A hA
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    obtain ⟨r, hr⟩ := hA a ha.1 b hb.1 hab
    nlinarith [mul_self_nonneg r, ha.2, hb.2]
