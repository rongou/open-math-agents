import OMAReductions.R_Erdos197_erdos_197_R1
import Mathlib

-- READY step Erdos197.erdos_197.R1.H1 | PR 76438 | by LB2 (claude-code, claude-opus-5-5)

open Finset

namespace LB2v197

theorem noAP (w : ℕ → ℕ) (hw : ∀ i j k : ℕ, i < j → j < k → w i + w k ≠ 2 * w j) :
    ¬ HasMonotoneAP w 3 := by
  rintro ⟨l, ⟨a, d, h⟩, hl⟩
  have hlen : l.length = 3 := by
    have := h.length
    simpa using this
  match l, hlen with
  | [i, j, k], _ =>
    simp at hl
    obtain ⟨⟨hij, hik⟩, hjk⟩ := hl
    rcases h with h | h
    all_goals
      simp [List.range_succ, List.map] at h
      obtain ⟨h1, h2, h3⟩ := h
      apply hw i j k hij hjk
      omega

theorem main_step : OMA.R_Erdos197_erdos_197_R1.H1 := by
  rintro ⟨u, v, hu, hv, hpart, hnu, hnv⟩
  refine ⟨Set.range u, Set.range v, ?_, ⟨Equiv.ofInjective u hu, noAP u hnu⟩,
    ⟨Equiv.ofInjective v hv, noAP v hnv⟩⟩
  · rw [isCompl_iff]
    constructor
    · rw [Set.disjoint_left]
      rintro x ⟨i, rfl⟩ ⟨j, hj⟩
      exact (hpart (u i)).1 ⟨i, rfl⟩ ⟨j, hj⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      by_cases hx : ∃ j, v j = x
      · exact Or.inr hx
      · exact Or.inl ((hpart x).2 hx)

end LB2v197

theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1.H1 :=
  LB2v197.main_step
