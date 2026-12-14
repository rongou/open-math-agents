import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3_H1_R1

/-! Adjoining the empty set preserves every element's occurrence family. -/

-- Step UnionClosed.union_closed.R1.H3.R3.H1.R1.H1
-- Credit: @AlexZander-666
-- Source: empty-set normalization in reductions/UnionClosed.union_closed.R1.H3.R3.H1.R1.lean
-- SPDX-License-Identifier: Apache-2.0

open Finset

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1.H1 := by
  classical
  intro h m A _ hclosed hsizes hthree hcount
  let B := insert (∅ : Finset (Fin m)) A
  have hsub : A ⊆ B := subset_insert _ _
  have hcard := card_le_card hsub
  have hfilter (i : Fin m) : B.filter (fun X ↦ i ∈ X) = A.filter (fun X ↦ i ∈ X) := by
    simp [B, filter_insert]
  have hclosedB : UnionClosed.IsUnionClosed B := by
    intro X hX Y hY
    rcases mem_insert.mp hX with rfl | hX
    · simpa using hY
    rcases mem_insert.mp hY with rfl | hY
    · simpa using hsub hX
    exact hsub (hclosed X hX Y hY)
  obtain ⟨T, hT, ht⟩ := hthree
  obtain ⟨i, hi⟩ := h m B (mem_insert_self _ _) hclosedB (by
    intro X hX
    rcases mem_insert.mp hX with rfl | hX
    · simp
    exact hsizes X hX) ⟨T, hsub hT, ht⟩ (by simpa only [hfilter] using hcount.trans_le hcard)
  rw [hfilter] at hi
  have hrat : (A.card : ℚ) ≤ 2 * (A.filter (fun X ↦ i ∈ X)).card := by
    exact_mod_cast hcard.trans hi
  exact ⟨i, by linarith⟩
