import OMAStatements.S_oeis_a151512
open Finset

-- j = 8, i = 7: one block of size at most 6 cannot cover 7 points, so A151512 7 6 = 0, while eqRel 7 1 = 1.
open OMA.S_oeis_a151512 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a151512.main) := fun h => by
  have e := h.1 8 7 (by norm_num) (by norm_num)
  have : A151512 7 6 = 0 := by
    simp only [A151512, A151359, card_eq_zero, filter_eq_empty_iff]
    rintro P - ⟨h1, h6⟩
    have := P.sum_card_parts
    have := sum_le_card_nsmul P.parts card 6 fun b hb => (h6 b hb).2
    simp_all
  have : 0 < eqRel 7 1 := card_pos.2 ⟨Finpartition.indiscrete univ_nonempty.ne_empty, by simp⟩
  simp_all
