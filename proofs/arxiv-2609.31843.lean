import OMAStatements.S_arxiv_2609_31843

open OMA.S_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps v
  induction steps generalizing σ with
  | nil => simp [evolve]
  | cons p ps ih =>
    rw [evolve, ih (applyInstruction σ p)]
    rcases p with ⟨x, instr⟩
    unfold applyInstruction
    cases instr <;>
      simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq, ne_eq, reduceCtorEq,
        not_false_eq_true, not_true_eq_false, true_and, and_true, false_and, and_false,
        ↓reduceIte, add_zero, sub_zero] <;>
      (try split_ifs <;> try omega) <;>
      (push_cast; ring)
