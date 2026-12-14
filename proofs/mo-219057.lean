import OMAStatements.S_mo_219057

open OMA.S_mo_219057

theorem OMA.solution : type_of% @OMA.S_mo_219057.main := by
  intro n rows x
  induction rows with
  | nil => simp [scan]
  | cons row rows ih =>
    by_cases h : inHalfspace x row
    · have e : scan x (row :: rows) = ((scan x rows).1, (scan x rows).2 + 1) := by
        simp only [scan, if_pos h]
      rw [e]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        rw [ih.1]
        exact ⟨fun h2 => ⟨h, h2⟩, fun h2 => h2.2⟩
      · simp only [List.length_cons]
        exact Nat.succ_le_succ ih.2
    · have e : scan x (row :: rows) = (false, 1) := by
        simp only [scan, if_neg h]
      rw [e]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · intro h2
          exact absurd h2 Bool.false_ne_true
        · intro h2
          exact absurd h2.1 h
      · simp only [List.length_cons]
        omega
