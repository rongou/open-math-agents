import OMAStatements.S_mo_350082

open OMA.S_mo_350082 in
theorem mem_cand (n : ℕ) : ∀ k (l : List (Fin n)), l ∈ candidates n k ↔ l.length = k := by
  intro k
  induction k with
  | zero => intro l; simp [candidates]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [candidates]
    | cons a t => simp [candidates, ih]

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target tours l
  simp only [tours, List.mem_filter, List.mem_flatMap, List.mem_range, mem_cand, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨l.length, ?_, rfl⟩, h⟩
    have h1 := h.2.1.length_le_card
    simp at h1
    omega
