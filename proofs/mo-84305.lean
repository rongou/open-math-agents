import OMAStatements.S_mo_84305

open OMA.S_mo_84305

theorem OMA.solution : type_of% @OMA.S_mo_84305.main := by
  intro V _ _ E
  have hadj : ∀ a b, (weakGraph E).Adj a b ↔ a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E) :=
    fun a b => SimpleGraph.fromRel_adj _ _ _
  have key : ∀ P : Setoid V, (∀ e ∈ E, P e.1 e.2) ↔ partition E ≤ P := by
    intro P
    constructor
    · intro h
      rw [Setoid.le_def]
      intro x y hxy
      have hr : (weakGraph E).Reachable x y := hxy
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      clear hxy
      induction hr with
      | refl => exact P.refl' x
      | tail _ hbc ih =>
        rcases (hadj _ _).1 hbc with ⟨_, h1 | h1⟩
        · exact P.trans' ih (h _ h1)
        · exact P.trans' ih (P.symm' (h _ h1))
    · intro h e he
      obtain ⟨a, b⟩ := e
      apply Setoid.le_def.1 h
      show (weakGraph E).Reachable a b
      by_cases hne : a = b
      · subst hne
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((hadj _ _).2 ⟨hne, Or.inl he⟩)
  have hin : ∀ (P : Setoid V) [DecidableRel P.r], inside E P = E.card ↔ ∀ e ∈ E, P e.1 e.2 := by
    intro P _
    exact Finset.card_filter_eq_iff
  have hout : ∀ (P : Setoid V) [DecidableRel P.r], outside E P = 0 ↔ ∀ e ∈ E, P e.1 e.2 := by
    intro P _
    unfold outside
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [not_not]
  have hall : ∀ e ∈ E, partition E e.1 e.2 := (key _).2 le_rfl
  refine ⟨(hin _).2 hall, (hout _).2 hall, ?_⟩
  intro P _
  rw [hin, hout, and_self, key]
