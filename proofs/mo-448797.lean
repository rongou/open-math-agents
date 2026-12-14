import OMAStatements.S_mo_448797

open OMA.S_mo_448797

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448797.main) := by
  intro h
  let α := ![0, 1, -1, 0]
  let β := ![(1 : ℤ), 0, 1, 0]
  have hα : α ∈ positiveRoots :=
    ⟨⟨1, 2, by decide, 1, -1, Or.inl rfl, Or.inr rfl, by
        funext i; fin_cases i <;> simp +decide [α]⟩,
     ⟨![0, 1, 0, 0], by
        funext i; fin_cases i <;> simp [α, simpleRoot, Fin.sum_univ_four]⟩⟩
  have hβ : β ∈ positiveRoots :=
    ⟨⟨0, 2, by decide, 1, 1, Or.inl rfl, Or.inl rfl, by
        funext i; fin_cases i <;> simp +decide [β]⟩,
     ⟨![1, 1, 1, 1], by
        funext i; fin_cases i <;> simp [β, simpleRoot, Fin.sum_univ_four]⟩⟩
  exact (h α hα β hβ (by dsimp [pairing, α, β]; rw [Fin.sum_univ_four]; decide)).1
    ⟨![1, 0, 1, 1], by
      funext i; fin_cases i <;> simp [α, β, simpleRoot, Fin.sum_univ_four]⟩

