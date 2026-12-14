import OMAStatements.S_mo_234889

open OMA.S_mo_234889

theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  intro P _
  have h₀ : delta P = colSum P 0 - rowSum P 0 := by
    unfold delta colSum rowSum
    ring
  have h₁ : delta P = rowSum P 1 - colSum P 1 := by
    unfold delta colSum rowSum
    ring
  exact ⟨h₀, h₁, by rw [← h₀, ← h₁, min_self]⟩
