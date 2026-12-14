import OMAStatements.S_mo_366586

theorem OMA.solution : type_of% @OMA.S_mo_366586.main := by
  intro HX HN HQ _ _ _ α β δ hαβ hβδ hδα hQ0
  have hpart1 : ∀ i, 2 ≤ i → Function.Bijective (α i) := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hi1 : 1 ≤ m + 1 := by omega
    have hQm : Subsingleton (HQ m) := hQ0 m hm1
    have hQi : Subsingleton (HQ (m + 1)) := hQ0 (m + 1) hi1
    constructor
    · rw [← AddMonoidHom.ker_eq_bot_iff]
      rw [← hδα m]
      ext x
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨q, rfl⟩
        rw [Subsingleton.elim q 0, map_zero]
      · rintro rfl
        exact ⟨0, map_zero _⟩
    · intro y
      have hy : y ∈ (β (m + 1)).ker := by
        rw [AddMonoidHom.mem_ker]
        exact Subsingleton.elim _ _
      rw [← hαβ (m + 1)] at hy
      exact hy
  have hpart2 : Function.Surjective (α 0) →
      Function.Injective (δ 0) ∧ Function.Surjective (α 1) ∧ (α 1).ker = (δ 0).range := by
    intro hsurj0
    have hβ0_zero : ∀ y : HN 0, β 0 y = 0 := by
      intro y
      rcases hsurj0 y with ⟨x, rfl⟩
      have hx : α 0 x ∈ (α 0).range := ⟨x, rfl⟩
      rw [hαβ 0, AddMonoidHom.mem_ker] at hx
      exact hx
    refine ⟨?_, ?_, (hδα 0).symm⟩
    · rw [← AddMonoidHom.ker_eq_bot_iff, ← hβδ 0]
      ext q
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨y, rfl⟩
        exact hβ0_zero y
      · rintro rfl
        exact ⟨0, map_zero _⟩
    · intro y
      have hQ1 : Subsingleton (HQ 1) := hQ0 1 le_rfl
      have hy : y ∈ (β 1).ker := by
        rw [AddMonoidHom.mem_ker]
        exact Subsingleton.elim _ _
      rw [← hαβ 1] at hy
      exact hy
  refine ⟨hpart1, hpart2, ?_⟩
  intro hsurj0 hSubN1 hNontrivQ0
  obtain ⟨hinjδ0, _, hker1⟩ := hpart2 hsurj0
  have hsurjδ0 : Function.Surjective (δ 0) := by
    intro x
    have hx : x ∈ (α 1).ker := by
      rw [AddMonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    rw [hker1] at hx
    exact hx
  refine ⟨⟨hinjδ0, hsurjδ0⟩, ?_⟩
  intro hinjα1
  obtain ⟨q₁, q₂, hqne⟩ := hNontrivQ0
  have hδne : δ 0 q₁ ≠ δ 0 q₂ := fun h => hqne (hinjδ0 h)
  have hαeq : α 1 (δ 0 q₁) = α 1 (δ 0 q₂) := Subsingleton.elim _ _
  exact hδne (hinjα1 hαeq)
