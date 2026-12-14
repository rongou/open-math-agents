import OMAStatements.S_arxiv_2608_14910

open OMA.S_arxiv_2608_14910

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14910.main := by
  classical
  intro la mu h
  have hc : ∀ b ∈ (nuPlus la mu).cells \ (nuMinus la mu).cells,
      (b.1 + 1, b.2) ∉ nuPlus la mu ∧ (b.1, b.2 + 1) ∉ nuPlus la mu := by
    intro b hb
    obtain ⟨hp, hm⟩ := Finset.mem_sdiff.mp hb
    have hp' : b ∈ la ∧ b ∈ mu := YoungDiagram.mem_inf.mp hp
    constructor
    · intro hn
      apply hm
      apply YoungDiagram.mem_sup.mpr
      left
      exact Finset.mem_filter.mpr ⟨hp'.1, (YoungDiagram.mem_inf.mp hn).1⟩
    · intro hn
      apply hm
      apply YoungDiagram.mem_sup.mpr
      right
      exact Finset.mem_filter.mpr ⟨hp'.2, (YoungDiagram.mem_inf.mp hn).2⟩
  refine ⟨hc, ?_⟩
  let m := nuMinus la mu
  let p := nuPlus la mu
  let D := {S : Finset (ℕ × ℕ) // S ⊆ p.cells \ m.cells}
  have hmp : m.cells ⊆ p.cells := h
  have lower : ∀ S : D, IsLowerSet (↑(m.cells ∪ S.val) : Set (ℕ × ℕ)) := by
    intro S b a hab hb
    change b ∈ m.cells ∪ S.val at hb
    change a ∈ m.cells ∪ S.val
    rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.mem_union_left _ (m.isLowerSet hab hb)
    · by_cases he : a = b
      · exact Finset.mem_union_right _ (he ▸ hb)
      have bp := (Finset.mem_sdiff.mp (S.property hb)).1
      have ap : a ∈ p.cells := p.isLowerSet hab bp
      apply Finset.mem_union_left
      by_contra ha
      have ac := hc a (Finset.mem_sdiff.mpr ⟨ap, ha⟩)
      have h1 := hab.1
      have h2 := hab.2
      by_cases hlt : a.1 < b.1
      · apply ac.1
        exact p.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, h2⟩) bp
      · apply ac.2
        have hlt2 : a.2 < b.2 := by
          by_contra hn
          apply he
          exact Prod.ext (by omega) (by omega)
        exact p.isLowerSet (Prod.mk_le_mk.mpr ⟨h1, by omega⟩) bp
  let f : Set.Icc m p → D := fun x =>
    ⟨x.val.cells \ m.cells, Finset.sdiff_subset_sdiff x.property.2 (by rfl)⟩
  let g : D → Set.Icc m p := fun S =>
    ⟨⟨m.cells ∪ S.val, lower S⟩,
      ⟨Finset.subset_union_left, Finset.union_subset hmp (fun _ hb =>
        (Finset.mem_sdiff.mp (S.property hb)).1)⟩⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }⟩
  · intro x
    apply Subtype.ext
    apply YoungDiagram.ext
    change m.cells ∪ (x.val.cells \ m.cells) = x.val.cells
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset x.property.1
  · intro S
    apply Subtype.ext
    change (m.cells ∪ S.val) \ m.cells = S.val
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hb | hb, hn⟩
      · exact (hn hb).elim
      · exact hb
    · intro hb
      exact ⟨Or.inr hb, (Finset.mem_sdiff.mp (S.property hb)).2⟩
  · intro x y
    change x.val.cells \ m.cells ⊆ y.val.cells \ m.cells ↔ x.val.cells ⊆ y.val.cells
    constructor
    · intro hxy b hb
      by_cases hm : b ∈ m.cells
      · exact y.property.1 hm
      · exact (Finset.mem_sdiff.mp (hxy (Finset.mem_sdiff.mpr ⟨hb, hm⟩))).1
    · intro hxy
      exact Finset.sdiff_subset_sdiff hxy (by rfl)
