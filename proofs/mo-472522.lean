import OMAStatements.S_mo_472522

open OMA.S_mo_472522

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_472522.main := by
  intro X _ _ orbit Y hY hfix A B split
  have hT : ∀ y ∈ Y, Tendsto (fun t => orbit t y) (𝓝[≠] (0 : ℂ)) (𝓝 y) := by
    intro y hy
    refine tendsto_const_nhds.congr' ?_
    exact eventually_nhdsWithin_of_forall fun t ht => (hfix y hy t ht).symm
  have hmem : ∀ (C : Set Y) (a : Y), (a : X) ∈ plus orbit (Subtype.val '' C) ↔ a ∈ C := by
    intro C a
    constructor
    · rintro ⟨z, ⟨b, hb, rfl⟩, hz⟩
      have : (a : X) = b := tendsto_nhds_unique (hT a a.2) hz
      rwa [Subtype.ext this]
    · intro ha
      exact ⟨a, ⟨a, ha, rfl⟩, hT a a.2⟩
  have key : split ↔ A ∪ B = univ ∧ Disjoint A B := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · apply eq_univ_of_forall
        intro a
        have : (a : X) ∈ plus orbit Y := ⟨a, a.2, hT a a.2⟩
        rw [h1] at this
        rcases this with h | h
        · exact Or.inl ((hmem A a).1 h)
        · exact Or.inr ((hmem B a).1 h)
      · exact Set.disjoint_left.2 fun a ha hb =>
          Set.disjoint_left.1 h2 ((hmem A a).2 ha) ((hmem B a).2 hb)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · ext x
        constructor
        · rintro ⟨y, hy, hx⟩
          have : (⟨y, hy⟩ : Y) ∈ A ∪ B := by rw [h1]; exact mem_univ _
          rcases this with h | h
          · exact Or.inl ⟨y, ⟨⟨y, hy⟩, h, rfl⟩, hx⟩
          · exact Or.inr ⟨y, ⟨⟨y, hy⟩, h, rfl⟩, hx⟩
        · rintro (⟨y, ⟨a, _, rfl⟩, hx⟩ | ⟨y, ⟨a, _, rfl⟩, hx⟩)
          · exact ⟨a, a.2, hx⟩
          · exact ⟨a, a.2, hx⟩
      · refine Set.disjoint_left.2 ?_
        rintro x ⟨y1, ⟨a, ha, rfl⟩, hx1⟩ ⟨y2, ⟨b, hb, rfl⟩, hx2⟩
        have : a = b := Subtype.ext (tendsto_nhds_unique hx1 hx2)
        subst this
        exact Set.disjoint_left.1 h2 ha hb
  refine ⟨key, ?_⟩
  intro hA hB hAn hBn hs
  obtain ⟨h1, h2⟩ := key.1 hs
  haveI : ConnectedSpace Y := isConnected_iff_connectedSpace.1 hY
  have hc : Bᶜ = A := by
    ext a
    constructor
    · intro ha
      have : a ∈ A ∪ B := by rw [h1]; exact mem_univ _
      rcases this with h | h
      · exact h
      · exact absurd h ha
    · intro ha hb
      exact Set.disjoint_left.1 h2 ha hb
  have hclo : IsClopen A := ⟨hA, hc ▸ hB.isOpen_compl⟩
  rcases isClopen_iff.1 hclo with h | h
  · rw [h] at hAn
    exact not_nonempty_empty hAn
  · obtain ⟨b, hb⟩ := hBn
    have : b ∈ A := by rw [h]; exact mem_univ _
    exact Set.disjoint_left.1 h2 this hb
