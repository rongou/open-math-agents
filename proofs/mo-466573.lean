import OMAStatements.S_mo_466573

open OMA.S_mo_466573 in
/-- A *-isomorphism `φ` is an order isomorphism for the C*-order (Mathlib's
`StarRingEquivClass.instOrderIsoClass`), so it preserves positivity, self-adjointness,
monotonicity and least upper bounds; hence the normality of `ω` transfers to `ω ∘ φ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_466573.main := by
  intro N M _ _ _ _ _ _ _ _ φ ω hω
  obtain ⟨⟨hpos, h1⟩, hn⟩ := hω
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simpa using hpos _ (by simpa using OrderHomClass.mono φ hx)
  · simpa using h1
  · intro ι _ _ _ y a hsa hmono hlub
    have hsa' : ∀ i, IsSelfAdjoint (φ (y i)) := fun i => (hsa i).map φ
    have hmono' : Monotone fun i => φ (y i) := fun i j hij => OrderHomClass.mono φ (hmono hij)
    have hlub' : IsLUB (Set.range fun i => φ (y i)) (φ a) := by
      have e := (OrderIso.isLUB_image' (OrderIsoClass.toOrderIso φ)).2 hlub
      rw [← Set.range_comp] at e
      exact e
    have := hn ι (fun i => φ (y i)) (φ a) hsa' hmono' hlub'
    simpa using this

