import OMAStatements.S_mo_472465

open OMA.S_mo_472465

theorem OMA.solution : type_of% @OMA.S_mo_472465.main := by
  intro I S _ _ _ _ A B m k hA hB
  constructor
  · rintro ⟨x, hx⟩
    choose i j hi hj using hx
    refine ⟨fun v => (i v.1 v.2, j v.1 v.2), fun c => (hi c).1, fun c => (hj c).1, fun p => ?_⟩
    dsimp only
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun v => ⟨x v.1, ?_⟩) (fun v w h => Subtype.ext (x.injective (congrArg Subtype.val h)))
    obtain ⟨⟨c, d⟩, hv⟩ := v
    subst hv
    exact Finset.mem_inter.2 ⟨(hi c).2 d, (hj c).2 d⟩
  · rintro ⟨cell, h1, h2, hcap⟩
    have f : ∀ p, {v // cell v = p} ↪ ↥(A p.1 ∩ B p.2) := fun p =>
      Classical.choice (Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_coe]; exact hcap p))
    have key : ∀ (p q : I × I) (hpq : p = q) (u : (c : Fin m) × Fin (k c))
        (hu : cell u = p) (hu' : cell u = q),
        ((f p ⟨u, hu⟩ : ↥(A p.1 ∩ B p.2)) : S) = ((f q ⟨u, hu'⟩ : ↥(A q.1 ∩ B q.2)) : S) := by
      intro p q hpq u hu hu'
      subst hpq
      rfl
    have hmem : ∀ v, ((f (cell v) ⟨v, rfl⟩ : ↥(A (cell v).1 ∩ B (cell v).2)) : S)
        ∈ A (cell v).1 ∩ B (cell v).2 := fun v => (f (cell v) ⟨v, rfl⟩).2
    have hinj : Function.Injective
        (fun v => ((f (cell v) ⟨v, rfl⟩ : ↥(A (cell v).1 ∩ B (cell v).2)) : S)) := by
      intro v w h
      simp only at h
      have hv := Finset.mem_inter.1 (hmem v)
      have hw := Finset.mem_inter.1 (hmem w)
      rw [h] at hv
      have e : cell v = cell w := by
        apply Prod.ext
        · by_contra hne
          exact Finset.disjoint_left.1 (hA hne) hv.1 hw.1
        · by_contra hne
          exact Finset.disjoint_left.1 (hB hne) hv.2 hw.2
      have h' := h.trans (key (cell w) (cell v) e.symm w rfl e.symm)
      have := (f (cell v)).injective (Subtype.ext h')
      exact congrArg Subtype.val this
    refine ⟨⟨_, hinj⟩, fun c => ⟨fun d => (cell ⟨c, d⟩).1, fun d => (cell ⟨c, d⟩).2,
      ⟨h1 c, fun d => (Finset.mem_inter.1 (hmem ⟨c, d⟩)).1⟩,
      ⟨h2 c, fun d => (Finset.mem_inter.1 (hmem ⟨c, d⟩)).2⟩⟩⟩
