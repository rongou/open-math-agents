import OMAStatements.S_mo_324223

open OMA.S_mo_324223

private theorem root_neighbor {V : Type} (G : SimpleGraph V) (x : Vertex G) :
    arc G none x ↔ ∃ u : V, x = some (Sum.inl u) := by
  rcases x with _ | (u | p) <;> simp [arc]

private theorem adj_incidence {V : Type} (G : SimpleGraph V) (u v : V) :
    G.Adj u v ↔ u ≠ v ∧ ∃ x : Vertex G,
      arc G (some (Sum.inl u)) x ∧ arc G (some (Sum.inl v)) x := by
  constructor
  · intro h
    exact ⟨h.ne, some (Sum.inr ⟨(u,v), h⟩), Or.inl rfl, Or.inr rfl⟩
  · rintro ⟨hne, x, hu, hv⟩
    rcases x with _ | (w | p)
    · exact False.elim hu
    · exact False.elim hu
    · change u = p.val.1 ∨ u = p.val.2 at hu
      change v = p.val.1 ∨ v = p.val.2 at hv
      rcases hu with h₁ | h₁ <;> rcases hv with h₂ | h₂
      · exact False.elim (hne (h₁.trans h₂.symm))
      · rw [h₁, h₂]
        exact p.property
      · rw [h₁, h₂]
        exact p.property.symm
      · exact False.elim (hne (h₁.trans h₂.symm))

theorem OMA.solution : type_of% @OMA.S_mo_324223.main := by
  constructor
  · intro V _ G _
    refine ⟨?_, ?_, ?_⟩
    · intro x y h
      rcases x with _ | (u | p) <;> rcases y with _ | (v | q) <;>
        simp [arc, level] at h ⊢
    · intro x
      rcases x with _ | (u | p)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl trivial)
      · exact Or.inr (Or.inr ⟨some (Sum.inl p.val.1), trivial, Or.inl rfl⟩)
    · rw [Fintype.card_option, Fintype.card_sum]
      have h := Fintype.card_subtype_le (fun p : V × V => G.Adj p.1 p.2)
      rw [Fintype.card_prod, ← pow_two] at h
      omega
  · intro V W G H
    constructor
    · rintro ⟨f⟩
      let ep := (f.toEquiv.prodCongr f.toEquiv).subtypeEquiv
        (p := fun p : V × V => G.Adj p.1 p.2)
        (q := fun p : W × W => H.Adj p.1 p.2)
        (fun p => f.map_rel_iff.symm)
      let e := Equiv.optionCongr (Equiv.sumCongr f.toEquiv ep)
      refine ⟨e, rfl, ?_⟩
      intro x y
      rcases x with _ | (u | p) <;> rcases y with _ | (v | q) <;>
        simp [e, ep, Equiv.optionCongr, Equiv.sumCongr, arc]
      change u = q.val.1 ∨ u = q.val.2 ↔
        f.toEquiv u = f.toEquiv q.val.1 ∨ f.toEquiv u = f.toEquiv q.val.2
      simp
    · rintro ⟨e, he, ha⟩
      classical
      have hf₀ (u : V) : ∃ w : W, e (some (Sum.inl u)) = some (Sum.inl w) := by
        apply (root_neighbor H _).mp
        rw [← he]
        exact (ha _ _).mp trivial
      choose f hf using hf₀
      have hfi : Function.Injective f := by
        intro u v huv
        have h := e.injective ((hf u).trans ((congrArg (fun w : W =>
          (some (Sum.inl w) : Vertex H)) huv).trans (hf v).symm))
        simpa using h
      have hfs : Function.Surjective f := by
        intro w
        let x := e.symm (some (Sum.inl w))
        have hx : e x = some (Sum.inl w) := e.apply_symm_apply _
        have hr : arc G none x := (ha _ _).mpr (by rw [he, hx]; trivial)
        obtain ⟨u, hu⟩ := (root_neighbor G x).mp hr
        refine ⟨u, ?_⟩
        have h := (hf u).symm.trans ((congrArg e hu).symm.trans hx)
        simpa using h
      let F := Equiv.ofBijective f ⟨hfi, hfs⟩
      refine ⟨{ toEquiv := F, map_rel_iff' := ?_ }⟩
      intro u v
      change H.Adj (f u) (f v) ↔ G.Adj u v
      rw [adj_incidence, adj_incidence]
      constructor
      · rintro ⟨hn, x, hu, hv⟩
        refine ⟨fun h => hn (congrArg f h), e.symm x, ?_, ?_⟩
        · apply (ha _ _).mpr
          rw [hf, e.apply_symm_apply]
          exact hu
        · apply (ha _ _).mpr
          rw [hf, e.apply_symm_apply]
          exact hv
      · rintro ⟨hn, x, hu, hv⟩
        refine ⟨fun h => hn (hfi h), e x, ?_, ?_⟩
        · simpa only [hf] using (ha _ _).mp hu
        · simpa only [hf] using (ha _ _).mp hv
