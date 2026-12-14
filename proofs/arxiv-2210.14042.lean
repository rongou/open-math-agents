import OMAStatements.S_arxiv_2210_14042

open OMA.S_arxiv_2210_14042

/-- Sort the chains of a transitive forward relation by their maximum length
ending at each vertex. Any comparable pair gets different ranks. -/
private theorem q1 {n b : ℕ} (r : Fin n → Fin n → Prop)
    (forward : ∀ ⦃i j⦄, r i j → i < j)
    (trans : ∀ ⦃i j k⦄, r i j → r j k → r i k)
    (bounded : ¬ HasPattern (b + 1) r) :
    ∃ z3 : Fin n → Fin b, ∀ ⦃i j⦄, r i j → z3 i < z3 j := by
  classical
  let valid (i : Fin n) (t : Finset (Fin n)) : Prop :=
    (∀ x ∈ t, x = i ∨ r x i) ∧ (∀ x ∈ t, ∀ y ∈ t, x < y → r x y)
  have z6 (i : Fin n) :
      ∃ t, valid i t ∧ 0 < t.card ∧ ∀ u, valid i u → u.card ≤ t.card := by
    let z1 := (Finset.univ : Finset (Finset (Fin n))).filter (valid i)
    have z2 : ({i} : Finset (Fin n)) ∈ z1 := by
      simp [z1, valid]
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image z1 Finset.card ⟨{i}, z2⟩
    have z14 := hmax {i} z2
    simp only [Finset.card_singleton] at z14
    exact ⟨t, (Finset.mem_filter.mp ht).2, by omega,
      fun u hu => hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩
  choose t ht hpos hmax using z6
  have z7 (i : Fin n) : (t i).card ≤ b := by
    by_contra! h
    exact bounded ⟨t i, by omega, (ht i).2⟩
  let z3 (i : Fin n) : Fin b := ⟨(t i).card - 1, by have := hpos i; have := z7 i; omega⟩
  refine ⟨z3, ?_⟩
  intro i j z12
  have z0 : ∀ x ∈ t i, r x j := by
    intro x hx
    rcases (ht i).1 x hx with rfl | z15
    · exact z12
    · exact trans z15 z12
  have z10 : j ∉ t i := fun h => (lt_irrefl j) (forward (z0 j h))
  have z4 : valid j (insert j (t i)) := by
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (z0 x hx)
    · intro x hx y hy z8
      rcases Finset.mem_insert.mp hx with z11 | z13
      · subst x
        rcases Finset.mem_insert.mp hy with z11 | z9
        · subst y
          exact (lt_irrefl _ z8).elim
        · exact (lt_asymm z8 (forward (z0 y z9))).elim
      · rcases Finset.mem_insert.mp hy with z11 | z9
        · subst y
          exact z0 x z13
        · exact (ht i).2 x z13 y z9 z8
  have z5 := hmax j _ z4
  rw [Finset.card_insert_of_notMem z10] at z5
  change (t i).card - 1 < (t j).card - 1
  have z16 := hpos i
  have z17 := hpos j
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14042.main := by
  intro ℓ s w _ _ _ left right z11 z8 z7 z2
  classical
  by_contra! noPattern
  obtain ⟨z9, noStack, noWave⟩ := noPattern
  obtain ⟨z1, hLine⟩ := q1 (fun i j => right i < left j)
    (by intro i j h; exact z11.lt_iff_lt.mp ((z7 i).trans h))
    (by intro i j k h₁ h₂; exact h₁.trans ((z7 j).trans h₂)) z9
  obtain ⟨z0, hStack⟩ := q1 (fun i j => i < j ∧ right j < right i)
    (by intro i j h; exact h.1)
    (by intro i j k h₁ h₂; exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩) (by
      rintro ⟨t, ht, h⟩
      exact noStack ⟨t, ht, fun i hi j hj z6 => (h i hi j hj z6).2⟩)
  let z5 i := (z1 i, z0 i)
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (f := z5) (n := w)
    (fun _ _ => Finset.mem_univ _) (by simp)
  apply noWave
  refine ⟨Finset.univ.filter (fun i => z5 i = c), by omega, ?_⟩
  intro i hi j hj z6
  have z10 := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have z4 : z1 i = z1 j := congrArg Prod.fst z10
  have z3 : z0 i = z0 j := congrArg Prod.snd z10
  constructor
  · apply lt_of_le_of_ne _ (z2 j i)
    exact le_of_not_gt (fun h => (ne_of_lt (hLine h)) z4)
  · apply lt_of_le_of_ne _ (fun h => (ne_of_lt z6) (z8 h))
    exact le_of_not_gt (fun h => (ne_of_lt (hStack ⟨z6, h⟩)) z3)
