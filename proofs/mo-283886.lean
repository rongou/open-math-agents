import OMAStatements.S_mo_283886

open OMA.S_mo_283886

private def valid {n : ℕ} (S : Finset (Edge n)) (closed : Bool)
    (b : Fin n → ℕ) (k : ℕ) (f : Edge n → ℕ) : Prop :=
  (∀ e ∈ S, f e < k) ∧
  (∀ v : Fin n, ((S.filter (fun e => v ∈ e)).image f).card ≤ b v) ∧
  (∀ a b c d : Fin n, IsSequence closed a b c d →
    s(a,b) ∈ S → s(b,c) ∈ S → s(c,d) ∈ S →
    ¬ (f s(a,b) = f s(b,c) ∧ f s(b,c) = f s(c,d)))

private theorem palette {n : ℕ} (S C : Finset (Edge n)) (f : Edge n → ℕ)
    (k : ℕ) (v : Fin n) (h : C ⊆ S)
    (hc : ∀ e ∈ S, e ∈ C ↔ f e = k) :
    ((S.filter (fun e => v ∈ e)).image f).card =
      (((S \ C).filter (fun e => v ∈ e)).image f).card + touch C v := by
  classical
  let T := ((S \ C).filter (fun e => v ∈ e)).image f
  have hk : k ∉ T := by
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
    rintro ⟨e, ⟨⟨he, hn⟩, _⟩, hf⟩
    exact hn ((hc e he).2 hf)
  unfold touch
  split
  · rename_i ht
    have heq : (S.filter (fun e => v ∈ e)).image f = insert k T := by
      ext x
      simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨e, ⟨he, hv⟩, rfl⟩
        by_cases hm : e ∈ C
        · exact Or.inl ((hc e he).1 hm)
        · exact Or.inr ⟨e, ⟨⟨he, hm⟩, hv⟩, rfl⟩
      · rintro (rfl | ⟨e, ⟨⟨he, _⟩, hv⟩, hf⟩)
        · obtain ⟨e, he, hv⟩ := ht
          exact ⟨e, ⟨h he, hv⟩, (hc e (h he)).1 he⟩
        · exact ⟨e, ⟨he, hv⟩, hf⟩
    rw [heq, Finset.card_insert_of_notMem hk]
  · rename_i ht
    have heq : (S.filter (fun e => v ∈ e)).image f = T := by
      ext x
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨e, ⟨he, hv⟩, hf⟩
        exact ⟨e, ⟨⟨he, fun hm => ht ⟨e, hm, hv⟩⟩, hv⟩, hf⟩
      · rintro ⟨e, ⟨⟨he, _⟩, hv⟩, hf⟩
        exact ⟨e, ⟨he, hv⟩, hf⟩
    simp [heq, T]

private theorem search_iff {n : ℕ} (closed : Bool) (k : ℕ)
    (S : Finset (Edge n)) (b : Fin n → ℕ) :
    search closed k S b = true ↔ ∃ f, valid S closed b k f := by
  classical
  induction k generalizing S b with
  | zero =>
    simp only [search, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, by simp [valid]⟩
    · rintro ⟨f,hf,_,_⟩
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact Nat.not_lt_zero _ (hf e he)
  | succ k ih =>
    simp only [search, decide_eq_true_eq, Finset.mem_powerset, ih]
    constructor
    · rintro ⟨C,hC,hgood,hbudget,f,hf,hlocal,hpath⟩
      let g : Edge n → ℕ := fun e => if e ∈ C then k else f e
      have hr : ∀ e ∈ S \ C, g e = f e := by
        intro e he
        simp [g, (Finset.mem_sdiff.mp he).2]
      have hc : ∀ e ∈ S, e ∈ C ↔ g e = k := by
        intro e he
        by_cases hm : e ∈ C
        · simp [g, hm]
        · have hh := hf e (Finset.mem_sdiff.mpr ⟨he, hm⟩)
          simp [g, hm, ne_of_lt hh]
      refine ⟨g, ?_, ?_, ?_⟩
      · intro e he
        by_cases hm : e ∈ C
        · simp [g, hm]
        · have hh := hf e (Finset.mem_sdiff.mpr ⟨he, hm⟩)
          simp [g, hm]; omega
      · intro v
        rw [palette S C g k v hC hc]
        have heq : ((S \ C).filter (fun e => v ∈ e)).image g =
            ((S \ C).filter (fun e => v ∈ e)).image f :=
          Finset.image_congr (fun e he => hr e (Finset.mem_filter.mp he).1)
        rw [heq]
        have h1 := hlocal v
        dsimp at h1
        have h2 := hbudget v
        omega
      · intro a b c d hs ha hb hd ⟨h1,h2⟩
        by_cases hm : s(a,b) ∈ C
        · exact hgood a b c d hs hm ((hc _ hb).2 (h1.symm.trans ((hc _ ha).1 hm)))
            ((hc _ hd).2 (h2.symm.trans (h1.symm.trans ((hc _ ha).1 hm))))
        · have hb' : s(b,c) ∉ C := fun hh => hm ((hc _ ha).2 (h1.trans ((hc _ hb).1 hh)))
          have hd' : s(c,d) ∉ C := fun hh => hb' ((hc _ hb).2 (h2.trans ((hc _ hd).1 hh)))
          have ra := Finset.mem_sdiff.mpr ⟨ha,hm⟩
          have rb := Finset.mem_sdiff.mpr ⟨hb,hb'⟩
          have rd := Finset.mem_sdiff.mpr ⟨hd,hd'⟩
          exact hpath a b c d hs ra rb rd ⟨by simpa only [hr _ ra, hr _ rb] using h1,
            by simpa only [hr _ rb, hr _ rd] using h2⟩
    · rintro ⟨f,hf,hlocal,hpath⟩
      let C := S.filter (fun e => f e = k)
      have hC : C ⊆ S := Finset.filter_subset _ _
      have hc : ∀ e ∈ S, e ∈ C ↔ f e = k := by
        intro e he
        simp [C, he]
      have hp := fun v => palette S C f k v hC hc
      refine ⟨C,hC,?_,?_,f,?_,?_,?_⟩
      · intro a b c d hs ha hb hd
        exact hpath a b c d hs (hC ha) (hC hb) (hC hd)
          ⟨((hc _ (hC ha)).1 ha).trans ((hc _ (hC hb)).1 hb).symm,
           ((hc _ (hC hb)).1 hb).trans ((hc _ (hC hd)).1 hd).symm⟩
      · intro v
        have h1 := hp v
        have h2 := hlocal v
        omega
      · intro e he
        obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
        have h1 := hf e he
        have h2 : f e ≠ k := fun h => hn ((hc e he).2 h)
        omega
      · intro v
        have h1 := hp v
        have h2 := hlocal v
        dsimp
        omega
      · intro a b c d hs ha hb hd
        exact hpath a b c d hs (Finset.mem_sdiff.mp ha).1
          (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hd).1

private theorem compress {n : ℕ} (G : Finset (Edge n)) (closed : Bool)
    (s k : ℕ) (f : Edge n → ℕ) (hf : Admissible G closed s k f) :
    ∃ j ≤ G.card, ∃ g, Admissible G closed s j g := by
  classical
  let T := G.image f
  let r : ℕ → ℕ := fun x => if h : x ∈ T then (T.equivFin ⟨x,h⟩).val else 0
  have hlt : ∀ x ∈ T, r x < T.card := by
    intro x hx
    simpa [r, hx] using (T.equivFin ⟨x,hx⟩).isLt
  have hinj : ∀ x ∈ T, ∀ y ∈ T, r x = r y → x = y := by
    intro x hx y hy h
    have h' : T.equivFin ⟨x,hx⟩ = T.equivFin ⟨y,hy⟩ := by
      apply Fin.ext
      simpa [r, hx, hy] using h
    exact congrArg Subtype.val (T.equivFin.injective h')
  have hm : ∀ e ∈ G, f e ∈ T := fun e he => Finset.mem_image_of_mem f he
  refine ⟨T.card,Finset.card_image_le,r ∘ f,?_,?_,?_⟩
  · exact fun e he => hlt _ (hm e he)
  · intro v
    rw [← Finset.image_image]
    exact Finset.card_image_le.trans (hf.2.1 v)
  · intro a b c d hs ha hb hd ⟨h1,h2⟩
    exact hf.2.2 a b c d hs ha hb hd
      ⟨hinj _ (hm _ ha) _ (hm _ hb) h1, hinj _ (hm _ hb) _ (hm _ hd) h2⟩

theorem OMA.solution : type_of% @OMA.S_mo_283886.main := by
  classical
  intro n G closed s _ _
  let T := candidates n G closed s
  have hm : ∀ k, k ∈ T ↔ k ≤ G.card ∧ ∃ f, Admissible G closed s k f := by
    intro k
    simp [T, candidates, search_iff, Nat.lt_succ_iff, valid, Admissible]
  have hex : (∃ k f, Admissible G closed s k f) → T.Nonempty := by
    rintro ⟨k,f,hf⟩
    obtain ⟨j,hj,g,hg⟩ := compress G closed s k f hf
    exact ⟨j,(hm j).2 ⟨hj,g,hg⟩⟩
  by_cases ht : T.Nonempty
  · have hmin := (hm _).1 (Finset.min'_mem T ht)
    have hsmall : ∀ j < T.min' ht, ¬ ∃ f, Admissible G closed s j f := by
      intro j hj h
      have hj' : j ∈ T := (hm j).2 ⟨by omega,h⟩
      exact (not_le_of_gt hj) (Finset.min'_le T j hj')
    have hsolve : solve n G closed s = some (T.min' ht) := by
      unfold solve
      exact dif_pos ht
    rw [hsolve]
    constructor
    · simp only [Option.some_ne_none, false_iff]
      exact fun h => h _ hmin.2
    · intro k
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hmin.2,hsmall⟩
      · rintro ⟨hk,hkmin⟩
        apply le_antisymm
        · by_contra hn
          exact hsmall k (by omega) hk
        · by_contra hn
          exact hkmin _ (by omega) hmin.2
  · have hn : ∀ k, ¬ ∃ f, Admissible G closed s k f := by
      intro k h
      exact ht (hex ⟨k,h⟩)
    have hsolve : solve n G closed s = none := by
      unfold solve
      exact dif_neg ht
    rw [hsolve]
    constructor
    · exact ⟨fun _ => hn, fun _ => rfl⟩
    · intro k
      constructor
      · intro h
        cases h
      · intro h
        exact (hn k h.1).elim
