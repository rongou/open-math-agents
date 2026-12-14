import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @denstu473

/-!
Classify the five medium lines through point 8 by the third point of one
specified line. The singleton points 16, 17, and 18 may be relabeled so that
the line through 0 and 6 has third point 13 or 16.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [0, 5], [2, 3, 5],
     [1], [1], [2], [3], [4], [4], [5], [5], [5]] :
    List (List (Fin 6)))[p.val]!).toFinset

private def col (M : Model) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true

private def Valid (M : Model) : Prop :=
  let A (p : Points) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (p : Points) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
  (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)

private def HasTriple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37,
    M (.inr (.inl b)) (.inl p) = true ∧
    M (.inr (.inl b)) (.inl q) = true ∧
    M (.inr (.inl b)) (.inl r) = true

private def ForcedNine (M : Model) : Prop :=
  HasTriple M 0 9 14 ∧ HasTriple M 5 9 10 ∧ HasTriple M 9 11 15

private def NoHeavyTriple (M : Model) : Prop :=
  ∀ b : Fin 37,
    (univ.filter fun p : Fin 10 =>
      M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2

private lemma count_equiv {α : Type} [Fintype α] (e : α ≃ α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun a => P (e a)).card = (univ.filter P).card := by
  classical
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (e.subtypeEquivOfSubtype (p := P))

private lemma relabel_model (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (r : Equiv.Perm (Fin 6)) (c : Equiv.Perm (Fin 19))
    (hsym : ∀ p a, r a ∈ D (c p) ↔ a ∈ D p) :
    let N : Model := fun l p => M (Equiv.sumCongr r (Equiv.refl _) l) (Equiv.sumCongr c (Equiv.refl _) p)
    Valid N ∧ (∀ p, col N p = D p) := by
  let er : Rows ≃ Rows := Equiv.sumCongr r (Equiv.refl _)
  let ec : Points ≃ Points := Equiv.sumCongr c (Equiv.refl _)
  let N : Model := fun l p => M (er l) (ec p)
  have hcol : ∀ p, col N p = D p := by
    intro p
    ext a
    simp only [col, mem_filter, mem_univ, true_and, N, er, ec, Equiv.sumCongr_apply, Sum.map_inl]
    have hcp : M (.inl (r a)) (.inl (c p)) = true ↔ r a ∈ D (c p) := by
      rw [← hc (c p)]
      simp [col]
    exact hcp.trans (hsym p a)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcol⟩
  · intro l
    change (univ.filter fun p => M (er l) (ec p) = true).card = 11
    rw [count_equiv ec (fun p => M (er l) p = true)]
    exact hv.1 (er l)
  · intro p
    change (univ.filter fun l => M (er l) (ec p) = true).card = 11
    rw [count_equiv er (fun l => M l (ec p) = true)]
    exact hv.2.1 (ec p)
  · intro l m hlm
    obtain ⟨p, hp, hu⟩ := hv.2.2.1 (er l) (er m) (fun h => hlm (er.injective h))
    refine ⟨ec.symm p, ?_, ?_⟩
    · change M (er l) (ec (ec.symm p)) = true ∧ M (er m) (ec (ec.symm p)) = true
      simpa using hp
    · intro q hq
      have heq : ec q = p := hu (ec q) hq
      simpa using congrArg ec.symm heq
  · intro p q hpq
    obtain ⟨l, hl, hu⟩ := hv.2.2.2.1 (ec p) (ec q) (fun h => hpq (ec.injective h))
    refine ⟨er.symm l, ?_, ?_⟩
    · change M (er (er.symm l)) (ec p) = true ∧ M (er (er.symm l)) (ec q) = true
      simpa using hl
    · intro m hm
      have heq : er m = l := hu (er m) hm
      simpa using congrArg er.symm heq
  · intro a
    change (univ.filter fun p : Fin 19 => M (.inl (r a)) (.inl (c p)) = true).card = 5
    rw [count_equiv c (fun p : Fin 19 => M (.inl (r a)) (.inl p) = true)]
    exact hv.2.2.2.2.1 (r a)
  · intro b
    change (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl (c p)) = true).card = 3
    rw [count_equiv c (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true)]
    exact hv.2.2.2.2.2.1 b
  · intro k
    change (univ.filter fun p : Fin 19 => M (.inr (.inr k)) (.inl (c p)) = true).card = 1
    rw [count_equiv c (fun p : Fin 19 => M (.inr (.inr k)) (.inl p) = true)]
    exact hv.2.2.2.2.2.2.1 k
  · intro p
    have hA : (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card =
        (univ.filter fun a : Fin 6 => M (.inl a) (.inl (c p)) = true).card := by
      change (univ.filter fun a : Fin 6 => M (.inl (r a)) (.inl (c p)) = true).card = _
      exact count_equiv r (fun a : Fin 6 => M (.inl a) (.inl (c p)) = true)
    have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card =
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl (c p)) = true).card := rfl
    change (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
        2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card = 9
    rw [hA, hB]
    exact hv.2.2.2.2.2.2.2.1 (c p)
  · intro p
    have hA : (univ.filter fun a : Fin 6 => N (.inl a) (.inr p) = true).card =
        (univ.filter fun a : Fin 6 => M (.inl a) (.inr p) = true).card := by
      change (univ.filter fun a : Fin 6 => M (.inl (r a)) (.inr p) = true).card = _
      exact count_equiv r (fun a : Fin 6 => M (.inl a) (.inr p) = true)
    have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr p) = true).card =
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card := rfl
    change (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr p) = true).card +
        2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inr p) = true).card = 4
    rw [hA, hB]
    exact hv.2.2.2.2.2.2.2.2 p

private lemma third_point_for_disjoint (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (p q : Fin 19) (hpq : p ≠ q) (hdisj : Disjoint (D p) (D q)) :
    ∃ (b : Fin 37) (t : Fin 19),
      t ≠ p ∧ t ≠ q ∧
      M (.inr (.inl b)) (.inl p) = true ∧
      M (.inr (.inl b)) (.inl q) = true ∧
      M (.inr (.inl b)) (.inl t) = true ∧
      Disjoint (D t) (D p ∪ D q) := by
  have loc (x : Fin 19) (a : Fin 6) : a ∈ D x ↔ M (.inl a) (.inl x) = true := by
    rw [← hc x]
    simp [col]
  obtain ⟨l, hl, _⟩ := hv.2.2.2.1 (.inl p) (.inl q) (fun h => hpq (Sum.inl.inj h))
  rcases l with a | (b | c)
  · exact False.elim (Finset.disjoint_left.mp hdisj ((loc p a).mpr hl.1) ((loc q a).mpr hl.2))
  · let S := univ.filter fun x : Fin 19 => M (.inr (.inl b)) (.inl x) = true
    have hcard : S.card = 3 := hv.2.2.2.2.2.1 b
    have hne : (S \ ({p, q} : Finset (Fin 19))).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      have hle := Finset.card_le_card hsub
      have h2 : ({p, q} : Finset (Fin 19)).card ≤ 2 :=
        (Finset.card_insert_le p {q}).trans_eq (by simp)
      omega
    obtain ⟨t, ht⟩ := hne
    obtain ⟨htS, htnot⟩ := Finset.mem_sdiff.mp ht
    have htb : M (.inr (.inl b)) (.inl t) = true := (Finset.mem_filter.mp htS).2
    have htp : t ≠ p := fun h => htnot (h ▸ Finset.mem_insert_self _ _)
    have htq : t ≠ q := fun h => htnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ⟨b, t, htp, htq, hl.1, hl.2, htb, Finset.disjoint_left.mpr ?_⟩
    intro a hat hapq
    have hta := (loc t a).mp hat
    obtain ⟨_, _, huniq⟩ := hv.2.2.1 (.inl a) (.inr (.inl b)) (by simp)
    rcases Finset.mem_union.mp hapq with hap | haq
    · exact htp (Sum.inl.inj ((huniq (.inl t) ⟨hta, htb⟩).trans
        (huniq (.inl p) ⟨(loc p a).mp hap, hl.1⟩).symm))
    · exact htq (Sum.inl.inj ((huniq (.inl t) ⟨hta, htb⟩).trans
        (huniq (.inl q) ⟨(loc q a).mp haq, hl.2⟩).symm))
  · let S := univ.filter fun x : Fin 19 => M (.inr (.inr c)) (.inl x) = true
    have hcard : S.card ≤ 1 := (hv.2.2.2.2.2.2.1 c).le
    exact False.elim (hpq (Finset.card_le_one.mp hcard p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.1⟩)
      q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2⟩)))

private lemma not_four_on_medium (M : Model) (hv : Valid M) (b : Fin 37)
    (x y z w : Fin 19) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hx : M (.inr (.inl b)) (.inl x) = true)
    (hy : M (.inr (.inl b)) (.inl y) = true)
    (hz : M (.inr (.inl b)) (.inl z) = true)
    (hw : M (.inr (.inl b)) (.inl w) = true) : False := by
  let S := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
  have hsub : ({x, y, z, w} : Finset (Fin 19)) ⊆ S := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
  have h4 : ({x, y, z, w} : Finset (Fin 19)).card = 4 := by
    simp [hxy, hxz, hxw, hyz, hyw, hzw]
  have hle := card_le_card hsub
  have h3 : S.card = 3 := hv.2.2.2.2.2.1 b
  omega

private lemma triple_symm23 {M : Model} {p q r : Fin 19} (h : HasTriple M p q r) :
    HasTriple M p r q := by
  rcases h with ⟨b, hp, hq, hr⟩
  exact ⟨b, hp, hr, hq⟩

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : HasTriple M p q r) (h2 : HasTriple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have hb : b1 = b2 :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans
      (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm))
  subst hb
  by_contra rs
  let S := univ.filter fun t : Fin 19 => M (.inr (.inl b1)) (.inl t) = true
  have hsub : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r, s} : Finset (Fin 19)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [rs]
    · simp [rq.symm, sq.symm]
    · simp [pq, rp.symm, sp.symm]
  have hle := card_le_card hsub
  have hS : S.card = 3 := valid.2.2.2.2.2.1 b1
  omega

private lemma clash {M : Model} (v : Valid M) {p q r : Fin 19}
    (hr : r ≠ 8) (hp : p ≠ 8) (hpr : p ≠ r) (hq : q ≠ 8) (hqr : q ≠ r)
    (hpq : p ≠ q) (h₁ : HasTriple M 8 r p) (h₂ : HasTriple M 8 r q) : False :=
  hpq (triple_unique v (Ne.symm hr) hp hpr hq hqr h₁ h₂)


private def Agree (M N : Model) : Prop :=
  ∀ (b : Fin 37) (p : Fin 19), p.val < 16 →
    N (.inr (.inl b)) (.inl p) = M (.inr (.inl b)) (.inl p)

private lemma triple_agree {M N : Model} (agree : Agree M N) {p q r : Fin 19}
    (hp : p.val < 16) (hq : q.val < 16) (hr : r.val < 16) :
    HasTriple N p q r ↔ HasTriple M p q r := by
  simp only [HasTriple, agree _ _ hp, agree _ _ hq, agree _ _ hr]

private lemma normalize06 (M : Model) (v : Valid M) (cols : ∀ p, col M p = D p) :
    ∃ N : Model, Valid N ∧ (∀ p, col N p = D p) ∧ Agree M N ∧
      (HasTriple N 0 6 13 ∨ HasTriple N 0 6 16) := by
  obtain ⟨b, t, ht0, ht6, h0, h6, ht, hd⟩ :=
    third_point_for_disjoint M v cols 0 6 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 6 → Disjoint (D t) (D 0 ∪ D 6) →
      t = 13 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  have relabel (t : Fin 19) (hlt : 16 ≤ t.val)
      (sym : ∀ p a, a ∈ D (Equiv.swap 16 t p) ↔ a ∈ D p)
      (ht : M (.inr (.inl b)) (.inl t) = true) :
      ∃ N : Model, Valid N ∧ (∀ p, col N p = D p) ∧ Agree M N ∧
        (HasTriple N 0 6 13 ∨ HasTriple N 0 6 16) := by
    let c := Equiv.swap (16 : Fin 19) t
    let rows : Rows ≃ Rows := Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)
    let N : Model := fun l p => M (rows l) (Equiv.sumCongr c (Equiv.refl _) p)
    have model := relabel_model M v cols (Equiv.refl _) c sym
    change Valid N ∧ (∀ p, col N p = D p) at model
    have hAgree : Agree M N := by
      intro k p hp
      change M (.inr (.inl k)) (.inl (Equiv.swap 16 t p)) = _
      have h16 : p ≠ 16 := by
        intro he
        subst p
        exact (by decide : ¬ (16 : Fin 19).val < 16) hp
      have ht' : p ≠ t := by
        intro he
        subst p
        omega
      rw [Equiv.swap_apply_of_ne_of_ne h16 ht']
    refine ⟨N, model.1, model.2, hAgree, Or.inr ⟨b, ?_, ?_, ?_⟩⟩
    · rw [hAgree b 0 (by decide)]
      exact h0
    · rw [hAgree b 6 (by decide)]
      exact h6
    · change M (.inr (.inl b)) (.inl (c 16)) = true
      simpa [c] using ht
  rcases opts t ht0 ht6 hd with rfl | rfl | rfl | rfl
  · exact ⟨M, v, cols, fun _ _ _ => rfl, Or.inl ⟨b, h0, h6, ht⟩⟩
  · exact ⟨M, v, cols, fun _ _ _ => rfl, Or.inr ⟨b, h0, h6, ht⟩⟩
  · exact relabel 17 (by decide) (by decide) ht
  · exact relabel 18 (by decide) (by decide) ht

private theorem excludesHeavy {M : Model} (h : NoHeavyTriple M)
    {p q r : Fin 10} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ¬ HasTriple M (Fin.castLE (by decide) p) (Fin.castLE (by decide) q)
      (Fin.castLE (by decide) r) := by
  rintro ⟨b, hp, hq, hr⟩
  let S := univ.filter fun t : Fin 10 => M (.inr (.inl b)) (.inl ⟨t.val, by omega⟩) = true
  have hs : ({p, q, r} : Finset (Fin 10)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r} : Finset (Fin 10)).card = 3 := by
    rw [card_insert_of_notMem, card_pair qr]
    simp [pq, pr]
  have hle := card_le_card hs
  rw [hcard] at hle
  have hb : S.card ≤ 2 := h b
  omega

private lemma choices2 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 2 7 ∨ HasTriple M 8 2 13 ∨ HasTriple M 8 2 14 ∨ HasTriple M 8 2 15 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 2 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 2 → Disjoint (D t) (D 8 ∪ D 2) →
      t = 7 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩)))

private lemma choices4 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 4 6 ∨ HasTriple M 8 4 12 ∨ HasTriple M 8 4 14 ∨ HasTriple M 8 4 15 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 4 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 4 → Disjoint (D t) (D 8 ∪ D 4) →
      t = 6 ∨ t = 12 ∨ t = 14 ∨ t = 15 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩)))

private lemma choices6 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 6 4 ∨ HasTriple M 8 6 10 ∨ HasTriple M 8 6 11 ∨ HasTriple M 8 6 13 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 6 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 6 → Disjoint (D t) (D 8 ∪ D 6) →
      t = 4 ∨ t = 10 ∨ t = 11 ∨ t = 13 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩)))

private lemma choices7 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 7 2 ∨ HasTriple M 8 7 10 ∨ HasTriple M 8 7 11 ∨ HasTriple M 8 7 12 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 7 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 7 → Disjoint (D t) (D 8 ∪ D 7) →
      t = 2 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩)))

private lemma choices10 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 10 6 ∨ HasTriple M 8 10 7 ∨ HasTriple M 8 10 12 ∨ HasTriple M 8 10 13 ∨ HasTriple M 8 10 14 ∨ HasTriple M 8 10 15 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 10 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 10 → Disjoint (D t) (D 8 ∪ D 10) →
      t = 6 ∨ t = 7 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩)))))

private lemma choices11 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 11 6 ∨ HasTriple M 8 11 7 ∨ HasTriple M 8 11 12 ∨ HasTriple M 8 11 13 ∨ HasTriple M 8 11 14 ∨ HasTriple M 8 11 15 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 11 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 11 → Disjoint (D t) (D 8 ∪ D 11) →
      t = 6 ∨ t = 7 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩)))))

private lemma choices12 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 12 4 ∨ HasTriple M 8 12 7 ∨ HasTriple M 8 12 10 ∨ HasTriple M 8 12 11 ∨ HasTriple M 8 12 13 ∨ HasTriple M 8 12 14 ∨ HasTriple M 8 12 15 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 12 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 12 → Disjoint (D t) (D 8 ∪ D 12) →
      t = 4 ∨ t = 7 ∨ t = 10 ∨ t = 11 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩))))))

private lemma choices13 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 13 2 ∨ HasTriple M 8 13 6 ∨ HasTriple M 8 13 10 ∨ HasTriple M 8 13 11 ∨ HasTriple M 8 13 12 ∨ HasTriple M 8 13 14 ∨ HasTriple M 8 13 15 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 13 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 13 → Disjoint (D t) (D 8 ∪ D 13) →
      t = 2 ∨ t = 6 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 14 ∨ t = 15 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩))))))

private lemma choices14 {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p) :
    HasTriple M 8 14 2 ∨ HasTriple M 8 14 4 ∨ HasTriple M 8 14 10 ∨ HasTriple M 8 14 11 ∨ HasTriple M 8 14 12 ∨ HasTriple M 8 14 13 := by
  obtain ⟨b, t, ht8, htp, h8, hp, ht, hd⟩ :=
    third_point_for_disjoint M v cols 8 14 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 14 → Disjoint (D t) (D 8 ∪ D 14) →
      t = 2 ∨ t = 4 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 := by decide
  rcases opts t ht8 htp hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b, h8, hp, ht⟩
  · exact Or.inr (Or.inl ⟨b, h8, hp, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h8, hp, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b, h8, hp, ht⟩)))))

/-- The star of point 8 when its line with 4 also contains 12. -/
private def Pattern1 (M : Model) : Prop :=
  (HasTriple M 8 4 12 ∧ HasTriple M 8 7 10 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 14 2 ∧ HasTriple M 8 13 15) ∨
  (HasTriple M 8 4 12 ∧ HasTriple M 8 7 10 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 14 13 ∧ HasTriple M 8 2 15) ∨
  (HasTriple M 8 4 12 ∧ HasTriple M 8 7 10 ∧ HasTriple M 8 6 13 ∧ HasTriple M 8 2 14 ∧ HasTriple M 8 11 15) ∨
  (HasTriple M 8 4 12 ∧ HasTriple M 8 7 10 ∧ HasTriple M 8 6 13 ∧ HasTriple M 8 2 15 ∧ HasTriple M 8 11 14) ∨
  (HasTriple M 8 4 12 ∧ HasTriple M 8 7 11 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 14 2 ∧ HasTriple M 8 13 15) ∨
  (HasTriple M 8 4 12 ∧ HasTriple M 8 7 11 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 14 13 ∧ HasTriple M 8 2 15) ∨
  (HasTriple M 8 4 12 ∧ HasTriple M 8 7 11 ∧ HasTriple M 8 6 13 ∧ HasTriple M 8 2 14 ∧ HasTriple M 8 10 15) ∨
  (HasTriple M 8 4 12 ∧ HasTriple M 8 7 11 ∧ HasTriple M 8 6 13 ∧ HasTriple M 8 2 15 ∧ HasTriple M 8 10 14)

/-- The star of point 8 when its line with 4 also contains 14. -/
private def Pattern2 (M : Model) : Prop :=
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 13 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 7 11 ∧ HasTriple M 8 12 15) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 13 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 7 12 ∧ HasTriple M 8 11 15) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 13 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 7 10 ∧ HasTriple M 8 12 15) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 13 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 7 12 ∧ HasTriple M 8 10 15) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 15 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 7 11 ∧ HasTriple M 8 12 13) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 15 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 7 12 ∧ HasTriple M 8 11 13) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 15 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 7 10 ∧ HasTriple M 8 12 13) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 15 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 7 12 ∧ HasTriple M 8 10 13) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 15 ∧ HasTriple M 8 6 13 ∧ HasTriple M 8 10 7 ∧ HasTriple M 8 11 12) ∨
  (HasTriple M 8 4 14 ∧ HasTriple M 8 2 15 ∧ HasTriple M 8 6 13 ∧ HasTriple M 8 10 12 ∧ HasTriple M 8 7 11)

/-- The star of point 8 when its line with 4 also contains 15. -/
private def Pattern3 (M : Model) : Prop :=
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 13 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 7 11 ∧ HasTriple M 8 12 14) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 13 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 7 12 ∧ HasTriple M 8 11 14) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 13 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 7 10 ∧ HasTriple M 8 12 14) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 13 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 7 12 ∧ HasTriple M 8 10 14) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 14 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 7 11 ∧ HasTriple M 8 12 13) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 14 ∧ HasTriple M 8 6 10 ∧ HasTriple M 8 7 12 ∧ HasTriple M 8 11 13) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 14 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 7 10 ∧ HasTriple M 8 12 13) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 14 ∧ HasTriple M 8 6 11 ∧ HasTriple M 8 7 12 ∧ HasTriple M 8 10 13) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 14 ∧ HasTriple M 8 6 13 ∧ HasTriple M 8 10 7 ∧ HasTriple M 8 11 12) ∨
  (HasTriple M 8 4 15 ∧ HasTriple M 8 2 14 ∧ HasTriple M 8 6 13 ∧ HasTriple M 8 10 12 ∧ HasTriple M 8 7 11)

def H1 : Prop :=
  ∀ M : Model, Valid M → (∀ p, col M p = D p) → ForcedNine M →
    (NoHeavyTriple M) → (HasTriple M 0 6 13 ∨ HasTriple M 0 6 16) →
    Pattern1 M → False

def H2 : Prop :=
  ∀ M : Model, Valid M → (∀ p, col M p = D p) → ForcedNine M →
    (NoHeavyTriple M) → (HasTriple M 0 6 13 ∨ HasTriple M 0 6 16) →
    Pattern2 M → False

def H3 : Prop :=
  ∀ M : Model, Valid M → (∀ p, col M p = D p) → ForcedNine M →
    (NoHeavyTriple M) → (HasTriple M 0 6 13 ∨ HasTriple M 0 6 16) →
    Pattern3 M → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3
  rintro ⟨original, valid, columns, forced, originalFacts⟩
  obtain ⟨M, v, cols, agree, normalized⟩ := normalize06 original valid columns
  have preserved {p q r : Fin 19} (hp : p.val < 16) (hq : q.val < 16) (hr : r.val < 16) :
      HasTriple M p q r ↔ HasTriple original p q r := triple_agree agree hp hq hr
  have fn : ForcedNine M := ⟨(preserved (by decide) (by decide) (by decide)).mpr forced.1,
    (preserved (by decide) (by decide) (by decide)).mpr forced.2.1,
    (preserved (by decide) (by decide) (by decide)).mpr forced.2.2⟩
  have caseFacts : NoHeavyTriple M := by
    intro b
    have same (p : Fin 10) :
        M (.inr (.inl b)) (.inl ⟨p.val, by omega⟩) =
          original (.inr (.inl b)) (.inl ⟨p.val, by omega⟩) :=
      agree b ⟨p.val, by omega⟩ (Nat.lt_trans p.isLt (by decide : 10 < 16))
    simpa only [NoHeavyTriple, same] using originalFacts b
  have no2_7 : ¬ HasTriple M 8 2 7 := by
    exact excludesHeavy caseFacts (p := 8) (q := 2) (r := 7) (by decide) (by decide) (by decide)
  have no4_6 : ¬ HasTriple M 8 4 6 := by
    exact excludesHeavy caseFacts (p := 8) (q := 4) (r := 6) (by decide) (by decide) (by decide)
  rcases choices4 v cols with t4_6 | t4_12 | t4_14 | t4_15
  · exact no4_6 t4_6
  · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
    · exact no2_7 (triple_symm23 t7_2)
    · rcases choices6 v cols with t6_4 | t6_10 | t6_11 | t6_13
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_4) t4_12
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_10) (triple_symm23 t7_10)
      · rcases choices14 v cols with t14_2 | t14_4 | t14_10 | t14_11 | t14_12 | t14_13
        · rcases choices13 v cols with t13_2 | t13_6 | t13_10 | t13_11 | t13_12 | t13_14 | t13_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_2) (triple_symm23 t14_2)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_6) t6_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_10) (triple_symm23 t7_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_11) (triple_symm23 t6_11)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_12) (triple_symm23 t4_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_14) t14_2
          · exact h1 M v cols fn caseFacts normalized (Or.inl ⟨t4_12, t7_10, t6_11, t14_2, t13_15⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14_4) t4_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14_10) (triple_symm23 t7_10)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14_11) (triple_symm23 t6_11)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14_12) (triple_symm23 t4_12)
        · rcases choices2 v cols with t2_7 | t2_13 | t2_14 | t2_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_7) t7_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_13) (triple_symm23 t14_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_14) t14_13
          · exact h1 M v cols fn caseFacts normalized (Or.inr (Or.inl ⟨t4_12, t7_10, t6_11, t14_13, t2_15⟩))
      · rcases choices2 v cols with t2_7 | t2_13 | t2_14 | t2_15
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_7) t7_10
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_13) (triple_symm23 t6_13)
        · rcases choices11 v cols with t11_6 | t11_7 | t11_12 | t11_13 | t11_14 | t11_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_6) t6_13
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_7) t7_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_12) (triple_symm23 t4_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_13) (triple_symm23 t6_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_14) (triple_symm23 t2_14)
          · exact h1 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inl ⟨t4_12, t7_10, t6_13, t2_14, t11_15⟩)))
        · rcases choices11 v cols with t11_6 | t11_7 | t11_12 | t11_13 | t11_14 | t11_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_6) t6_13
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_7) t7_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_12) (triple_symm23 t4_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_13) (triple_symm23 t6_13)
          · exact h1 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_12, t7_10, t6_13, t2_15, t11_14⟩))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_15) (triple_symm23 t2_15)
    · rcases choices6 v cols with t6_4 | t6_10 | t6_11 | t6_13
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_4) t4_12
      · rcases choices14 v cols with t14_2 | t14_4 | t14_10 | t14_11 | t14_12 | t14_13
        · rcases choices13 v cols with t13_2 | t13_6 | t13_10 | t13_11 | t13_12 | t13_14 | t13_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_2) (triple_symm23 t14_2)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_6) t6_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_10) (triple_symm23 t6_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_11) (triple_symm23 t7_11)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_12) (triple_symm23 t4_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t13_14) t14_2
          · exact h1 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_12, t7_11, t6_10, t14_2, t13_15⟩)))))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14_4) t4_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14_10) (triple_symm23 t6_10)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14_11) (triple_symm23 t7_11)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14_12) (triple_symm23 t4_12)
        · rcases choices2 v cols with t2_7 | t2_13 | t2_14 | t2_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_7) t7_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_13) (triple_symm23 t14_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_14) t14_13
          · exact h1 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_12, t7_11, t6_10, t14_13, t2_15⟩))))))
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_11) (triple_symm23 t7_11)
      · rcases choices2 v cols with t2_7 | t2_13 | t2_14 | t2_15
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_7) t7_11
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_13) (triple_symm23 t6_13)
        · rcases choices10 v cols with t10_6 | t10_7 | t10_12 | t10_13 | t10_14 | t10_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_6) t6_13
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_7) t7_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_12) (triple_symm23 t4_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_13) (triple_symm23 t6_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_14) (triple_symm23 t2_14)
          · exact h1 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_12, t7_11, t6_13, t2_14, t10_15⟩)))))))
        · rcases choices10 v cols with t10_6 | t10_7 | t10_12 | t10_13 | t10_14 | t10_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_6) t6_13
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_7) t7_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_12) (triple_symm23 t4_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_13) (triple_symm23 t6_13)
          · exact h1 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t4_12, t7_11, t6_13, t2_15, t10_14⟩))))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_15) (triple_symm23 t2_15)
    · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_12) (triple_symm23 t4_12)
  · rcases choices2 v cols with t2_7 | t2_13 | t2_14 | t2_15
    · exact no2_7 t2_7
    · rcases choices6 v cols with t6_4 | t6_10 | t6_11 | t6_13
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_4) t4_14
      · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_10) (triple_symm23 t6_10)
        · rcases choices12 v cols with t12_4 | t12_7 | t12_10 | t12_11 | t12_13 | t12_14 | t12_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_4) t4_14
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_7) t7_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_10) (triple_symm23 t6_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_11) (triple_symm23 t7_11)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_13) (triple_symm23 t2_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_14) (triple_symm23 t4_14)
          · exact h2 M v cols fn caseFacts normalized (Or.inl ⟨t4_14, t2_13, t6_10, t7_11, t12_15⟩)
        · rcases choices11 v cols with t11_6 | t11_7 | t11_12 | t11_13 | t11_14 | t11_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_6) t6_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_7) t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_12) (triple_symm23 t7_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_13) (triple_symm23 t2_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_14) (triple_symm23 t4_14)
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inl ⟨t4_14, t2_13, t6_10, t7_12, t11_15⟩))
      · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_13
        · rcases choices12 v cols with t12_4 | t12_7 | t12_10 | t12_11 | t12_13 | t12_14 | t12_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_4) t4_14
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_7) t7_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_10) (triple_symm23 t7_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_11) (triple_symm23 t6_11)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_13) (triple_symm23 t2_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_14) (triple_symm23 t4_14)
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inl ⟨t4_14, t2_13, t6_11, t7_10, t12_15⟩)))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_11) (triple_symm23 t6_11)
        · rcases choices10 v cols with t10_6 | t10_7 | t10_12 | t10_13 | t10_14 | t10_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_6) t6_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_7) t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_12) (triple_symm23 t7_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_13) (triple_symm23 t2_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_14) (triple_symm23 t4_14)
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_14, t2_13, t6_11, t7_12, t10_15⟩))))
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_13) (triple_symm23 t2_13)
    · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_14) (triple_symm23 t4_14)
    · rcases choices6 v cols with t6_4 | t6_10 | t6_11 | t6_13
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_4) t4_14
      · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_15
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_10) (triple_symm23 t6_10)
        · rcases choices12 v cols with t12_4 | t12_7 | t12_10 | t12_11 | t12_13 | t12_14 | t12_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_4) t4_14
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_7) t7_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_10) (triple_symm23 t6_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_11) (triple_symm23 t7_11)
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_14, t2_15, t6_10, t7_11, t12_13⟩)))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_14) (triple_symm23 t4_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_15) (triple_symm23 t2_15)
        · rcases choices11 v cols with t11_6 | t11_7 | t11_12 | t11_13 | t11_14 | t11_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_6) t6_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_7) t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_12) (triple_symm23 t7_12)
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_14, t2_15, t6_10, t7_12, t11_13⟩))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_14) (triple_symm23 t4_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_15) (triple_symm23 t2_15)
      · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_15
        · rcases choices12 v cols with t12_4 | t12_7 | t12_10 | t12_11 | t12_13 | t12_14 | t12_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_4) t4_14
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_7) t7_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_10) (triple_symm23 t7_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_11) (triple_symm23 t6_11)
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_14, t2_15, t6_11, t7_10, t12_13⟩)))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_14) (triple_symm23 t4_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_15) (triple_symm23 t2_15)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_11) (triple_symm23 t6_11)
        · rcases choices10 v cols with t10_6 | t10_7 | t10_12 | t10_13 | t10_14 | t10_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_6) t6_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_7) t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_12) (triple_symm23 t7_12)
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_14, t2_15, t6_11, t7_12, t10_13⟩))))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_14) (triple_symm23 t4_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_15) (triple_symm23 t2_15)
      · rcases choices10 v cols with t10_6 | t10_7 | t10_12 | t10_13 | t10_14 | t10_15
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_6) t6_13
        · rcases choices11 v cols with t11_6 | t11_7 | t11_12 | t11_13 | t11_14 | t11_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_6) t6_13
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_7) (triple_symm23 t10_7)
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_14, t2_15, t6_13, t10_7, t11_12⟩)))))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_13) (triple_symm23 t6_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_14) (triple_symm23 t4_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_15) (triple_symm23 t2_15)
        · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_10) t10_12
          · exact h2 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t4_14, t2_15, t6_13, t10_12, t7_11⟩))))))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_12) (triple_symm23 t10_12)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_13) (triple_symm23 t6_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_14) (triple_symm23 t4_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_15) (triple_symm23 t2_15)
  · rcases choices2 v cols with t2_7 | t2_13 | t2_14 | t2_15
    · exact no2_7 t2_7
    · rcases choices6 v cols with t6_4 | t6_10 | t6_11 | t6_13
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_4) t4_15
      · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_10) (triple_symm23 t6_10)
        · rcases choices12 v cols with t12_4 | t12_7 | t12_10 | t12_11 | t12_13 | t12_14 | t12_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_4) t4_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_7) t7_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_10) (triple_symm23 t6_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_11) (triple_symm23 t7_11)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_13) (triple_symm23 t2_13)
          · exact h3 M v cols fn caseFacts normalized (Or.inl ⟨t4_15, t2_13, t6_10, t7_11, t12_14⟩)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_15) (triple_symm23 t4_15)
        · rcases choices11 v cols with t11_6 | t11_7 | t11_12 | t11_13 | t11_14 | t11_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_6) t6_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_7) t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_12) (triple_symm23 t7_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_13) (triple_symm23 t2_13)
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inl ⟨t4_15, t2_13, t6_10, t7_12, t11_14⟩))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_15) (triple_symm23 t4_15)
      · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_13
        · rcases choices12 v cols with t12_4 | t12_7 | t12_10 | t12_11 | t12_13 | t12_14 | t12_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_4) t4_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_7) t7_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_10) (triple_symm23 t7_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_11) (triple_symm23 t6_11)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_13) (triple_symm23 t2_13)
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inl ⟨t4_15, t2_13, t6_11, t7_10, t12_14⟩)))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_15) (triple_symm23 t4_15)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_11) (triple_symm23 t6_11)
        · rcases choices10 v cols with t10_6 | t10_7 | t10_12 | t10_13 | t10_14 | t10_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_6) t6_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_7) t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_12) (triple_symm23 t7_12)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_13) (triple_symm23 t2_13)
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_15, t2_13, t6_11, t7_12, t10_14⟩))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_15) (triple_symm23 t4_15)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_13) (triple_symm23 t2_13)
    · rcases choices6 v cols with t6_4 | t6_10 | t6_11 | t6_13
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t6_4) t4_15
      · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_14
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_10) (triple_symm23 t6_10)
        · rcases choices12 v cols with t12_4 | t12_7 | t12_10 | t12_11 | t12_13 | t12_14 | t12_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_4) t4_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_7) t7_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_10) (triple_symm23 t6_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_11) (triple_symm23 t7_11)
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_15, t2_14, t6_10, t7_11, t12_13⟩)))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_14) (triple_symm23 t2_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_15) (triple_symm23 t4_15)
        · rcases choices11 v cols with t11_6 | t11_7 | t11_12 | t11_13 | t11_14 | t11_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_6) t6_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_7) t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_12) (triple_symm23 t7_12)
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_15, t2_14, t6_10, t7_12, t11_13⟩))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_14) (triple_symm23 t2_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_15) (triple_symm23 t4_15)
      · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_14
        · rcases choices12 v cols with t12_4 | t12_7 | t12_10 | t12_11 | t12_13 | t12_14 | t12_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_4) t4_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_7) t7_10
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_10) (triple_symm23 t7_10)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_11) (triple_symm23 t6_11)
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_15, t2_14, t6_11, t7_10, t12_13⟩)))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_14) (triple_symm23 t2_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t12_15) (triple_symm23 t4_15)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_11) (triple_symm23 t6_11)
        · rcases choices10 v cols with t10_6 | t10_7 | t10_12 | t10_13 | t10_14 | t10_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_6) t6_11
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_7) t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_12) (triple_symm23 t7_12)
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_15, t2_14, t6_11, t7_12, t10_13⟩))))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_14) (triple_symm23 t2_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_15) (triple_symm23 t4_15)
      · rcases choices10 v cols with t10_6 | t10_7 | t10_12 | t10_13 | t10_14 | t10_15
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_6) t6_13
        · rcases choices11 v cols with t11_6 | t11_7 | t11_12 | t11_13 | t11_14 | t11_15
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_6) t6_13
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_7) (triple_symm23 t10_7)
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t4_15, t2_14, t6_13, t10_7, t11_12⟩)))))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_13) (triple_symm23 t6_13)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_14) (triple_symm23 t2_14)
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t11_15) (triple_symm23 t4_15)
        · rcases choices7 v cols with t7_2 | t7_10 | t7_11 | t7_12
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_2) t2_14
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_10) t10_12
          · exact h3 M v cols fn caseFacts normalized (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t4_15, t2_14, t6_13, t10_12, t7_11⟩))))))))))
          · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t7_12) (triple_symm23 t10_12)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_13) (triple_symm23 t6_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_14) (triple_symm23 t2_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t10_15) (triple_symm23 t4_15)
    · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (triple_symm23 t2_15) (triple_symm23 t4_15)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
