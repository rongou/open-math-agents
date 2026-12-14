import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @denstu473

/-! Normalize the five-secant layout and split the medium line through points 3 and 8. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5],
    [2, 3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

private def col (M : Model) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inl p) = true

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

private def Fixed (M : Model) : Prop :=
  HasTriple M 1 7 8 ∧ HasTriple M 5 8 13

private def Frame (M : Model) : Prop :=
  HasTriple M 0 9 14 ∧ (HasTriple M 0 6 13 ∨ HasTriple M 0 6 16)

private def move (M : Model) (c : Equiv.Perm (Fin 19)) : Model :=
  fun l p => M (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _) l) (Equiv.sumCongr c (Equiv.refl _) p)

private lemma move_valid (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (c : Equiv.Perm (Fin 19)) (hs : ∀ p, D (c p) = D p) :
    Valid (move M c) ∧ (∀ p, col (move M c) p = D p) :=
  relabel_model M hv hc (Equiv.refl _) c (fun p a => by simp [hs p])

private lemma move_triple {M : Model} {c : Equiv.Perm (Fin 19)} {p q t : Fin 19} :
    HasTriple (move M c) p q t ↔ HasTriple M (c p) (c q) (c t) := Iff.rfl

private lemma first_frame (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (hf : Fixed M) :
    ∃ N : Model, Valid N ∧ (∀ p, col N p = D p) ∧ Fixed N ∧ HasTriple N 0 9 14 := by
  obtain ⟨b, t, ht0, ht9, h0, h9, ht, hd⟩ :=
    third_point_for_disjoint M hv hc 0 9 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 9 → Disjoint (D t) (D 0 ∪ D 9) →
      t = 14 ∨ t = 15 := by decide
  rcases opts t ht0 ht9 hd with rfl | rfl
  · exact ⟨M, hv, hc, hf, b, h0, h9, ht⟩
  · let c : Equiv.Perm (Fin 19) := Equiv.swap 14 15
    have model := move_valid M hv hc c (by decide)
    refine ⟨move M c, model.1, model.2, ⟨?_, ?_⟩, ?_⟩
    · exact move_triple.mpr hf.1
    · exact move_triple.mpr hf.2
    · exact move_triple.mpr ⟨b, h0, h9, ht⟩

private lemma normalize (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (hf : Fixed M) :
    ∃ N : Model, Valid N ∧ (∀ p, col N p = D p) ∧ Fixed N ∧ Frame N := by
  obtain ⟨A, av, ac, af, a14⟩ := first_frame M hv hc hf
  obtain ⟨b, t, ht0, ht6, h0, h6, ht, hd⟩ :=
    third_point_for_disjoint A av ac 0 6 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 0 → t ≠ 6 → Disjoint (D t) (D 0 ∪ D 6) →
      t = 13 ∨ t = 16 ∨ t = 17 ∨ t = 18 := by decide
  have swap_tail (u : Fin 19) (hs : ∀ p, D (Equiv.swap 16 u p) = D p)
      (hp : ∀ p : Fin 19, p.val < 16 → Equiv.swap 16 u p = p)
      (hu : Equiv.swap (16 : Fin 19) u 16 = u) (hb : HasTriple A 0 6 u) :
      ∃ N : Model, Valid N ∧ (∀ p, col N p = D p) ∧ Fixed N ∧ Frame N := by
    let c : Equiv.Perm (Fin 19) := Equiv.swap 16 u
    have m := move_valid A av ac c hs
    have keep {p q t : Fin 19} (hp' : p.val < 16) (hq : q.val < 16) (ht' : t.val < 16)
        (h : HasTriple A p q t) : HasTriple (move A c) p q t := by
      apply move_triple.mpr
      simpa only [c, hp p hp', hp q hq, hp t ht'] using h
    refine ⟨move A c, m.1, m.2, ⟨keep (by decide) (by decide) (by decide) af.1,
      keep (by decide) (by decide) (by decide) af.2⟩,
      keep (by decide) (by decide) (by decide) a14, Or.inr ?_⟩
    apply move_triple.mpr
    simpa only [c, hp 0 (by decide), hp 6 (by decide), hu] using hb
  rcases opts t ht0 ht6 hd with rfl | rfl | rfl | rfl
  · exact ⟨A, av, ac, af, a14, Or.inl ⟨b, h0, h6, ht⟩⟩
  · exact ⟨A, av, ac, af, a14, Or.inr ⟨b, h0, h6, ht⟩⟩
  · exact swap_tail 17 (by decide) (by decide) (by decide) ⟨b, h0, h6, ht⟩
  · exact swap_tail 18 (by decide) (by decide) (by decide) ⟨b, h0, h6, ht⟩

private lemma inconsistent {M : Model} (v : Valid M)
    (h₁ : HasTriple M 5 8 13) (h₂ : HasTriple M 3 8 13) : False := by
  obtain ⟨a, h5, h8, ha⟩ := h₁
  obtain ⟨b, h3, h8', hb⟩ := h₂
  obtain ⟨l, _, unique⟩ := v.2.2.2.1 (.inl 8) (.inl 13) (by decide)
  have same := (unique _ ⟨h8, ha⟩).trans (unique _ ⟨h8', hb⟩).symm
  have e : a = b := Sum.inl.inj (Sum.inr.inj same)
  subst b
  let s := univ.filter fun p : Fin 19 => M (.inr (.inl a)) (.inl p) = true
  have ss : ({3, 5, 8, 13} : Finset (Fin 19)) ⊆ s := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [s, h3, h5, h8, ha]
  have c := card_le_card ss
  have card : s.card = 3 := v.2.2.2.2.2.1 a
  rw [card, show ({3, 5, 8, 13} : Finset (Fin 19)).card = 4 by decide] at c
  omega
open scoped Classical in
private noncomputable def innerCode (M : Model) : ℕ :=
  ∑ p : Fin 19, ∑ q : Fin 19, ∑ t : Fin 19,
    if p < q ∧ q < t ∧ HasTriple M p q t
    then 2 ^ (361 * p.val + 19 * q.val + t.val) else 0

private def Canonical (M : Model) : Prop :=
  ∀ c : Equiv.Perm (Fin 19), (∀ p, D (c p) = D p) →
    Fixed (move M c) → Frame (move M c) → innerCode M ≤ innerCode (move M c)

open scoped Classical in
private lemma canonical_exists (M : Model) (hv : Valid M) (hc : ∀ p, col M p = D p)
    (hf : Fixed M) :
    ∃ N : Model, Valid N ∧ (∀ p, col N p = D p) ∧ Fixed N ∧ Frame N ∧ Canonical N := by
  obtain ⟨N, nv, nc, nf, nh⟩ := normalize M hv hc hf
  let A (n : ℕ) := ∃ Q : Model, Valid Q ∧ (∀ p, col Q p = D p) ∧
    Fixed Q ∧ Frame Q ∧ innerCode Q = n
  have ha : ∃ n, A n := ⟨innerCode N, N, nv, nc, nf, nh, rfl⟩
  obtain ⟨Q, qv, qc, qf, qh, w⟩ := Nat.find_spec ha
  refine ⟨Q, qv, qc, qf, qh, ?_⟩
  intro c hs cf ch
  have mv := move_valid Q qv qc c hs
  rw [w]
  exact Nat.find_min' ha ⟨move Q c, mv.1, mv.2, cf, ch, rfl⟩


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


private lemma no_middle_case {M : Model} (v : Valid M) (cols : ∀ p, col M p = D p)
    (fixed : Fixed M) (branch : HasTriple M 3 8 12) : False := by
  obtain ⟨a, a1, a7, a8⟩ := fixed.1
  obtain ⟨b, b5, b8, b13⟩ := fixed.2
  obtain ⟨c, c3, c8, c12⟩ := branch
  have t610 : HasTriple M 6 8 10 := by
    obtain ⟨d, t, ht6, ht8, d6, d8, dt, disj⟩ :=
      third_point_for_disjoint M v cols 6 8 (by decide) (by decide)
    have opts : ∀ t : Fin 19, t ≠ 6 → t ≠ 8 → Disjoint (D t) (D 6 ∪ D 8) →
        t = 3 ∨ t = 10 ∨ t = 13 := by decide
    rcases opts t ht6 ht8 disj with rfl | rfl | rfl
    · exact (by decide : (6 : Fin 19) ≠ 12)
        (triple_unique v (by decide) (by decide) (by decide) (by decide) (by decide)
          (⟨d, d8, dt, d6⟩ : HasTriple M 8 3 6) ⟨c, c8, c3, c12⟩) |>.elim
    · exact ⟨d, d6, d8, dt⟩
    · exact (by decide : (6 : Fin 19) ≠ 5)
        (triple_unique v (by decide) (by decide) (by decide) (by decide) (by decide)
          (⟨d, d8, dt, d6⟩ : HasTriple M 8 13 6) ⟨b, b8, b13, b5⟩) |>.elim
  obtain ⟨d, d6, d8, d10⟩ := t610
  obtain ⟨e, t, ht8, ht14, e8, e14, et, disj⟩ :=
    third_point_for_disjoint M v cols 8 14 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 8 → t ≠ 14 → Disjoint (D t) (D 8 ∪ D 14) →
      t = 1 ∨ t = 3 ∨ t = 10 ∨ t = 12 ∨ t = 13 := by decide
  rcases opts t ht8 ht14 disj with rfl | rfl | rfl | rfl | rfl
  · exact (by decide : (14 : Fin 19) ≠ 7)
      (triple_unique v (by decide) (by decide) (by decide) (by decide) (by decide)
        (⟨e, e8, et, e14⟩ : HasTriple M 8 1 14) ⟨a, a8, a1, a7⟩)
  · exact (by decide : (14 : Fin 19) ≠ 12)
      (triple_unique v (by decide) (by decide) (by decide) (by decide) (by decide)
        (⟨e, e8, et, e14⟩ : HasTriple M 8 3 14) ⟨c, c8, c3, c12⟩)
  · exact (by decide : (14 : Fin 19) ≠ 6)
      (triple_unique v (by decide) (by decide) (by decide) (by decide) (by decide)
        (⟨e, e8, et, e14⟩ : HasTriple M 8 10 14) ⟨d, d8, d10, d6⟩)
  · exact (by decide : (14 : Fin 19) ≠ 3)
      (triple_unique v (by decide) (by decide) (by decide) (by decide) (by decide)
        (⟨e, e8, et, e14⟩ : HasTriple M 8 12 14) ⟨c, c8, c12, c3⟩)
  · exact (by decide : (14 : Fin 19) ≠ 5)
      (triple_unique v (by decide) (by decide) (by decide) (by decide) (by decide)
        (⟨e, e8, et, e14⟩ : HasTriple M 8 13 14) ⟨b, b8, b13, b5⟩)

def H1 : Prop :=
  ∀ M : Model, Valid M → (∀ p, col M p = D p) → Fixed M →
    Frame M → Canonical M → HasTriple M 3 8 6 → False

def H2 : Prop :=
  ∀ M : Model, Valid M → (∀ p, col M p = D p) → Fixed M →
    Frame M → Canonical M → HasTriple M 3 8 14 → False

def H3 : Prop :=
  ∀ M : Model, Valid M → (∀ p, col M p = D p) → Fixed M →
    Frame M → Canonical M → HasTriple M 3 8 15 → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨M, hv, hc, hfixed⟩
  obtain ⟨N, nv, nc, nf, nh, can⟩ := canonical_exists M hv hc hfixed
  obtain ⟨b, t, ht3, ht8, at3, at8, ht, hd⟩ :=
    third_point_for_disjoint N nv nc 3 8 (by decide) (by decide)
  have opts : ∀ t : Fin 19, t ≠ 3 → t ≠ 8 → Disjoint (D t) (D 3 ∪ D 8) →
      t = 6 ∨ t = 12 ∨ t = 14 ∨ t = 15 := by decide
  rcases opts t ht3 ht8 hd with rfl | rfl | rfl | rfl
  · exact h1 N nv nc nf nh can ⟨b, at3, at8, ht⟩
  · exact no_middle_case nv nc nf ⟨b, at3, at8, ht⟩
  · exact h2 N nv nc nf nh can ⟨b, at3, at8, ht⟩
  · exact h3 N nv nc nf nh can ⟨b, at3, at8, ht⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
