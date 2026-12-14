import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @denstu473

/-! Classify selected three-secants incident with the two triple points up to relabeling. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[1, 2, 3], [0, 4, 5], [0, 1], [0, 2], [0, 3], [1, 4], [2, 4], [3, 4], [1, 5], [2, 5], [3, 5], [0], [1], [2], [3], [4], [5], [], []] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))
private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private def HasTriple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma mem_B {M : Model} {p : Points} {b : Fin 37} :
    b ∈ B M p ↔ T M b p = true := by simp [B]

private lemma pair_on_B (M : Model) (valid : Valid M) (fixed : ∀ p, A M (.inl p) = D p)
    {p q : Fin 19} (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧
      ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ T M b (.inl r) = true ∧
        Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨r, hr, rp, rq⟩ := sub
    have rh := (mem_filter.mp hr).2
    have sep (t : Fin 19) (ne : r ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D r) (D t) := by
      apply disjoint_left.mpr
      intro d hdr hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl r) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed r ▸ hdr), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨rh, ht⟩).symm
      cases eq
    exact ⟨b, hits.1, hits.2, r, rp, rq, rh, sep p rp hits.1, sep q rq hits.2⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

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
  let S := univ.filter fun t : Fin 19 => T M b1 (.inl t) = true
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

private def relabel (M : Model) (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37))
    (π : Equiv.Perm (Fin 19)) : Model :=
  fun l p => M (Equiv.sumCongr e (Equiv.sumCongr f (Equiv.refl _)) l)
    (Equiv.sumCongr π (Equiv.refl _) p)

private theorem card_relabel {α : Type} [Fintype α] (e : Equiv.Perm α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private theorem unique_relabel {α : Type} (e : Equiv.Perm α) {P : α → Prop}
    (h : ∃! x, P x) : ∃! x, P (e x) := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨e.symm x, by simpa only [Equiv.apply_symm_apply] using hx, ?_⟩
  intro y hy
  apply e.injective
  simpa only [Equiv.apply_symm_apply] using hu (e y) hy

private theorem relabel_valid {M : Model} (h : Valid M)
    (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) :
    Valid (relabel M e f π) := by
  rcases h with ⟨rows, cols, rowPairs, colPairs, five, three, one, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.sumCongr f (Equiv.refl (Fin 68)))
  let c := Equiv.sumCongr π (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
  · intro p
    exact (card_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
  · intro l m ne
    exact unique_relabel c (rowPairs (r l) (r m) (r.injective.ne ne))
  · intro p q ne
    exact unique_relabel r (colPairs (c p) (c q) (c.injective.ne ne))
  · intro a
    exact (card_relabel π (fun p => M (.inl (e a)) (.inl p) = true)).trans (five (e a))
  · intro b
    exact (card_relabel π (fun p => M (.inr (.inl (f b))) (.inl p) = true)).trans (three (f b))
  · intro d
    exact (card_relabel π (fun p => M (.inr (.inr d)) (.inl p) = true)).trans (one d)
  · intro p
    change (univ.filter fun b : Fin 37 => M (.inr (.inl (f b))) (.inl (π p)) = true).card +
      2 * (univ.filter fun a : Fin 6 => M (.inl (e a)) (.inl (π p)) = true).card = 9
    rw [card_relabel f (fun b => M (.inr (.inl b)) (.inl (π p)) = true),
      card_relabel e (fun a => M (.inl a) (.inl (π p)) = true)]
    exact inside (π p)
  · intro p
    change (univ.filter fun b : Fin 37 => M (.inr (.inl (f b))) (.inr p) = true).card +
      2 * (univ.filter fun a : Fin 6 => M (.inl (e a)) (.inr p) = true).card = 4
    rw [card_relabel f (fun b => M (.inr (.inl b)) (.inr p) = true),
      card_relabel e (fun a => M (.inl a) (.inr p) = true)]
    exact outside p

private lemma move_fixed {M : Model} (fixed : ∀ p, A M (.inl p) = D p)
    (e : Equiv.Perm (Fin 6)) (π : Equiv.Perm (Fin 19))
    (preserves : ∀ p a, e a ∈ D (π p) ↔ a ∈ D p) :
    ∀ p, A (relabel M e (Equiv.refl _) π) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl (e a)) (.inl (π p)) = true ↔ _
  rw [← mem_A, fixed]
  exact preserves p a

private lemma move_triple {M : Model} (e : Equiv.Perm (Fin 6)) (π : Equiv.Perm (Fin 19))
    (p q r : Fin 19) (hit : HasTriple M (π p) (π q) (π r)) :
    HasTriple (relabel M e (Equiv.refl _) π) p q r := hit

private def Seed (M : Model) : Prop :=
  HasTriple M 0 1 18

private lemma choices0_11 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 0 11 15 ∨ HasTriple M 0 11 16 ∨ HasTriple M 0 11 17 ∨ HasTriple M 0 11 18 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 0) (q := 11) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 0 → r ≠ 11 → Disjoint (D r) (D 0) →
      Disjoint (D r) (D 11) → r ∈ ({15, 16, 17, 18} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩)))

private lemma choices0_15 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 0 15 11 ∨ HasTriple M 0 15 16 ∨ HasTriple M 0 15 17 ∨ HasTriple M 0 15 18 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 0) (q := 15) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 0 → r ≠ 15 → Disjoint (D r) (D 0) →
      Disjoint (D r) (D 15) → r ∈ ({11, 16, 17, 18} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩)))

private lemma choices0_16 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 0 16 11 ∨ HasTriple M 0 16 15 ∨ HasTriple M 0 16 17 ∨ HasTriple M 0 16 18 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 0) (q := 16) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 0 → r ≠ 16 → Disjoint (D r) (D 0) →
      Disjoint (D r) (D 16) → r ∈ ({11, 15, 17, 18} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩)))

private lemma choices1_12 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 1 12 13 ∨ HasTriple M 1 12 14 ∨ HasTriple M 1 12 17 ∨ HasTriple M 1 12 18 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 1) (q := 12) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 1 → r ≠ 12 → Disjoint (D r) (D 1) →
      Disjoint (D r) (D 12) → r ∈ ({13, 14, 17, 18} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩)))

private def Pattern1 (M : Model) : Prop :=
    (HasTriple M 0 11 15 ∧ HasTriple M 0 16 17 ∧ HasTriple M 1 12 13)

private def Pattern2 (M : Model) : Prop :=
    (HasTriple M 0 11 15 ∧ HasTriple M 0 16 17 ∧ HasTriple M 1 12 17)

set_option maxHeartbeats 0 in
private lemma normalize (M : Model) (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) (pin0 : Seed M) :
    ∃ N : Model, Valid N ∧ (∀ p, A N (.inl p) = D p) ∧ Seed N ∧ (Pattern1 N ∨ Pattern2 N) := by
  rcases choices0_11 v cols with t0_11_15 | t0_11_16 | t0_11_17 | t0_11_18
  · rcases choices0_16 v cols with t0_16_11 | t0_16_15 | t0_16_17 | t0_16_18
    · exfalso
      exact (by decide : (16 : Fin 19) ≠ 15)
        (triple_unique v (p := 0) (q := 11) (r := 16) (s := 15)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h16, h11⟩ := t0_16_11; exact ⟨b, h0, h11, h16⟩) t0_11_15)
    · exfalso
      exact (by decide : (16 : Fin 19) ≠ 11)
        (triple_unique v (p := 0) (q := 15) (r := 16) (s := 11)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h16, h15⟩ := t0_16_15; exact ⟨b, h0, h15, h16⟩) (by obtain ⟨b, h0, h11, h15⟩ := t0_11_15; exact ⟨b, h0, h15, h11⟩))
    · rcases choices1_12 v cols with t1_12_13 | t1_12_14 | t1_12_17 | t1_12_18
      · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
        let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 11 15
          exact t0_11_15
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 16 17
          exact t0_16_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 13 := by
          apply move_triple
          change HasTriple M 1 12 13
          exact t1_12_13
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inl (⟨move1, move2, move3⟩)⟩
      · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 2 3))
        let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 3 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 9 10)).trans (Equiv.swap 13 14))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 11 15
          exact t0_11_15
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 16 17
          exact t0_16_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 13 := by
          apply move_triple
          change HasTriple M 1 12 14
          exact t1_12_14
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inl (⟨move1, move2, move3⟩)⟩
      · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
        let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 11 15
          exact t0_11_15
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 16 17
          exact t0_16_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 17 := by
          apply move_triple
          change HasTriple M 1 12 17
          exact t1_12_17
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inr (⟨move1, move2, move3⟩)⟩
      · exfalso
        exact (by decide : (12 : Fin 19) ≠ 0)
          (triple_unique v (p := 1) (q := 18) (r := 12) (s := 0)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h1, h12, h18⟩ := t1_12_18; exact ⟨b, h1, h18, h12⟩) (by obtain ⟨b, h0, h1, h18⟩ := pin0; exact ⟨b, h1, h18, h0⟩))
    · exfalso
      exact (by decide : (16 : Fin 19) ≠ 1)
        (triple_unique v (p := 0) (q := 18) (r := 16) (s := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h16, h18⟩ := t0_16_18; exact ⟨b, h0, h18, h16⟩) (by obtain ⟨b, h0, h1, h18⟩ := pin0; exact ⟨b, h0, h18, h1⟩))
  · rcases choices0_15 v cols with t0_15_11 | t0_15_16 | t0_15_17 | t0_15_18
    · exfalso
      exact (by decide : (15 : Fin 19) ≠ 16)
        (triple_unique v (p := 0) (q := 11) (r := 15) (s := 16)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h15, h11⟩ := t0_15_11; exact ⟨b, h0, h11, h15⟩) t0_11_16)
    · exfalso
      exact (by decide : (15 : Fin 19) ≠ 11)
        (triple_unique v (p := 0) (q := 16) (r := 15) (s := 11)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h15, h16⟩ := t0_15_16; exact ⟨b, h0, h16, h15⟩) (by obtain ⟨b, h0, h11, h16⟩ := t0_11_16; exact ⟨b, h0, h16, h11⟩))
    · rcases choices1_12 v cols with t1_12_13 | t1_12_14 | t1_12_17 | t1_12_18
      · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 4 5))
        let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 5 8)).trans (Equiv.swap 6 9)).trans (Equiv.swap 7 10)).trans (Equiv.swap 15 16))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 11 16
          exact t0_11_16
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 15 17
          exact t0_15_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 13 := by
          apply move_triple
          change HasTriple M 1 12 13
          exact t1_12_13
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inl (⟨move1, move2, move3⟩)⟩
      · let e : Equiv.Perm (Fin 6) := (((Equiv.refl (Fin 6)).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5))
        let π : Equiv.Perm (Fin 19) := (((((((Equiv.refl (Fin 19)).trans (Equiv.swap 3 4)).trans (Equiv.swap 5 8)).trans (Equiv.swap 6 10)).trans (Equiv.swap 7 9)).trans (Equiv.swap 13 14)).trans (Equiv.swap 15 16))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 11 16
          exact t0_11_16
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 15 17
          exact t0_15_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 13 := by
          apply move_triple
          change HasTriple M 1 12 14
          exact t1_12_14
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inl (⟨move1, move2, move3⟩)⟩
      · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 4 5))
        let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 5 8)).trans (Equiv.swap 6 9)).trans (Equiv.swap 7 10)).trans (Equiv.swap 15 16))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 11 16
          exact t0_11_16
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 15 17
          exact t0_15_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 17 := by
          apply move_triple
          change HasTriple M 1 12 17
          exact t1_12_17
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inr (⟨move1, move2, move3⟩)⟩
      · exfalso
        exact (by decide : (12 : Fin 19) ≠ 0)
          (triple_unique v (p := 1) (q := 18) (r := 12) (s := 0)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h1, h12, h18⟩ := t1_12_18; exact ⟨b, h1, h18, h12⟩) (by obtain ⟨b, h0, h1, h18⟩ := pin0; exact ⟨b, h1, h18, h0⟩))
    · exfalso
      exact (by decide : (15 : Fin 19) ≠ 1)
        (triple_unique v (p := 0) (q := 18) (r := 15) (s := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h15, h18⟩ := t0_15_18; exact ⟨b, h0, h18, h15⟩) (by obtain ⟨b, h0, h1, h18⟩ := pin0; exact ⟨b, h0, h18, h1⟩))
  · rcases choices0_15 v cols with t0_15_11 | t0_15_16 | t0_15_17 | t0_15_18
    · exfalso
      exact (by decide : (15 : Fin 19) ≠ 17)
        (triple_unique v (p := 0) (q := 11) (r := 15) (s := 17)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h15, h11⟩ := t0_15_11; exact ⟨b, h0, h11, h15⟩) t0_11_17)
    · rcases choices1_12 v cols with t1_12_13 | t1_12_14 | t1_12_17 | t1_12_18
      · let e : Equiv.Perm (Fin 6) := (((Equiv.refl (Fin 6)).trans (Equiv.swap 0 4)).trans (Equiv.swap 0 5))
        let π : Equiv.Perm (Fin 19) := (((((((((Equiv.refl (Fin 19)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 7)).trans (Equiv.swap 2 8)).trans (Equiv.swap 3 9)).trans (Equiv.swap 4 10)).trans (Equiv.swap 11 15)).trans (Equiv.swap 11 16))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 15 16
          exact t0_15_16
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 11 17
          exact t0_11_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 13 := by
          apply move_triple
          change HasTriple M 1 12 13
          exact t1_12_13
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inl (⟨move1, move2, move3⟩)⟩
      · let e : Equiv.Perm (Fin 6) := ((((Equiv.refl (Fin 6)).trans (Equiv.swap 0 4)).trans (Equiv.swap 2 3)).trans (Equiv.swap 0 5))
        let π : Equiv.Perm (Fin 19) := (((((((((((Equiv.refl (Fin 19)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 6)).trans (Equiv.swap 2 8)).trans (Equiv.swap 4 10)).trans (Equiv.swap 3 9)).trans (Equiv.swap 3 4)).trans (Equiv.swap 11 15)).trans (Equiv.swap 13 14)).trans (Equiv.swap 11 16))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 15 16
          exact t0_15_16
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 11 17
          exact t0_11_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 13 := by
          apply move_triple
          change HasTriple M 1 12 14
          exact t1_12_14
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inl (⟨move1, move2, move3⟩)⟩
      · let e : Equiv.Perm (Fin 6) := (((Equiv.refl (Fin 6)).trans (Equiv.swap 0 4)).trans (Equiv.swap 0 5))
        let π : Equiv.Perm (Fin 19) := (((((((((Equiv.refl (Fin 19)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 7)).trans (Equiv.swap 2 8)).trans (Equiv.swap 3 9)).trans (Equiv.swap 4 10)).trans (Equiv.swap 11 15)).trans (Equiv.swap 11 16))
        have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 1 18 := by
          apply move_triple
          change HasTriple M 0 1 18
          exact pin0
        have move1 : HasTriple (relabel M e (Equiv.refl _) π) 0 11 15 := by
          apply move_triple
          change HasTriple M 0 15 16
          exact t0_15_16
        have move2 : HasTriple (relabel M e (Equiv.refl _) π) 0 16 17 := by
          apply move_triple
          change HasTriple M 0 11 17
          exact t0_11_17
        have move3 : HasTriple (relabel M e (Equiv.refl _) π) 1 12 17 := by
          apply move_triple
          change HasTriple M 1 12 17
          exact t1_12_17
        refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
          move_fixed cols e π (by decide), move0, Or.inr (⟨move1, move2, move3⟩)⟩
      · exfalso
        exact (by decide : (12 : Fin 19) ≠ 0)
          (triple_unique v (p := 1) (q := 18) (r := 12) (s := 0)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h1, h12, h18⟩ := t1_12_18; exact ⟨b, h1, h18, h12⟩) (by obtain ⟨b, h0, h1, h18⟩ := pin0; exact ⟨b, h1, h18, h0⟩))
    · exfalso
      exact (by decide : (15 : Fin 19) ≠ 11)
        (triple_unique v (p := 0) (q := 17) (r := 15) (s := 11)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h15, h17⟩ := t0_15_17; exact ⟨b, h0, h17, h15⟩) (by obtain ⟨b, h0, h11, h17⟩ := t0_11_17; exact ⟨b, h0, h17, h11⟩))
    · exfalso
      exact (by decide : (15 : Fin 19) ≠ 1)
        (triple_unique v (p := 0) (q := 18) (r := 15) (s := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h15, h18⟩ := t0_15_18; exact ⟨b, h0, h18, h15⟩) (by obtain ⟨b, h0, h1, h18⟩ := pin0; exact ⟨b, h0, h18, h1⟩))
  · exfalso
    exact (by decide : (11 : Fin 19) ≠ 1)
      (triple_unique v (p := 0) (q := 18) (r := 11) (s := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h0, h11, h18⟩ := t0_11_18; exact ⟨b, h0, h18, h11⟩) (by obtain ⟨b, h0, h1, h18⟩ := pin0; exact ⟨b, h0, h18, h1⟩))

def H1 : Prop :=
  ∀ M : Model, Valid M → (∀ p, A M (.inl p) = D p) → Seed M →
    Pattern1 M → False

def H2 : Prop :=
  ∀ M : Model, Valid M → (∀ p, A M (.inl p) = D p) → Seed M →
    Pattern2 M → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  rintro ⟨M, v, cols, a, b, c⟩
  obtain ⟨N, vN, cN, sN, patterns⟩ := normalize M v cols ⟨0, a, b, c⟩
  rcases patterns with pattern | pattern
  · exact h1 N vN cN sN pattern
  · exact h2 N vN cN sN pattern

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
