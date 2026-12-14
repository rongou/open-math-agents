import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Fintype.Fin

/-! Fix the 3-secants through two selected points using the heavy-line layout. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5],
    [3, 4, 5], [1], [2], [3], [4], [5], [5], [5], []] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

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

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y, yes, only⟩ := h
  refine ⟨e.symm y, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using yes
  · intro x hx
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using only (e x) hx

private def reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M ((Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))) l)
    ((Equiv.sumCongr t (Equiv.refl (Fin 92))) p)

private lemma valid_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (v : Valid M) : Valid (reindex e t M) := by
  rcases v with ⟨rowSizes, colSizes, rowPairs, colPairs, aSizes, bSizes, cSizes, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))
  let c := Equiv.sumCongr t (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rowSizes (r l))
  · intro p
    exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (colSizes (c p))
  · intro l m ne
    exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
  · intro p q ne
    exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
  · intro a
    exact (card_filter_relabel t (fun p => M (.inl (e a)) (.inl p) = true)).trans (aSizes (e a))
  · intro b
    exact (card_filter_relabel t (fun p => M (.inr (.inl b)) (.inl p) = true)).trans (bSizes b)
  · intro d
    exact (card_filter_relabel t (fun p => M (.inr (.inr d)) (.inl p) = true)).trans (cSizes d)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inl (t p)) = true).card = 9
    rw [card_filter_relabel e (fun a => M (.inl a) (.inl (t p)) = true)]
    exact inside (t p)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inr p) = true).card = 4
    rw [card_filter_relabel e (fun a => M (.inl a) (.inr p) = true)]
    exact outside p

private lemma fixed_reindex {D : Fin 19 → Finset (Fin 6)}
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (fixed : ∀ p, A M (.inl p) = D p)
    (automorphism : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) :
    ∀ p, A (reindex e t M) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl (e a)) (.inl (t p)) = true ↔ a ∈ D p
  rw [← mem_A, fixed]
  exact (automorphism p a).symm


private def Base (M : Model) : Prop :=
  Valid M ∧ ∀ p, A M (.inl p) = D p

private lemma flip {M : Model} {p q r : Fin 19}
    (h : Triple M p q r) : Triple M p r q := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hp, hr, hq⟩

-- A pair of selected points determines a unique 3-secant and hence a unique third point.
private lemma third_unique {M : Model} (base : Base M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h : Triple M p q r) (k : Triple M p q s) : r = s := by
  obtain ⟨b, bp, bq, br⟩ := h
  obtain ⟨c, cp, cq, cs⟩ := k
  obtain ⟨_, _, only⟩ := base.1.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have eq := (only (.inr (.inl b)) ⟨bp, bq⟩).trans
    (only (.inr (.inl c)) ⟨cp, cq⟩).symm
  have bc : b = c := Sum.inl.inj (Sum.inr.inj eq)
  subst c
  let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
  have size : S.card = 3 := base.1.2.2.2.2.2.1 b
  by_contra rs
  have incl : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have bound := card_le_card incl
  simp [pq, rp.symm, rq.symm, sp.symm, sq.symm, rs, size] at bound

private lemma base_reindex {M : Model} (base : Base M)
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (preserve : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) : Base (reindex e t M) :=
  ⟨valid_reindex e t M base.1, fixed_reindex e t M base.2 preserve⟩

-- All three 3-secants through point 10 are forced in both layouts.
private lemma star_ten {M : Model} (base : Base M) (seed : Triple M 2 10 18) :
    Triple M 10 0 12 ∧ Triple M 10 1 11 := by
  obtain ⟨b, h2, h10, h18⟩ := seed
  have anchor : Triple M 10 18 2 := ⟨b, h10, h18, h2⟩
  obtain ⟨r, hr0, hr1, rd0, rd1, hit⟩ :=
    triangle M base.1 base.2 10 0 (by decide) (by decide)
  have opts : ∀ r : Fin 19, r ≠ 10 → r ≠ 0 → Disjoint (D r) (D 10) →
      Disjoint (D r) (D 0) → r = 12 ∨ r = 18 := by decide
  have first : Triple M 10 0 12 := by
    rcases opts r hr0 hr1 rd0 rd1 with rfl | rfl
    · exact hit
    · exact (by decide : (0 : Fin 19) ≠ 2)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (flip hit) anchor) |>.elim
  obtain ⟨s, hs0, hs1, sd0, sd1, other⟩ :=
    triangle M base.1 base.2 10 1 (by decide) (by decide)
  have more : ∀ s : Fin 19, s ≠ 10 → s ≠ 1 → Disjoint (D s) (D 10) →
      Disjoint (D s) (D 1) → s = 11 ∨ s = 18 := by decide
  refine ⟨first, ?_⟩
  rcases more s hs0 hs1 sd0 sd1 with rfl | rfl
  · exact other
  · exact (by decide : (1 : Fin 19) ≠ 2)
      (third_unique base (by decide) (by decide) (by decide)
        (by decide) (by decide) (flip other) anchor) |>.elim

private def StarA (M : Model) : Prop :=
  Triple M 2 3 15 ∧
  Triple M 2 6 16 ∧
  Triple M 2 9 13 ∧
  Triple M 2 10 18 ∧
  Triple M 2 14 17

-- Classify the matching of neighbors of point 2 under the layout symmetries.
set_option maxHeartbeats 3000000 in
private lemma normalize (M : Model) (base : Base M) :
    ∃ N : Model, Base N ∧ StarA N := by
  obtain ⟨r, hn, hp, dn, dp, h10⟩ :=
    triangle M base.1 base.2 2 10 (by decide) (by decide)
  have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 10 →
      Disjoint (D r) (D 2) → Disjoint (D r) (D 10) →
      r = 18 := by decide
  rcases opts r hn hp dn dp with rfl
  obtain ⟨r, hn, hp, dn, dp, h9⟩ :=
    triangle M base.1 base.2 2 9 (by decide) (by decide)
  have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 9 →
      Disjoint (D r) (D 2) → Disjoint (D r) (D 9) →
      r = 13 ∨ r = 14 ∨ r = 18 := by decide
  rcases opts r hn hp dn dp with rfl | rfl | rfl
  ·
    obtain ⟨r, hn, hp, dn, dp, h6⟩ :=
      triangle M base.1 base.2 2 6 (by decide) (by decide)
    have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 6 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 6) →
        r = 13 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
    ·
      exact (by decide : (6 : Fin 19) ≠ 9)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip h6) (flip h9)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h16⟩ :=
        triangle M base.1 base.2 2 16 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 16) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h17⟩ :=
          triangle M base.1 base.2 2 17 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 17) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (17 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h16)) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) h6) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 9)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h9)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨flip h16, h6, h9, h10, flip h17⟩
        ·
          exact (by decide : (17 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h10)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 15)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) h6) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 9)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h9)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
          triangle M base.1 base.2 2 3 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
            r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (3 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h16)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h6)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) h16) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16 * Equiv.swap 15 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨h3, h6, h9, h10, flip h16⟩
        ·
          exact (by decide : (3 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h10)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
        triangle M base.1 base.2 2 15 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h17⟩ :=
          triangle M base.1 base.2 2 17 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 17) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (17 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h15)) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) h6) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 9)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h9)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.refl _
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨flip h15, h6, h9, h10, flip h17⟩
        ·
          exact (by decide : (17 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h10)) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) h6) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 9)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) (flip h9)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
          triangle M base.1 base.2 2 3 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
            r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (3 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h15)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) h15) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h6)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 15 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨h3, h6, h9, h10, flip h15⟩
        ·
          exact (by decide : (3 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h10)) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
        triangle M base.1 base.2 2 15 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h16⟩ :=
          triangle M base.1 base.2 2 16 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 16) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (16 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h15)) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) h6) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 9)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h9)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 16 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨flip h15, h6, h9, h10, flip h16⟩
        ·
          exact (by decide : (16 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h10)) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) h6) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 9)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) (flip h9)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
          triangle M base.1 base.2 2 3 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
            r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (3 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h15)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) h15) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 15 17 * Equiv.swap 15 16
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨h3, h6, h9, h10, flip h15⟩
        ·
          exact (by decide : (3 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h6)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h10)) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) (flip h10)) |>.elim
    ·
      exact (by decide : (6 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip h6) (flip h10)) |>.elim
  ·
    obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
      triangle M base.1 base.2 2 3 (by decide) (by decide)
    have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
        r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
    ·
      exact (by decide : (3 : Fin 19) ≠ 9)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip h3) (flip h9)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h16⟩ :=
        triangle M base.1 base.2 2 16 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 16) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        exact (by decide : (16 : Fin 19) ≠ 15)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) h3) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h17⟩ :=
          triangle M base.1 base.2 2 17 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 17) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (17 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) h3) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h16)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 3 4
          let t : Equiv.Perm (Fin 19) := Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14 * Equiv.swap 15 16
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨flip h16, h3, h9, h10, flip h17⟩
        ·
          exact (by decide : (17 : Fin 19) ≠ 9)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h9)) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h10)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h6⟩ :=
          triangle M base.1 base.2 2 6 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 6 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 6) →
            r = 13 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (6 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h16)) |>.elim
        ·
          exact (by decide : (6 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h3)) |>.elim
        ·
          exact (by decide : (6 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) h16) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 3 4
          let t : Equiv.Perm (Fin 19) := Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14 * Equiv.swap 15 16 * Equiv.swap 15 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨h6, h3, h9, h10, flip h16⟩
        ·
          exact (by decide : (6 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h10)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 9)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h9)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
        triangle M base.1 base.2 2 15 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        exact (by decide : (15 : Fin 19) ≠ 16)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) h3) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h17⟩ :=
          triangle M base.1 base.2 2 17 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 17) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (17 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) h3) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h15)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 3 4
          let t : Equiv.Perm (Fin 19) := Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨flip h15, h3, h9, h10, flip h17⟩
        ·
          exact (by decide : (17 : Fin 19) ≠ 9)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h9)) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h10)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h6⟩ :=
          triangle M base.1 base.2 2 6 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 6 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 6) →
            r = 13 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (6 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h15)) |>.elim
        ·
          exact (by decide : (6 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) h15) |>.elim
        ·
          exact (by decide : (6 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h3)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 3 4
          let t : Equiv.Perm (Fin 19) := Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14 * Equiv.swap 15 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨h6, h3, h9, h10, flip h15⟩
        ·
          exact (by decide : (6 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h10)) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 9)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) (flip h9)) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
        triangle M base.1 base.2 2 15 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        exact (by decide : (15 : Fin 19) ≠ 17)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) h3) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h16⟩ :=
          triangle M base.1 base.2 2 16 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 16) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (16 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) h3) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h15)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 3 4
          let t : Equiv.Perm (Fin 19) := Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14 * Equiv.swap 16 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨flip h15, h3, h9, h10, flip h16⟩
        ·
          exact (by decide : (16 : Fin 19) ≠ 9)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h9)) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h10)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h6⟩ :=
          triangle M base.1 base.2 2 6 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 6 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 6) →
            r = 13 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (6 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h15)) |>.elim
        ·
          exact (by decide : (6 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) h15) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 3 4
          let t : Equiv.Perm (Fin 19) := Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14 * Equiv.swap 15 17 * Equiv.swap 15 16
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact ⟨h6, h3, h9, h10, flip h15⟩
        ·
          exact (by decide : (6 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h3)) |>.elim
        ·
          exact (by decide : (6 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h6) (flip h10)) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 9)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) (flip h9)) |>.elim
      ·
        exact (by decide : (15 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h15) (flip h10)) |>.elim
    ·
      exact (by decide : (3 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip h3) (flip h10)) |>.elim
  ·
    exact (by decide : (9 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (flip h9) (flip h10)) |>.elim

-- The stabilizer of the chosen star exchanges points 11 and 12 and fixes
-- point 14. On candidates for the chord through 9 and 18 the same symmetry
-- exchanges 4 with 5 and 7 with 8.
private lemma split_chord (M : Model) (base : Base M) (star : StarA M) :
    ∃ N : Model, Base N ∧ StarA N ∧
      (Triple N 9 18 4 ∨ Triple N 9 18 7 ∨ Triple N 9 18 11 ∨ Triple N 9 18 14) := by
  obtain ⟨r, h9, h18, d9, d18, hit⟩ :=
    triangle M base.1 base.2 9 18 (by decide) (by decide)
  have opts : ∀ r : Fin 19, r ≠ 9 → r ≠ 18 → Disjoint (D r) (D 9) →
      Disjoint (D r) (D 18) →
      r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 ∨
        r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
  let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2
  let t : Equiv.Perm (Fin 19) :=
    Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 11 12
  have relabeled : Base (reindex e t M) := base_reindex base e t (by decide)
  obtain ⟨b, b2, b9, b13⟩ := star.2.2.1
  have conflict : Triple M 9 2 13 := ⟨b, b9, b2, b13⟩
  rcases opts r h9 h18 d9 d18 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : (18 : Fin 19) ≠ 13)
      (third_unique base (by decide) (by decide) (by decide)
        (by decide) (by decide) (flip hit) conflict) |>.elim
  · exact ⟨M, base, star, Or.inl hit⟩
  · exact ⟨reindex e t M, relabeled, star, Or.inl hit⟩
  · exact ⟨M, base, star, Or.inr (Or.inl hit)⟩
  · exact ⟨reindex e t M, relabeled, star, Or.inr (Or.inl hit)⟩
  · exact ⟨M, base, star, Or.inr (Or.inr (Or.inl hit))⟩
  · exact ⟨reindex e t M, relabeled, star, Or.inr (Or.inr (Or.inl hit))⟩
  · exact (by decide : (18 : Fin 19) ≠ 2)
      (third_unique base (by decide) (by decide) (by decide)
        (by decide) (by decide) (flip hit) (flip conflict)) |>.elim
  · exact ⟨M, base, star, Or.inr (Or.inr (Or.inr hit))⟩

def H1 : Prop :=
  ∀ M : Model, Base M → StarA M →
    (Triple M 10 0 12 ∧ Triple M 10 1 11) → Triple M 9 18 4 → False


def H2 : Prop :=
  ∀ M : Model, Base M → StarA M →
    (Triple M 10 0 12 ∧ Triple M 10 1 11) → Triple M 9 18 7 → False


def H3 : Prop :=
  ∀ M : Model, Base M → StarA M →
    (Triple M 10 0 12 ∧ Triple M 10 1 11) → Triple M 9 18 11 → False


def H4 : Prop :=
  ∀ M : Model, Base M → StarA M →
    (Triple M 10 0 12 ∧ Triple M 10 1 11) → Triple M 9 18 14 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  rintro ⟨M, valid, fixed⟩
  obtain ⟨N, base, star⟩ := normalize M ⟨valid, fixed⟩
  obtain ⟨P, baseP, starP, chord⟩ := split_chord N base star
  have ten := star_ten baseP starP.2.2.2.1
  rcases chord with hit | hit | hit | hit
  · exact h1 P baseP starP ten hit
  · exact h2 P baseP starP ten hit
  · exact h3 P baseP starP ten hit
  · exact h4 P baseP starP ten hit

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
