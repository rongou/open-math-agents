import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Fintype.Fin

/-! Fix the 3-secants through two selected points using the heavy-line layout. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [0, 5], [2, 5],
    [3, 4, 5], [1], [2], [3], [4], [4], [5], [5], []] : List (List (Fin 6)))[p.val]!).toFinset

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

private def Join (M : Model) (x y : Fin 92) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, L M c (.inr x) = true ∧ L M c (.inr y) = true ∧ L M c (.inl p) = true

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma mem_B {M : Model} {p : Points} {b : Fin 37} :
    b ∈ B M p ↔ T M b p = true := by simp [B]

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

private lemma exterior_point {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (a b : Fin 6)
    (different : a ≠ b) (missing : ∀ p, a ∈ D p → b ∉ D p) :
    ∃ q : Fin 92, A M (.inr q) = {a, b} := by
  obtain ⟨q, hits, _⟩ := valid.2.2.1 (.inl a) (.inl b) (fun eq => different (Sum.inl.inj eq))
  cases q with
  | inl p =>
    have ha : a ∈ D p := fixed p ▸ mem_A.mpr hits.1
    have hb : b ∈ D p := fixed p ▸ mem_A.mpr hits.2
    exact (missing p ha hb).elim
  | inr q =>
    have bound := valid.2.2.2.2.2.2.2.2 q
    have sub : ({a, b} : Finset (Fin 6)) ⊆ A M (.inr q) := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_A.mpr hits.1
      · have eq := mem_singleton.mp hd
        subst d
        exact mem_A.mpr hits.2
    exact ⟨q, (eq_of_subset_of_card_le sub (by simp [different]; omega)).symm⟩

private lemma no_medium (M : Model) (valid : Valid M) {q : Fin 92}
    (double : (A M (.inr q)).card = 2) (b : Fin 37) : T M b (.inr q) ≠ true := by
  intro hit
  have count := valid.2.2.2.2.2.2.2.2 q
  have pos := card_pos.mpr ⟨b, mem_B.mpr hit⟩
  omega

private lemma avoid_at_center (M : Model) (valid : Valid M)
    {q : Fin 92} {p : Fin 19} {c : Fin 68}
    (hq : L M c (.inr q) = true) (hp : L M c (.inl p) = true) {a : Fin 6}
    (ha : a ∈ A M (.inr q)) : a ∉ A M (.inl p) := by
  intro both
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inr q) (.inl p) (by simp)
  have eq := (only (.inl a) ⟨mem_A.mp ha, mem_A.mp both⟩).trans
    (only (.inr (.inr c)) ⟨hq, hp⟩).symm
  cases eq

private lemma find_join (M : Model) (valid : Valid M) {x y : Fin 92}
    (different : x ≠ y) (apart : Disjoint (A M (.inr x)) (A M (.inr y)))
    (double : (A M (.inr x)).card = 2) :
    ∃ p : Fin 19, Join M x y p ∧
      Disjoint (A M (.inl p)) (A M (.inr x) ∪ A M (.inr y)) := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inr x) (.inr y) (fun eq => different (Sum.inr.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (mem_A.mpr hits.1) (mem_A.mpr hits.2)).elim
  · exact (no_medium M valid double b hits.1).elim
  · obtain ⟨p, hp⟩ := card_pos.mp (show
        0 < (univ.filter fun p : Fin 19 => L M c (.inl p) = true).card by
      rw [valid.2.2.2.2.2.2.1 c]
      decide)
    have hit := (mem_filter.mp hp).2
    refine ⟨p, ⟨c, hits.1, hits.2, hit⟩, disjoint_left.mpr ?_⟩
    intro a ha hxy
    rcases mem_union.mp hxy with hx | hy
    · exact avoid_at_center M valid hits.1 hit hx ha
    · exact avoid_at_center M valid hits.2 hit hy ha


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
  Triple M 2 3 14 ∧
  Triple M 2 6 16 ∧
  Triple M 2 8 13 ∧
  Triple M 2 10 18 ∧
  Triple M 2 15 17

private def StarB (M : Model) : Prop :=
  Triple M 2 3 14 ∧
  Triple M 2 6 16 ∧
  Triple M 2 8 15 ∧
  Triple M 2 10 18 ∧
  Triple M 2 13 17

-- Classify the matching of neighbors of point 2 under the layout symmetries.
set_option maxHeartbeats 3000000 in
private lemma normalize (M : Model) (base : Base M) :
    ∃ N : Model, Base N ∧ (StarA N ∨ StarB N) := by
  obtain ⟨r, hn, hp, dn, dp, h10⟩ :=
    triangle M base.1 base.2 2 10 (by decide) (by decide)
  have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 10 →
      Disjoint (D r) (D 2) → Disjoint (D r) (D 10) →
      r = 18 := by decide
  rcases opts r hn hp dn dp with rfl
  obtain ⟨r, hn, hp, dn, dp, h6⟩ :=
    triangle M base.1 base.2 2 6 (by decide) (by decide)
  have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 6 →
      Disjoint (D r) (D 2) → Disjoint (D r) (D 6) →
      r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
  rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl
  ·
    obtain ⟨r, hn, hp, dn, dp, h8⟩ :=
      triangle M base.1 base.2 2 8 (by decide) (by decide)
    have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 8 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 8) →
        r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
    rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl
    ·
      exact (by decide : (8 : Fin 19) ≠ 6)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip h8) (flip h6)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h16⟩ :=
        triangle M base.1 base.2 2 16 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 16) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
          triangle M base.1 base.2 2 15 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
            r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (15 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h16)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) h8) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h6)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) h16) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
          let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 * Equiv.swap 11 12 * Equiv.swap 14 16 * Equiv.swap 15 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inl ⟨flip h16, h8, h6, h10, flip h15⟩
        ·
          exact (by decide : (15 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h10)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 13)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) h6) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 6)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h6)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 8)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h8)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
          triangle M base.1 base.2 2 3 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
            r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (3 : Fin 19) ≠ 8)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h8)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h16)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) h16) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
          let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 * Equiv.swap 11 12 * Equiv.swap 14 16 * Equiv.swap 14 15 * Equiv.swap 14 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inl ⟨h3, h8, h6, h10, h16⟩
        ·
          exact (by decide : (3 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h10)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h16⟩ :=
        triangle M base.1 base.2 2 16 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 16) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h14⟩ :=
          triangle M base.1 base.2 2 14 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 14 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 14) →
            r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (14 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h16)) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) h8) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h6)) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) h16) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
          let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 * Equiv.swap 11 12 * Equiv.swap 14 17 * Equiv.swap 14 15 * Equiv.swap 14 16
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inl ⟨flip h16, h8, h6, h10, flip h14⟩
        ·
          exact (by decide : (14 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h10)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 13)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) h6) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 6)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h6)) |>.elim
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
          exact (by decide : (3 : Fin 19) ≠ 8)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h8)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) h16) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
          let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 * Equiv.swap 11 12 * Equiv.swap 14 17 * Equiv.swap 15 16
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inl ⟨h3, h8, h6, h10, h16⟩
        ·
          exact (by decide : (3 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h10)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 8)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h8)) |>.elim
      ·
        exact (by decide : (16 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h16) (flip h10)) |>.elim
    ·
      exact (by decide : (8 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip h8) (flip h10)) |>.elim
  ·
    obtain ⟨r, hn, hp, dn, dp, h8⟩ :=
      triangle M base.1 base.2 2 8 (by decide) (by decide)
    have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 8 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 8) →
        r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
    rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl
    ·
      obtain ⟨r, hn, hp, dn, dp, h14⟩ :=
        triangle M base.1 base.2 2 14 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 14 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 14) →
          r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
          triangle M base.1 base.2 2 15 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
            r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (15 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h14)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) h8) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 8)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h8)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h6)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.refl _
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inl ⟨flip h14, h6, h8, h10, h15⟩
        ·
          exact (by decide : (15 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h10)) |>.elim
      ·
        exact (by decide : (14 : Fin 19) ≠ 13)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h14) h8) |>.elim
      ·
        exact (by decide : (14 : Fin 19) ≠ 8)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h14) (flip h8)) |>.elim
      ·
        exact (by decide : (14 : Fin 19) ≠ 6)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h14) (flip h6)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
          triangle M base.1 base.2 2 3 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
            r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (3 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) h14) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 14 15
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inl ⟨h3, h6, h8, h10, h14⟩
        ·
          exact (by decide : (3 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h6)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h14)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h10)) |>.elim
      ·
        exact (by decide : (14 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h14) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
        triangle M base.1 base.2 2 3 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
          r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        exact (by decide : (3 : Fin 19) ≠ 8)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h8)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h17⟩ :=
          triangle M base.1 base.2 2 17 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 17) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (17 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) h3) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) h6) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 14 15
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inr ⟨h3, h6, h8, h10, flip h17⟩
        ·
          exact (by decide : (17 : Fin 19) ≠ 8)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h8)) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h3)) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h10)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 6)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h6)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
          triangle M base.1 base.2 2 15 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
            r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (15 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) h3) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) h8) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
          let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 * Equiv.swap 11 12 * Equiv.swap 14 16 * Equiv.swap 14 15 * Equiv.swap 14 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inr ⟨h3, h8, h6, h10, flip h15⟩
        ·
          exact (by decide : (15 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h6)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h3)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h10)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
        triangle M base.1 base.2 2 3 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
          r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h17⟩ :=
          triangle M base.1 base.2 2 17 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 17) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (17 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) h3) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) h6) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.refl _
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inr ⟨h3, h6, h8, h10, flip h17⟩
        ·
          exact (by decide : (17 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h3)) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 8)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h8)) |>.elim
        ·
          exact (by decide : (17 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h17) (flip h10)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 8)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h8)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 6)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h6)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h14⟩ :=
          triangle M base.1 base.2 2 14 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 14 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 14) →
            r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (14 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) h3) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) h8) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
          let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 * Equiv.swap 11 12 * Equiv.swap 14 17 * Equiv.swap 15 16
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inr ⟨h3, h8, h6, h10, flip h14⟩
        ·
          exact (by decide : (14 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h6)) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h3)) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h10)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h10)) |>.elim
    ·
      exact (by decide : (8 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip h8) (flip h10)) |>.elim
  ·
    obtain ⟨r, hn, hp, dn, dp, h8⟩ :=
      triangle M base.1 base.2 2 8 (by decide) (by decide)
    have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 8 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 8) →
        r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
    rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl
    ·
      obtain ⟨r, hn, hp, dn, dp, h14⟩ :=
        triangle M base.1 base.2 2 14 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 14 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 14) →
          r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
          triangle M base.1 base.2 2 15 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
            r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (15 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h14)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) h8) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 8)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h8)) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 16 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inl ⟨flip h14, h6, h8, h10, h15⟩
        ·
          exact (by decide : (15 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h6)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h10)) |>.elim
      ·
        exact (by decide : (14 : Fin 19) ≠ 13)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h14) h8) |>.elim
      ·
        exact (by decide : (14 : Fin 19) ≠ 8)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h14) (flip h8)) |>.elim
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
                (by decide) (by decide) (flip h3) h14) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 14 15 * Equiv.swap 16 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inl ⟨h3, h6, h8, h10, h14⟩
        ·
          exact (by decide : (3 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h14)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h6)) |>.elim
        ·
          exact (by decide : (3 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h3) (flip h10)) |>.elim
      ·
        exact (by decide : (14 : Fin 19) ≠ 6)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h14) (flip h6)) |>.elim
      ·
        exact (by decide : (14 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h14) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
        triangle M base.1 base.2 2 3 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
          r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        exact (by decide : (3 : Fin 19) ≠ 8)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h8)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h16⟩ :=
          triangle M base.1 base.2 2 16 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 16) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (16 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) h3) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) h6) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 14 15 * Equiv.swap 16 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inr ⟨h3, h6, h8, h10, flip h16⟩
        ·
          exact (by decide : (16 : Fin 19) ≠ 8)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h8)) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h3)) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h10)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h15⟩ :=
          triangle M base.1 base.2 2 15 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 15) →
            r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (15 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) h3) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) h8) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
          let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 * Equiv.swap 11 12 * Equiv.swap 14 16 * Equiv.swap 15 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inr ⟨h3, h8, h6, h10, flip h15⟩
        ·
          exact (by decide : (15 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h3)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h6)) |>.elim
        ·
          exact (by decide : (15 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h15) (flip h10)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 6)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h6)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h10)) |>.elim
    ·
      obtain ⟨r, hn, hp, dn, dp, h3⟩ :=
        triangle M base.1 base.2 2 3 (by decide) (by decide)
      have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 3) →
          r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
      rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl
      ·
        obtain ⟨r, hn, hp, dn, dp, h16⟩ :=
          triangle M base.1 base.2 2 16 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 16) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (16 : Fin 19) ≠ 14)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) h3) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) h6) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.refl _
          let t : Equiv.Perm (Fin 19) := Equiv.swap 16 17
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inr ⟨h3, h6, h8, h10, flip h16⟩
        ·
          exact (by decide : (16 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h3)) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 8)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h8)) |>.elim
        ·
          exact (by decide : (16 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h16) (flip h10)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 8)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h8)) |>.elim
      ·
        obtain ⟨r, hn, hp, dn, dp, h14⟩ :=
          triangle M base.1 base.2 2 14 (by decide) (by decide)
        have opts : ∀ r : Fin 19, r ≠ 2 → r ≠ 14 →
            Disjoint (D r) (D 2) → Disjoint (D r) (D 14) →
            r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        rcases opts r hn hp dn dp with rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact (by decide : (14 : Fin 19) ≠ 16)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) h3) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 15)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) h8) |>.elim
        ·
          let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
          let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 * Equiv.swap 11 12 * Equiv.swap 14 17 * Equiv.swap 14 15 * Equiv.swap 14 16
          refine ⟨reindex e t M, base_reindex base e t (by decide), ?_⟩
          exact Or.inr ⟨h3, h8, h6, h10, flip h14⟩
        ·
          exact (by decide : (14 : Fin 19) ≠ 3)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h3)) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 6)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h6)) |>.elim
        ·
          exact (by decide : (14 : Fin 19) ≠ 10)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip h14) (flip h10)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 6)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h6)) |>.elim
      ·
        exact (by decide : (3 : Fin 19) ≠ 10)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (flip h3) (flip h10)) |>.elim
    ·
      exact (by decide : (8 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip h8) (flip h10)) |>.elim
  ·
    exact (by decide : (6 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (flip h6) (flip h10)) |>.elim

private def Exterior (M : Model) (x y : Fin 92) : Prop :=
  A M (.inr x) = {1, 5} ∧ A M (.inr y) = {2, 4} ∧
    (Join M x y 3 ∨ Join M x y 13 ∨ Join M x y 18)

private lemma exterior_centers (M : Model) (base : Base M) :
    ∃ x y : Fin 92, Exterior M x y := by
  obtain ⟨x, hx⟩ := exterior_point M base.1 base.2 1 5 (by decide) (by decide)
  obtain ⟨y, hy⟩ := exterior_point M base.1 base.2 2 4 (by decide) (by decide)
  have different : x ≠ y := by
    rintro rfl
    exact (by decide : ({1, 5} : Finset (Fin 6)) ≠ {2, 4}) (hx.symm.trans hy)
  obtain ⟨p, join, sep⟩ := find_join M base.1 different
    (by rw [hx, hy]; decide) (by rw [hx]; decide)
  have centers : ∀ p : Fin 19, Disjoint (D p) (({1, 5} : Finset (Fin 6)) ∪ {2, 4}) →
      p = 3 ∨ p = 13 ∨ p = 18 := by decide
  rw [base.2, hx, hy] at sep
  refine ⟨x, y, hx, hy, ?_⟩
  rcases centers p sep with rfl | rfl | rfl
  · exact Or.inl join
  · exact Or.inr (Or.inl join)
  · exact Or.inr (Or.inr join)

def H1 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → StarA M →
    (Triple M 10 0 12 ∧ Triple M 10 1 11) → Exterior M x y → False


def H2 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → StarB M →
    (Triple M 10 0 12 ∧ Triple M 10 1 11) → Exterior M x y → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2
  rintro ⟨M, valid, fixed⟩
  obtain ⟨N, base, star⟩ := normalize M ⟨valid, fixed⟩
  obtain ⟨x, y, exterior⟩ := exterior_centers N base
  rcases star with ha | hb
  · exact h1 N x y base ha (star_ten base ha.2.2.2.1) exterior
  · exact h2 N x y base hb (star_ten base hb.2.2.2.1) exterior

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
