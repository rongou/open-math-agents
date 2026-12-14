import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Classify the selected secants under the layout symmetries. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ Fin 37
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5],
    [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr b) p = true

private def Valid (M : Model) : Prop :=
  (∀ r, (univ.filter fun p => M r p = true).card = 11) ∧
  (∀ r s, r ≠ s → ∀ p q,
    M r p = true → M s p = true →
    M r q = true → M s q = true → p = q) ∧
  (∀ b : Fin 37,
    (univ.filter fun p : Fin 19 => M (.inr b) (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19,
    (B M (.inl p)).card +
    2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card = 9) ∧
  (∀ p : Fin 92,
    (univ.filter fun b : Fin 37 => M (.inr b) (.inr p) = true).card +
    2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inr p) = true).card = 4)

private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr b)

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma compatible {M : Model} (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (b : Fin 37) {p q : Fin 19}
    (ne : p ≠ q) (hp : T M b (.inl p) = true) (hq : T M b (.inl q) = true) :
    Disjoint (D p) (D q) := by
  apply disjoint_left.mpr
  intro a ha hb
  apply ne
  exact Sum.inl.inj (valid.2.1 (.inl a) (.inr b) (by simp) _ _
    (mem_A.mp (fixed p ▸ ha)) hp (mem_A.mp (fixed q ▸ hb)) hq)

-- The two other points on each 3-secant through p exhaust its disjoint-support neighbors.
private lemma covering {M : Model} (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p : Fin 19) :
    (univ.filter fun q : Fin 19 => q ≠ p ∧ Disjoint (D q) (D p)) =
      (B M (.inl p)).biUnion (fun b =>
        (univ.filter fun q : Fin 19 => T M b (.inl q) = true).erase p) := by
  let S := B M (.inl p)
  let N := univ.filter fun q : Fin 19 => q ≠ p ∧ Disjoint (D q) (D p)
  let U (b : Fin 37) := (univ.filter fun q : Fin 19 => T M b (.inl q) = true).erase p
  have hits (b) (hb : b ∈ S) : T M b (.inl p) = true := (mem_filter.mp hb).2
  have other (b q) (hq : q ∈ U b) : T M b (.inl q) = true :=
    (mem_filter.mp (mem_erase.mp hq).2).2
  have apart : (S : Set (Fin 37)).PairwiseDisjoint U := by
    intro b hb c hc ne
    apply disjoint_left.mpr
    intro q qb qc
    exact (mem_erase.mp qb).1 (Sum.inl.inj
      (valid.2.1 (.inr b) (.inr c) (fun h => ne (Sum.inr.inj h)) _ _
        (other b q qb) (other c q qc) (hits b hb) (hits c hc)))
  have count : (S.biUnion U).card = S.card * 2 := by
    rw [card_biUnion apart]
    calc
      _ = ∑ _b ∈ S, 2 := by
        apply sum_congr rfl
        intro b hb
        change ((univ.filter fun q : Fin 19 => T M b (.inl q) = true).erase p).card = 2
        have hp : p ∈ (univ.filter fun q : Fin 19 => T M b (.inl q) = true) :=
          mem_filter.mpr ⟨mem_univ _, hits b hb⟩
        rw [card_erase_of_mem hp, valid.2.2.1 b]
      _ = _ := by simp
  have degree : S.card + 2 * (D p).card = 9 := by
    rw [← fixed p]
    exact valid.2.2.2.1 p
  have expected : N.card + 4 * (D p).card = 18 := by
    exact (by decide : ∀ p : Fin 19,
      (univ.filter fun q : Fin 19 => q ≠ p ∧ Disjoint (D q) (D p)).card +
      4 * (D p).card = 18) p
  symm
  apply eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨b, hb, qb⟩ := mem_biUnion.mp hq
    have ne := (mem_erase.mp qb).1
    exact mem_filter.mpr ⟨mem_univ _, ne, compatible valid fixed b ne (other b q qb) (hits b hb)⟩
  · change N.card ≤ (S.biUnion U).card
    omega

private lemma triangle (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  have hq : q ∈ (univ.filter fun s : Fin 19 => s ≠ p ∧ Disjoint (D s) (D p)) :=
    mem_filter.mpr ⟨mem_univ _, neq.symm, apart.symm⟩
  rw [covering valid fixed p] at hq
  obtain ⟨b, bp, bq⟩ := mem_biUnion.mp hq
  have hp := (mem_filter.mp bp).2
  have hq := (mem_filter.mp (mem_erase.mp bq).2).2
  let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
  have size : S.card = 3 := valid.2.2.1 b
  have third : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
    by_contra! no
    have incl : S ⊆ {p, q} := by
      intro s hs
      by_cases sp : s = p
      · simp [sp]
      · simp [no s hs sp]
    have le := card_le_card incl
    simp [neq, size] at le
  obtain ⟨r, hr, rp, rq⟩ := third
  have h : T M b (.inl r) = true := (mem_filter.mp hr).2
  exact ⟨r, rp, rq, compatible valid fixed b rp h hp, compatible valid fixed b rq h hq, b, hp, hq, h⟩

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
  fun l p => M ((Equiv.sumCongr e (Equiv.refl (Fin 37))) l)
    ((Equiv.sumCongr t (Equiv.refl (Fin 92))) p)

private lemma valid_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (v : Valid M) : Valid (reindex e t M) := by
  rcases v with ⟨rows, pair, three, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.refl (Fin 37))
  let c := Equiv.sumCongr t (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
  · intro l m ne p q lp mp lq mq
    exact c.injective (pair (r l) (r m) (fun h => ne (r.injective h)) (c p) (c q) lp mp lq mq)
  · intro b
    exact (card_filter_relabel t (fun p => T M b (.inl p) = true)).trans (three b)
  · intro p
    change (B M (.inl (t p))).card +
      2 * (univ.filter fun a => M (.inl (e a)) (.inl (t p)) = true).card = 9
    rw [card_filter_relabel e (fun a => M (.inl a) (.inl (t p)) = true)]
    exact inside (t p)
  · intro p
    change (B M (.inr p)).card +
      2 * (univ.filter fun a => M (.inl (e a)) (.inr p) = true).card = 4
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
  have bc : b = c := by
    by_contra ne
    exact pq (Sum.inl.inj (base.1.2.1 (.inr b) (.inr c)
      (fun h => ne (Sum.inr.inj h)) _ _ bp cp bq cq))
  subst c
  let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
  have size : S.card = 3 := base.1.2.2.1 b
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

private lemma rotate {M : Model} {p q r : Fin 19}
    (h : Triple M p q r) : Triple M q r p := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hq, hr, hp⟩

set_option maxHeartbeats 6000000 in
private lemma eliminate
    (h1 : ∀ M : Model, Base M →
    Triple M 0 8 15 →
    Triple M 2 5 13 →
    Triple M 3 6 7 →
    Triple M 4 5 17 →
    Triple M 5 7 12 →
    Triple M 5 8 11 →
    Triple M 5 14 18 →
    Triple M 8 10 16 → False)
    (h2 : ∀ M : Model, Base M →
    Triple M 0 8 15 →
    Triple M 2 5 13 →
    Triple M 3 6 7 →
    Triple M 4 5 17 →
    Triple M 5 7 14 →
    Triple M 5 8 11 →
    Triple M 5 12 18 →
    Triple M 8 10 16 → False)
    (h3 : ∀ M : Model, Base M →
    Triple M 0 8 15 →
    Triple M 2 5 17 →
    Triple M 3 6 7 →
    Triple M 4 5 12 →
    Triple M 5 7 13 →
    Triple M 5 8 11 →
    Triple M 5 14 18 →
    Triple M 8 10 16 → False)
    (h4 : ∀ M : Model, Base M →
    Triple M 0 8 15 →
    Triple M 2 5 17 →
    Triple M 3 6 7 →
    Triple M 4 5 18 →
    Triple M 5 7 13 →
    Triple M 5 8 11 →
    Triple M 5 12 14 →
    Triple M 8 10 16 → False)
    : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨M, rows, pair, three, inside, outside, fixed, b, hp, hq, hr⟩
  have valid : Valid M := ⟨rows, pair, three, inside, outside⟩
  have seed : Triple M 3 6 7 := ⟨b, hp, hq, hr⟩
  have base : Base M := ⟨valid, fixed⟩
  obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 8 (by decide) (by decide)
  have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 8 →
      Disjoint (D r) (D 5) → Disjoint (D r) (D 8) → r = 11 := by decide
  rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl
  have t5_8_11 : Triple M 5 8 11 := hit
  obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 8 (by decide) (by decide)
  have choices : ∀ r : Fin 19, r ≠ 0 → r ≠ 8 →
      Disjoint (D r) (D 0) → Disjoint (D r) (D 8) → r = 15 ∨ r = 16 := by decide
  rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl
  ·
    have t0_8_15 : Triple M 0 8 15 := hit
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 8 10 (by decide) (by decide)
    have choices : ∀ r : Fin 19, r ≠ 8 → r ≠ 10 →
        Disjoint (D r) (D 8) → Disjoint (D r) (D 10) → r = 11 ∨ r = 15 ∨ r = 16 := by decide
    rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
    ·
      exact (by decide : (5 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (rotate t5_8_11) (flip hit))
    ·
      exact (by decide : (0 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (rotate t0_8_15) (flip hit))
    ·
      have t8_10_16 : Triple M 8 10 16 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 4 5 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 4 → r ≠ 5 →
          Disjoint (D r) (D 4) → Disjoint (D r) (D 5) → r = 12 ∨ r = 17 ∨ r = 18 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      ·
        have t4_5_12 : Triple M 4 5 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 7 (by decide) (by decide)
        have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 7 →
            Disjoint (D r) (D 5) → Disjoint (D r) (D 7) → r = 12 ∨ r = 13 ∨ r = 14 := by decide
        rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
        ·
          exact (by decide : (4 : Fin 19) ≠ 7)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t4_5_12) (flip hit))
        ·
          have t5_7_13 : Triple M 5 7 13 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 17 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 17 →
              Disjoint (D r) (D 5) → Disjoint (D r) (D 17) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have t2_5_17 : Triple M 2 5 17 := (rotate (rotate hit))
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_13 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_12) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_17) (flip hit))
            ·
              have t5_14_18 : Triple M 5 14 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.refl _
              refine h3 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_17
                seed
                t4_5_12
                t5_7_13
                t5_8_11
                t5_14_18
                t8_10_16
          ·
            exact (by decide : (12 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) t4_5_12 (rotate (rotate hit)))
          ·
            exact (by decide : (8 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_8_11) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_12) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_13) (flip hit))
          ·
            have t5_14_17 : Triple M 5 14 17 := (flip hit)
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
                Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
            ·
              exact (by decide : (7 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_13) (rotate hit))
            ·
              exact (by decide : (17 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_14_17 (rotate hit))
            ·
              exact (by decide : (14 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_14_17) (rotate hit))
            ·
              have t2_5_18 : Triple M 2 5 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 17 18
              refine h3 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_18
                seed
                t4_5_12
                t5_7_13
                t5_8_11
                t5_14_17
                t8_10_16
        ·
          have t5_7_14 : Triple M 5 7 14 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 17 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 17 →
              Disjoint (D r) (D 5) → Disjoint (D r) (D 17) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have t2_5_17 : Triple M 2 5 17 := (rotate (rotate hit))
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (14 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_14 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_12) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_17) (flip hit))
            ·
              have t5_13_18 : Triple M 5 13 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14
              refine h3 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_17
                seed
                t4_5_12
                t5_7_14
                t5_8_11
                t5_13_18
                t8_10_16
          ·
            exact (by decide : (12 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) t4_5_12 (rotate (rotate hit)))
          ·
            exact (by decide : (8 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_8_11) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_12) (flip hit))
          ·
            have t5_13_17 : Triple M 5 13 17 := (flip hit)
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
                Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_13_17 (rotate hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_14) (rotate hit))
            ·
              exact (by decide : (13 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_13_17) (rotate hit))
            ·
              have t2_5_18 : Triple M 2 5 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 17 18
              refine h3 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_18
                seed
                t4_5_12
                t5_7_14
                t5_8_11
                t5_13_17
                t8_10_16
          ·
            exact (by decide : (7 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_14) (flip hit))
      ·
        have t4_5_17 : Triple M 4 5 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 7 (by decide) (by decide)
        have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 7 →
            Disjoint (D r) (D 5) → Disjoint (D r) (D 7) → r = 12 ∨ r = 13 ∨ r = 14 := by decide
        rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
        ·
          have t5_7_12 : Triple M 5 7 12 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
              Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have t2_5_13 : Triple M 2 5 13 := (rotate (rotate hit))
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_13 (rotate (rotate hit)))
            ·
              exact (by decide : (12 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_12 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_12) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_17) (flip hit))
            ·
              have t5_14_18 : Triple M 5 14 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.refl _
              refine h1 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_13
                seed
                t4_5_17
                t5_7_12
                t5_8_11
                t5_14_18
                t8_10_16
          ·
            exact (by decide : (12 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) t5_7_12 (flip hit))
          ·
            exact (by decide : (8 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_8_11) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_12) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_17) (flip hit))
          ·
            have t5_13_18 : Triple M 5 13 18 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
                Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
            ·
              exact (by decide : (18 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_13_18 (rotate hit))
            ·
              have t2_5_14 : Triple M 2 5 14 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14
              refine h1 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_14
                seed
                t4_5_17
                t5_7_12
                t5_8_11
                t5_13_18
                t8_10_16
            ·
              exact (by decide : (4 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_17) (rotate hit))
            ·
              exact (by decide : (13 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_13_18) (rotate hit))
        ·
          have t5_7_13 : Triple M 5 7 13 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
              Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
          ·
            exact (by decide : (7 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_13) (rotate hit))
          ·
            have t2_5_14 : Triple M 2 5 14 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 18 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 18 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 18) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (14 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_14 (rotate (rotate hit)))
            ·
              exact (by decide : (17 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t4_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (8 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_18 : Triple M 5 12 18 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14
              refine h2 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_14
                seed
                t4_5_17
                t5_7_13
                t5_8_11
                t5_12_18
                t8_10_16
            ·
              exact (by decide : (7 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_13) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_14) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_17) (rotate hit))
          ·
            have t2_5_18 : Triple M 2 5 18 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (18 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_18 (rotate (rotate hit)))
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_13 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_14 : Triple M 5 12 14 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 17 18
              refine h4 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_18
                seed
                t4_5_17
                t5_7_13
                t5_8_11
                t5_12_14
                t8_10_16
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_17) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_18) (flip hit))
        ·
          have t5_7_14 : Triple M 5 7 14 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
              Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
          ·
            have t2_5_13 : Triple M 2 5 13 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 18 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 18 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 18) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (13 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_13 (rotate (rotate hit)))
            ·
              exact (by decide : (17 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t4_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (8 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_18 : Triple M 5 12 18 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.refl _
              refine h2 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_13
                seed
                t4_5_17
                t5_7_14
                t5_8_11
                t5_12_18
                t8_10_16
            ·
              exact (by decide : (2 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_13) (flip hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_14) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_14) (rotate hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_17) (rotate hit))
          ·
            have t2_5_18 : Triple M 2 5 18 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (18 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_18 (rotate (rotate hit)))
            ·
              exact (by decide : (14 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_14 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_13 : Triple M 5 12 13 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 17 18
              refine h4 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_18
                seed
                t4_5_17
                t5_7_14
                t5_8_11
                t5_12_13
                t8_10_16
            ·
              exact (by decide : (4 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_17) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_18) (flip hit))
      ·
        have t4_5_18 : Triple M 4 5 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 7 (by decide) (by decide)
        have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 7 →
            Disjoint (D r) (D 5) → Disjoint (D r) (D 7) → r = 12 ∨ r = 13 ∨ r = 14 := by decide
        rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
        ·
          have t5_7_12 : Triple M 5 7 12 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
              Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have t2_5_13 : Triple M 2 5 13 := (rotate (rotate hit))
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_13 (rotate (rotate hit)))
            ·
              exact (by decide : (12 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_12 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_12) (flip hit))
            ·
              have t5_14_17 : Triple M 5 14 17 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 17 18
              refine h1 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_13
                seed
                t4_5_18
                t5_7_12
                t5_8_11
                t5_14_17
                t8_10_16
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_18) (flip hit))
          ·
            exact (by decide : (12 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) t5_7_12 (flip hit))
          ·
            exact (by decide : (8 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_8_11) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_12) (flip hit))
          ·
            have t5_13_17 : Triple M 5 13 17 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
                Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_13_17 (rotate hit))
            ·
              have t2_5_14 : Triple M 2 5 14 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 17 18
              refine h1 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_14
                seed
                t4_5_18
                t5_7_12
                t5_8_11
                t5_13_17
                t8_10_16
            ·
              exact (by decide : (13 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_13_17) (rotate hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_18) (rotate hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_18) (flip hit))
        ·
          have t5_7_13 : Triple M 5 7 13 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
              Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
          ·
            exact (by decide : (7 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_13) (rotate hit))
          ·
            have t2_5_14 : Triple M 2 5 14 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 17 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 17 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 17) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (14 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_14 (rotate (rotate hit)))
            ·
              exact (by decide : (18 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t4_5_18 (rotate (rotate hit)))
            ·
              exact (by decide : (8 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_17 : Triple M 5 12 17 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 17 18
              refine h2 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_14
                seed
                t4_5_18
                t5_7_13
                t5_8_11
                t5_12_17
                t8_10_16
            ·
              exact (by decide : (7 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_13) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_14) (flip hit))
          ·
            have t2_5_17 : Triple M 2 5 17 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_13 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_14 : Triple M 5 12 14 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.refl _
              refine h4 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_17
                seed
                t4_5_18
                t5_7_13
                t5_8_11
                t5_12_14
                t8_10_16
            ·
              exact (by decide : (2 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_17) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_18) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_18) (rotate hit))
        ·
          have t5_7_14 : Triple M 5 7 14 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
              Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
          ·
            have t2_5_13 : Triple M 2 5 13 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 17 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 17 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 17) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (13 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_13 (rotate (rotate hit)))
            ·
              exact (by decide : (18 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t4_5_18 (rotate (rotate hit)))
            ·
              exact (by decide : (8 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_17 : Triple M 5 12 17 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 17 18
              refine h2 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_13
                seed
                t4_5_18
                t5_7_14
                t5_8_11
                t5_12_17
                t8_10_16
            ·
              exact (by decide : (2 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_13) (flip hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_14) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_14) (rotate hit))
          ·
            have t2_5_17 : Triple M 2 5 17 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (14 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_14 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_13 : Triple M 5 12 13 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14
              refine h4 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_15
                t2_5_17
                seed
                t4_5_18
                t5_7_14
                t5_8_11
                t5_12_13
                t8_10_16
            ·
              exact (by decide : (2 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_17) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_18) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_18) (rotate hit))
  ·
    have t0_8_16 : Triple M 0 8 16 := hit
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 8 10 (by decide) (by decide)
    have choices : ∀ r : Fin 19, r ≠ 8 → r ≠ 10 →
        Disjoint (D r) (D 8) → Disjoint (D r) (D 10) → r = 11 ∨ r = 15 ∨ r = 16 := by decide
    rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
    ·
      exact (by decide : (5 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (rotate t5_8_11) (flip hit))
    ·
      have t8_10_15 : Triple M 8 10 15 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 4 5 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 4 → r ≠ 5 →
          Disjoint (D r) (D 4) → Disjoint (D r) (D 5) → r = 12 ∨ r = 17 ∨ r = 18 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
      ·
        have t4_5_12 : Triple M 4 5 12 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 7 (by decide) (by decide)
        have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 7 →
            Disjoint (D r) (D 5) → Disjoint (D r) (D 7) → r = 12 ∨ r = 13 ∨ r = 14 := by decide
        rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
        ·
          exact (by decide : (4 : Fin 19) ≠ 7)
            (third_unique base (by decide) (by decide) (by decide)
              (by decide) (by decide) (rotate t4_5_12) (flip hit))
        ·
          have t5_7_13 : Triple M 5 7 13 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 17 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 17 →
              Disjoint (D r) (D 5) → Disjoint (D r) (D 17) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have t2_5_17 : Triple M 2 5 17 := (rotate (rotate hit))
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_13 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_12) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_17) (flip hit))
            ·
              have t5_14_18 : Triple M 5 14 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16
              refine h3 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_17
                seed
                t4_5_12
                t5_7_13
                t5_8_11
                t5_14_18
                t8_10_15
          ·
            exact (by decide : (12 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) t4_5_12 (rotate (rotate hit)))
          ·
            exact (by decide : (8 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_8_11) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_12) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_13) (flip hit))
          ·
            have t5_14_17 : Triple M 5 14 17 := (flip hit)
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
                Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
            ·
              exact (by decide : (7 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_13) (rotate hit))
            ·
              exact (by decide : (17 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_14_17 (rotate hit))
            ·
              exact (by decide : (14 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_14_17) (rotate hit))
            ·
              have t2_5_18 : Triple M 2 5 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16 * Equiv.swap 17 18
              refine h3 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_18
                seed
                t4_5_12
                t5_7_13
                t5_8_11
                t5_14_17
                t8_10_15
        ·
          have t5_7_14 : Triple M 5 7 14 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 17 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 17 →
              Disjoint (D r) (D 5) → Disjoint (D r) (D 17) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have t2_5_17 : Triple M 2 5 17 := (rotate (rotate hit))
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (14 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_14 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_12) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_17) (flip hit))
            ·
              have t5_13_18 : Triple M 5 13 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 15 16
              refine h3 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_17
                seed
                t4_5_12
                t5_7_14
                t5_8_11
                t5_13_18
                t8_10_15
          ·
            exact (by decide : (12 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) t4_5_12 (rotate (rotate hit)))
          ·
            exact (by decide : (8 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_8_11) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_12) (flip hit))
          ·
            have t5_13_17 : Triple M 5 13 17 := (flip hit)
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
                Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_13_17 (rotate hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_14) (rotate hit))
            ·
              exact (by decide : (13 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_13_17) (rotate hit))
            ·
              have t2_5_18 : Triple M 2 5 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 15 16 * Equiv.swap 17 18
              refine h3 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_18
                seed
                t4_5_12
                t5_7_14
                t5_8_11
                t5_13_17
                t8_10_15
          ·
            exact (by decide : (7 : Fin 19) ≠ 17)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_14) (flip hit))
      ·
        have t4_5_17 : Triple M 4 5 17 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 7 (by decide) (by decide)
        have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 7 →
            Disjoint (D r) (D 5) → Disjoint (D r) (D 7) → r = 12 ∨ r = 13 ∨ r = 14 := by decide
        rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
        ·
          have t5_7_12 : Triple M 5 7 12 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
              Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have t2_5_13 : Triple M 2 5 13 := (rotate (rotate hit))
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_13 (rotate (rotate hit)))
            ·
              exact (by decide : (12 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_12 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_12) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_17) (flip hit))
            ·
              have t5_14_18 : Triple M 5 14 18 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16
              refine h1 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_13
                seed
                t4_5_17
                t5_7_12
                t5_8_11
                t5_14_18
                t8_10_15
          ·
            exact (by decide : (12 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) t5_7_12 (flip hit))
          ·
            exact (by decide : (8 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_8_11) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_12) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_17) (flip hit))
          ·
            have t5_13_18 : Triple M 5 13 18 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
                Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
            ·
              exact (by decide : (18 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_13_18 (rotate hit))
            ·
              have t2_5_14 : Triple M 2 5 14 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 15 16
              refine h1 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_14
                seed
                t4_5_17
                t5_7_12
                t5_8_11
                t5_13_18
                t8_10_15
            ·
              exact (by decide : (4 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_17) (rotate hit))
            ·
              exact (by decide : (13 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_13_18) (rotate hit))
        ·
          have t5_7_13 : Triple M 5 7 13 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
              Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
          ·
            exact (by decide : (7 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_13) (rotate hit))
          ·
            have t2_5_14 : Triple M 2 5 14 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 18 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 18 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 18) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (14 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_14 (rotate (rotate hit)))
            ·
              exact (by decide : (17 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t4_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (8 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_18 : Triple M 5 12 18 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 15 16
              refine h2 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_14
                seed
                t4_5_17
                t5_7_13
                t5_8_11
                t5_12_18
                t8_10_15
            ·
              exact (by decide : (7 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_13) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_14) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_17) (rotate hit))
          ·
            have t2_5_18 : Triple M 2 5 18 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (18 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_18 (rotate (rotate hit)))
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_13 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_14 : Triple M 5 12 14 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16 * Equiv.swap 17 18
              refine h4 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_18
                seed
                t4_5_17
                t5_7_13
                t5_8_11
                t5_12_14
                t8_10_15
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_17) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_18) (flip hit))
        ·
          have t5_7_14 : Triple M 5 7 14 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
              Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
          ·
            have t2_5_13 : Triple M 2 5 13 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 18 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 18 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 18) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (13 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_13 (rotate (rotate hit)))
            ·
              exact (by decide : (17 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t4_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (8 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_18 : Triple M 5 12 18 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16
              refine h2 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_13
                seed
                t4_5_17
                t5_7_14
                t5_8_11
                t5_12_18
                t8_10_15
            ·
              exact (by decide : (2 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_13) (flip hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 18)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_14) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_14) (rotate hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_17) (rotate hit))
          ·
            have t2_5_18 : Triple M 2 5 18 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (18 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_18 (rotate (rotate hit)))
            ·
              exact (by decide : (14 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_14 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_13 : Triple M 5 12 13 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 15 16 * Equiv.swap 17 18
              refine h4 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_18
                seed
                t4_5_17
                t5_7_14
                t5_8_11
                t5_12_13
                t8_10_15
            ·
              exact (by decide : (4 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_17) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_18) (flip hit))
      ·
        have t4_5_18 : Triple M 4 5 18 := hit
        obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 7 (by decide) (by decide)
        have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 7 →
            Disjoint (D r) (D 5) → Disjoint (D r) (D 7) → r = 12 ∨ r = 13 ∨ r = 14 := by decide
        rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl
        ·
          have t5_7_12 : Triple M 5 7 12 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
              Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have t2_5_13 : Triple M 2 5 13 := (rotate (rotate hit))
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_13 (rotate (rotate hit)))
            ·
              exact (by decide : (12 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_12 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_12) (flip hit))
            ·
              have t5_14_17 : Triple M 5 14 17 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16 * Equiv.swap 17 18
              refine h1 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_13
                seed
                t4_5_18
                t5_7_12
                t5_8_11
                t5_14_17
                t8_10_15
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_18) (flip hit))
          ·
            exact (by decide : (12 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) t5_7_12 (flip hit))
          ·
            exact (by decide : (8 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_8_11) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_12) (flip hit))
          ·
            have t5_13_17 : Triple M 5 13 17 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
                Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_13_17 (rotate hit))
            ·
              have t2_5_14 : Triple M 2 5 14 := hit
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 15 16 * Equiv.swap 17 18
              refine h1 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_14
                seed
                t4_5_18
                t5_7_12
                t5_8_11
                t5_13_17
                t8_10_15
            ·
              exact (by decide : (13 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_13_17) (rotate hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 2)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_18) (rotate hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 13)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_18) (flip hit))
        ·
          have t5_7_13 : Triple M 5 7 13 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
              Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
          ·
            exact (by decide : (7 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_13) (rotate hit))
          ·
            have t2_5_14 : Triple M 2 5 14 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 17 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 17 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 17) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (14 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_14 (rotate (rotate hit)))
            ·
              exact (by decide : (18 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t4_5_18 (rotate (rotate hit)))
            ·
              exact (by decide : (8 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_17 : Triple M 5 12 17 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 15 16 * Equiv.swap 17 18
              refine h2 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_14
                seed
                t4_5_18
                t5_7_13
                t5_8_11
                t5_12_17
                t8_10_15
            ·
              exact (by decide : (7 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_13) (flip hit))
            ·
              exact (by decide : (2 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_14) (flip hit))
          ·
            have t2_5_17 : Triple M 2 5 17 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 14 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 14 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 14) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (13 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_13 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_14 : Triple M 5 12 14 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16
              refine h4 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_17
                seed
                t4_5_18
                t5_7_13
                t5_8_11
                t5_12_14
                t8_10_15
            ·
              exact (by decide : (2 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_17) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 14)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_18) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_18) (rotate hit))
        ·
          have t5_7_14 : Triple M 5 7 14 := hit
          obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
          have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
              Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 := by decide
          rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
          ·
            have t2_5_13 : Triple M 2 5 13 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 17 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 17 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 17) → r = 2 ∨ r = 4 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (13 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_13 (rotate (rotate hit)))
            ·
              exact (by decide : (18 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t4_5_18 (rotate (rotate hit)))
            ·
              exact (by decide : (8 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_17 : Triple M 5 12 17 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16 * Equiv.swap 17 18
              refine h2 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_13
                seed
                t4_5_18
                t5_7_14
                t5_8_11
                t5_12_17
                t8_10_15
            ·
              exact (by decide : (2 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_13) (flip hit))
            ·
              exact (by decide : (7 : Fin 19) ≠ 17)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_7_14) (flip hit))
          ·
            exact (by decide : (7 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (flip t5_7_14) (rotate hit))
          ·
            have t2_5_17 : Triple M 2 5 17 := hit
            obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 5 13 (by decide) (by decide)
            have choices : ∀ r : Fin 19, r ≠ 5 → r ≠ 13 →
                Disjoint (D r) (D 5) → Disjoint (D r) (D 13) → r = 2 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 17 ∨ r = 18 := by decide
            rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl | rfl | rfl
            ·
              exact (by decide : (17 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t2_5_17 (rotate (rotate hit)))
            ·
              exact (by decide : (14 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) t5_7_14 (flip hit))
            ·
              exact (by decide : (8 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (flip t5_8_11) (flip hit))
            ·
              have t5_12_13 : Triple M 5 12 13 := (flip hit)
              let e : Equiv.Perm (Fin 6) := Equiv.refl _
              let t : Equiv.Perm (Fin 19) := Equiv.swap 13 14 * Equiv.swap 15 16
              refine h4 (reindex e t M) (base_reindex base e t (by decide))
                t0_8_16
                t2_5_17
                seed
                t4_5_18
                t5_7_14
                t5_8_11
                t5_12_13
                t8_10_15
            ·
              exact (by decide : (2 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t2_5_17) (flip hit))
            ·
              exact (by decide : (4 : Fin 19) ≠ 13)
                (third_unique base (by decide) (by decide) (by decide)
                  (by decide) (by decide) (rotate t4_5_18) (flip hit))
          ·
            exact (by decide : (4 : Fin 19) ≠ 2)
              (third_unique base (by decide) (by decide) (by decide)
                (by decide) (by decide) (rotate t4_5_18) (rotate hit))
    ·
      exact (by decide : (0 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (rotate t0_8_16) (flip hit))

def H1 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 8 15 →
    Triple M 2 5 13 →
    Triple M 3 6 7 →
    Triple M 4 5 17 →
    Triple M 5 7 12 →
    Triple M 5 8 11 →
    Triple M 5 14 18 →
    Triple M 8 10 16 → False

def H2 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 8 15 →
    Triple M 2 5 13 →
    Triple M 3 6 7 →
    Triple M 4 5 17 →
    Triple M 5 7 14 →
    Triple M 5 8 11 →
    Triple M 5 12 18 →
    Triple M 8 10 16 → False

def H3 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 8 15 →
    Triple M 2 5 17 →
    Triple M 3 6 7 →
    Triple M 4 5 12 →
    Triple M 5 7 13 →
    Triple M 5 8 11 →
    Triple M 5 14 18 →
    Triple M 8 10 16 → False

def H4 : Prop :=
  ∀ M : Model, Base M →
    Triple M 0 8 15 →
    Triple M 2 5 17 →
    Triple M 3 6 7 →
    Triple M 4 5 18 →
    Triple M 5 7 13 →
    Triple M 5 8 11 →
    Triple M 5 12 14 →
    Triple M 8 10 16 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  exact eliminate

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
