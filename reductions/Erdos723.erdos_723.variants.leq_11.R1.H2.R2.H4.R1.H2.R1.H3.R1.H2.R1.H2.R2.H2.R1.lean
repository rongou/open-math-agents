import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R2
import Mathlib.Data.Fintype.Fin

/-! Classify the selected secants under the layout symmetries. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R2.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R2.H2
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points (k : ℕ) := Fin 19 ⊕ Fin k
private abbrev Model (k : ℕ) := Rows → Points k → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1, 2, 3], [0, 4], [0, 5], [1, 4], [1, 5], [2, 4], [2, 5], [3, 4], [3, 5], [0],
    [0], [1], [1], [2], [2], [3], [3], [4], [5]] : List (List (Fin 6)))[p.val]!).toFinset

private def A {k : ℕ} (M : Model k) (p : Points k) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B {k : ℕ} (M : Model k) (p : Points k) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private def Valid {k : ℕ} (M : Model k) : Prop :=
  k ≤ 36 ∧
  (∀ l, (univ.filter fun p => M l p = true).card ≤ 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m p q, l ≠ m → M l p = true → M m p = true →
    M l q = true → M m q = true → p = q) ∧
  (∀ a : Fin 6, ∀ l, Sum.inl a ≠ l →
    ∃! p, M (.inl a) p = true ∧ M l p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun q : Fin k => M (.inl a) (.inr q) = true).card = 6) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
    2 * (A M (.inl p)).card = 9) ∧
  (∀ q : Fin k,
    let A := (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true).card
    let B := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card
    0 < A ∧ B + 2 * A = 4)

private abbrev L {k : ℕ} (M : Model k) (c : Fin 68) : Points k → Bool := M (.inr (.inr c))
private abbrev T {k : ℕ} (M : Model k) (b : Fin 37) : Points k → Bool := M (.inr (.inl b))

private def Triple {k : ℕ} (M : Model k) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {k : ℕ} {M : Model k} {p : Points k} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triangle {k : ℕ} {D : Fin 19 → Finset (Fin 6)} (M : Model k) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.2.2.1 b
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
      obtain ⟨_, _, only⟩ := valid.2.2.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.2.2.1 c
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

private def reindex {k : ℕ} (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19)) (M : Model k) : Model k :=
  fun l p => M ((Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))) l)
    ((Equiv.sumCongr t (Equiv.refl (Fin k))) p)

private lemma valid_reindex {k : ℕ} (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model k) (v : Valid M) : Valid (reindex e t M) := by
  rcases v with ⟨size, rows, cols, pair, heavy, join, degree, three, one, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))
  let c := Equiv.sumCongr t (Equiv.refl (Fin k))
  refine ⟨size, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans_le (rows (r l))
  · intro p
    exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
  · intro l m p q ne lp mp lq mq
    exact c.injective (pair (r l) (r m) (c p) (c q) (fun h => ne (r.injective h)) lp mp lq mq)
  · intro a l ne
    exact unique_relabel c _ (heavy (e a) (r l) (fun h => ne (r.injective h)))
  · intro p q ne
    exact unique_relabel r _ (join (c p) (c q) (fun h => ne (c.injective h)))
  · intro a
    exact degree (e a)
  · intro b
    exact (card_filter_relabel t (fun p => T M b (.inl p) = true)).trans (three b)
  · intro l
    exact (card_filter_relabel t (fun p => L M l (.inl p) = true)).trans (one l)
  · intro p
    change (B M (.inl (t p))).card +
      2 * (univ.filter fun a => M (.inl (e a)) (.inl (t p)) = true).card = 9
    rw [card_filter_relabel e (fun a => M (.inl a) (.inl (t p)) = true)]
    exact inside (t p)
  · intro p
    change 0 < (univ.filter fun a => M (.inl (e a)) (.inr p) = true).card ∧
      (B M (.inr p)).card + 2 * (univ.filter fun a => M (.inl (e a)) (.inr p) = true).card = 4
    rw [card_filter_relabel e (fun a => M (.inl a) (.inr p) = true)]
    exact outside p

private lemma fixed_reindex {k : ℕ} {D : Fin 19 → Finset (Fin 6)}
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model k) (fixed : ∀ p, A M (.inl p) = D p)
    (automorphism : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) :
    ∀ p, A (reindex e t M) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl (e a)) (.inl (t p)) = true ↔ a ∈ D p
  rw [← mem_A, fixed]
  exact (automorphism p a).symm


private def Base {k : ℕ} (M : Model k) : Prop :=
  Valid M ∧ ∀ p, A M (.inl p) = D p

private lemma flip {k : ℕ} {M : Model k} {p q r : Fin 19}
    (h : Triple M p q r) : Triple M p r q := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hp, hr, hq⟩

-- A pair of selected points determines a unique 3-secant and hence a unique third point.
private lemma third_unique {k : ℕ} {M : Model k} (base : Base M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h : Triple M p q r) (other : Triple M p q s) : r = s := by
  obtain ⟨b, bp, bq, br⟩ := h
  obtain ⟨c, cp, cq, cs⟩ := other
  obtain ⟨_, _, only⟩ := base.1.2.2.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have eq := (only (.inr (.inl b)) ⟨bp, bq⟩).trans
    (only (.inr (.inl c)) ⟨cp, cq⟩).symm
  have bc : b = c := Sum.inl.inj (Sum.inr.inj eq)
  subst c
  let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
  have size : S.card = 3 := base.1.2.2.2.2.2.2.2.1 b
  by_contra rs
  have incl : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have bound := card_le_card incl
  simp [pq, rp.symm, rq.symm, sp.symm, sq.symm, rs, size] at bound

private lemma base_reindex {k : ℕ} {M : Model k} (base : Base M)
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (preserve : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) : Base (reindex e t M) :=
  ⟨valid_reindex e t M base.1, fixed_reindex e t M base.2 preserve⟩

private lemma rotate {k : ℕ} {M : Model k} {p q r : Fin 19}
    (h : Triple M p q r) : Triple M q r p := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hq, hr, hp⟩

set_option maxHeartbeats 6000000 in
private lemma eliminate
    (h1 : ∀ (k : ℕ) (M : Model k), Base M →
    Triple M 0 17 18 →
    Triple M 1 4 13 →
    Triple M 1 6 11 →
    Triple M 1 8 12 → False)
    (h2 : ∀ (k : ℕ) (M : Model k), Base M →
    Triple M 0 17 18 →
    Triple M 1 4 13 →
    Triple M 1 6 15 →
    Triple M 1 8 11 → False)
    : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨k, M, size, rows, cols, pair, heavy, join, degree, three, one, inside, outside, fixed⟩
  have support (p : Fin 19) : A M (.inl p) = D p := fixed p
  have valid : Valid M := ⟨size, rows, cols, pair, heavy, join, degree, three, one,
    fun p => by rw [support p]; exact inside p, outside⟩
  have base : Base M := ⟨valid, fixed⟩
  obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 0 17 (by decide) (by decide)
  have choices : ∀ r : Fin 19, r ≠ 0 → r ≠ 17 →
      Disjoint (D r) (D 0) → Disjoint (D r) (D 17) → r = 18 := by decide
  rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl
  have t0_17_18 : Triple M 0 17 18 := hit
  obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 3 (by decide) (by decide)
  have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 →
      Disjoint (D r) (D 2) → Disjoint (D r) (D 3) → r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 := by decide
  rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
  ·
    have t2_3_13 : Triple M 2 3 13 := hit
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 7 (by decide) (by decide)
    have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
    rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
    ·
      have t2_7_11 : Triple M 2 7 11 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        exact (by decide : (7 : Fin 19) ≠ 5)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip t2_7_11) (flip hit))
      ·
        have t2_5_12 : Triple M 2 5 12 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 11 12 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_13
          t2_5_12
          t2_7_11
      ·
        have t2_5_15 : Triple M 2 5 15 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_13
          t2_5_15
          t2_7_11
      ·
        have t2_5_16 : Triple M 2 5 16 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 15 16 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_13
          t2_5_16
          t2_7_11
    ·
      have t2_7_12 : Triple M 2 7 12 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        have t2_5_11 : Triple M 2 5 11 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_13
          t2_5_11
          t2_7_12
      ·
        exact (by decide : (7 : Fin 19) ≠ 5)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip t2_7_12) (flip hit))
      ·
        have t2_5_15 : Triple M 2 5 15 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 11 12 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_13
          t2_5_15
          t2_7_12
      ·
        have t2_5_16 : Triple M 2 5 16 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 11 12 * Equiv.swap 15 16 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_13
          t2_5_16
          t2_7_12
    ·
      exact (by decide : (3 : Fin 19) ≠ 7)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (flip t2_3_13) (flip hit))
    ·
      have t2_7_14 : Triple M 2 7 14 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        have t2_5_11 : Triple M 2 5 11 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 11 13 * Equiv.swap 12 14 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_11
          t2_3_13
          t2_7_14
      ·
        have t2_5_12 : Triple M 2 5 12 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 11 14 * Equiv.swap 11 12 * Equiv.swap 11 13 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_12
          t2_3_13
          t2_7_14
      ·
        have t2_5_15 : Triple M 2 5 15 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 3 5 * Equiv.swap 3 4 * Equiv.swap 3 7 * Equiv.swap 3 6 * Equiv.swap 11 15 * Equiv.swap 11 13 * Equiv.swap 11 12 * Equiv.swap 11 16 * Equiv.swap 11 14 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_15
          t2_7_14
          t2_3_13
      ·
        have t2_5_16 : Triple M 2 5 16 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 3 5 * Equiv.swap 3 4 * Equiv.swap 3 7 * Equiv.swap 3 6 * Equiv.swap 11 15 * Equiv.swap 11 14 * Equiv.swap 12 16 * Equiv.swap 12 13 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_16
          t2_7_14
          t2_3_13
  ·
    have t2_3_14 : Triple M 2 3 14 := hit
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 7 (by decide) (by decide)
    have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
    rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
    ·
      have t2_7_11 : Triple M 2 7 11 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        exact (by decide : (7 : Fin 19) ≠ 5)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip t2_7_11) (flip hit))
      ·
        have t2_5_12 : Triple M 2 5 12 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 11 12 * Equiv.swap 13 14 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_14
          t2_5_12
          t2_7_11
      ·
        have t2_5_15 : Triple M 2 5 15 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 13 14 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_14
          t2_5_15
          t2_7_11
      ·
        have t2_5_16 : Triple M 2 5 16 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 13 14 * Equiv.swap 15 16 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_14
          t2_5_16
          t2_7_11
    ·
      have t2_7_12 : Triple M 2 7 12 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        have t2_5_11 : Triple M 2 5 11 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 13 14 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_14
          t2_5_11
          t2_7_12
      ·
        exact (by decide : (7 : Fin 19) ≠ 5)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip t2_7_12) (flip hit))
      ·
        have t2_5_15 : Triple M 2 5 15 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 11 12 * Equiv.swap 13 14 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_14
          t2_5_15
          t2_7_12
      ·
        have t2_5_16 : Triple M 2 5 16 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6 * Equiv.swap 7 8 * Equiv.swap 11 12 * Equiv.swap 13 14 * Equiv.swap 15 16 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_14
          t2_5_16
          t2_7_12
    ·
      have t2_7_13 : Triple M 2 7 13 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        have t2_5_11 : Triple M 2 5 11 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 11 13 * Equiv.swap 11 12 * Equiv.swap 11 14 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_11
          t2_3_14
          t2_7_13
      ·
        have t2_5_12 : Triple M 2 5 12 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 11 14 * Equiv.swap 12 13 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_12
          t2_3_14
          t2_7_13
      ·
        have t2_5_15 : Triple M 2 5 15 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 3 5 * Equiv.swap 3 4 * Equiv.swap 3 7 * Equiv.swap 3 6 * Equiv.swap 11 15 * Equiv.swap 11 13 * Equiv.swap 12 16 * Equiv.swap 12 14 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_15
          t2_7_13
          t2_3_14
      ·
        have t2_5_16 : Triple M 2 5 16 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 3 5 * Equiv.swap 3 4 * Equiv.swap 3 7 * Equiv.swap 3 6 * Equiv.swap 11 15 * Equiv.swap 11 14 * Equiv.swap 11 12 * Equiv.swap 11 16 * Equiv.swap 11 13 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_16
          t2_7_13
          t2_3_14
    ·
      exact (by decide : (3 : Fin 19) ≠ 7)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (flip t2_3_14) (flip hit))
  ·
    have t2_3_15 : Triple M 2 3 15 := hit
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
    have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 := by decide
    rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
    ·
      have t2_5_11 : Triple M 2 5 11 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 7 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        exact (by decide : (5 : Fin 19) ≠ 7)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip t2_5_11) (flip hit))
      ·
        have t2_7_12 : Triple M 2 7 12 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 11 12 * Equiv.swap 13 15 * Equiv.swap 14 16 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_15
          t2_7_12
          t2_5_11
      ·
        have t2_7_13 : Triple M 2 7 13 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 13 15 * Equiv.swap 14 16 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_15
          t2_7_13
          t2_5_11
      ·
        have t2_7_14 : Triple M 2 7 14 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 13 16 * Equiv.swap 13 14 * Equiv.swap 13 15 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_15
          t2_7_14
          t2_5_11
    ·
      have t2_5_12 : Triple M 2 5 12 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 7 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        have t2_7_11 : Triple M 2 7 11 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 13 15 * Equiv.swap 14 16 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_15
          t2_7_11
          t2_5_12
      ·
        exact (by decide : (5 : Fin 19) ≠ 7)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip t2_5_12) (flip hit))
      ·
        have t2_7_13 : Triple M 2 7 13 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 11 14 * Equiv.swap 11 12 * Equiv.swap 11 13 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_12
          t2_3_15
          t2_7_13
      ·
        have t2_7_14 : Triple M 2 7 14 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 11 14 * Equiv.swap 12 13 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_5_12
          t2_3_15
          t2_7_14
    ·
      exact (by decide : (3 : Fin 19) ≠ 5)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (flip t2_3_15) (flip hit))
    ·
      have t2_5_16 : Triple M 2 5 16 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 7 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        have t2_7_11 : Triple M 2 7 11 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 3 7 * Equiv.swap 3 4 * Equiv.swap 3 5 * Equiv.swap 3 8 * Equiv.swap 11 13 * Equiv.swap 11 15 * Equiv.swap 12 14 * Equiv.swap 12 16 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_11
          t2_3_15
          t2_5_16
      ·
        have t2_7_12 : Triple M 2 7 12 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 3 7 * Equiv.swap 3 4 * Equiv.swap 3 5 * Equiv.swap 3 8 * Equiv.swap 11 14 * Equiv.swap 11 16 * Equiv.swap 11 12 * Equiv.swap 11 13 * Equiv.swap 11 15 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_12
          t2_3_15
          t2_5_16
      ·
        have t2_7_13 : Triple M 2 7 13 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 4 7 * Equiv.swap 5 6 * Equiv.swap 11 15 * Equiv.swap 11 12 * Equiv.swap 11 16 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_13
          t2_5_16
          t2_3_15
      ·
        have t2_7_14 : Triple M 2 7 14 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 4 7 * Equiv.swap 5 6 * Equiv.swap 11 15 * Equiv.swap 11 12 * Equiv.swap 11 16 * Equiv.swap 13 14 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_14
          t2_5_16
          t2_3_15
  ·
    have t2_3_16 : Triple M 2 3 16 := hit
    obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 5 (by decide) (by decide)
    have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 5 →
        Disjoint (D r) (D 2) → Disjoint (D r) (D 5) → r = 11 ∨ r = 12 ∨ r = 15 ∨ r = 16 := by decide
    rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
    ·
      have t2_5_11 : Triple M 2 5 11 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 7 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        exact (by decide : (5 : Fin 19) ≠ 7)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip t2_5_11) (flip hit))
      ·
        have t2_7_12 : Triple M 2 7 12 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 11 12 * Equiv.swap 13 15 * Equiv.swap 13 14 * Equiv.swap 13 16 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_16
          t2_7_12
          t2_5_11
      ·
        have t2_7_13 : Triple M 2 7 13 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 13 15 * Equiv.swap 13 14 * Equiv.swap 13 16 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_16
          t2_7_13
          t2_5_11
      ·
        have t2_7_14 : Triple M 2 7 14 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 13 16 * Equiv.swap 14 15 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_16
          t2_7_14
          t2_5_11
    ·
      have t2_5_12 : Triple M 2 5 12 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 7 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        have t2_7_11 : Triple M 2 7 11 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 13 15 * Equiv.swap 13 14 * Equiv.swap 13 16 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_16
          t2_7_11
          t2_5_12
      ·
        exact (by decide : (5 : Fin 19) ≠ 7)
          (third_unique base (by decide) (by decide) (by decide)
            (by decide) (by decide) (flip t2_5_12) (flip hit))
      ·
        have t2_7_13 : Triple M 2 7 13 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 4 7 * Equiv.swap 5 6 * Equiv.swap 11 16 * Equiv.swap 12 15 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_13
          t2_5_12
          t2_3_16
      ·
        have t2_7_14 : Triple M 2 7 14 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 8 * Equiv.swap 6 7 * Equiv.swap 11 12 * Equiv.swap 13 16 * Equiv.swap 14 15 * Equiv.swap 17 18
        refine h2 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_3_16
          t2_7_14
          t2_5_12
    ·
      have t2_5_15 : Triple M 2 5 15 := hit
      obtain ⟨r, hr₁, hr₂, hd₁, hd₂, hit⟩ := triangle M valid fixed 2 7 (by decide) (by decide)
      have choices : ∀ r : Fin 19, r ≠ 2 → r ≠ 7 →
          Disjoint (D r) (D 2) → Disjoint (D r) (D 7) → r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
      rcases choices r hr₁ hr₂ hd₁ hd₂ with rfl | rfl | rfl | rfl
      ·
        have t2_7_11 : Triple M 2 7 11 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 3 7 * Equiv.swap 3 4 * Equiv.swap 3 5 * Equiv.swap 3 8 * Equiv.swap 11 13 * Equiv.swap 11 15 * Equiv.swap 11 12 * Equiv.swap 11 14 * Equiv.swap 11 16 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_11
          t2_3_16
          t2_5_15
      ·
        have t2_7_12 : Triple M 2 7 12 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 6 * Equiv.swap 3 7 * Equiv.swap 3 4 * Equiv.swap 3 5 * Equiv.swap 3 8 * Equiv.swap 11 14 * Equiv.swap 11 16 * Equiv.swap 12 13 * Equiv.swap 12 15 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_12
          t2_3_16
          t2_5_15
      ·
        have t2_7_13 : Triple M 2 7 13 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 4 7 * Equiv.swap 5 6 * Equiv.swap 11 15 * Equiv.swap 12 16 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_13
          t2_5_15
          t2_3_16
      ·
        have t2_7_14 : Triple M 2 7 14 := hit
        let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3 * Equiv.swap 4 5
        let t : Equiv.Perm (Fin 19) := Equiv.swap 1 2 * Equiv.swap 3 8 * Equiv.swap 4 7 * Equiv.swap 5 6 * Equiv.swap 11 15 * Equiv.swap 12 16 * Equiv.swap 13 14 * Equiv.swap 17 18
        refine h1 k (reindex e t M) (base_reindex base e t (by decide))
          (flip t0_17_18)
          t2_7_14
          t2_5_15
          t2_3_16
    ·
      exact (by decide : (3 : Fin 19) ≠ 5)
        (third_unique base (by decide) (by decide) (by decide)
          (by decide) (by decide) (flip t2_3_16) (flip hit))

def H1 : Prop :=
  ∀ (k : ℕ) (M : Model k), Base M →
    Triple M 0 17 18 →
    Triple M 1 4 13 →
    Triple M 1 6 11 →
    Triple M 1 8 12 → False

def H2 : Prop :=
  ∀ (k : ℕ) (M : Model k), Base M →
    Triple M 0 17 18 →
    Triple M 1 4 13 →
    Triple M 1 6 15 →
    Triple M 1 8 11 → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R2.H2 := by
  exact eliminate

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R2_H2_R1
