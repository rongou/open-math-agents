import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
The fixed support layout restricts the three secants through point 2 to
eight matchings, grouped by the partner of point 7.
-/

-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.lean
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 =>
    (([7, 25, 42, 52, 33, 18, 12, 1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32] : List Nat)[p.val]!).testBit a.val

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

private lemma triple_symm23 {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M p r q := by
  rcases h with ⟨b, hp, hq, hr⟩
  exact ⟨b, hp, hr, hq⟩

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : Triple M p q r) (h2 : Triple M p q s) : r = s := by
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
      have eq := (only (.inl d) ⟨mem_A.mp ((fixed s).symm ▸ hds), mem_A.mp ((fixed t).symm ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private def E (q : Fin 92) : Finset (Fin 6) :=
  (((List.finRange 6).flatMap fun a => List.replicate 6 [a])[q.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private def Layout (M : Model) : Prop :=
  (∀ p, A M (.inl p) = D p) ∧
  (∀ q, A M (.inr q) = E q) ∧
  (∀ c p, L M c (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 13 ∨ p = 15)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 0 ∨ p = 14 ∨ p = 17)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 0 ∨ p = 16 ∨ p = 18)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 9 ∨ p = 11))

private def Pattern2 (M : Model) : Prop :=
  (Triple M 1 12 17 ∧ Triple M 1 10 18)

private abbrev Pair := Fin 19 × Fin 19

private theorem choices {M : Model} (valid : Valid M) (layout : Layout M)
    (a : Fin 19) (used : List Pair) (options : List (Fin 19))
    (different : a ≠ 2) (apart : Disjoint (D 2) (D a))
    (known : ∀ e ∈ used, Triple M 2 e.1 e.2)
    (fresh : ∀ e ∈ used, a ≠ e.1 ∧ a ≠ e.2 ∧ e.1 ≠ 2 ∧ e.2 ≠ 2 ∧ e.1 ≠ e.2)
    (check : ∀ b : Fin 19, b ≠ 2 → b ≠ a → Disjoint (D b) (D 2) → Disjoint (D b) (D a) →
      (∀ e ∈ used, b ≠ e.1 ∧ b ≠ e.2) → b ∈ options) :
    ∃ b ∈ options, Triple M 2 a b := by
  obtain ⟨b, b2, ba, db2, dba, hit⟩ :=
    triangle M valid layout.1 2 a different.symm apart
  have unused : ∀ e ∈ used, b ≠ e.1 ∧ b ≠ e.2 := by
    intro e he
    obtain ⟨ha1, ha2, h12, h22, hne⟩ := fresh e he
    have pin := known e he
    constructor
    · intro eq
      rw [eq] at hit
      exact ha2 (triple_unique valid h12.symm different ha1 h22 hne.symm
        (triple_symm23 hit) pin)
    · intro eq
      rw [eq] at hit
      exact ha1 (triple_unique valid h22.symm different ha2 h12 hne
        (triple_symm23 hit) (triple_symm23 pin))
  exact ⟨b, check b b2 ba db2 dba unused, hit⟩

private def Matching (M : Model) (a b c : Pair) : Prop :=
  Triple M 2 a.1 a.2 ∧ Triple M 2 b.1 b.2 ∧ Triple M 2 c.1 c.2

private def First (M : Model) : Prop :=
  Matching M (7, 11) (8, 15) (12, 16) ∨
  Matching M (7, 11) (8, 16) (12, 15) ∨
  Matching M (7, 12) (8, 15) (11, 16) ∨
  Matching M (7, 12) (8, 16) (11, 15)

private def Second (M : Model) : Prop :=
  Matching M (7, 15) (8, 11) (12, 16) ∨
  Matching M (7, 15) (8, 12) (11, 16) ∨
  Matching M (7, 16) (8, 11) (12, 15) ∨
  Matching M (7, 16) (8, 12) (11, 15)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem matchings {M : Model} (valid : Valid M) (layout : Layout M) :
    First M ∨ Second M := by
  obtain ⟨r, hr, hfirst⟩ :=
    choices valid layout 7 [] [11, 12, 15, 16] (by decide) (by decide)
      (by simp) (by decide) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · have pinned : ∀ e ∈ ([(7, 11)] : List Pair), Triple M 2 e.1 e.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e rfl
      exact hfirst
    obtain ⟨s, hs, hsecond⟩ :=
      choices valid layout 8 [(7, 11)] [15, 16, 12] (by decide) (by decide)
        pinned (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have both : ∀ e ∈ ([(7, 11), (8, 15)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, hthird⟩ :=
        choices valid layout 12 [(7, 11), (8, 15)] [16] (by decide) (by decide)
          both (by decide) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact Or.inl (Or.inl ⟨hfirst, hsecond, hthird⟩)
    · have both : ∀ e ∈ ([(7, 11), (8, 16)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, hthird⟩ :=
        choices valid layout 12 [(7, 11), (8, 16)] [15] (by decide) (by decide)
          both (by decide) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact Or.inl (Or.inr (Or.inl ⟨hfirst, hsecond, hthird⟩))
    · have both : ∀ e ∈ ([(7, 11), (8, 12)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, _⟩ :=
        choices valid layout 15 [(7, 11), (8, 12)] [] (by decide) (by decide)
          both (by decide) (by decide)
      simp at ht
  · have pinned : ∀ e ∈ ([(7, 12)] : List Pair), Triple M 2 e.1 e.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e rfl
      exact hfirst
    obtain ⟨s, hs, hsecond⟩ :=
      choices valid layout 8 [(7, 12)] [15, 16, 11] (by decide) (by decide)
        pinned (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have both : ∀ e ∈ ([(7, 12), (8, 15)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, hthird⟩ :=
        choices valid layout 11 [(7, 12), (8, 15)] [16] (by decide) (by decide)
          both (by decide) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hfirst, hsecond, hthird⟩)))
    · have both : ∀ e ∈ ([(7, 12), (8, 16)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, hthird⟩ :=
        choices valid layout 11 [(7, 12), (8, 16)] [15] (by decide) (by decide)
          both (by decide) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hfirst, hsecond, hthird⟩)))
    · have both : ∀ e ∈ ([(7, 12), (8, 11)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, _⟩ :=
        choices valid layout 15 [(7, 12), (8, 11)] [] (by decide) (by decide)
          both (by decide) (by decide)
      simp at ht
  · have pinned : ∀ e ∈ ([(7, 15)] : List Pair), Triple M 2 e.1 e.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e rfl
      exact hfirst
    obtain ⟨s, hs, hsecond⟩ :=
      choices valid layout 8 [(7, 15)] [11, 12, 16] (by decide) (by decide)
        pinned (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have both : ∀ e ∈ ([(7, 15), (8, 11)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, hthird⟩ :=
        choices valid layout 12 [(7, 15), (8, 11)] [16] (by decide) (by decide)
          both (by decide) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact Or.inr (Or.inl ⟨hfirst, hsecond, hthird⟩)
    · have both : ∀ e ∈ ([(7, 15), (8, 12)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, hthird⟩ :=
        choices valid layout 11 [(7, 15), (8, 12)] [16] (by decide) (by decide)
          both (by decide) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact Or.inr (Or.inr (Or.inl ⟨hfirst, hsecond, hthird⟩))
    · have both : ∀ e ∈ ([(7, 15), (8, 16)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, _⟩ :=
        choices valid layout 11 [(7, 15), (8, 16)] [] (by decide) (by decide)
          both (by decide) (by decide)
      simp at ht
  · have pinned : ∀ e ∈ ([(7, 16)] : List Pair), Triple M 2 e.1 e.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e rfl
      exact hfirst
    obtain ⟨s, hs, hsecond⟩ :=
      choices valid layout 8 [(7, 16)] [11, 12, 15] (by decide) (by decide)
        pinned (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have both : ∀ e ∈ ([(7, 16), (8, 11)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, hthird⟩ :=
        choices valid layout 12 [(7, 16), (8, 11)] [15] (by decide) (by decide)
          both (by decide) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfirst, hsecond, hthird⟩)))
    · have both : ∀ e ∈ ([(7, 16), (8, 12)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, hthird⟩ :=
        choices valid layout 11 [(7, 16), (8, 12)] [15] (by decide) (by decide)
          both (by decide) (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hfirst, hsecond, hthird⟩)))
    · have both : ∀ e ∈ ([(7, 16), (8, 15)] : List Pair), Triple M 2 e.1 e.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e (rfl | rfl)
        · exact hfirst
        · exact hsecond
      obtain ⟨t, ht, _⟩ :=
        choices valid layout 11 [(7, 16), (8, 15)] [] (by decide) (by decide)
          both (by decide) (by decide)
      simp at ht

/-- The point 2 has its 3-secant with 7 completed by point 11 or 12. -/
def H1 : Prop := ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern2 M ∧ First M

/-- The point 2 has its 3-secant with 7 completed by point 15 or 16. -/
def H2 : Prop := ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern2 M ∧ Second M

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro first second
  change ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern2 M
  rintro ⟨M, valid, layout, pattern⟩
  rcases matchings valid layout with hit | hit
  · exact first ⟨M, valid, layout, pattern, hit⟩
  · exact second ⟨M, valid, layout, pattern, hit⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
