import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2.H2
-- Credit: @denstu473

/-! Classify the three-secants through point 8 up to incidence-preserving relabeling. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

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

private def Forced9 (M : Model) : Prop :=
  HasTriple M 0 9 12 ∧ HasTriple M 1 9 11 ∧ HasTriple M 2 9 10

private def Join (M : Model) (x y : Fin 92) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, L M c (.inr x) = true ∧ L M c (.inr y) = true ∧ L M c (.inl p) = true

private def Exterior (M : Model) (x y z : Fin 92) : Prop :=
  A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 5} ∧ A M (.inr z) = {2, 4} ∧
  (∃ p ∈ ({4, 11, 13} : Finset (Fin 19)), Join M x z p) ∧
  (∃ q ∈ ({3, 10, 13} : Finset (Fin 19)), Join M y z q)

private def Star0Case1 (M : Model) : Prop :=
  HasTriple M 0 5 16 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 14 17 ∧ HasTriple M 0 15 18

private def Star0Case2 (M : Model) : Prop :=
  HasTriple M 0 5 16 ∧ HasTriple M 0 8 14 ∧ HasTriple M 0 13 17 ∧ HasTriple M 0 15 18

private lemma exterior_point (M : Model) (valid : Valid M)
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

private lemma build_exterior (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) :
    ∃ x y z : Fin 92, Exterior M x y z := by
  obtain ⟨x, hx⟩ := exterior_point M valid fixed 0 5 (by decide) (by decide)
  obtain ⟨y, hy⟩ := exterior_point M valid fixed 1 5 (by decide) (by decide)
  obtain ⟨z, hz⟩ := exterior_point M valid fixed 2 4 (by decide) (by decide)
  have hxz_ne : x ≠ z := by
    rintro rfl
    have := hx.symm.trans hz
    exact absurd this (by decide)
  have hyz_ne : y ≠ z := by
    rintro rfl
    have := hy.symm.trans hz
    exact absurd this (by decide)
  obtain ⟨p, hp, xp⟩ := find_join M valid hxz_ne
    (by simpa only [hx, hz] using (by decide : Disjoint ({0, 5} : Finset (Fin 6)) {2, 4}))
    (by simp [hx])
  obtain ⟨q, hq, yq⟩ := find_join M valid hyz_ne
    (by simpa only [hy, hz] using (by decide : Disjoint ({1, 5} : Finset (Fin 6)) {2, 4}))
    (by simp [hy])
  have test1 : ∀ r : Fin 19, Disjoint (D r) (({0, 5} : Finset (Fin 6)) ∪ {2, 4}) →
      r ∈ ({4, 11, 13} : Finset (Fin 19)) := by decide
  have test2 : ∀ r : Fin 19, Disjoint (D r) (({1, 5} : Finset (Fin 6)) ∪ {2, 4}) →
      r ∈ ({3, 10, 13} : Finset (Fin 19)) := by decide
  refine ⟨x, y, z, hx, hy, hz, ?_, ?_⟩
  · exact ⟨p, test1 p (by simpa only [fixed p, hx, hz] using xp), hp⟩
  · exact ⟨q, test2 q (by simpa only [fixed q, hy, hz] using yq), hq⟩

private def Seed (M : Model) : Prop :=
  HasTriple M 0 9 12 ∧ HasTriple M 1 9 11 ∧ HasTriple M 2 9 10 ∧ HasTriple M 0 5 16 ∧ HasTriple M 0 8 14 ∧ HasTriple M 0 13 17 ∧ HasTriple M 0 15 18

private lemma choices3_8 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 3 8 7 ∨ HasTriple M 3 8 11 ∨ HasTriple M 3 8 14 ∨ HasTriple M 3 8 15 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 3) (q := 8) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 8 → Disjoint (D r) (D 3) →
      Disjoint (D r) (D 8) → r ∈ ({7, 11, 14, 15} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩)))

private lemma choices4_8 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 4 8 6 ∨ HasTriple M 4 8 10 ∨ HasTriple M 4 8 14 ∨ HasTriple M 4 8 15 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 4) (q := 8) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 4 → r ≠ 8 → Disjoint (D r) (D 4) →
      Disjoint (D r) (D 8) → r ∈ ({6, 10, 14, 15} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩)))

private lemma choices6_8 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 6 8 4 ∨ HasTriple M 6 8 11 ∨ HasTriple M 6 8 13 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 6) (q := 8) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 6 → r ≠ 8 → Disjoint (D r) (D 6) →
      Disjoint (D r) (D 8) → r ∈ ({4, 11, 13} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (⟨l, ha, hb, hr⟩))

private lemma choices7_8 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 7 8 3 ∨ HasTriple M 7 8 10 ∨ HasTriple M 7 8 13 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 7) (q := 8) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 7 → r ≠ 8 → Disjoint (D r) (D 7) →
      Disjoint (D r) (D 8) → r ∈ ({3, 10, 13} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (⟨l, ha, hb, hr⟩))

private lemma choices8_10 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 8 10 4 ∨ HasTriple M 8 10 7 ∨ HasTriple M 8 10 11 ∨ HasTriple M 8 10 13 ∨ HasTriple M 8 10 14 ∨ HasTriple M 8 10 15 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 8) (q := 10) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 8 → r ≠ 10 → Disjoint (D r) (D 8) →
      Disjoint (D r) (D 10) → r ∈ ({4, 7, 11, 13, 14, 15} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩)))))

private lemma choices8_11 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 8 11 3 ∨ HasTriple M 8 11 6 ∨ HasTriple M 8 11 10 ∨ HasTriple M 8 11 13 ∨ HasTriple M 8 11 14 ∨ HasTriple M 8 11 15 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 8) (q := 11) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 8 → r ≠ 11 → Disjoint (D r) (D 8) →
      Disjoint (D r) (D 11) → r ∈ ({3, 6, 10, 13, 14, 15} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩)))))

private lemma choices8_13 {M : Model} (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) : HasTriple M 8 13 0 ∨ HasTriple M 8 13 6 ∨ HasTriple M 8 13 7 ∨ HasTriple M 8 13 10 ∨ HasTriple M 8 13 11 ∨ HasTriple M 8 13 14 ∨ HasTriple M 8 13 15 := by
  obtain ⟨l, ha, hb, r, h₁, h₂, hr, d₁, d₂⟩ :=
    pair_on_B M v cols (p := 8) (q := 13) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 8 → r ≠ 13 → Disjoint (D r) (D 8) →
      Disjoint (D r) (D 13) → r ∈ ({0, 6, 7, 10, 11, 14, 15} : Finset (Fin 19)) := by decide
  have hr' := options r h₁ h₂ d₁ d₂
  simp only [mem_insert, mem_singleton] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (⟨l, ha, hb, hr⟩)
  · exact Or.inr (Or.inl (⟨l, ha, hb, hr⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨l, ha, hb, hr⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨l, ha, hb, hr⟩))))))

private def Pattern1 (M : Model) : Prop :=
    (HasTriple M 3 7 8 ∧ HasTriple M 4 6 8 ∧ HasTriple M 8 10 11 ∧ HasTriple M 8 13 15) ∨
    (HasTriple M 3 7 8 ∧ HasTriple M 4 6 8 ∧ HasTriple M 8 10 13 ∧ HasTriple M 8 11 15)

private def Pattern2 (M : Model) : Prop :=
    (HasTriple M 3 7 8 ∧ HasTriple M 4 8 10 ∧ HasTriple M 6 8 11 ∧ HasTriple M 8 13 15) ∨
    (HasTriple M 3 7 8 ∧ HasTriple M 4 8 10 ∧ HasTriple M 6 8 13 ∧ HasTriple M 8 11 15)

private def Pattern3 (M : Model) : Prop :=
    (HasTriple M 3 7 8 ∧ HasTriple M 4 8 15 ∧ HasTriple M 6 8 11 ∧ HasTriple M 8 10 13) ∨
    (HasTriple M 3 7 8 ∧ HasTriple M 4 8 15 ∧ HasTriple M 6 8 13 ∧ HasTriple M 8 10 11)

private def Pattern4 (M : Model) : Prop :=
    (HasTriple M 3 8 11 ∧ HasTriple M 4 8 15 ∧ HasTriple M 6 8 13 ∧ HasTriple M 7 8 10)

set_option maxHeartbeats 0 in
private lemma normalize (M : Model) (v : Valid M)
    (cols : ∀ p, A M (.inl p) = D p) (seed : Seed M) :
    ∃ N : Model, Valid N ∧ (∀ p, A N (.inl p) = D p) ∧ Seed N ∧ (Pattern1 N ∨ Pattern2 N ∨ Pattern3 N ∨ Pattern4 N) := by
  rcases seed with ⟨pin0, pin1, pin2, pin3, pin4, pin5, pin6⟩
  rcases choices3_8 v cols with t3_8_7 | t3_8_11 | t3_8_14 | t3_8_15
  · rcases choices4_8 v cols with t4_8_6 | t4_8_10 | t4_8_14 | t4_8_15
    · rcases choices8_10 v cols with t8_10_4 | t8_10_7 | t8_10_11 | t8_10_13 | t8_10_14 | t8_10_15
      · exfalso
        exact (by decide : (10 : Fin 19) ≠ 6)
          (triple_unique v (p := 4) (q := 8) (r := 10) (s := 6)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h4⟩ := t8_10_4; exact ⟨b, h4, h8, h10⟩) t4_8_6)
      · exfalso
        exact (by decide : (10 : Fin 19) ≠ 3)
          (triple_unique v (p := 7) (q := 8) (r := 10) (s := 3)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h7⟩ := t8_10_7; exact ⟨b, h7, h8, h10⟩) (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h7, h8, h3⟩))
      · rcases choices8_13 v cols with t8_13_0 | t8_13_6 | t8_13_7 | t8_13_10 | t8_13_11 | t8_13_14 | t8_13_15
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 14)
            (triple_unique v (p := 0) (q := 8) (r := 13) (s := 14)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h0⟩ := t8_13_0; exact ⟨b, h0, h8, h13⟩) pin4)
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 4)
            (triple_unique v (p := 6) (q := 8) (r := 13) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h6⟩ := t8_13_6; exact ⟨b, h6, h8, h13⟩) (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h6, h8, h4⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 3)
            (triple_unique v (p := 7) (q := 8) (r := 13) (s := 3)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h7⟩ := t8_13_7; exact ⟨b, h7, h8, h13⟩) (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h7, h8, h3⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 11)
            (triple_unique v (p := 8) (q := 10) (r := 13) (s := 11)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h10⟩ := t8_13_10; exact ⟨b, h8, h10, h13⟩) t8_10_11)
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 10)
            (triple_unique v (p := 8) (q := 11) (r := 13) (s := 10)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h11⟩ := t8_13_11; exact ⟨b, h8, h11, h13⟩) (by obtain ⟨b, h8, h10, h11⟩ := t8_10_11; exact ⟨b, h8, h11, h10⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 13) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h14⟩ := t8_13_14; exact ⟨b, h8, h14, h13⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
          let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 3 7 8
            exact (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h3, h7, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 6 8 := by
            apply move_triple
            change HasTriple M 4 6 8
            exact (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h4, h6, h8⟩)
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 8 10 11 := by
            apply move_triple
            change HasTriple M 8 10 11
            exact t8_10_11
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 13 15 := by
            apply move_triple
            change HasTriple M 8 13 15
            exact t8_13_15
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inl (Or.inl (⟨move7, move8, move9, move10⟩))⟩
      · rcases choices8_11 v cols with t8_11_3 | t8_11_6 | t8_11_10 | t8_11_13 | t8_11_14 | t8_11_15
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 7)
            (triple_unique v (p := 3) (q := 8) (r := 11) (s := 7)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h3⟩ := t8_11_3; exact ⟨b, h3, h8, h11⟩) t3_8_7)
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 4)
            (triple_unique v (p := 6) (q := 8) (r := 11) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h6⟩ := t8_11_6; exact ⟨b, h6, h8, h11⟩) (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h6, h8, h4⟩))
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 13)
            (triple_unique v (p := 8) (q := 10) (r := 11) (s := 13)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h10⟩ := t8_11_10; exact ⟨b, h8, h10, h11⟩) t8_10_13)
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 10)
            (triple_unique v (p := 8) (q := 13) (r := 11) (s := 10)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h13⟩ := t8_11_13; exact ⟨b, h8, h13, h11⟩) (by obtain ⟨b, h8, h10, h13⟩ := t8_10_13; exact ⟨b, h8, h13, h10⟩))
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 11) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h14⟩ := t8_11_14; exact ⟨b, h8, h14, h11⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
          let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 3 7 8
            exact (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h3, h7, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 6 8 := by
            apply move_triple
            change HasTriple M 4 6 8
            exact (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h4, h6, h8⟩)
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 8 10 13 := by
            apply move_triple
            change HasTriple M 8 10 13
            exact t8_10_13
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 11 15 := by
            apply move_triple
            change HasTriple M 8 11 15
            exact t8_11_15
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inl (Or.inr (⟨move7, move8, move9, move10⟩))⟩
      · exfalso
        exact (by decide : (10 : Fin 19) ≠ 0)
          (triple_unique v (p := 8) (q := 14) (r := 10) (s := 0)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h14⟩ := t8_10_14; exact ⟨b, h8, h14, h10⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
      · rcases choices8_11 v cols with t8_11_3 | t8_11_6 | t8_11_10 | t8_11_13 | t8_11_14 | t8_11_15
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 7)
            (triple_unique v (p := 3) (q := 8) (r := 11) (s := 7)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h3⟩ := t8_11_3; exact ⟨b, h3, h8, h11⟩) t3_8_7)
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 4)
            (triple_unique v (p := 6) (q := 8) (r := 11) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h6⟩ := t8_11_6; exact ⟨b, h6, h8, h11⟩) (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h6, h8, h4⟩))
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 15)
            (triple_unique v (p := 8) (q := 10) (r := 11) (s := 15)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h10⟩ := t8_11_10; exact ⟨b, h8, h10, h11⟩) t8_10_15)
        · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 0 1))
          let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 1 2)).trans (Equiv.swap 3 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 4 6 8
            exact (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h4, h6, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 6 8 := by
            apply move_triple
            change HasTriple M 3 7 8
            exact (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h3, h7, h8⟩)
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 8 10 13 := by
            apply move_triple
            change HasTriple M 8 11 13
            exact t8_11_13
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 11 15 := by
            apply move_triple
            change HasTriple M 8 10 15
            exact t8_10_15
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inl (Or.inr (⟨move7, move8, move9, move10⟩))⟩
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 11) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h14⟩ := t8_11_14; exact ⟨b, h8, h14, h11⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 10)
            (triple_unique v (p := 8) (q := 15) (r := 11) (s := 10)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h15⟩ := t8_11_15; exact ⟨b, h8, h15, h11⟩) (by obtain ⟨b, h8, h10, h15⟩ := t8_10_15; exact ⟨b, h8, h15, h10⟩))
    · rcases choices6_8 v cols with t6_8_4 | t6_8_11 | t6_8_13
      · exfalso
        exact (by decide : (6 : Fin 19) ≠ 10)
          (triple_unique v (p := 4) (q := 8) (r := 6) (s := 10)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h6, h8, h4⟩ := t6_8_4; exact ⟨b, h4, h8, h6⟩) t4_8_10)
      · rcases choices8_13 v cols with t8_13_0 | t8_13_6 | t8_13_7 | t8_13_10 | t8_13_11 | t8_13_14 | t8_13_15
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 14)
            (triple_unique v (p := 0) (q := 8) (r := 13) (s := 14)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h0⟩ := t8_13_0; exact ⟨b, h0, h8, h13⟩) pin4)
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 11)
            (triple_unique v (p := 6) (q := 8) (r := 13) (s := 11)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h6⟩ := t8_13_6; exact ⟨b, h6, h8, h13⟩) t6_8_11)
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 3)
            (triple_unique v (p := 7) (q := 8) (r := 13) (s := 3)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h7⟩ := t8_13_7; exact ⟨b, h7, h8, h13⟩) (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h7, h8, h3⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 4)
            (triple_unique v (p := 8) (q := 10) (r := 13) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h10⟩ := t8_13_10; exact ⟨b, h8, h10, h13⟩) (by obtain ⟨b, h4, h8, h10⟩ := t4_8_10; exact ⟨b, h8, h10, h4⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 6)
            (triple_unique v (p := 8) (q := 11) (r := 13) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h11⟩ := t8_13_11; exact ⟨b, h8, h11, h13⟩) (by obtain ⟨b, h6, h8, h11⟩ := t6_8_11; exact ⟨b, h8, h11, h6⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 13) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h14⟩ := t8_13_14; exact ⟨b, h8, h14, h13⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
          let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 3 7 8
            exact (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h3, h7, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 10 := by
            apply move_triple
            change HasTriple M 4 8 10
            exact t4_8_10
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 11 := by
            apply move_triple
            change HasTriple M 6 8 11
            exact t6_8_11
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 13 15 := by
            apply move_triple
            change HasTriple M 8 13 15
            exact t8_13_15
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inl (Or.inl (⟨move7, move8, move9, move10⟩)))⟩
      · rcases choices8_11 v cols with t8_11_3 | t8_11_6 | t8_11_10 | t8_11_13 | t8_11_14 | t8_11_15
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 7)
            (triple_unique v (p := 3) (q := 8) (r := 11) (s := 7)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h3⟩ := t8_11_3; exact ⟨b, h3, h8, h11⟩) t3_8_7)
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 13)
            (triple_unique v (p := 6) (q := 8) (r := 11) (s := 13)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h6⟩ := t8_11_6; exact ⟨b, h6, h8, h11⟩) t6_8_13)
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 4)
            (triple_unique v (p := 8) (q := 10) (r := 11) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h10⟩ := t8_11_10; exact ⟨b, h8, h10, h11⟩) (by obtain ⟨b, h4, h8, h10⟩ := t4_8_10; exact ⟨b, h8, h10, h4⟩))
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 6)
            (triple_unique v (p := 8) (q := 13) (r := 11) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h13⟩ := t8_11_13; exact ⟨b, h8, h13, h11⟩) (by obtain ⟨b, h6, h8, h13⟩ := t6_8_13; exact ⟨b, h8, h13, h6⟩))
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 11) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h14⟩ := t8_11_14; exact ⟨b, h8, h14, h11⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
          let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 3 7 8
            exact (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h3, h7, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 10 := by
            apply move_triple
            change HasTriple M 4 8 10
            exact t4_8_10
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 13 := by
            apply move_triple
            change HasTriple M 6 8 13
            exact t6_8_13
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 11 15 := by
            apply move_triple
            change HasTriple M 8 11 15
            exact t8_11_15
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inl (Or.inr (⟨move7, move8, move9, move10⟩)))⟩
    · exfalso
      exact (by decide : (4 : Fin 19) ≠ 0)
        (triple_unique v (p := 8) (q := 14) (r := 4) (s := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h4, h8, h14⟩ := t4_8_14; exact ⟨b, h8, h14, h4⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
    · rcases choices6_8 v cols with t6_8_4 | t6_8_11 | t6_8_13
      · exfalso
        exact (by decide : (6 : Fin 19) ≠ 15)
          (triple_unique v (p := 4) (q := 8) (r := 6) (s := 15)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h6, h8, h4⟩ := t6_8_4; exact ⟨b, h4, h8, h6⟩) t4_8_15)
      · rcases choices8_10 v cols with t8_10_4 | t8_10_7 | t8_10_11 | t8_10_13 | t8_10_14 | t8_10_15
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 15)
            (triple_unique v (p := 4) (q := 8) (r := 10) (s := 15)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h4⟩ := t8_10_4; exact ⟨b, h4, h8, h10⟩) t4_8_15)
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 3)
            (triple_unique v (p := 7) (q := 8) (r := 10) (s := 3)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h7⟩ := t8_10_7; exact ⟨b, h7, h8, h10⟩) (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h7, h8, h3⟩))
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 6)
            (triple_unique v (p := 8) (q := 11) (r := 10) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h11⟩ := t8_10_11; exact ⟨b, h8, h11, h10⟩) (by obtain ⟨b, h6, h8, h11⟩ := t6_8_11; exact ⟨b, h8, h11, h6⟩))
        · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
          let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 3 7 8
            exact (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h3, h7, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 15 := by
            apply move_triple
            change HasTriple M 4 8 15
            exact t4_8_15
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 11 := by
            apply move_triple
            change HasTriple M 6 8 11
            exact t6_8_11
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 10 13 := by
            apply move_triple
            change HasTriple M 8 10 13
            exact t8_10_13
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inr (Or.inl (Or.inl (⟨move7, move8, move9, move10⟩))))⟩
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 10) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h14⟩ := t8_10_14; exact ⟨b, h8, h14, h10⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 4)
            (triple_unique v (p := 8) (q := 15) (r := 10) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h15⟩ := t8_10_15; exact ⟨b, h8, h15, h10⟩) (by obtain ⟨b, h4, h8, h15⟩ := t4_8_15; exact ⟨b, h8, h15, h4⟩))
      · rcases choices8_10 v cols with t8_10_4 | t8_10_7 | t8_10_11 | t8_10_13 | t8_10_14 | t8_10_15
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 15)
            (triple_unique v (p := 4) (q := 8) (r := 10) (s := 15)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h4⟩ := t8_10_4; exact ⟨b, h4, h8, h10⟩) t4_8_15)
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 3)
            (triple_unique v (p := 7) (q := 8) (r := 10) (s := 3)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h7⟩ := t8_10_7; exact ⟨b, h7, h8, h10⟩) (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h7, h8, h3⟩))
        · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
          let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 3 7 8
            exact (by obtain ⟨b, h3, h8, h7⟩ := t3_8_7; exact ⟨b, h3, h7, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 15 := by
            apply move_triple
            change HasTriple M 4 8 15
            exact t4_8_15
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 13 := by
            apply move_triple
            change HasTriple M 6 8 13
            exact t6_8_13
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 10 11 := by
            apply move_triple
            change HasTriple M 8 10 11
            exact t8_10_11
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inr (Or.inl (Or.inr (⟨move7, move8, move9, move10⟩))))⟩
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 6)
            (triple_unique v (p := 8) (q := 13) (r := 10) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h13⟩ := t8_10_13; exact ⟨b, h8, h13, h10⟩) (by obtain ⟨b, h6, h8, h13⟩ := t6_8_13; exact ⟨b, h8, h13, h6⟩))
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 10) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h14⟩ := t8_10_14; exact ⟨b, h8, h14, h10⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 4)
            (triple_unique v (p := 8) (q := 15) (r := 10) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h15⟩ := t8_10_15; exact ⟨b, h8, h15, h10⟩) (by obtain ⟨b, h4, h8, h15⟩ := t4_8_15; exact ⟨b, h8, h15, h4⟩))
  · rcases choices4_8 v cols with t4_8_6 | t4_8_10 | t4_8_14 | t4_8_15
    · rcases choices7_8 v cols with t7_8_3 | t7_8_10 | t7_8_13
      · exfalso
        exact (by decide : (7 : Fin 19) ≠ 11)
          (triple_unique v (p := 3) (q := 8) (r := 7) (s := 11)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h3⟩ := t7_8_3; exact ⟨b, h3, h8, h7⟩) t3_8_11)
      · rcases choices8_13 v cols with t8_13_0 | t8_13_6 | t8_13_7 | t8_13_10 | t8_13_11 | t8_13_14 | t8_13_15
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 14)
            (triple_unique v (p := 0) (q := 8) (r := 13) (s := 14)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h0⟩ := t8_13_0; exact ⟨b, h0, h8, h13⟩) pin4)
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 4)
            (triple_unique v (p := 6) (q := 8) (r := 13) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h6⟩ := t8_13_6; exact ⟨b, h6, h8, h13⟩) (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h6, h8, h4⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 10)
            (triple_unique v (p := 7) (q := 8) (r := 13) (s := 10)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h7⟩ := t8_13_7; exact ⟨b, h7, h8, h13⟩) t7_8_10)
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 7)
            (triple_unique v (p := 8) (q := 10) (r := 13) (s := 7)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h10⟩ := t8_13_10; exact ⟨b, h8, h10, h13⟩) (by obtain ⟨b, h7, h8, h10⟩ := t7_8_10; exact ⟨b, h8, h10, h7⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 3)
            (triple_unique v (p := 8) (q := 11) (r := 13) (s := 3)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h11⟩ := t8_13_11; exact ⟨b, h8, h11, h13⟩) (by obtain ⟨b, h3, h8, h11⟩ := t3_8_11; exact ⟨b, h8, h11, h3⟩))
        · exfalso
          exact (by decide : (13 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 13) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h13, h14⟩ := t8_13_14; exact ⟨b, h8, h14, h13⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 0 1))
          let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 1 2)).trans (Equiv.swap 3 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 4 6 8
            exact (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h4, h6, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 10 := by
            apply move_triple
            change HasTriple M 3 8 11
            exact t3_8_11
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 11 := by
            apply move_triple
            change HasTriple M 7 8 10
            exact t7_8_10
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 13 15 := by
            apply move_triple
            change HasTriple M 8 13 15
            exact t8_13_15
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inl (Or.inl (⟨move7, move8, move9, move10⟩)))⟩
      · rcases choices8_10 v cols with t8_10_4 | t8_10_7 | t8_10_11 | t8_10_13 | t8_10_14 | t8_10_15
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 6)
            (triple_unique v (p := 4) (q := 8) (r := 10) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h4⟩ := t8_10_4; exact ⟨b, h4, h8, h10⟩) t4_8_6)
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 13)
            (triple_unique v (p := 7) (q := 8) (r := 10) (s := 13)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h7⟩ := t8_10_7; exact ⟨b, h7, h8, h10⟩) t7_8_13)
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 3)
            (triple_unique v (p := 8) (q := 11) (r := 10) (s := 3)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h11⟩ := t8_10_11; exact ⟨b, h8, h11, h10⟩) (by obtain ⟨b, h3, h8, h11⟩ := t3_8_11; exact ⟨b, h8, h11, h3⟩))
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 7)
            (triple_unique v (p := 8) (q := 13) (r := 10) (s := 7)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h13⟩ := t8_10_13; exact ⟨b, h8, h13, h10⟩) (by obtain ⟨b, h7, h8, h13⟩ := t7_8_13; exact ⟨b, h8, h13, h7⟩))
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 10) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h14⟩ := t8_10_14; exact ⟨b, h8, h14, h10⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 0 1))
          let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 1 2)).trans (Equiv.swap 3 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 4 6 8
            exact (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h4, h6, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 10 := by
            apply move_triple
            change HasTriple M 3 8 11
            exact t3_8_11
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 13 := by
            apply move_triple
            change HasTriple M 7 8 13
            exact t7_8_13
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 11 15 := by
            apply move_triple
            change HasTriple M 8 10 15
            exact t8_10_15
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inl (Or.inr (⟨move7, move8, move9, move10⟩)))⟩
    · rcases choices6_8 v cols with t6_8_4 | t6_8_11 | t6_8_13
      · exfalso
        exact (by decide : (6 : Fin 19) ≠ 10)
          (triple_unique v (p := 4) (q := 8) (r := 6) (s := 10)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h6, h8, h4⟩ := t6_8_4; exact ⟨b, h4, h8, h6⟩) t4_8_10)
      · exfalso
        exact (by decide : (6 : Fin 19) ≠ 3)
          (triple_unique v (p := 8) (q := 11) (r := 6) (s := 3)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h6, h8, h11⟩ := t6_8_11; exact ⟨b, h8, h11, h6⟩) (by obtain ⟨b, h3, h8, h11⟩ := t3_8_11; exact ⟨b, h8, h11, h3⟩))
      · rcases choices7_8 v cols with t7_8_3 | t7_8_10 | t7_8_13
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 11)
            (triple_unique v (p := 3) (q := 8) (r := 7) (s := 11)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h3⟩ := t7_8_3; exact ⟨b, h3, h8, h7⟩) t3_8_11)
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 4)
            (triple_unique v (p := 8) (q := 10) (r := 7) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h10⟩ := t7_8_10; exact ⟨b, h8, h10, h7⟩) (by obtain ⟨b, h4, h8, h10⟩ := t4_8_10; exact ⟨b, h8, h10, h4⟩))
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 6)
            (triple_unique v (p := 8) (q := 13) (r := 7) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h13⟩ := t7_8_13; exact ⟨b, h8, h13, h7⟩) (by obtain ⟨b, h6, h8, h13⟩ := t6_8_13; exact ⟨b, h8, h13, h6⟩))
    · exfalso
      exact (by decide : (4 : Fin 19) ≠ 0)
        (triple_unique v (p := 8) (q := 14) (r := 4) (s := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h4, h8, h14⟩ := t4_8_14; exact ⟨b, h8, h14, h4⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
    · rcases choices6_8 v cols with t6_8_4 | t6_8_11 | t6_8_13
      · exfalso
        exact (by decide : (6 : Fin 19) ≠ 15)
          (triple_unique v (p := 4) (q := 8) (r := 6) (s := 15)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h6, h8, h4⟩ := t6_8_4; exact ⟨b, h4, h8, h6⟩) t4_8_15)
      · exfalso
        exact (by decide : (6 : Fin 19) ≠ 3)
          (triple_unique v (p := 8) (q := 11) (r := 6) (s := 3)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h6, h8, h11⟩ := t6_8_11; exact ⟨b, h8, h11, h6⟩) (by obtain ⟨b, h3, h8, h11⟩ := t3_8_11; exact ⟨b, h8, h11, h3⟩))
      · rcases choices7_8 v cols with t7_8_3 | t7_8_10 | t7_8_13
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 11)
            (triple_unique v (p := 3) (q := 8) (r := 7) (s := 11)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h3⟩ := t7_8_3; exact ⟨b, h3, h8, h7⟩) t3_8_11)
        · let e : Equiv.Perm (Fin 6) := (Equiv.refl (Fin 6))
          let π : Equiv.Perm (Fin 19) := (Equiv.refl (Fin 19))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 8 11 := by
            apply move_triple
            change HasTriple M 3 8 11
            exact t3_8_11
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 15 := by
            apply move_triple
            change HasTriple M 4 8 15
            exact t4_8_15
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 13 := by
            apply move_triple
            change HasTriple M 6 8 13
            exact t6_8_13
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 7 8 10 := by
            apply move_triple
            change HasTriple M 7 8 10
            exact t7_8_10
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inr (Or.inr (⟨move7, move8, move9, move10⟩)))⟩
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 6)
            (triple_unique v (p := 8) (q := 13) (r := 7) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h13⟩ := t7_8_13; exact ⟨b, h8, h13, h7⟩) (by obtain ⟨b, h6, h8, h13⟩ := t6_8_13; exact ⟨b, h8, h13, h6⟩))
  · exfalso
    exact (by decide : (3 : Fin 19) ≠ 0)
      (triple_unique v (p := 8) (q := 14) (r := 3) (s := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h3, h8, h14⟩ := t3_8_14; exact ⟨b, h8, h14, h3⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
  · rcases choices4_8 v cols with t4_8_6 | t4_8_10 | t4_8_14 | t4_8_15
    · rcases choices7_8 v cols with t7_8_3 | t7_8_10 | t7_8_13
      · exfalso
        exact (by decide : (7 : Fin 19) ≠ 15)
          (triple_unique v (p := 3) (q := 8) (r := 7) (s := 15)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h3⟩ := t7_8_3; exact ⟨b, h3, h8, h7⟩) t3_8_15)
      · rcases choices8_11 v cols with t8_11_3 | t8_11_6 | t8_11_10 | t8_11_13 | t8_11_14 | t8_11_15
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 15)
            (triple_unique v (p := 3) (q := 8) (r := 11) (s := 15)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h3⟩ := t8_11_3; exact ⟨b, h3, h8, h11⟩) t3_8_15)
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 4)
            (triple_unique v (p := 6) (q := 8) (r := 11) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h6⟩ := t8_11_6; exact ⟨b, h6, h8, h11⟩) (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h6, h8, h4⟩))
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 7)
            (triple_unique v (p := 8) (q := 10) (r := 11) (s := 7)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h10⟩ := t8_11_10; exact ⟨b, h8, h10, h11⟩) (by obtain ⟨b, h7, h8, h10⟩ := t7_8_10; exact ⟨b, h8, h10, h7⟩))
        · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 0 1))
          let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 1 2)).trans (Equiv.swap 3 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 4 6 8
            exact (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h4, h6, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 15 := by
            apply move_triple
            change HasTriple M 3 8 15
            exact t3_8_15
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 11 := by
            apply move_triple
            change HasTriple M 7 8 10
            exact t7_8_10
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 10 13 := by
            apply move_triple
            change HasTriple M 8 11 13
            exact t8_11_13
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inr (Or.inl (Or.inl (⟨move7, move8, move9, move10⟩))))⟩
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 11) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h14⟩ := t8_11_14; exact ⟨b, h8, h14, h11⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · exfalso
          exact (by decide : (11 : Fin 19) ≠ 3)
            (triple_unique v (p := 8) (q := 15) (r := 11) (s := 3)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h11, h15⟩ := t8_11_15; exact ⟨b, h8, h15, h11⟩) (by obtain ⟨b, h3, h8, h15⟩ := t3_8_15; exact ⟨b, h8, h15, h3⟩))
      · rcases choices8_10 v cols with t8_10_4 | t8_10_7 | t8_10_11 | t8_10_13 | t8_10_14 | t8_10_15
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 6)
            (triple_unique v (p := 4) (q := 8) (r := 10) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h4⟩ := t8_10_4; exact ⟨b, h4, h8, h10⟩) t4_8_6)
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 13)
            (triple_unique v (p := 7) (q := 8) (r := 10) (s := 13)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h7⟩ := t8_10_7; exact ⟨b, h7, h8, h10⟩) t7_8_13)
        · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 0 1))
          let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 1 2)).trans (Equiv.swap 3 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 7 8 := by
            apply move_triple
            change HasTriple M 4 6 8
            exact (by obtain ⟨b, h4, h8, h6⟩ := t4_8_6; exact ⟨b, h4, h6, h8⟩)
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 15 := by
            apply move_triple
            change HasTriple M 3 8 15
            exact t3_8_15
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 13 := by
            apply move_triple
            change HasTriple M 7 8 13
            exact t7_8_13
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 8 10 11 := by
            apply move_triple
            change HasTriple M 8 11 10
            exact (by obtain ⟨b, h8, h10, h11⟩ := t8_10_11; exact ⟨b, h8, h11, h10⟩)
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inr (Or.inl (Or.inr (⟨move7, move8, move9, move10⟩))))⟩
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 7)
            (triple_unique v (p := 8) (q := 13) (r := 10) (s := 7)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h13⟩ := t8_10_13; exact ⟨b, h8, h13, h10⟩) (by obtain ⟨b, h7, h8, h13⟩ := t7_8_13; exact ⟨b, h8, h13, h7⟩))
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 0)
            (triple_unique v (p := 8) (q := 14) (r := 10) (s := 0)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h14⟩ := t8_10_14; exact ⟨b, h8, h14, h10⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
        · exfalso
          exact (by decide : (10 : Fin 19) ≠ 3)
            (triple_unique v (p := 8) (q := 15) (r := 10) (s := 3)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h8, h10, h15⟩ := t8_10_15; exact ⟨b, h8, h15, h10⟩) (by obtain ⟨b, h3, h8, h15⟩ := t3_8_15; exact ⟨b, h8, h15, h3⟩))
    · rcases choices6_8 v cols with t6_8_4 | t6_8_11 | t6_8_13
      · exfalso
        exact (by decide : (6 : Fin 19) ≠ 10)
          (triple_unique v (p := 4) (q := 8) (r := 6) (s := 10)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h6, h8, h4⟩ := t6_8_4; exact ⟨b, h4, h8, h6⟩) t4_8_10)
      · rcases choices7_8 v cols with t7_8_3 | t7_8_10 | t7_8_13
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 15)
            (triple_unique v (p := 3) (q := 8) (r := 7) (s := 15)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h3⟩ := t7_8_3; exact ⟨b, h3, h8, h7⟩) t3_8_15)
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 4)
            (triple_unique v (p := 8) (q := 10) (r := 7) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h10⟩ := t7_8_10; exact ⟨b, h8, h10, h7⟩) (by obtain ⟨b, h4, h8, h10⟩ := t4_8_10; exact ⟨b, h8, h10, h4⟩))
        · let e : Equiv.Perm (Fin 6) := ((Equiv.refl (Fin 6)).trans (Equiv.swap 0 1))
          let π : Equiv.Perm (Fin 19) := (((((Equiv.refl (Fin 19)).trans (Equiv.swap 1 2)).trans (Equiv.swap 3 4)).trans (Equiv.swap 6 7)).trans (Equiv.swap 10 11))
          have move0 : HasTriple (relabel M e (Equiv.refl _) π) 0 9 12 := by
            apply move_triple
            change HasTriple M 0 9 12
            exact pin0
          have move1 : HasTriple (relabel M e (Equiv.refl _) π) 1 9 11 := by
            apply move_triple
            change HasTriple M 2 9 10
            exact pin2
          have move2 : HasTriple (relabel M e (Equiv.refl _) π) 2 9 10 := by
            apply move_triple
            change HasTriple M 1 9 11
            exact pin1
          have move3 : HasTriple (relabel M e (Equiv.refl _) π) 0 5 16 := by
            apply move_triple
            change HasTriple M 0 5 16
            exact pin3
          have move4 : HasTriple (relabel M e (Equiv.refl _) π) 0 8 14 := by
            apply move_triple
            change HasTriple M 0 8 14
            exact pin4
          have move5 : HasTriple (relabel M e (Equiv.refl _) π) 0 13 17 := by
            apply move_triple
            change HasTriple M 0 13 17
            exact pin5
          have move6 : HasTriple (relabel M e (Equiv.refl _) π) 0 15 18 := by
            apply move_triple
            change HasTriple M 0 15 18
            exact pin6
          have move7 : HasTriple (relabel M e (Equiv.refl _) π) 3 8 11 := by
            apply move_triple
            change HasTriple M 4 8 10
            exact t4_8_10
          have move8 : HasTriple (relabel M e (Equiv.refl _) π) 4 8 15 := by
            apply move_triple
            change HasTriple M 3 8 15
            exact t3_8_15
          have move9 : HasTriple (relabel M e (Equiv.refl _) π) 6 8 13 := by
            apply move_triple
            change HasTriple M 7 8 13
            exact t7_8_13
          have move10 : HasTriple (relabel M e (Equiv.refl _) π) 7 8 10 := by
            apply move_triple
            change HasTriple M 6 8 11
            exact t6_8_11
          refine ⟨relabel M e (Equiv.refl _) π, relabel_valid v e _ π,
            move_fixed cols e π (by decide), ⟨move0, move1, move2, move3, move4, move5, move6⟩, Or.inr (Or.inr (Or.inr (⟨move7, move8, move9, move10⟩)))⟩
      · rcases choices7_8 v cols with t7_8_3 | t7_8_10 | t7_8_13
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 15)
            (triple_unique v (p := 3) (q := 8) (r := 7) (s := 15)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h3⟩ := t7_8_3; exact ⟨b, h3, h8, h7⟩) t3_8_15)
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 4)
            (triple_unique v (p := 8) (q := 10) (r := 7) (s := 4)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h10⟩ := t7_8_10; exact ⟨b, h8, h10, h7⟩) (by obtain ⟨b, h4, h8, h10⟩ := t4_8_10; exact ⟨b, h8, h10, h4⟩))
        · exfalso
          exact (by decide : (7 : Fin 19) ≠ 6)
            (triple_unique v (p := 8) (q := 13) (r := 7) (s := 6)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h7, h8, h13⟩ := t7_8_13; exact ⟨b, h8, h13, h7⟩) (by obtain ⟨b, h6, h8, h13⟩ := t6_8_13; exact ⟨b, h8, h13, h6⟩))
    · exfalso
      exact (by decide : (4 : Fin 19) ≠ 0)
        (triple_unique v (p := 8) (q := 14) (r := 4) (s := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h4, h8, h14⟩ := t4_8_14; exact ⟨b, h8, h14, h4⟩) (by obtain ⟨b, h0, h8, h14⟩ := pin4; exact ⟨b, h8, h14, h0⟩))
    · exfalso
      exact (by decide : (4 : Fin 19) ≠ 3)
        (triple_unique v (p := 8) (q := 15) (r := 4) (s := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by obtain ⟨b, h4, h8, h15⟩ := t4_8_15; exact ⟨b, h8, h15, h4⟩) (by obtain ⟨b, h3, h8, h15⟩ := t3_8_15; exact ⟨b, h8, h15, h3⟩))

def H1 : Prop :=
  ∀ M : Model, Valid M → (∀ p, A M (.inl p) = D p) → Seed M →
    (∃ x y z, Exterior M x y z) → Pattern1 M → False

def H2 : Prop :=
  ∀ M : Model, Valid M → (∀ p, A M (.inl p) = D p) → Seed M →
    (∃ x y z, Exterior M x y z) → Pattern2 M → False

def H3 : Prop :=
  ∀ M : Model, Valid M → (∀ p, A M (.inl p) = D p) → Seed M →
    (∃ x y z, Exterior M x y z) → Pattern3 M → False

def H4 : Prop :=
  ∀ M : Model, Valid M → (∀ p, A M (.inl p) = D p) → Seed M →
    (∃ x y z, Exterior M x y z) → Pattern4 M → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 M x y z v cols forced exterior star
  rcases forced with ⟨p0, p1, p2⟩
  rcases star with ⟨p3, p4, p5, p6⟩
  obtain ⟨N, vN, cN, sN, patterns⟩ := normalize M v cols ⟨p0, p1, p2, p3, p4, p5, p6⟩
  have exteriorN := build_exterior N vN cN
  rcases patterns with pattern | pattern | pattern | pattern
  · exact h1 N vN cN sN exteriorN pattern
  · exact h2 N vN cN sN exteriorN pattern
  · exact h3 N vN cN sN exteriorN pattern
  · exact h4 N vN cN sN exteriorN pattern

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1
