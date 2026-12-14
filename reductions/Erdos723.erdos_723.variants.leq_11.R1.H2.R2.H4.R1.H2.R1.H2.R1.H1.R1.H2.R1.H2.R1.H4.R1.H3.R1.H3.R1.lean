import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-! Normalize the three 3-secants through point 3 and split a second chord. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [0, 3], [1, 2, 3], [1, 4], [2, 4], [3, 4], [1, 5],
      [2, 5], [3, 5], [0], [0], [1], [2], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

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

private lemma base_reindex {M : Model} (base : Base M)
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (preserve : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) : Base (reindex e t M) :=
  ⟨valid_reindex e t M base.1, fixed_reindex e t M base.2 preserve⟩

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

private def Small (M : Model) : Prop :=
  ∀ b : Fin 37, (univ.filter fun p : Fin 10 =>
    T M b (.inl (p.castLE (by decide : 10 ≤ 19))) = true).card ≤ 2

private lemma small_reindex {M : Model} (small : Small M)
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19)) (u : Equiv.Perm (Fin 10))
    (first : ∀ p : Fin 10, t (p.castLE (by decide : 10 ≤ 19)) =
      (u p).castLE (by decide : 10 ≤ 19)) : Small (reindex e t M) := by
  intro b
  change (univ.filter fun p : Fin 10 =>
    T M b (.inl (t (p.castLE (by decide : 10 ≤ 19)))) = true).card ≤ 2
  simp only [first]
  rw [card_filter_relabel u (fun p => T M b (.inl (p.castLE (by decide : 10 ≤ 19))) = true)]
  exact small b

private def Star (M : Model) : Prop :=
  Triple M 3 10 15 ∧ Triple M 3 11 17 ∧ Triple M 3 16 18

-- The eight labeled matchings through point 3 form a single orbit.
set_option maxHeartbeats 3000000 in
private lemma normalize (M : Model) (base : Base M) (safe : Small M) :
    ∃ N : Model, Base N ∧ Star N ∧ Small N := by
  obtain ⟨r, hrp, hrq, dp, dq, hstar10⟩ :=
    triangle M base.1 base.2 3 10 (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 10 →
      Disjoint (D r) (D 3) → Disjoint (D r) (D 10) →
      r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
  rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
  ·
    obtain ⟨r, hrp, hrq, dp, dq, hstar11⟩ :=
      triangle M base.1 base.2 3 11 (by decide) (by decide)
    have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 11 →
        Disjoint (D r) (D 3) → Disjoint (D r) (D 11) →
        r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
    ·
      have first : Triple M 3 15 11 := by
        obtain ⟨b, h3, h11, h15⟩ := hstar11
        exact ⟨b, h3, h15, h11⟩
      have second : Triple M 3 15 10 := by
        obtain ⟨b, h3, h10, h15⟩ := hstar10
        exact ⟨b, h3, h15, h10⟩
      exact ((by decide : (11 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide) (by decide)
          (by decide) first second)).elim
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar17⟩ :=
        triangle M base.1 base.2 3 17 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 17 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 17) →
          r = 10 ∨ r = 11 ∨ r = 15 ∨ r = 16 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 17 := by
          obtain ⟨b, h3, h17, h10⟩ := hstar17
          exact ⟨b, h3, h10, h17⟩
        have second : Triple M 3 10 15 := by
          obtain ⟨b, h3, h10, h15⟩ := hstar10
          exact ⟨b, h3, h10, h15⟩
        exact ((by decide : (17 : Fin 19) ≠ 15)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 17 := by
          obtain ⟨b, h3, h17, h11⟩ := hstar17
          exact ⟨b, h3, h11, h17⟩
        have second : Triple M 3 11 16 := by
          obtain ⟨b, h3, h11, h16⟩ := hstar11
          exact ⟨b, h3, h11, h16⟩
        exact ((by decide : (17 : Fin 19) ≠ 16)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 15 17 := by
          obtain ⟨b, h3, h17, h15⟩ := hstar17
          exact ⟨b, h3, h15, h17⟩
        have second : Triple M 3 15 10 := by
          obtain ⟨b, h3, h10, h15⟩ := hstar10
          exact ⟨b, h3, h15, h10⟩
        exact ((by decide : (17 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 16 17 := by
          obtain ⟨b, h3, h17, h16⟩ := hstar17
          exact ⟨b, h3, h16, h17⟩
        have second : Triple M 3 16 11 := by
          obtain ⟨b, h3, h11, h16⟩ := hstar11
          exact ⟨b, h3, h16, h11⟩
        exact ((by decide : (17 : Fin 19) ≠ 11)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar16⟩ :=
        triangle M base.1 base.2 3 16 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 16 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 16) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 16 := by
          obtain ⟨b, h3, h16, h10⟩ := hstar16
          exact ⟨b, h3, h10, h16⟩
        have second : Triple M 3 10 15 := by
          obtain ⟨b, h3, h10, h15⟩ := hstar10
          exact ⟨b, h3, h10, h15⟩
        exact ((by decide : (16 : Fin 19) ≠ 15)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 16 := by
          obtain ⟨b, h3, h16, h11⟩ := hstar16
          exact ⟨b, h3, h11, h16⟩
        have second : Triple M 3 11 17 := by
          obtain ⟨b, h3, h11, h17⟩ := hstar11
          exact ⟨b, h3, h11, h17⟩
        exact ((by decide : (16 : Fin 19) ≠ 17)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 17 16 := by
          obtain ⟨b, h3, h16, h17⟩ := hstar16
          exact ⟨b, h3, h17, h16⟩
        have second : Triple M 3 17 11 := by
          obtain ⟨b, h3, h11, h17⟩ := hstar11
          exact ⟨b, h3, h17, h11⟩
        exact ((by decide : (16 : Fin 19) ≠ 11)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        let e : Equiv.Perm (Fin 6) := Equiv.refl _
        let t : Equiv.Perm (Fin 19) := Equiv.refl _
        let u : Equiv.Perm (Fin 10) := Equiv.refl _
        have safe' := small_reindex safe e t u (by decide)
        have hit0 : Triple (reindex e t M) 3 10 15 := by
          obtain ⟨b, h3, h10, h15⟩ := hstar10
          exact ⟨b, h3, h10, h15⟩
        have hit1 : Triple (reindex e t M) 3 11 17 := by
          obtain ⟨b, h3, h11, h17⟩ := hstar11
          exact ⟨b, h3, h11, h17⟩
        have hit2 : Triple (reindex e t M) 3 16 18 := by
          obtain ⟨b, h3, h16, h18⟩ := hstar16
          exact ⟨b, h3, h16, h18⟩
        exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe'⟩
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar16⟩ :=
        triangle M base.1 base.2 3 16 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 16 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 16) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 16 := by
          obtain ⟨b, h3, h16, h10⟩ := hstar16
          exact ⟨b, h3, h10, h16⟩
        have second : Triple M 3 10 15 := by
          obtain ⟨b, h3, h10, h15⟩ := hstar10
          exact ⟨b, h3, h10, h15⟩
        exact ((by decide : (16 : Fin 19) ≠ 15)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 16 := by
          obtain ⟨b, h3, h16, h11⟩ := hstar16
          exact ⟨b, h3, h11, h16⟩
        have second : Triple M 3 11 18 := by
          obtain ⟨b, h3, h11, h18⟩ := hstar11
          exact ⟨b, h3, h11, h18⟩
        exact ((by decide : (16 : Fin 19) ≠ 18)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        let e : Equiv.Perm (Fin 6) := Equiv.refl _
        let t : Equiv.Perm (Fin 19) := Equiv.swap 17 18
        let u : Equiv.Perm (Fin 10) := Equiv.refl _
        have safe' := small_reindex safe e t u (by decide)
        have hit0 : Triple (reindex e t M) 3 10 15 := by
          obtain ⟨b, h3, h10, h15⟩ := hstar10
          exact ⟨b, h3, h10, h15⟩
        have hit1 : Triple (reindex e t M) 3 11 17 := by
          obtain ⟨b, h3, h11, h18⟩ := hstar11
          exact ⟨b, h3, h11, h18⟩
        have hit2 : Triple (reindex e t M) 3 16 18 := by
          obtain ⟨b, h3, h16, h17⟩ := hstar16
          exact ⟨b, h3, h16, h17⟩
        exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe'⟩
      ·
        have first : Triple M 3 18 16 := by
          obtain ⟨b, h3, h16, h18⟩ := hstar16
          exact ⟨b, h3, h18, h16⟩
        have second : Triple M 3 18 11 := by
          obtain ⟨b, h3, h11, h18⟩ := hstar11
          exact ⟨b, h3, h18, h11⟩
        exact ((by decide : (16 : Fin 19) ≠ 11)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
  ·
    obtain ⟨r, hrp, hrq, dp, dq, hstar11⟩ :=
      triangle M base.1 base.2 3 11 (by decide) (by decide)
    have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 11 →
        Disjoint (D r) (D 3) → Disjoint (D r) (D 11) →
        r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar17⟩ :=
        triangle M base.1 base.2 3 17 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 17 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 17) →
          r = 10 ∨ r = 11 ∨ r = 15 ∨ r = 16 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 17 := by
          obtain ⟨b, h3, h17, h10⟩ := hstar17
          exact ⟨b, h3, h10, h17⟩
        have second : Triple M 3 10 16 := by
          obtain ⟨b, h3, h10, h16⟩ := hstar10
          exact ⟨b, h3, h10, h16⟩
        exact ((by decide : (17 : Fin 19) ≠ 16)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 17 := by
          obtain ⟨b, h3, h17, h11⟩ := hstar17
          exact ⟨b, h3, h11, h17⟩
        have second : Triple M 3 11 15 := by
          obtain ⟨b, h3, h11, h15⟩ := hstar11
          exact ⟨b, h3, h11, h15⟩
        exact ((by decide : (17 : Fin 19) ≠ 15)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 15 17 := by
          obtain ⟨b, h3, h17, h15⟩ := hstar17
          exact ⟨b, h3, h15, h17⟩
        have second : Triple M 3 15 11 := by
          obtain ⟨b, h3, h11, h15⟩ := hstar11
          exact ⟨b, h3, h15, h11⟩
        exact ((by decide : (17 : Fin 19) ≠ 11)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 16 17 := by
          obtain ⟨b, h3, h17, h16⟩ := hstar17
          exact ⟨b, h3, h16, h17⟩
        have second : Triple M 3 16 10 := by
          obtain ⟨b, h3, h10, h16⟩ := hstar10
          exact ⟨b, h3, h16, h10⟩
        exact ((by decide : (17 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
    ·
      have first : Triple M 3 16 11 := by
        obtain ⟨b, h3, h11, h16⟩ := hstar11
        exact ⟨b, h3, h16, h11⟩
      have second : Triple M 3 16 10 := by
        obtain ⟨b, h3, h10, h16⟩ := hstar10
        exact ⟨b, h3, h16, h10⟩
      exact ((by decide : (11 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide) (by decide)
          (by decide) first second)).elim
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar15⟩ :=
        triangle M base.1 base.2 3 15 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 15 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 15) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 15 := by
          obtain ⟨b, h3, h15, h10⟩ := hstar15
          exact ⟨b, h3, h10, h15⟩
        have second : Triple M 3 10 16 := by
          obtain ⟨b, h3, h10, h16⟩ := hstar10
          exact ⟨b, h3, h10, h16⟩
        exact ((by decide : (15 : Fin 19) ≠ 16)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 15 := by
          obtain ⟨b, h3, h15, h11⟩ := hstar15
          exact ⟨b, h3, h11, h15⟩
        have second : Triple M 3 11 17 := by
          obtain ⟨b, h3, h11, h17⟩ := hstar11
          exact ⟨b, h3, h11, h17⟩
        exact ((by decide : (15 : Fin 19) ≠ 17)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 17 15 := by
          obtain ⟨b, h3, h15, h17⟩ := hstar15
          exact ⟨b, h3, h17, h15⟩
        have second : Triple M 3 17 11 := by
          obtain ⟨b, h3, h11, h17⟩ := hstar11
          exact ⟨b, h3, h17, h11⟩
        exact ((by decide : (15 : Fin 19) ≠ 11)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        let e : Equiv.Perm (Fin 6) := Equiv.refl _
        let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16
        let u : Equiv.Perm (Fin 10) := Equiv.refl _
        have safe' := small_reindex safe e t u (by decide)
        have hit0 : Triple (reindex e t M) 3 10 15 := by
          obtain ⟨b, h3, h10, h16⟩ := hstar10
          exact ⟨b, h3, h10, h16⟩
        have hit1 : Triple (reindex e t M) 3 11 17 := by
          obtain ⟨b, h3, h11, h17⟩ := hstar11
          exact ⟨b, h3, h11, h17⟩
        have hit2 : Triple (reindex e t M) 3 16 18 := by
          obtain ⟨b, h3, h15, h18⟩ := hstar15
          exact ⟨b, h3, h15, h18⟩
        exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe'⟩
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar15⟩ :=
        triangle M base.1 base.2 3 15 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 15 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 15) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 15 := by
          obtain ⟨b, h3, h15, h10⟩ := hstar15
          exact ⟨b, h3, h10, h15⟩
        have second : Triple M 3 10 16 := by
          obtain ⟨b, h3, h10, h16⟩ := hstar10
          exact ⟨b, h3, h10, h16⟩
        exact ((by decide : (15 : Fin 19) ≠ 16)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 15 := by
          obtain ⟨b, h3, h15, h11⟩ := hstar15
          exact ⟨b, h3, h11, h15⟩
        have second : Triple M 3 11 18 := by
          obtain ⟨b, h3, h11, h18⟩ := hstar11
          exact ⟨b, h3, h11, h18⟩
        exact ((by decide : (15 : Fin 19) ≠ 18)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        let e : Equiv.Perm (Fin 6) := Equiv.refl _
        let t : Equiv.Perm (Fin 19) := Equiv.swap 15 16 * Equiv.swap 17 18
        let u : Equiv.Perm (Fin 10) := Equiv.refl _
        have safe' := small_reindex safe e t u (by decide)
        have hit0 : Triple (reindex e t M) 3 10 15 := by
          obtain ⟨b, h3, h10, h16⟩ := hstar10
          exact ⟨b, h3, h10, h16⟩
        have hit1 : Triple (reindex e t M) 3 11 17 := by
          obtain ⟨b, h3, h11, h18⟩ := hstar11
          exact ⟨b, h3, h11, h18⟩
        have hit2 : Triple (reindex e t M) 3 16 18 := by
          obtain ⟨b, h3, h15, h17⟩ := hstar15
          exact ⟨b, h3, h15, h17⟩
        exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe'⟩
      ·
        have first : Triple M 3 18 15 := by
          obtain ⟨b, h3, h15, h18⟩ := hstar15
          exact ⟨b, h3, h18, h15⟩
        have second : Triple M 3 18 11 := by
          obtain ⟨b, h3, h11, h18⟩ := hstar11
          exact ⟨b, h3, h18, h11⟩
        exact ((by decide : (15 : Fin 19) ≠ 11)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
  ·
    obtain ⟨r, hrp, hrq, dp, dq, hstar11⟩ :=
      triangle M base.1 base.2 3 11 (by decide) (by decide)
    have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 11 →
        Disjoint (D r) (D 3) → Disjoint (D r) (D 11) →
        r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar16⟩ :=
        triangle M base.1 base.2 3 16 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 16 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 16) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 16 := by
          obtain ⟨b, h3, h16, h10⟩ := hstar16
          exact ⟨b, h3, h10, h16⟩
        have second : Triple M 3 10 17 := by
          obtain ⟨b, h3, h10, h17⟩ := hstar10
          exact ⟨b, h3, h10, h17⟩
        exact ((by decide : (16 : Fin 19) ≠ 17)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 16 := by
          obtain ⟨b, h3, h16, h11⟩ := hstar16
          exact ⟨b, h3, h11, h16⟩
        have second : Triple M 3 11 15 := by
          obtain ⟨b, h3, h11, h15⟩ := hstar11
          exact ⟨b, h3, h11, h15⟩
        exact ((by decide : (16 : Fin 19) ≠ 15)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 17 16 := by
          obtain ⟨b, h3, h16, h17⟩ := hstar16
          exact ⟨b, h3, h17, h16⟩
        have second : Triple M 3 17 10 := by
          obtain ⟨b, h3, h10, h17⟩ := hstar10
          exact ⟨b, h3, h17, h10⟩
        exact ((by decide : (16 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        let e : Equiv.Perm (Fin 6) := Equiv.refl _
        let t : Equiv.Perm (Fin 19) := Equiv.swap 10 11
        let u : Equiv.Perm (Fin 10) := Equiv.refl _
        have safe' := small_reindex safe e t u (by decide)
        have hit0 : Triple (reindex e t M) 3 10 15 := by
          obtain ⟨b, h3, h11, h15⟩ := hstar11
          exact ⟨b, h3, h11, h15⟩
        have hit1 : Triple (reindex e t M) 3 11 17 := by
          obtain ⟨b, h3, h10, h17⟩ := hstar10
          exact ⟨b, h3, h10, h17⟩
        have hit2 : Triple (reindex e t M) 3 16 18 := by
          obtain ⟨b, h3, h16, h18⟩ := hstar16
          exact ⟨b, h3, h16, h18⟩
        exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe'⟩
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar15⟩ :=
        triangle M base.1 base.2 3 15 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 15 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 15) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 15 := by
          obtain ⟨b, h3, h15, h10⟩ := hstar15
          exact ⟨b, h3, h10, h15⟩
        have second : Triple M 3 10 17 := by
          obtain ⟨b, h3, h10, h17⟩ := hstar10
          exact ⟨b, h3, h10, h17⟩
        exact ((by decide : (15 : Fin 19) ≠ 17)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 15 := by
          obtain ⟨b, h3, h15, h11⟩ := hstar15
          exact ⟨b, h3, h11, h15⟩
        have second : Triple M 3 11 16 := by
          obtain ⟨b, h3, h11, h16⟩ := hstar11
          exact ⟨b, h3, h11, h16⟩
        exact ((by decide : (15 : Fin 19) ≠ 16)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 17 15 := by
          obtain ⟨b, h3, h15, h17⟩ := hstar15
          exact ⟨b, h3, h17, h15⟩
        have second : Triple M 3 17 10 := by
          obtain ⟨b, h3, h10, h17⟩ := hstar10
          exact ⟨b, h3, h17, h10⟩
        exact ((by decide : (15 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        let e : Equiv.Perm (Fin 6) := Equiv.refl _
        let t : Equiv.Perm (Fin 19) := Equiv.swap 10 11 * Equiv.swap 15 16
        let u : Equiv.Perm (Fin 10) := Equiv.refl _
        have safe' := small_reindex safe e t u (by decide)
        have hit0 : Triple (reindex e t M) 3 10 15 := by
          obtain ⟨b, h3, h11, h16⟩ := hstar11
          exact ⟨b, h3, h11, h16⟩
        have hit1 : Triple (reindex e t M) 3 11 17 := by
          obtain ⟨b, h3, h10, h17⟩ := hstar10
          exact ⟨b, h3, h10, h17⟩
        have hit2 : Triple (reindex e t M) 3 16 18 := by
          obtain ⟨b, h3, h15, h18⟩ := hstar15
          exact ⟨b, h3, h15, h18⟩
        exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe'⟩
    ·
      have first : Triple M 3 17 11 := by
        obtain ⟨b, h3, h11, h17⟩ := hstar11
        exact ⟨b, h3, h17, h11⟩
      have second : Triple M 3 17 10 := by
        obtain ⟨b, h3, h10, h17⟩ := hstar10
        exact ⟨b, h3, h17, h10⟩
      exact ((by decide : (11 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide) (by decide)
          (by decide) first second)).elim
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar15⟩ :=
        triangle M base.1 base.2 3 15 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 15 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 15) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 15 := by
          obtain ⟨b, h3, h15, h10⟩ := hstar15
          exact ⟨b, h3, h10, h15⟩
        have second : Triple M 3 10 17 := by
          obtain ⟨b, h3, h10, h17⟩ := hstar10
          exact ⟨b, h3, h10, h17⟩
        exact ((by decide : (15 : Fin 19) ≠ 17)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 15 := by
          obtain ⟨b, h3, h15, h11⟩ := hstar15
          exact ⟨b, h3, h11, h15⟩
        have second : Triple M 3 11 18 := by
          obtain ⟨b, h3, h11, h18⟩ := hstar11
          exact ⟨b, h3, h11, h18⟩
        exact ((by decide : (15 : Fin 19) ≠ 18)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 17 15 := by
          obtain ⟨b, h3, h15, h17⟩ := hstar15
          exact ⟨b, h3, h17, h15⟩
        have second : Triple M 3 17 10 := by
          obtain ⟨b, h3, h10, h17⟩ := hstar10
          exact ⟨b, h3, h17, h10⟩
        exact ((by decide : (15 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 18 15 := by
          obtain ⟨b, h3, h15, h18⟩ := hstar15
          exact ⟨b, h3, h18, h15⟩
        have second : Triple M 3 18 11 := by
          obtain ⟨b, h3, h11, h18⟩ := hstar11
          exact ⟨b, h3, h18, h11⟩
        exact ((by decide : (15 : Fin 19) ≠ 11)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
  ·
    obtain ⟨r, hrp, hrq, dp, dq, hstar11⟩ :=
      triangle M base.1 base.2 3 11 (by decide) (by decide)
    have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 11 →
        Disjoint (D r) (D 3) → Disjoint (D r) (D 11) →
        r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar16⟩ :=
        triangle M base.1 base.2 3 16 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 16 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 16) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 16 := by
          obtain ⟨b, h3, h16, h10⟩ := hstar16
          exact ⟨b, h3, h10, h16⟩
        have second : Triple M 3 10 18 := by
          obtain ⟨b, h3, h10, h18⟩ := hstar10
          exact ⟨b, h3, h10, h18⟩
        exact ((by decide : (16 : Fin 19) ≠ 18)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 16 := by
          obtain ⟨b, h3, h16, h11⟩ := hstar16
          exact ⟨b, h3, h11, h16⟩
        have second : Triple M 3 11 15 := by
          obtain ⟨b, h3, h11, h15⟩ := hstar11
          exact ⟨b, h3, h11, h15⟩
        exact ((by decide : (16 : Fin 19) ≠ 15)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        let e : Equiv.Perm (Fin 6) := Equiv.refl _
        let t : Equiv.Perm (Fin 19) := Equiv.swap 10 11 * Equiv.swap 17 18
        let u : Equiv.Perm (Fin 10) := Equiv.refl _
        have safe' := small_reindex safe e t u (by decide)
        have hit0 : Triple (reindex e t M) 3 10 15 := by
          obtain ⟨b, h3, h11, h15⟩ := hstar11
          exact ⟨b, h3, h11, h15⟩
        have hit1 : Triple (reindex e t M) 3 11 17 := by
          obtain ⟨b, h3, h10, h18⟩ := hstar10
          exact ⟨b, h3, h10, h18⟩
        have hit2 : Triple (reindex e t M) 3 16 18 := by
          obtain ⟨b, h3, h16, h17⟩ := hstar16
          exact ⟨b, h3, h16, h17⟩
        exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe'⟩
      ·
        have first : Triple M 3 18 16 := by
          obtain ⟨b, h3, h16, h18⟩ := hstar16
          exact ⟨b, h3, h18, h16⟩
        have second : Triple M 3 18 10 := by
          obtain ⟨b, h3, h10, h18⟩ := hstar10
          exact ⟨b, h3, h18, h10⟩
        exact ((by decide : (16 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar15⟩ :=
        triangle M base.1 base.2 3 15 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 15 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 15) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 15 := by
          obtain ⟨b, h3, h15, h10⟩ := hstar15
          exact ⟨b, h3, h10, h15⟩
        have second : Triple M 3 10 18 := by
          obtain ⟨b, h3, h10, h18⟩ := hstar10
          exact ⟨b, h3, h10, h18⟩
        exact ((by decide : (15 : Fin 19) ≠ 18)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 15 := by
          obtain ⟨b, h3, h15, h11⟩ := hstar15
          exact ⟨b, h3, h11, h15⟩
        have second : Triple M 3 11 16 := by
          obtain ⟨b, h3, h11, h16⟩ := hstar11
          exact ⟨b, h3, h11, h16⟩
        exact ((by decide : (15 : Fin 19) ≠ 16)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        let e : Equiv.Perm (Fin 6) := Equiv.refl _
        let t : Equiv.Perm (Fin 19) := Equiv.swap 10 11 * Equiv.swap 15 16 * Equiv.swap 17 18
        let u : Equiv.Perm (Fin 10) := Equiv.refl _
        have safe' := small_reindex safe e t u (by decide)
        have hit0 : Triple (reindex e t M) 3 10 15 := by
          obtain ⟨b, h3, h11, h16⟩ := hstar11
          exact ⟨b, h3, h11, h16⟩
        have hit1 : Triple (reindex e t M) 3 11 17 := by
          obtain ⟨b, h3, h10, h18⟩ := hstar10
          exact ⟨b, h3, h10, h18⟩
        have hit2 : Triple (reindex e t M) 3 16 18 := by
          obtain ⟨b, h3, h15, h17⟩ := hstar15
          exact ⟨b, h3, h15, h17⟩
        exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe'⟩
      ·
        have first : Triple M 3 18 15 := by
          obtain ⟨b, h3, h15, h18⟩ := hstar15
          exact ⟨b, h3, h18, h15⟩
        have second : Triple M 3 18 10 := by
          obtain ⟨b, h3, h10, h18⟩ := hstar10
          exact ⟨b, h3, h18, h10⟩
        exact ((by decide : (15 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
    ·
      obtain ⟨r, hrp, hrq, dp, dq, hstar15⟩ :=
        triangle M base.1 base.2 3 15 (by decide) (by decide)
      have options : ∀ r : Fin 19, r ≠ 3 → r ≠ 15 →
          Disjoint (D r) (D 3) → Disjoint (D r) (D 15) →
          r = 10 ∨ r = 11 ∨ r = 17 ∨ r = 18 := by decide
      rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl
      ·
        have first : Triple M 3 10 15 := by
          obtain ⟨b, h3, h15, h10⟩ := hstar15
          exact ⟨b, h3, h10, h15⟩
        have second : Triple M 3 10 18 := by
          obtain ⟨b, h3, h10, h18⟩ := hstar10
          exact ⟨b, h3, h10, h18⟩
        exact ((by decide : (15 : Fin 19) ≠ 18)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 11 15 := by
          obtain ⟨b, h3, h15, h11⟩ := hstar15
          exact ⟨b, h3, h11, h15⟩
        have second : Triple M 3 11 17 := by
          obtain ⟨b, h3, h11, h17⟩ := hstar11
          exact ⟨b, h3, h11, h17⟩
        exact ((by decide : (15 : Fin 19) ≠ 17)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 17 15 := by
          obtain ⟨b, h3, h15, h17⟩ := hstar15
          exact ⟨b, h3, h17, h15⟩
        have second : Triple M 3 17 11 := by
          obtain ⟨b, h3, h11, h17⟩ := hstar11
          exact ⟨b, h3, h17, h11⟩
        exact ((by decide : (15 : Fin 19) ≠ 11)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
      ·
        have first : Triple M 3 18 15 := by
          obtain ⟨b, h3, h15, h18⟩ := hstar15
          exact ⟨b, h3, h18, h15⟩
        have second : Triple M 3 18 10 := by
          obtain ⟨b, h3, h10, h18⟩ := hstar10
          exact ⟨b, h3, h18, h10⟩
        exact ((by decide : (15 : Fin 19) ≠ 10)
          (third_unique base (by decide) (by decide) (by decide) (by decide)
            (by decide) first second)).elim
    ·
      have first : Triple M 3 18 11 := by
        obtain ⟨b, h3, h11, h18⟩ := hstar11
        exact ⟨b, h3, h18, h11⟩
      have second : Triple M 3 18 10 := by
        obtain ⟨b, h3, h10, h18⟩ := hstar10
        exact ⟨b, h3, h18, h10⟩
      exact ((by decide : (11 : Fin 19) ≠ 10)
        (third_unique base (by decide) (by decide) (by decide) (by decide)
          (by decide) first second)).elim

-- Classify the third point under the stabilizer of the normalized rows.
set_option maxHeartbeats 3000000 in
private lemma split_chord (M : Model) (base : Base M) (star : Star M) (safe : Small M) :
    ∃ N : Model, Base N ∧ Star N ∧ Small N ∧
      (Triple N 10 18 4 ∨ Triple N 10 18 12) := by
  obtain ⟨s0, s1, s2⟩ := star
  obtain ⟨r, hrp, hrq, dp, dq, chord⟩ :=
    triangle M base.1 base.2 10 18 (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 10 → r ≠ 18 →
      Disjoint (D r) (D 10) → Disjoint (D r) (D 18) →
      r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 := by decide
  rcases options r hrp hrq dp dq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have first : Triple M 3 10 18 := by
      obtain ⟨b, h10, h18, h3⟩ := chord
      exact ⟨b, h3, h10, h18⟩
    have second : Triple M 3 10 15 := by
      obtain ⟨b, h3, h10, h15⟩ := s0
      exact ⟨b, h3, h10, h15⟩
    exact ((by decide : (18 : Fin 19) ≠ 15)
      (third_unique base (by decide) (by decide) (by decide) (by decide)
        (by decide) first second)).elim
  ·
    exact ⟨M, base, ⟨s0, s1, s2⟩, safe, Or.inl (chord)⟩
  ·
    let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2
    let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 12 13
    let u : Equiv.Perm (Fin 10) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 7 8
    have safe' := small_reindex safe e t u (by decide)
    have hit0 : Triple (reindex e t M) 3 10 15 := by
      obtain ⟨b, h3, h10, h15⟩ := s0
      exact ⟨b, h3, h10, h15⟩
    have hit1 : Triple (reindex e t M) 3 11 17 := by
      obtain ⟨b, h3, h11, h17⟩ := s1
      exact ⟨b, h3, h11, h17⟩
    have hit2 : Triple (reindex e t M) 3 16 18 := by
      obtain ⟨b, h3, h16, h18⟩ := s2
      exact ⟨b, h3, h16, h18⟩
    have hit3 : Triple (reindex e t M) 10 18 4 := by
      obtain ⟨b, h10, h18, h5⟩ := chord
      exact ⟨b, h10, h18, h5⟩
    exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe', Or.inl (hit3)⟩
  ·
    let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3
    let t : Equiv.Perm (Fin 19) := Equiv.swap 0 2 * Equiv.swap 4 6 * Equiv.swap 7 9 * Equiv.swap 12 14
    let u : Equiv.Perm (Fin 10) := Equiv.swap 0 2 * Equiv.swap 4 6 * Equiv.swap 7 9
    have safe' := small_reindex safe e t u (by decide)
    have hit0 : Triple (reindex e t M) 3 10 15 := by
      obtain ⟨b, h3, h10, h15⟩ := s0
      exact ⟨b, h3, h10, h15⟩
    have hit1 : Triple (reindex e t M) 3 11 17 := by
      obtain ⟨b, h3, h11, h17⟩ := s1
      exact ⟨b, h3, h11, h17⟩
    have hit2 : Triple (reindex e t M) 3 16 18 := by
      obtain ⟨b, h3, h16, h18⟩ := s2
      exact ⟨b, h3, h16, h18⟩
    have hit3 : Triple (reindex e t M) 10 18 4 := by
      obtain ⟨b, h10, h18, h6⟩ := chord
      exact ⟨b, h10, h18, h6⟩
    exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe', Or.inl (hit3)⟩
  ·
    exact ⟨M, base, ⟨s0, s1, s2⟩, safe, Or.inr (chord)⟩
  ·
    let e : Equiv.Perm (Fin 6) := Equiv.swap 1 2
    let t : Equiv.Perm (Fin 19) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 12 13
    let u : Equiv.Perm (Fin 10) := Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 7 8
    have safe' := small_reindex safe e t u (by decide)
    have hit0 : Triple (reindex e t M) 3 10 15 := by
      obtain ⟨b, h3, h10, h15⟩ := s0
      exact ⟨b, h3, h10, h15⟩
    have hit1 : Triple (reindex e t M) 3 11 17 := by
      obtain ⟨b, h3, h11, h17⟩ := s1
      exact ⟨b, h3, h11, h17⟩
    have hit2 : Triple (reindex e t M) 3 16 18 := by
      obtain ⟨b, h3, h16, h18⟩ := s2
      exact ⟨b, h3, h16, h18⟩
    have hit3 : Triple (reindex e t M) 10 18 12 := by
      obtain ⟨b, h10, h18, h13⟩ := chord
      exact ⟨b, h10, h18, h13⟩
    exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe', Or.inr (hit3)⟩
  ·
    let e : Equiv.Perm (Fin 6) := Equiv.swap 1 3
    let t : Equiv.Perm (Fin 19) := Equiv.swap 0 2 * Equiv.swap 4 6 * Equiv.swap 7 9 * Equiv.swap 12 14
    let u : Equiv.Perm (Fin 10) := Equiv.swap 0 2 * Equiv.swap 4 6 * Equiv.swap 7 9
    have safe' := small_reindex safe e t u (by decide)
    have hit0 : Triple (reindex e t M) 3 10 15 := by
      obtain ⟨b, h3, h10, h15⟩ := s0
      exact ⟨b, h3, h10, h15⟩
    have hit1 : Triple (reindex e t M) 3 11 17 := by
      obtain ⟨b, h3, h11, h17⟩ := s1
      exact ⟨b, h3, h11, h17⟩
    have hit2 : Triple (reindex e t M) 3 16 18 := by
      obtain ⟨b, h3, h16, h18⟩ := s2
      exact ⟨b, h3, h16, h18⟩
    have hit3 : Triple (reindex e t M) 10 18 12 := by
      obtain ⟨b, h10, h18, h14⟩ := chord
      exact ⟨b, h10, h18, h14⟩
    exact ⟨reindex e t M, base_reindex base e t (by decide), ⟨hit0, hit1, hit2⟩, safe', Or.inr (hit3)⟩
  ·
    have first : Triple M 10 15 18 := by
      obtain ⟨b, h10, h18, h15⟩ := chord
      exact ⟨b, h10, h15, h18⟩
    have second : Triple M 10 15 3 := by
      obtain ⟨b, h3, h10, h15⟩ := s0
      exact ⟨b, h10, h15, h3⟩
    exact ((by decide : (18 : Fin 19) ≠ 3)
      (third_unique base (by decide) (by decide) (by decide) (by decide)
        (by decide) first second)).elim
  ·
    have first : Triple M 16 18 10 := by
      obtain ⟨b, h10, h18, h16⟩ := chord
      exact ⟨b, h16, h18, h10⟩
    have second : Triple M 16 18 3 := by
      obtain ⟨b, h3, h16, h18⟩ := s2
      exact ⟨b, h16, h18, h3⟩
    exact ((by decide : (10 : Fin 19) ≠ 3)
      (third_unique base (by decide) (by decide) (by decide) (by decide)
        (by decide) first second)).elim

def H1 : Prop :=
  ∀ M : Model, Base M → Star M → Small M → Triple M 10 18 4 → False

def H2 : Prop :=
  ∀ M : Model, Base M → Star M → Small M → Triple M 10 18 12 → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2
  rintro ⟨M, valid, fixed, safe⟩
  let N := M
  have base : Base N := ⟨valid, fixed⟩
  obtain ⟨P, base, star, safe⟩ := normalize N base safe
  obtain ⟨Q, base, star, safe, chord⟩ := split_chord P base star safe
  rcases chord with hit | hit
  · exact h1 Q base star safe hit
  · exact h2 Q base star safe hit

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
