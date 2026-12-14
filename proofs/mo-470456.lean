import OMAStatements.S_mo_470456

open SimpleGraph OMA.S_mo_470456

private abbrev PairColors {V : Type} {k : ℕ} (c : V → Fin k) :=
  Fin k ⊕ {x : V × V // c x.1 < c x.2}

private def pairColor {V : Type} {k : ℕ} (c : V → Fin k) (x : V × V) : PairColors c :=
  if h : c x.1 < c x.2 then .inr ⟨x, h⟩
  else if h' : c x.2 < c x.1 then .inr ⟨x.swap, h'⟩
  else .inl (c x.1)

private theorem pairColor_lt {V : Type} {k : ℕ} (c : V → Fin k) (x : V × V)
    (h : c x.1 < c x.2) : pairColor c x = .inr ⟨x, h⟩ := by
  simp [pairColor, h]

private theorem pairColor_gt {V : Type} {k : ℕ} (c : V → Fin k) (x : V × V)
    (h : c x.2 < c x.1) : pairColor c x = .inr ⟨x.swap, h⟩ := by
  simp [pairColor, h, not_lt_of_ge h.le]

private theorem pairColor_eq {V : Type} {k : ℕ} (c : V → Fin k) (x : V × V)
    (h : c x.1 = c x.2) : pairColor c x = .inl (c x.1) := by
  simp [pairColor, h]

private theorem pairColor_valid {V : Type} (G H : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (hc : ∀ a b, (G ⊔ H).Adj a b → c a ≠ c b) {x y : V × V} (h : (crossed G H).Adj x y) :
    pairColor c x ≠ pairColor c y := by
  intro he
  rcases lt_trichotomy (c x.1) (c x.2) with hx | hx | hx <;>
    rcases lt_trichotomy (c y.1) (c y.2) with hy | hy | hy <;>
    simp (disch := assumption) only [pairColor_lt, pairColor_eq, pairColor_gt,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Subtype.mk.injEq] at he
  · exact h.1 he
  · rw [he] at h
    have hr := h.2
    simp [rawAdjacent] at hr
  · exact h.2.elim (fun h' => hc _ _ h' (he.trans hy))
      (fun h' => hc _ _ h' (hx.symm.trans he))
  · rw [← he] at h
    have hr := h.2
    simp [rawAdjacent] at hr
  · exact h.1 (Prod.swap_injective he)

private theorem upper {V : Type} [Fintype V] (G H : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (hc : ∀ a b, (G ⊔ H).Adj a b → c a ≠ c b) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  let col : (crossed G H).Coloring (PairColors c) :=
    Coloring.mk (pairColor c) (pairColor_valid G H c hc)
  simpa [colorBound, Nat.card_eq_fintype_card] using col.colorable.chromaticNumber_le

private theorem lower {V : Type} [Fintype V] (G H : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (hs : Function.Surjective c) (hc : ∀ a b, (G ⊔ H).Adj a b ↔ c a ≠ c b) :
    (colorBound k c : ℕ∞) ≤ (crossed G H).chromaticNumber := by
  classical
  let pick := Function.surjInv hs
  have pick_spec : ∀ i, c (pick i) = i := Function.rightInverse_surjInv hs
  let rep : PairColors c → V × V := Sum.elim (fun i => (pick i, pick i)) Subtype.val
  have hrep : Function.LeftInverse (pairColor c) rep := by
    intro u
    cases u with
    | inl i => simp [rep, pairColor, pick_spec i]
    | inr u => exact pairColor_lt c u.val u.property
  have horder : ∀ u, c (rep u).1 ≤ c (rep u).2 := by
    intro u
    cases u with
    | inl i => exact le_rfl
    | inr u => exact u.property.le
  apply le_chromaticNumber_of_pairwise_adj (f := rep)
  · simp [colorBound]
  · intro u v huv
    refine ⟨fun h => huv (hrep.injective h), ?_⟩
    by_contra he
    have hcross := not_or.mp he
    have h₁ : c (rep u).1 = c (rep v).2 := not_ne_iff.mp (fun h => hcross.1 ((hc _ _).mpr h))
    have h₂ : c (rep u).2 = c (rep v).1 := not_ne_iff.mp (fun h => hcross.2 ((hc _ _).mpr h))
    have hu : c (rep u).1 = c (rep u).2 := le_antisymm (horder u) (by
      rw [h₂, h₁]
      exact horder v)
    have hv : c (rep v).1 = c (rep v).2 := h₂.symm.trans (hu.symm.trans h₁)
    apply huv
    rw [← hrep u, ← hrep v, pairColor_eq c _ hu, pairColor_eq c _ hv, hu, h₂]

theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  intro V _ G H
  have hloops : (∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b := by
    constructor
    · rintro ⟨x, hx⟩
      exact hx.elim (fun h => ⟨x.1, x.2, h⟩) (fun h => ⟨x.2, x.1, h⟩)
    · rintro ⟨a, b, h⟩
      exact ⟨(a,b), Or.inl h⟩
  refine ⟨hloops, ?_, ?_, fun _ => upper G H, ?_⟩
  · constructor
    · rintro ⟨k, f, hf⟩ h
      obtain ⟨x, hx⟩ := hloops.mpr h
      exact hf x x hx rfl
    · intro h
      refine ⟨1, fun _ => 0, ?_⟩
      intro x y hxy
      exact (h (hxy.elim (fun ha => ⟨x.1, y.2, ha⟩) (fun hb => ⟨x.2, y.1, hb⟩))).elim
  · apply chromaticNumber_mono_of_hom
    refine ⟨fun a => (a,a), ?_⟩
    intro a b h
    exact ⟨fun he => (G ⊔ H).ne_of_adj h (congrArg Prod.fst he), Or.inl h⟩
  · intro k c hs hc
    exact le_antisymm (upper G H c fun x y h => (hc x y).mp h) (lower G H c hs hc)
