import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-! Use the layout symmetry to fix one triple, then split the medium row through points 5 and 8. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Incidence := Rows → Points → Bool

private def layout (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5],
    [2, 3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

private def column (M : Incidence) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inl p) = true

private def Valid (M : Incidence) : Prop :=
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

private def HasTriple (M : Incidence) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, M (.inr (.inl b)) (.inl p) = true ∧
    M (.inr (.inl b)) (.inl q) = true ∧ M (.inr (.inl b)) (.inl r) = true

private def longSwap : Fin 6 ≃ Fin 6 := Equiv.swap 2 3

private def innerSwap : Fin 19 ≃ Fin 19 :=
  (Equiv.swap 1 3).trans ((Equiv.swap 2 4).trans ((Equiv.swap 6 7).trans (Equiv.swap 12 13)))

private def rowPerm : Rows ≃ Rows := Equiv.sumCongr longSwap (Equiv.refl _)

private def pointPerm : Points ≃ Points := Equiv.sumCongr innerSwap (Equiv.refl _)

private def relabel (M : Incidence) : Incidence :=
  fun l p => M (rowPerm l) (pointPerm p)

private theorem card_relabel {α : Type} [Fintype α] (e : α ≃ α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  apply Finset.card_bij (fun x _ => e x)
  · simp
  · intro a ha b hb hab
    exact e.injective hab
  · intro b hb
    exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩

private theorem unique_relabel {α : Type} (e : α ≃ α) {P : α → Prop}
    (h : ∃! x, P x) : ∃! x, P (e x) := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨e.symm x, by simpa using hx, ?_⟩
  intro y hy
  apply e.injective
  simpa using hu (e y) hy

private theorem relabel_valid {M : Incidence} (h : Valid M) : Valid (relabel M) := by
  rcases h with ⟨hRows, hPoints, hRR, hPP, hA, hB, hC, hI, hE⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_relabel pointPerm _).trans (hRows (rowPerm l))
  · intro p
    exact (card_relabel rowPerm _).trans (hPoints (pointPerm p))
  · intro l m hlm
    exact unique_relabel pointPerm (hRR _ _ (rowPerm.injective.ne hlm))
  · intro p q hpq
    exact unique_relabel rowPerm (hPP _ _ (pointPerm.injective.ne hpq))
  · intro a
    exact (card_relabel innerSwap _).trans (hA (longSwap a))
  · intro b
    exact (card_relabel innerSwap _).trans (hB b)
  · intro c
    exact (card_relabel innerSwap _).trans (hC c)
  · intro p
    change (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl (innerSwap p)) = true).card +
      2 * (univ.filter fun a : Fin 6 => M (.inl (longSwap a)) (.inl (innerSwap p)) = true).card = 9
    rw [card_relabel longSwap (fun a => M (.inl a) (.inl (innerSwap p)) = true)]
    exact hI (innerSwap p)
  · intro p
    change (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr p) = true).card +
      2 * (univ.filter fun a : Fin 6 => M (.inl (longSwap a)) (.inr p) = true).card = 4
    rw [card_relabel longSwap (fun a => M (.inl a) (.inr p) = true)]
    exact hE p

private theorem long_incident {M : Incidence} (hCols : ∀ p, column M p = layout p)
    (a : Fin 6) (p : Fin 19) : M (.inl a) (.inl p) = true ↔ a ∈ layout p := by
  rw [← hCols p]
  simp [column]

set_option maxRecDepth 4096 in
private theorem swap_support :
    ∀ (p : Fin 19) (a : Fin 6), longSwap a ∈ layout (innerSwap p) ↔ a ∈ layout p := by
  decide

private theorem relabel_columns {M : Incidence} (hCols : ∀ p, column M p = layout p) :
    ∀ p, column (relabel M) p = layout p := by
  intro p
  ext a
  simp only [column, mem_filter, mem_univ, true_and]
  change M (.inl (longSwap a)) (.inl (innerSwap p)) = true ↔ a ∈ layout p
  exact (long_incident hCols (longSwap a) (innerSwap p)).trans (swap_support p a)

private theorem medium_disjoint {M : Incidence} (h : Valid M)
    (hCols : ∀ p, column M p = layout p) (b : Fin 37)
    {p q : Fin 19} (hpq : p ≠ q)
    (hp : M (.inr (.inl b)) (.inl p) = true)
    (hq : M (.inr (.inl b)) (.inl q) = true) : Disjoint (layout p) (layout q) := by
  refine Finset.disjoint_left.mpr (fun a ha ha' => ?_)
  obtain ⟨x, _, hu⟩ := h.2.2.1 (.inl a) (.inr (.inl b)) (by simp)
  exact hpq (Sum.inl.inj ((hu _ ⟨(long_incident hCols a p).mpr ha, hp⟩).trans
    (hu _ ⟨(long_incident hCols a q).mpr ha', hq⟩).symm))

set_option maxRecDepth 4096 in
private theorem third_candidates : ∀ p : Fin 19, Disjoint (layout 5) (layout p) →
    Disjoint (layout 8) (layout p) → p = 12 ∨ p = 13 := by
  decide

private theorem row_through_five_eight {M : Incidence} (h : Valid M)
    (hCols : ∀ p, column M p = layout p) : HasTriple M 5 8 12 ∨ HasTriple M 5 8 13 := by
  obtain ⟨l, ⟨h5, h8⟩, _⟩ := h.2.2.2.1 (.inl 5) (.inl 8) (by decide)
  cases l with
  | inl a =>
    have hd : Disjoint (layout 5) (layout 8) := by decide
    exact (Finset.disjoint_left.mp hd
      ((long_incident hCols a 5).mp h5) ((long_incident hCols a 8).mp h8)).elim
  | inr l =>
    cases l with
    | inr c =>
      let s := univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true
      have hsub : ({5, 8} : Finset (Fin 19)) ⊆ s := by
        intro p hp
        rcases (by simpa using hp : p = 5 ∨ p = 8) with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, h5⟩
        · exact mem_filter.mpr ⟨mem_univ _, h8⟩
      have hc := card_le_card hsub
      have hs : s.card = 1 := h.2.2.2.2.2.2.1 c
      rw [hs, show ({5, 8} : Finset (Fin 19)).card = 2 by decide] at hc
      omega
    | inl b =>
      let s := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
      have hs : s.card = 3 := h.2.2.2.2.2.1 b
      have hex : ∃ p ∈ s, p ∉ ({5, 8} : Finset (Fin 19)) := by
        by_contra! hn
        have hc := card_le_card (show s ⊆ ({5, 8} : Finset (Fin 19)) from hn)
        rw [hs, show ({5, 8} : Finset (Fin 19)).card = 2 by decide] at hc
        omega
      obtain ⟨p, hp, hne⟩ := hex
      have hne' : p ≠ 5 ∧ p ≠ 8 := by simpa using hne
      have hp' := (mem_filter.mp hp).2
      rcases third_candidates p
          (medium_disjoint h hCols b (Ne.symm hne'.1) h5 hp')
          (medium_disjoint h hCols b (Ne.symm hne'.2) h8 hp') with rfl | rfl
      · exact Or.inl ⟨b, h5, h8, hp'⟩
      · exact Or.inr ⟨b, h5, h8, hp'⟩

def H1 : Prop :=
  ¬ ∃ M : Incidence, Valid M ∧ (∀ p, column M p = layout p) ∧
    HasTriple M 1 7 8 ∧ HasTriple M 5 8 12

def H2 : Prop :=
  ¬ ∃ M : Incidence, Valid M ∧ (∀ p, column M p = layout p) ∧
    HasTriple M 1 7 8 ∧ HasTriple M 5 8 13

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2
  rintro ⟨M, hValid, hCols, b, hb⟩
  have finish (N : Incidence) (hN : Valid N) (hc : ∀ p, column N p = layout p)
      (ht : HasTriple N 1 7 8) : False := by
    rcases row_through_five_eight hN hc with h12 | h13
    · exact h1 ⟨N, hN, hc, ht, h12⟩
    · exact h2 ⟨N, hN, hc, ht, h13⟩
  rcases hb with h178 | h368
  · exact finish M hValid hCols ⟨b, h178⟩
  · exact finish (relabel M) (relabel_valid hValid) (relabel_columns hCols) ⟨b, h368⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

