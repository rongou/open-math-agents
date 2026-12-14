import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Complementary-triple normalization by @deetilya.
/-! Group medium rows by their exterior intersection with the distinguished row. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

open Finset
open scoped BigOperators

private def canonical (i : Fin 2) (p : Fin 19) : Finset (Fin 6) :=
  ((([[[1,2,3], [0,4,5], [0,1], [0,2], [0,3], [1,4], [2,4], [3,4], [1,5], [2,5],
       [0], [1], [2], [3], [3], [4], [5], [5], []],
      [[1,2,3], [0,4,5], [0,1], [0,2], [0,3], [1,4], [2,4], [3,4], [1,5], [2,5],
       [3,5], [0], [1], [2], [3], [4], [5], [], []]] :
      List (List (List (Fin 6))))[i.val]!)[p.val]!).toFinset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Incidence := Rows → Points → Bool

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

private def Excludes (i : Fin 2) : Prop :=
  ¬ ∃ M : Incidence, Valid M ∧ (∀ p, column M p = canonical i p) ∧
    M (.inr (.inl 0)) (.inl 0) = true ∧ M (.inr (.inl 0)) (.inl 1) = true ∧
    M (.inr (.inl 0)) (.inl 18) = true

private def medium (b : Fin 37) : Rows := .inr (.inl b)

private def inner (M : Incidence) (b : Fin 37) : Finset (Fin 19) :=
  univ.filter fun p => M (medium b) (.inl p) = true

private def exterior (M : Incidence) : Finset (Fin 92) :=
  univ.filter fun x => M (medium 0) (.inr x) = true

private def groupAt (M : Incidence) (x : Fin 92) : Finset (Fin 37) :=
  (univ.filter fun b => M (medium b) (.inr x) = true).erase 0

private def Grouping (M : Incidence) : Prop :=
  (exterior M).card = 8 ∧
  (∀ x ∈ exterior M, (groupAt M x).card = 3 ∧
    (∀ a : Fin 6, M (.inl a) (.inr x) ≠ true) ∧
    ∀ b ∈ groupAt M x, ∀ c ∈ groupAt M x, b ≠ c → Disjoint (inner M b) (inner M c)) ∧
  ∀ b : Fin 37, Disjoint (inner M b) (inner M 0) ↔
    ∃! x : Fin 92, x ∈ exterior M ∧ b ∈ groupAt M x

private theorem group_medium {M : Incidence} (h : Valid M)
    (hc : ∀ p, column M p = canonical 0 p)
    (h0 : M (medium 0) (.inl 0) = true) (h1 : M (medium 0) (.inl 1) = true) :
    Grouping M := by
  rcases h with ⟨rows, _, pairs, _, _, three, _, _, outside⟩
  have apart (x : Fin 92) (l k : Rows) (ne : l ≠ k)
      (hl : M l (.inr x) = true) (hk : M k (.inr x) = true)
      (p : Fin 19) (hp : M l (.inl p) = true) (hq : M k (.inl p) = true) : False := by
    have eq : (Sum.inl p : Points) = .inr x := (pairs l k ne).unique ⟨hp, hq⟩ ⟨hl, hk⟩
    cases eq
  have disj (x : Fin 92) (b c : Fin 37) (ne : b ≠ c)
      (hb : M (medium b) (.inr x) = true) (hc' : M (medium c) (.inr x) = true) :
      Disjoint (inner M b) (inner M c) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact apart x (medium b) (medium c) (by simpa [medium] using ne) hb hc' p
      (mem_filter.mp hp).2 (mem_filter.mp hq).2
  refine ⟨?_, ?_, ?_⟩
  · have size : (inner M 0).card + (exterior M).card = 11 := by
      let f (p : Points) : Nat := if M (medium 0) p = true then 1 else 0
      have total : (∑ p : Points, f p) = 11 := by
        unfold f
        rw [← Finset.sum_filter]
        simp [rows]
      rw [Fintype.sum_sum_type] at total
      simpa [f, ← Finset.sum_filter, inner, exterior] using total
    have hin : (inner M 0).card = 3 := three 0
    omega
  · intro x hx
    have hit : M (medium 0) (.inr x) = true := (mem_filter.mp hx).2
    have noHeavy (a : Fin 6) : M (.inl a) (.inr x) ≠ true := by
      intro ha
      have cover : canonical 0 0 ∪ canonical 0 1 = univ := by decide
      have mem : a ∈ column M 0 ∪ column M 1 := by rw [hc, hc, cover]; exact mem_univ _
      rcases mem_union.mp mem with left | right
      · exact apart x (.inl a) (medium 0) (by simp [medium]) ha hit 0 (mem_filter.mp left).2 h0
      · exact apart x (.inl a) (medium 0) (by simp [medium]) ha hit 1 (mem_filter.mp right).2 h1
    refine ⟨?_, noHeavy, ?_⟩
    · have empty : (univ.filter fun a : Fin 6 => M (.inl a) (.inr x) = true) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        exact noHeavy a (mem_filter.mp ha).2
      let s := univ.filter fun b : Fin 37 => M (medium b) (.inr x) = true
      have count := outside x
      change s.card + 2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inr x) = true).card = 4 at count
      rw [empty, card_empty] at count
      have mem : (0 : Fin 37) ∈ s := mem_filter.mpr ⟨mem_univ _, hit⟩
      change (s.erase 0).card = 3
      rw [card_erase_of_mem mem]
      omega
    · intro b hb c hc' ne
      exact disj x b c ne (mem_filter.mp (mem_erase.mp hb).2).2
        (mem_filter.mp (mem_erase.mp hc').2).2
  · intro b
    constructor
    · intro hd
      have ne : b ≠ 0 := by
        rintro rfl
        have mem : (0 : Fin 19) ∈ inner M 0 := mem_filter.mpr ⟨mem_univ _, h0⟩
        exact disjoint_left.mp hd mem mem
      obtain ⟨p, ⟨hb, hz⟩, hu⟩ := pairs (medium b) (medium 0) (by simpa [medium] using ne)
      cases p with
      | inl p =>
        exact (disjoint_left.mp hd (show p ∈ inner M b from mem_filter.mpr ⟨mem_univ _, hb⟩)
          (mem_filter.mpr ⟨mem_univ _, hz⟩)).elim
      | inr x =>
        refine ⟨x, ⟨mem_filter.mpr ⟨mem_univ _, hz⟩,
          mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_univ _, hb⟩⟩⟩, ?_⟩
        rintro y ⟨hy, hyb⟩
        exact Sum.inr.inj (hu (.inr y)
          ⟨(mem_filter.mp (mem_erase.mp hyb).2).2, (mem_filter.mp hy).2⟩)
    · rintro ⟨x, ⟨hx, hb⟩, _⟩
      exact disj x b 0 (mem_erase.mp hb).1 (mem_filter.mp (mem_erase.mp hb).2).2
        (mem_filter.mp hx).2

private def Extension (M : Incidence) : Prop :=
  Valid M ∧ (∀ p, column M p = canonical 0 p) ∧
    M (medium 0) (.inl 0) = true ∧ M (medium 0) (.inl 1) = true ∧
    M (medium 0) (.inl 18) = true ∧ Grouping M

private def doubleCount (M : Incidence) (x : Fin 92) : Nat :=
  ∑ b ∈ groupAt M x, ((inner M b).filter fun p => (canonical 0 p).card = 2).card

/-- Some group covers at least five of the eight double points. -/
def H1 : Prop :=
  ¬ ∃ M : Incidence, Extension M ∧ ∃ x ∈ exterior M, 5 ≤ doubleCount M x

/-- Every group covers at most four double points. -/
def H2 : Prop :=
  ¬ ∃ M : Incidence, Extension M ∧ ∀ x ∈ exterior M, doubleCount M x ≤ 4

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro dense sparse
  change Excludes 0
  rintro ⟨M, h, hc, h0, h1, h18⟩
  have extM : Extension M := ⟨h, hc, h0, h1, h18, group_medium h hc h0 h1⟩
  by_cases many : ∃ x ∈ exterior M, 5 ≤ doubleCount M x
  · exact dense ⟨M, extM, many⟩
  · refine sparse ⟨M, extM, ?_⟩
    intro x hx
    have lt : ¬ 5 ≤ doubleCount M x := fun le => many ⟨x, hx, le⟩
    omega

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2
