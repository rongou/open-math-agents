import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Fintype.Powerset

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3
-- Credit: @deetilya

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

open Finset

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem classifySupports :
    let layout : Fin 19 → Finset (Fin 6) := fun p =>
      (([[0, 1], [0, 2], [0, 3], [1, 2, 3], [1, 4], [2, 4], [3, 4], [1, 5],
        [2, 5], [3, 5], [0], [0], [1], [2], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
    ∀ s : Finset (Fin 10), 3 ≤ s.card →
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        Disjoint (layout (p.castLE (by decide : 10 ≤ 19)))
          (layout (q.castLE (by decide : 10 ≤ 19)))) →
      s = {0, 5, 9} ∨ s = {1, 6, 7} ∨ s = {2, 4, 8} ∨
      s = {0, 6, 8} ∨ s = {1, 4, 9} ∨ s = {2, 5, 7} := by
  dsimp only
  decide

-- A middle row contains a triple in cyclic order across the three pairs of row labels.
def H1 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [0, 3], [1, 2, 3], [1, 4], [2, 4], [3, 4], [1, 5],
      [2, 5], [3, 5], [0], [0], [1], [2], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column (M : Rows → Points → Bool) (p : Fin 19) :=
    univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let Valid (M : Rows → Points → Bool) : Prop :=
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
  ¬ ∃ M : Rows → Points → Bool, Valid M ∧ (∀ p : Fin 19, column M p = layout p) ∧
    let on (p : Fin 19) (b : Fin 37) := M (.inr (.inl b)) (.inl p) = true
    ∃ b : Fin 37,
      (on 0 b ∧ on 5 b ∧ on 9 b) ∨
      (on 1 b ∧ on 6 b ∧ on 7 b) ∨
      (on 2 b ∧ on 4 b ∧ on 8 b)

-- Some middle row contains a reverse cyclic triple, and no row has a cyclic triple.
def H2 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [0, 3], [1, 2, 3], [1, 4], [2, 4], [3, 4], [1, 5],
      [2, 5], [3, 5], [0], [0], [1], [2], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column (M : Rows → Points → Bool) (p : Fin 19) :=
    univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let Valid (M : Rows → Points → Bool) : Prop :=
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
  ¬ ∃ M : Rows → Points → Bool, Valid M ∧ (∀ p : Fin 19, column M p = layout p) ∧
    let on (p : Fin 19) (b : Fin 37) := M (.inr (.inl b)) (.inl p) = true
    (¬ ∃ b : Fin 37,
        (on 0 b ∧ on 5 b ∧ on 9 b) ∨
        (on 1 b ∧ on 6 b ∧ on 7 b) ∨
        (on 2 b ∧ on 4 b ∧ on 8 b)) ∧
    ∃ b : Fin 37,
      (on 0 b ∧ on 6 b ∧ on 8 b) ∨
      (on 1 b ∧ on 4 b ∧ on 9 b) ∨
      (on 2 b ∧ on 5 b ∧ on 7 b)

-- Every middle row contains at most two of the first ten points.
def H3 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [0, 3], [1, 2, 3], [1, 4], [2, 4], [3, 4], [1, 5],
      [2, 5], [3, 5], [0], [0], [1], [2], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column (M : Rows → Points → Bool) (p : Fin 19) :=
    univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let Valid (M : Rows → Points → Bool) : Prop :=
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
  ¬ ∃ M : Rows → Points → Bool, Valid M ∧ (∀ p : Fin 19, column M p = layout p) ∧
    ∀ b : Fin 37,
      (univ.filter fun p : Fin 10 =>
        M (.inr (.inl b)) (.inl (p.castLE (by decide : 10 ≤ 19))) = true).card ≤ 2

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3
  rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3]
  intro i hlo hhi hM
  have hi : i = (9 : Fin 18) := Fin.ext (by omega)
  subst i
  obtain ⟨M, hValid, hColumns⟩ := hM
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [0, 3], [1, 2, 3], [1, 4], [2, 4], [3, 4], [1, 5],
      [2, 5], [3, 5], [0], [0], [1], [2], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  change ∀ p : Fin 19,
    (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = layout p at hColumns
  let on (p : Fin 19) (b : Fin 37) := M (.inr (.inl b)) (.inl p) = true
  by_cases hCyclic : ∃ b : Fin 37,
      (on 0 b ∧ on 5 b ∧ on 9 b) ∨
      (on 1 b ∧ on 6 b ∧ on 7 b) ∨
      (on 2 b ∧ on 4 b ∧ on 8 b)
  · exact h1 ⟨M, hValid, hColumns, hCyclic⟩
  let points (b : Fin 37) : Finset (Fin 10) :=
    univ.filter fun p => on (p.castLE (by decide : 10 ≤ 19)) b
  by_cases hSmall : ∀ b : Fin 37, (points b).card ≤ 2
  · exact h3 ⟨M, hValid, hColumns, hSmall⟩
  push Not at hSmall
  obtain ⟨b, hb⟩ := hSmall
  have hOn (p : Fin 10) (hp : p ∈ points b) :
      on (p.castLE (by decide : 10 ≤ 19)) b :=
    (mem_filter.mp hp).2
  have hDisjoint (p : Fin 10) (hp : p ∈ points b)
      (q : Fin 10) (hq : q ∈ points b) (hpq : p ≠ q) :
      Disjoint (layout (p.castLE (by decide : 10 ≤ 19)))
        (layout (q.castLE (by decide : 10 ≤ 19))) := by
    apply Finset.disjoint_left.mpr
    intro a hap haq
    rw [← hColumns] at hap haq
    obtain ⟨_, _, hUnique⟩ := hValid.2.2.1 (.inl a) (.inr (.inl b)) (by simp)
    have hEq := (hUnique _ ⟨(mem_filter.mp hap).2, hOn p hp⟩).trans
      (hUnique _ ⟨(mem_filter.mp haq).2, hOn q hq⟩).symm
    exact hpq (Fin.ext (congrArg (fun x : Fin 19 => x.val) (Sum.inl.inj hEq)))
  rcases classifySupports (points b) (by omega) hDisjoint with h | h | h | h | h | h
  · apply hCyclic
    refine ⟨b, Or.inl ⟨hOn 0 ?_, hOn 5 ?_, hOn 9 ?_⟩⟩ <;> rw [h] <;> decide
  · apply hCyclic
    refine ⟨b, Or.inr (Or.inl ⟨hOn 1 ?_, hOn 6 ?_, hOn 7 ?_⟩)⟩ <;> rw [h] <;> decide
  · apply hCyclic
    refine ⟨b, Or.inr (Or.inr ⟨hOn 2 ?_, hOn 4 ?_, hOn 8 ?_⟩)⟩ <;> rw [h] <;> decide
  · apply h2
    refine ⟨M, hValid, hColumns, hCyclic, b, Or.inl ⟨hOn 0 ?_, hOn 6 ?_, hOn 8 ?_⟩⟩ <;>
      rw [h] <;> decide
  · apply h2
    refine ⟨M, hValid, hColumns, hCyclic, b, Or.inr (Or.inl ⟨hOn 1 ?_, hOn 4 ?_, hOn 9 ?_⟩)⟩ <;>
      rw [h] <;> decide
  · apply h2
    refine ⟨M, hValid, hColumns, hCyclic, b, Or.inr (Or.inr ⟨hOn 2 ?_, hOn 5 ?_, hOn 7 ?_⟩)⟩ <;>
      rw [h] <;> decide

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
