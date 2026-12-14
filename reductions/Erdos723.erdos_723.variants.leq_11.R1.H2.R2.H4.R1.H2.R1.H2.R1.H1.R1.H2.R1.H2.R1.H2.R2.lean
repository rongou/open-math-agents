import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Partition pairs with disjoint heavy supports by their unique medium row. -/
-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2

open Finset
open scoped BigOperators

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92

private def layout (i : Fin 18) (p : Fin 19) : Finset (Fin 6) :=
  ((([[[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [3, 4, 5], [0], [1], [2], [3], [4], [5], [5], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4], [2, 3, 4], [2, 5], [3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [0, 5], [2, 3, 5], [1], [1], [2], [3], [4], [4], [5], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5], [2, 3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5], [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 5], [3, 4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 3, 4], [2, 5], [3, 5], [4, 5], [0], [1], [1], [2], [3], [4], [4], [5], [5]],
   [[0, 1], [0, 2], [0, 3], [1, 2, 3], [1, 4], [2, 4], [3, 4], [1, 5], [2, 5], [3, 5], [0], [0], [1], [2], [3], [4], [4], [5], [5]],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5], [3, 4, 5], [1], [2], [3], [4], [5], [5], [5], []],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [0, 5], [2, 5], [3, 4, 5], [1], [2], [3], [4], [4], [5], [5], []],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4], [2, 3, 4], [0, 5], [2, 5], [3, 5], [1], [2], [3], [4], [4], [5], [5], []],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4], [2, 3, 4], [2, 5], [3, 5], [4, 5], [0], [1], [2], [3], [4], [5], [5], []],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [4], [5], [5], []],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5], [1, 5], [3, 4, 5], [2], [3], [4], [5], [5], [], []],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4], [2, 3, 4], [0, 5], [2, 5], [3, 5], [4, 5], [1], [2], [3], [4], [5], [], []],
   [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5], [1, 5], [2, 5], [3, 4, 5], [3], [4], [5], [], [], []]] : List (List (List (Fin 6))))[i.val]!)[p.val]!).toFinset

private def column (M : Rows → Points → Bool) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inl p) = true

private def Valid (M : Rows → Points → Bool) : Prop :=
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

private def Excludes (lo hi : Nat) : Prop :=
  ∀ i : Fin 18, lo ≤ i.val → i.val < hi →
    ¬ ∃ M : Rows → Points → Bool, Valid M ∧ ∀ p : Fin 19, column M p = layout i p

private def triangle (M : Rows → Points → Bool) (b : Fin 37) : Finset (Fin 19) :=
  univ.filter fun p => M (.inr (.inl b)) (.inl p) = true

private theorem on_medium {M : Rows → Points → Bool} {b : Fin 37} {p : Fin 19} :
    p ∈ triangle M b ↔ M (.inr (.inl b)) (.inl p) = true := by
  simp [triangle]

private theorem on_heavy {M : Rows → Points → Bool} {a : Fin 6} {p : Fin 19} :
    a ∈ column M p ↔ M (.inl a) (.inl p) = true := by
  simp [column]

/-- The medium rows partition the edges absent from the six heavy rows into triangles. -/
private def Decomposes (i : Fin 18) (M : Rows → Points → Bool) : Prop :=
  (∀ b, (triangle M b).card = 3) ∧
  (∀ b p q, p ≠ q → p ∈ triangle M b → q ∈ triangle M b →
    Disjoint (layout i p) (layout i q)) ∧
  (∀ p q, p ≠ q → Disjoint (layout i p) (layout i q) →
    ∃! b : Fin 37, p ∈ triangle M b ∧ q ∈ triangle M b)

private theorem decomposes {i : Fin 18} {M : Rows → Points → Bool}
    (valid : Valid M) (shaped : ∀ p : Fin 19, column M p = layout i p) :
    Decomposes i M := by
  obtain ⟨_, _, _, pairs, _, medium, light, _, _⟩ := valid
  have unique {p q : Fin 19} (ne : p ≠ q) {l k : Rows}
      (hlp : M l (.inl p) = true) (hlq : M l (.inl q) = true)
      (hkp : M k (.inl p) = true) (hkq : M k (.inl q) = true) : l = k :=
    (pairs (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))).unique
      ⟨hlp, hlq⟩ ⟨hkp, hkq⟩
  refine ⟨medium, ?_, ?_⟩
  · intro b p q ne hp hq
    rw [← shaped p, ← shaped q]
    apply Finset.disjoint_left.mpr
    intro a hap haq
    have impossible : (Sum.inl a : Rows) = .inr (.inl b) :=
      unique ne (on_heavy.mp hap) (on_heavy.mp haq) (on_medium.mp hp) (on_medium.mp hq)
    cases impossible
  · intro p q ne edge
    obtain ⟨l, ⟨hp, hq⟩, _⟩ := pairs (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))
    cases l with
    | inl a =>
      have hap : a ∈ layout i p := by
        rw [← shaped p]
        exact on_heavy.mpr hp
      have haq : a ∈ layout i q := by
        rw [← shaped q]
        exact on_heavy.mpr hq
      exact (Finset.disjoint_left.mp edge hap haq).elim
    | inr tail =>
      cases tail with
      | inl b =>
        refine ⟨b, ⟨on_medium.mpr hp, on_medium.mpr hq⟩, ?_⟩
        intro d hd
        exact Sum.inl.inj (Sum.inr.inj (unique ne
          (on_medium.mp hd.1) (on_medium.mp hd.2) hp hq))
      | inr c =>
        have sub : ({p, q} : Finset (Fin 19)) ⊆
            (univ.filter fun t : Fin 19 => M (.inr (.inr c)) (.inl t) = true) := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · simp [hp]
          · simp [hq]
        have bound := card_le_card sub
        rw [card_pair ne, light c] at bound
        omega

private def AllDouble (i : Fin 18) (M : Rows → Points → Bool) : Prop :=
  ∃ b : Fin 37, ((triangle M b).filter fun p => (layout i p).card = 2).card = 3

/-- Rule out the layouts in which a medium triangle consists of double points. -/
def H1 : Prop :=
  ∀ i : Fin 18, 1 ≤ i.val → i.val < 4 → ¬ ∃ M : Rows → Points → Bool,
    Valid M ∧ (∀ p : Fin 19, column M p = layout i p) ∧
      Decomposes i M ∧ AllDouble i M

/-- Rule out the layouts in which each medium triangle contains a point of another size. -/
def H2 : Prop :=
  ∀ i : Fin 18, 1 ≤ i.val → i.val < 4 → ¬ ∃ M : Rows → Points → Bool,
    Valid M ∧ (∀ p : Fin 19, column M p = layout i p) ∧
      Decomposes i M ∧ ¬ AllDouble i M

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro withDouble withoutDouble
  classical
  change Excludes 1 4
  rintro i low high ⟨M, valid, shaped⟩
  have partition := decomposes valid shaped
  by_cases h : AllDouble i M
  · exact withDouble i low high ⟨M, valid, shaped, partition, h⟩
  · exact withoutDouble i low high ⟨M, valid, shaped, partition, h⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2
