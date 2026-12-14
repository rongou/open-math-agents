import OMAReductions.R_oeis_a261993_R1
import Mathlib

namespace A261993H3Proof

def S (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p =>
    p = (1, 1) ∨
      (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
        p ≠ (5, 5) ∧ p ≠ (18, 18) ∧ p ≠ (6, 18)))

theorem step (n : ℕ) (hn : 18 ≤ n) :
    S (n + 1) = S n ∪ (Finset.Icc 2 (n + 1) ×ˢ {n + 1}) := by
  ext ⟨a, b⟩
  simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, Prod.mk.injEq, ne_eq]
  constructor <;> intro h <;> omega

theorem disj (n : ℕ) : Disjoint (S n) (Finset.Icc 2 (n + 1) ×ˢ {n + 1}) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton] at h1 h2
  omega

theorem base : 2 * (S 19).card + 4 = 19 * (19 - 1) := by
  first
    | decide +kernel
    | decide
    | rfl

theorem formula (n : ℕ) (hn : 19 ≤ n) : 2 * (S n).card + 4 = n * (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    rw [step n (by omega)]
    first
      | rw [Finset.card_union_eq_card_add_card.mpr (disj n)]
      | rw [Finset.card_union_of_disjoint (disj n)]
      | rw [Finset.card_disjoint_union (disj n)]
    rw [Finset.card_product, Nat.card_Icc, Finset.card_singleton]
    have h2 : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [h2]
    generalize n * (n - 1) = t at ih ⊢
    omega

end A261993H3Proof

theorem OMA.solution : OMA.R_oeis_a261993_R1.H3 := by
  unfold OMA.R_oeis_a261993_R1.H3
  intro n hn
  have h := A261993H3Proof.formula n (by omega)
  show (A261993H3Proof.S n).card = n * (n - 1) / 2 - 2
  generalize n * (n - 1) = t at h ⊢
  omega
