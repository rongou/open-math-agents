import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1
import Mathlib

/-! Orient the one-sided triples by splitting centers at half the degree threshold. -/
-- Source: reductions/Erdos101.erdos_101.R9.H2.R2.H2.R1.H3.R1.lean

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1_H1_R1

open Finset
open scoped Classical

/-- Centers at the rightmost end. -/
def H1 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1 + l.2
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ P L A T : Finset (ℝ × ℝ),
    let F := fun p : ℝ × ℝ => P.filter fun q => q.1 = p.1 ∨ q.2 = p.2
    let red := A.biUnion F
    let endpoint := fun (l p : ℝ × ℝ) =>
      (∀ q ∈ P, J l q → q.1 ≤ p.1)
    N ≤ P.card → A ⊆ P → T ⊆ A →
    (∀ b : ℝ, (P.filter (fun p => p.1 = b)).card ≤ 3) →
    (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) →
    (∀ p ∈ A, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3) →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (F p) (F q)) →
    (∀ p ∈ T, η * P.card ≤
      ((L.filter (fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ endpoint l p)).card : ℝ)) →
    (T.card : ℝ) ≤ η * P.card

/-- Centers at the leftmost end. -/
def H2 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1 + l.2
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ P L A T : Finset (ℝ × ℝ),
    let F := fun p : ℝ × ℝ => P.filter fun q => q.1 = p.1 ∨ q.2 = p.2
    let red := A.biUnion F
    let endpoint := fun (l p : ℝ × ℝ) =>
      (∀ q ∈ P, J l q → p.1 ≤ q.1)
    N ≤ P.card → A ⊆ P → T ⊆ A →
    (∀ b : ℝ, (P.filter (fun p => p.1 = b)).card ≤ 3) →
    (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) →
    (∀ p ∈ A, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3) →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (F p) (F q)) →
    (∀ p ∈ T, η * P.card ≤
      ((L.filter (fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ endpoint l p)).card : ℝ)) →
    (T.card : ℝ) ≤ η * P.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1.H1 := by
  classical
  intro hr hl
  unfold OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1.H1
  dsimp only
  intro η hη
  let b := η / 2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨N, hN⟩ := hr b hb
  obtain ⟨M, hM⟩ := hl b hb
  refine ⟨max N M, ?_⟩
  intro P L A T large sub inc cols rows graphs four triples sep rich
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1 + l.2
  let F := fun p : ℝ × ℝ => P.filter fun q => q.1 = p.1 ∨ q.2 = p.2
  let red := A.biUnion F
  let R := fun (l p : ℝ × ℝ) => ∀ q ∈ P, J l q → q.1 ≤ p.1
  let S := fun (l p : ℝ × ℝ) => ∀ q ∈ P, J l q → p.1 ≤ q.1
  let U := fun p => L.filter fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ R l p
  let V := fun p => L.filter fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ S l p
  let W := fun p => L.filter fun l => J l p ∧ (∀ q ∈ red, J l q → q = p) ∧ (R l p ∨ S l p)
  let many := fun p => b * P.card ≤ ((U p).card : ℝ)
  have scale : η * P.card = 2 * (b * P.card) := by dsimp [b]; ring
  have x := hN P L A (T.filter many) ((le_max_left ..).trans large) sub
    (fun {_} h => inc (mem_filter.mp h).1) cols rows graphs four triples sep
    (fun p hp => (mem_filter.mp hp).2)
  have y := hM P L A (T.filter fun p => ¬ many p) ((le_max_right ..).trans large) sub
    (fun {_} h => inc (mem_filter.mp h).1) cols rows graphs four triples sep (by
      intro p hp
      obtain ⟨hpT, low⟩ := mem_filter.mp hp
      have total : η * P.card ≤ ((W p).card : ℝ) := rich p hpT
      have cover : W p ⊆ U p ∪ V p := by
        intro l h
        obtain ⟨hL, hj, hc, he⟩ := mem_filter.mp h
        rcases he with h | h
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hL, hj, hc, h⟩))
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hL, hj, hc, h⟩))
      have count : ((W p).card : ℝ) ≤ ((U p).card : ℝ) + ((V p).card : ℝ) := by
        exact_mod_cast (card_le_card cover).trans (card_union_le _ _)
      change ¬ b * P.card ≤ ((U p).card : ℝ) at low
      change b * P.card ≤ ((V p).card : ℝ)
      linarith only [total, count, low, scale])
  have count : ((T.filter many).card : ℝ) +
      ((T.filter fun p => ¬ many p).card : ℝ) = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) (p := many)
  linarith only [x, y, count, scale]

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1_H1_R1
