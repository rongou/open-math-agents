import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R5
import Mathlib

/-! Separate lines by whether they contain a shallow negative-slope witness. -/

-- Source: reductions/Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R5.lean
namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R5_H2_R1

open EuclideanGeometry
open scoped EuclideanGeometry Classical

private def shallow (p q : ℝ²) : Prop := |q 1 - p 1| ≤ |q 0 - p 0|

private def Bound (slope : ℝ² → ℝ² → Prop) : Prop :=
∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∃ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
          (q 0 - p 0) * (q 1 - p 1) < 0 ∧ slope p q) ∧
      T.card ^ 2 ≤ 8 * s * A.card) →
    False

def H1 : Prop := Bound shallow

def H2 : Prop := Bound (fun p q => ¬ shallow p q)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R5.H2 := by
  intro h1 h2 s C hs
  obtain ⟨M,flat⟩ := h1 s C hs
  obtain ⟨N,steep⟩ := h2 s C hs
  refine ⟨max M N, ?_⟩
  intro T B hN hcap hBT hBcard hgen hclean hdense U hUsize hUdense hcap2 h4dist hlines
  obtain ⟨A,good,dense⟩ := hlines
  let short := fun L : AffineSubspace ℝ ℝ² =>
    ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      (q 0 - p 0) * (q 1 - p 1) < 0 ∧ shallow p q
  let X := A.filter short
  let Y := A.filter (fun L => ¬ short L)
  have total : X.card + Y.card = A.card := Finset.card_filter_add_card_filter_not short
  by_cases big : T.card ^ 2 ≤ 8 * s * X.card
  · apply flat T B ((le_max_left _ _).trans hN) hcap hBT hBcard hgen hclean hdense
      hUsize hUdense hcap2 h4dist
    refine ⟨X, ?_, big⟩
    intro L hL
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hL
    exact ⟨(good L mem).1, hit⟩
  · apply steep T B ((le_max_right _ _).trans hN) hcap hBT hBcard hgen hclean hdense
      hUsize hUdense hcap2 h4dist
    refine ⟨Y, ?_, ?_⟩
    · intro L hL
      obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hL
      obtain ⟨line4,p,hp,q,hq,a,b,d,e⟩ := good L mem
      exact ⟨line4,p,hp,q,hq,a,b,d,e,fun f => miss ⟨p,hp,q,hq,a,b,d,e,f⟩⟩
    · rw [← total] at dense
      linarith only [dense, big]

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R5_H2_R1
