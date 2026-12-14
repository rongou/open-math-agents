import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Encode a triangle by its outer corners and its middle corner. Two distinct
corners recover each side as their affine span. -/
def H1 : Prop :=
  ∀ (V : Finset ℝ²) (s t u : ℝ), s < t → t < u →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, ∃ x y : ℝ², L = line[ℝ, x, y]) →
    let B := (V ×ˢ V).filter (fun e => e.1 0 < s ∧ u < e.2 0 ∧ line[ℝ, e.1, e.2] ∈ A)
    let tips := fun e : ℝ² × ℝ² => V.filter (fun b => s < b 0 ∧ b 0 < t ∧
      line[ℝ, e.1, b] ∈ A ∧ line[ℝ, b, e.2] ∈ A)
    (((A ×ˢ (A ×ˢ A)).filter (fun p =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1 ∧
      (∃ a ∈ V, a 0 < s ∧ a ∈ p.1 ∧ a ∈ p.2.1) ∧
      (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ p.2.1 ∧ b ∈ p.2.2) ∧
      (∃ d ∈ V, u < d 0 ∧ d ∈ p.2.2 ∧ d ∈ p.1))).card : ℝ) ≤ ∑ e ∈ B, ((tips e).card : ℝ)

/-- A dense sum of bounded fiber sizes forces quadratically many large fibers. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (α : Type) (B : Finset α) (f : α → ℕ) (n : ℕ), 0 < n →
    B.card ≤ n ^ 2 → (∀ e ∈ B, f e ≤ n) →
    ε * (n : ℝ) ^ 3 ≤ ∑ e ∈ B, (f e : ℝ) →
    δ * (n : ℝ) ^ 2 ≤ (B.filter (fun e => δ * (n : ℝ) ≤ f e)).card

/-- Rich bases are sparse: few outer secants have linearly many common
middle-strip neighbors joined to both ends by four-strip secants. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (V : Finset ℝ²),
    N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ s t u : ℝ, s < t → t < u → ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ d ∈ V,
      a 0 < s ∧ s < b 0 ∧ b 0 < t ∧ t < c 0 ∧ c 0 < u ∧ u < d 0 ∧
      L = line[ℝ, a, d] ∧ b ∈ L ∧ c ∈ L) →
    let B := (V ×ˢ V).filter (fun e => e.1 0 < s ∧ u < e.2 0 ∧ line[ℝ, e.1, e.2] ∈ A)
    let tips := fun e : ℝ² × ℝ² => V.filter (fun b => s < b 0 ∧ b 0 < t ∧
      line[ℝ, e.1, b] ∈ A ∧ line[ℝ, b, e.2] ∈ A)
    ((B.filter (fun e => δ * (V.card : ℝ) ≤ (tips e).card)).card : ℝ) < δ * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1.H3 := by
  intro encode dense sparse ε hε
  obtain ⟨δ, hδ, many⟩ := dense ε hε
  obtain ⟨N, bound⟩ := sparse δ hδ
  refine ⟨max 1 N, ?_⟩
  intro V hn hnc s t u hst htu A hA
  have upper := encode V s t u hst htu A (by
    intro L hL
    obtain ⟨a, _, b, _, c, _, d, _, _, _, _, _, _, _, he, _⟩ := hA L hL
    exact ⟨a, d, he⟩)
  by_contra! h
  apply (not_le_of_gt (bound V ((le_max_right 1 N).trans hn) hnc s t u hst htu A hA))
  apply many _ _ _ V.card ((le_max_left 1 N).trans hn)
  · exact (Finset.card_filter_le ..).trans (by simp [pow_two])
  · intro e he
    exact Finset.card_filter_le ..
  · exact h.trans upper

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1
