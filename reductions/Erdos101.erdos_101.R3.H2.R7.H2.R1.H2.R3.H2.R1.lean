import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

-- Delete a point of low degree and charge all incident edges to that point.
def H1 : Prop :=
  ∀ (V : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²)) (k n : ℕ),
    (∀ L ∈ E, ∃ p ∈ V, p ∈ L) →
    (∀ W ⊆ V, W.Nonempty →
      ∀ F ⊆ E, (∀ L ∈ F, ∀ p ∈ V, p ∈ L → p ∈ W) →
      ∃ p ∈ W, k * (F.filter (fun L => p ∈ L)).card ≤ n) →
    k * E.card ≤ V.card * n

-- Every nonempty supported configuration has a point of small pencil size.
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (T.card ≤ 3 * ((((B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)).image
      (fun ab => line[ℝ, ab.1, ab.2])).filter
      (fun L => ((T \ B).filter (fun p => p ∈ L)).card = 2)).card) →
    ∀ U : Finset ℝ², U ⊆ T \ B →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    (∀ L ∈ A, ¬ (∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
        p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c])) →
    U.Nonempty → ∃ p ∈ U, s * (A.filter (fun L => p ∈ L)).card ≤ T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3.H2 := by
  intro peel localBound s hs
  obtain ⟨N, hN⟩ := localBound (2*s) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro T B hn cap sub budget gen sat U hu A ha sep
  have pos : 1 ≤ T.card := (le_max_right _ _).trans hn
  have bound := hN T B ((le_max_left _ _).trans hn) cap sub budget gen sat
  have count := peel U A (2*s) T.card
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  rw [← Nat.mul_assoc]
  calc
    _ ≤ U.card * T.card := count (by
      intro L hl
      obtain ⟨⟨a, haU, b, _, _, he⟩, _⟩ := ha L hl
      exact ⟨a, haU, he ▸ left_mem_affineSpan_pair ℝ a b⟩) (by
      intro W hw hne F hf closed
      apply bound W (hw.trans hu) F _ _ hne
      · intro L hl
        obtain ⟨⟨a, haU, b, hbU, hab, he⟩, hc⟩ := ha L (hf hl)
        have keep := closed L hl
        refine ⟨⟨a, keep a haU (he ▸ left_mem_affineSpan_pair ℝ a b),
          b, keep b hbU (he ▸ right_mem_affineSpan_pair ℝ a b), hab, he⟩, ?_⟩
        have eqs : (L : Set ℝ²) ∩ (W : Set ℝ²) = (L : Set ℝ²) ∩ U := by
          ext x
          exact ⟨fun h => ⟨h.1, hw h.2⟩, fun h => ⟨h.1, keep x h.2 h.1⟩⟩
        simpa only [eqs] using hc
      · intro L hl bad
        apply sep L (hf hl)
        obtain ⟨p, hp, q, hq, rest⟩ := bad
        exact ⟨p, hw hp, q, hw hq, rest⟩)
    _ ≤ T.card * T.card := Nat.mul_le_mul_right _ (Finset.card_le_card (hu.trans Finset.sdiff_subset))
    _ < 2 * T.card ^ 2 := by nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1
