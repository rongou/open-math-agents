import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Peel vertices of degree below t, charging each discarded edge to its first
discarded vertex. Surviving edges retain their entire original incidence set. -/
def H1 : Prop :=
  ∀ (W D : Finset ℝ²) (I : ℝ² → ℝ² → Prop) (t : ℝ), 0 ≤ t →
    ∃ V ⊆ W, ∃ E ⊆ D,
      (D.card : ℝ) - t * W.card ≤ E.card ∧
      (∀ u ∈ E, ∀ p ∈ W, I u p → p ∈ V) ∧
      ∀ p ∈ V, t ≤ ((E.filter fun u => I u p).card : ℝ)

/-- The geometric inverse problem on a uniformly incident core. The ambient
size bound n keeps the slope and degree estimates on the same scale. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ V E : Finset ℝ², V.card ≤ n →
      NonCollinearFor 5 (V : Set ℝ²) →
      (∀ p ∈ V, ∀ q ∈ V, p ≠ q → p 0 ≠ q 0) →
      a * (n : ℝ)^2 ≤ E.card →
      (∀ p ∈ V, a * n ≤ ((E.filter fun u => p 1 = u 0 * p 0 + u 1).card : ℝ)) →
      (∀ u ∈ E, (V.filter fun p => p 1 = u 0 * p 0 + u 1).card = 4) →
      (∀ u ∈ E, ((E.filter fun v => v 0 = u 0).card : ℝ) < 2 * a * n) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∃ B ⊆ E, η * (n : ℝ)^2 ≤ B.card ∧
          ∀ u ∈ B, 3 ≤ (V.filter fun p =>
            p 1 = u 0 * p 0 + u 1 ∧ eval (fun i => p i) F = 0).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3.H2 := by
  intro peel core τ hτ
  obtain ⟨d, η, hη, N, hc⟩ := core (τ / 4) (by positivity)
  refine ⟨d, η, hη, N, ?_⟩
  intro W D hn hfive hx hd hfour hs
  let I (u p : ℝ²) := p 1 = u 0 * p 0 + u 1
  obtain ⟨V, hV, E, hE, hsize, hclosed, hdeg⟩ :=
    peel W D I (τ / 4 * W.card) (by positivity)
  have hcount : τ / 4 * (W.card : ℝ)^2 ≤ E.card := by
    linarith only [hsize, hd]
  have hfour' (u) (hu : u ∈ E) : (V.filter (I u)).card = 4 := by
    have heq : V.filter (I u) = W.filter (I u) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hV h.1, h.2⟩, fun h => ⟨hclosed u hu p h.1 h.2, h.2⟩⟩
    rw [heq]
    exact hfour u (hE hu)
  have hs' (u) (hu : u ∈ E) :
      ((E.filter fun v => v 0 = u 0).card : ℝ) < 2 * (τ / 4) * W.card := by
    have hsub := Finset.card_le_card (Finset.filter_subset_filter (fun v => v 0 = u 0) hE)
    have hlt := lt_of_le_of_lt (Nat.cast_le.mpr hsub) (hs u (hE hu))
    linarith only [hlt]
  obtain ⟨F, hf, hfd, B, hB, hBc, hcap⟩ := hc W.card hn V E
    (Finset.card_le_card hV) (fun s h => hfive s (fun p hp => hV (h hp)))
    (fun p hp q hq => hx p (hV hp) q (hV hq)) hcount hdeg hfour' hs'
  refine ⟨F, hf, hfd, B, hB.trans hE, hBc, fun u hu => (hcap u hu).trans ?_⟩
  exact Finset.card_le_card (Finset.filter_subset_filter _ hV)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1
