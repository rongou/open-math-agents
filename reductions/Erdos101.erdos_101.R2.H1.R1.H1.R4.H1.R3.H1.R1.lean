import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3

/-! Split three-point curve capture into secant capture and a residual incidence. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ W D : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → p 0 ≠ q 0) →
      (τ / 2) * (W.card : ℝ) ^ 2 ≤ D.card →
      (∀ u ∈ D, (W.filter (fun p => p 1 = u 0 * p 0 + u 1)).card = 4) →
      (∀ m : ℝ, 4 * (D.filter (fun v => v 0 = m)).card ≤ W.card) →
      (∀ u ∈ D, (τ / 2) * (W.card : ℝ) ≤ (D.filter (fun v => v 0 = u 0)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∃ B ⊆ D, η * (W.card : ℝ) ^ 2 ≤ B.card ∧
          ∀ u ∈ B, 2 ≤ (W.filter
            (fun p => p 1 = u 0 * p 0 + u 1 ∧ eval (fun i => p i) F = 0)).card

/-- On secants with exactly two marked curve points, capture a residual incidence. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ e : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ W A : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → p 0 ≠ q 0) →
      δ * (W.card : ℝ) ^ 2 ≤ A.card →
      (∀ u ∈ A, (W.filter (fun p => p 1 = u 0 * p 0 + u 1)).card = 4) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      (∀ u ∈ A, (W.filter (fun p => p 1 = u 0 * p 0 + u 1 ∧
        eval (fun i => p i) F = 0)).card = 2) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
        ∃ B ⊆ A, ε * (W.card : ℝ) ^ 2 ≤ B.card ∧
          ∀ u ∈ B, ∃ p ∈ W, p 1 = u 0 * p 0 + u 1 ∧
            eval (fun i => p i) F ≠ 0 ∧ eval (fun i => p i) G = 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3.H1 := by
  classical
  intro pairs residual τ hτ
  obtain ⟨d, δ, hδ, N, hpairs⟩ := pairs τ hτ
  obtain ⟨e, ε, hε, M, hres⟩ := residual d (δ / 2) (half_pos hδ)
  refine ⟨d + e, min (δ / 2) ε, lt_min (half_pos hδ) hε, max N M, ?_⟩
  intro W D hsize hcap hx hden hfour hpack hrich
  obtain ⟨F, hF, hd, A, hAD, hA, htwo⟩ :=
    hpairs W D ((le_max_left _ _).trans hsize) hcap hx hden hfour hpack hrich
  let hits (u : ℝ²) := W.filter (fun p => p 1 = u 0 * p 0 + u 1 ∧
    eval (fun i => p i) F = 0)
  let T := A.filter (fun u => 3 ≤ (hits u).card)
  have hscale : 0 ≤ (W.card : ℝ) ^ 2 := sq_nonneg _
  by_cases ht : δ / 2 * (W.card : ℝ) ^ 2 ≤ T.card
  · exact ⟨F, hF, by omega, T, (Finset.filter_subset _ _).trans hAD,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hscale).trans ht,
      fun u hu => (Finset.mem_filter.mp hu).2⟩
  let S := A \ T
  have hST : S.card + T.card = A.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hSTr : (S.card : ℝ) + T.card = A.card := by exact_mod_cast hST
  have hs : δ / 2 * (W.card : ℝ) ^ 2 ≤ S.card := by linarith
  have hSA : S ⊆ A := Finset.sdiff_subset
  have hexact : ∀ u ∈ S, (hits u).card = 2 := by
    intro u hu
    have ha := hSA hu
    have hlo : 2 ≤ (hits u).card := htwo u ha
    have hnot := (Finset.mem_sdiff.mp hu).2
    have hlt : ¬ 3 ≤ (hits u).card := fun h => hnot (Finset.mem_filter.mpr ⟨ha,h⟩)
    omega
  obtain ⟨G, hG, he, B, hBS, hB, hpoint⟩ :=
    hres W S ((le_max_right _ _).trans hsize) hcap hx hs
      (fun u hu => hfour u (hAD (hSA hu))) F hF hd hexact
  refine ⟨F * G, mul_ne_zero hF hG, (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add hd he), B, hBS.trans (hSA.trans hAD),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hscale).trans hB, ?_⟩
  intro u hu
  obtain ⟨p, hp, hline, hmiss, hzero⟩ := hpoint u hu
  have hout : p ∉ hits u := fun h => hmiss (Finset.mem_filter.mp h).2.2
  have hsub : insert p (hits u) ⊆ W.filter (fun q =>
      q 1 = u 0 * q 0 + u 1 ∧ eval (fun i => q i) (F * G) = 0) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact Finset.mem_filter.mpr ⟨hp, hline, by simp [hzero]⟩
    · obtain ⟨hw, hl, hz⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hw, hl, by simp [hz]⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hout, hexact u (hBS hu)] at hc

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H1_R1
