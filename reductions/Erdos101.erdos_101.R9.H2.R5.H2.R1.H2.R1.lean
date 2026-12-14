import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1

namespace OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H2_R1

open scoped Classical

-- Delete vertices of small incident degree together with their lines. Each deletion
-- costs fewer than the initial edge budget divided by the initial vertex count.
-- Surviving lines through a vertex give distinct partners in each other slab.
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ V W : Finset (Fin 3 → ℝ), 0 < V.card →
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0) →
    ∀ f g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ c : Fin 5 → ℝ,
      StrictMono c → (∀ v ∈ V, g v ≠ 0) →
      (∀ w ∈ W, ∀ i : Fin 4, ∃ v ∈ V, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧ c i.castSucc < f v / g v ∧ f v / g v < c i.succ) →
      η * (V.card : ℝ) ^ 2 ≤ W.card →
      ∃ U ⊆ V, U.Nonempty ∧ ∀ v ∈ U, ∀ i : Fin 4,
        ¬ (c i.castSucc < f v / g v ∧ f v / g v < c i.succ) →
        η * (V.card : ℝ) ≤ (U.filter (fun u => u ≠ v ∧ c i.castSucc < f u / g u ∧ f u / g u < c i.succ ∧
            ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
              w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧
              w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 ∧
              ∀ j : Fin 4, ∃ z ∈ U, w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = 0 ∧
                c j.castSucc < f z / g z ∧ f z / g z < c j.succ)).card

-- In a uniformly expanding configuration the least cross-slab partner count
-- is bounded in terms of the expansion ratio alone.
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ U : Finset (Fin 3 → ℝ), U.Nonempty →
    (∀ v ∈ U, v ≠ 0) →
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (U.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
    ∀ f g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ c : Fin 5 → ℝ,
      StrictMono c → (∀ v ∈ U, g v ≠ 0) →
      ∃ v ∈ U, ∃ i : Fin 4, (¬ (c i.castSucc < f v / g v ∧ f v / g v < c i.succ)) ∧
        (let d := (U.filter (fun u => u ≠ v ∧ c i.castSucc < f u / g u ∧ f u / g u < c i.succ ∧
            ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
              w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧
              w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 ∧
              ∀ j : Fin 4, ∃ z ∈ U, w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = 0 ∧
                c j.castSucc < f z / g z ∧ f z / g z < c j.succ)).card
         (d : ℝ) < η * U.card ∨ d ≤ B)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1.H2 := by
  intro prune localBound η hη
  obtain ⟨B, hB⟩ := localBound η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) / η)
  refine ⟨N + 1, ?_⟩
  intro V W hsize hv hind hw hcap hnz f g c hc hg hits
  by_contra! hd
  obtain ⟨U, hU, hne, expand⟩ :=
    prune η hη V W (by omega) hv hind hw hcap hnz f g c hc hg hits hd
  obtain ⟨v, hvm, i, hout, hsmall⟩ := hB U hne
    (fun u hu => hv u (hU hu))
    (fun u hu v hv' => hind u (hU hu) v (hU hv'))
    (fun w hw' => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hU)) (hcap w hw'))
    f g c hc (fun u hu => hg u (hU hu))
  have hl := expand v hvm i hout
  have hUV : (U.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hU
  rcases hsmall with hs | hs
  · exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hUV hη.le).trans hl)) hs
  · have hNV : (N : ℝ) ≤ V.card := by exact_mod_cast (show N ≤ V.card by omega)
    have hlt := (div_lt_iff₀ hη).mp hN
    have hb := (mul_le_mul_of_nonneg_left hNV hη.le).trans hl
    exact (not_lt_of_ge (Nat.cast_le.mpr hs : (_ : ℝ) ≤ B)) (by linarith)

end OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H2_R1
