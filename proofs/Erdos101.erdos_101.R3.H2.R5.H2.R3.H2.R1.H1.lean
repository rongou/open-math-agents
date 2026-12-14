import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R1

open EuclideanGeometry

theorem OMA.prune_aux (U : Finset ℝ²) (p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²) (d : ℝ)
    (hd : 0 < d) : ∀ n : ℕ, ∀ (T : Finset (Fin 4 × ℝ²)) (B : Finset (AffineSubspace ℝ ℝ²)),
    T.card = n → (∀ L ∈ B, ∀ i, (i, p L i) ∈ T) →
    d * U.card * T.card < B.card →
    ∃ B' ⊆ B, B'.Nonempty ∧ ∀ L ∈ B', ∀ i,
      d * U.card ≤ ((B'.filter (fun M => p M i = p L i)).card : ℝ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T B hT hBT hc
    refine ⟨B, subset_rfl, ?_, ?_⟩
    · rw [← Finset.card_pos]; exact_mod_cast (show (0:ℝ) < B.card by
        rw [hT] at hc; simpa using hc)
    · intro L hL i
      have := hBT L hL i
      rw [Finset.card_eq_zero.mp hT] at this
      simp at this
  | succ n ih =>
    intro T B hT hBT hc
    by_cases hgood : ∀ L ∈ B, ∀ i,
        d * U.card ≤ ((B.filter (fun M => p M i = p L i)).card : ℝ)
    · refine ⟨B, subset_rfl, ?_, hgood⟩
      rw [← Finset.card_pos]
      have : (0:ℝ) ≤ d * U.card * T.card := by positivity
      exact_mod_cast (show (0:ℝ) < B.card by linarith)
    · push_neg at hgood
      obtain ⟨L, hL, i, hlt⟩ := hgood
      set C := B.filter (fun M => p M i = p L i) with hC
      have hmem : (i, p L i) ∈ T := hBT L hL i
      obtain ⟨B', hB'sub, hB'⟩ := ih (T.erase (i, p L i)) (B \ C)
        (by rw [Finset.card_erase_of_mem hmem, hT]; rfl)
        (by
          intro M hM j
          rw [Finset.mem_sdiff] at hM
          refine Finset.mem_erase.mpr ⟨?_, hBT M hM.1 j⟩
          intro h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact hM.2 (by rw [hC, Finset.mem_filter]; exact ⟨hM.1, h2⟩))
        (by
          have hCB : C ⊆ B := Finset.filter_subset _ _
          rw [Finset.card_sdiff_of_subset hCB, Nat.cast_sub (Finset.card_le_card hCB),
            Finset.card_erase_of_mem hmem]
          have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨_, hmem⟩
          rw [Nat.cast_sub h1]
          push_cast
          nlinarith)
      exact ⟨B', hB'sub.trans Finset.sdiff_subset, hB'⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R1.H1 := by
  classical
  intro U A p d hd hpU hcard
  refine OMA.prune_aux U p d hd _ (Finset.univ ×ˢ U) A rfl ?_ ?_
  · intro L hL i
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hpU L hL i⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    nlinarith
