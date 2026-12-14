import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R3.H3.R2
-- Credit: @dogaozden

open EuclideanGeometry
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2.H1
  intro S A d hd
  classical
  have key : ∀ n : ℕ, ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (S : Finset ℝ²), A.card = n →
      ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ C.card ∧
        ∀ p ∈ S, 0 < (C.filter (fun L => p ∈ L)).card → d ≤ ((C.filter (fun L => p ∈ L)).card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A S hn
      by_cases h : ∃ p ∈ S, 0 < (A.filter (fun L => p ∈ L)).card ∧
          ((A.filter (fun L => p ∈ L)).card : ℝ) < d
      · obtain ⟨p, hpS, hpos, hlt⟩ := h
        have hsplit : (A.filter (fun L => p ∈ L)).card + (A.filter (fun L => ¬ p ∈ L)).card = A.card := by
          first
          | exact Finset.card_filter_add_card_filter_not (s := A) (fun L => p ∈ L)
          | exact Finset.filter_card_add_filter_neg_card_eq_card (fun L => p ∈ L)
          | exact Finset.card_filter_add_card_filter_compl (s := A) (fun L => p ∈ L)
          | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg A A (fun L => p ∈ L)),
                Finset.filter_union_filter_neg_eq])
        obtain ⟨C, hCA, hCc, hC⟩ := ih (A.filter (fun L => ¬ p ∈ L)).card (by omega)
          (A.filter (fun L => ¬ p ∈ L)) (S.erase p) rfl
        refine ⟨C, hCA.trans (Finset.filter_subset _ _), ?_, ?_⟩
        · have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
          have he : ((S.erase p).card : ℝ) = S.card - 1 := by
            rw [Finset.card_erase_of_mem hpS, Nat.cast_sub h1, Nat.cast_one]
          have hs : ((A.filter (fun L => p ∈ L)).card : ℝ) + (A.filter (fun L => ¬ p ∈ L)).card = A.card := by
            exact_mod_cast hsplit
          rw [he] at hCc
          nlinarith
        · intro q hqS hq
          by_cases hqp : q = p
          · subst hqp
            exfalso
            obtain ⟨L, hL⟩ := Finset.card_pos.mp hq
            have hL' := Finset.mem_filter.mp hL
            exact (Finset.mem_filter.mp (hCA hL'.1)).2 hL'.2
          · exact hC q (Finset.mem_erase.mpr ⟨hqp, hqS⟩) hq
      · push_neg at h
        refine ⟨A, Finset.Subset.refl _, ?_, fun p hp hpos => h p hp hpos⟩
        have := mul_nonneg hd (Nat.cast_nonneg (α := ℝ) S.card)
        linarith
  exact key _ A S rfl
