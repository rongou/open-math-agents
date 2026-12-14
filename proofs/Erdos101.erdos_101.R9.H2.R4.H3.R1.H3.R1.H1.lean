import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R1_H3_R1
import Mathlib

-- Step Erdos101.erdos_101.R9.H2.R4.H3.R1.H3.R1.H1: peel off the lines through a point with at most d of them; that point then meets none of the remaining lines, so each step uses a new point (strong induction on the number of lines)
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1_H3_R1.H1 := by
  intro P L I _ d hd h
  have key : ∀ n : ℕ, ∀ S : Finset (ℝ × ℝ), S ⊆ L → S.card = n →
      (S.card : ℝ) ≤ ((P.filter (fun p => (S.filter (I p)).Nonempty)).card : ℝ) * d := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSL hn
      rcases Finset.eq_empty_or_nonempty S with hS | hS
      · rw [hS, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hd
      · obtain ⟨p, hpP, hne, hcard⟩ := h S hSL hS
        obtain ⟨S', hS'⟩ : ∃ S' : Finset (ℝ × ℝ), S' = S.filter (fun l => ¬ I p l) := ⟨_, rfl⟩
        have hsplit : (S.filter (I p)).card + S'.card = S.card := by
          rw [hS']
          exact Finset.card_filter_add_card_filter_not (I p)
        have hS'sub : S' ⊆ S := by
          rw [hS']
          exact Finset.filter_subset _ _
        have hlt : S'.card < n := by
          have h0 := Finset.card_pos.mpr hne
          omega
        have ih' := ih S'.card hlt S' (hS'sub.trans hSL) rfl
        have hA : (P.filter (fun p' => (S'.filter (I p')).Nonempty)) ⊆
            (P.filter (fun p' => (S.filter (I p')).Nonempty)).erase p := by
          intro p' hp'
          have hm := Finset.mem_filter.mp hp'
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_filter.mpr ⟨hm.1, ?_⟩⟩
          · intro hpp
            rw [hpp] at hm
            obtain ⟨l, hl⟩ := hm.2
            have hl' := Finset.mem_filter.mp hl
            rw [hS'] at hl'
            exact (Finset.mem_filter.mp hl'.1).2 hl'.2
          · obtain ⟨l, hl⟩ := hm.2
            have hl' := Finset.mem_filter.mp hl
            exact ⟨l, Finset.mem_filter.mpr ⟨hS'sub hl'.1, hl'.2⟩⟩
        have hpA : p ∈ P.filter (fun p' => (S.filter (I p')).Nonempty) :=
          Finset.mem_filter.mpr ⟨hpP, hne⟩
        have hcardA : (P.filter (fun p' => (S'.filter (I p')).Nonempty)).card + 1 ≤
            (P.filter (fun p' => (S.filter (I p')).Nonempty)).card := by
          have h1 := Finset.card_le_card hA
          rw [Finset.card_erase_of_mem hpA] at h1
          have h2 := Finset.card_pos.mpr ⟨p, hpA⟩
          omega
        have hc1 : ((P.filter (fun p' => (S'.filter (I p')).Nonempty)).card : ℝ) + 1 ≤
            ((P.filter (fun p' => (S.filter (I p')).Nonempty)).card : ℝ) := by
          exact_mod_cast hcardA
        have hc2 : (S.card : ℝ) = ((S.filter (I p)).card : ℝ) + (S'.card : ℝ) := by
          rw [← hsplit]
          push_cast
          ring
        have hmul := mul_le_mul_of_nonneg_right hc1 hd
        rw [hc2]
        nlinarith [hmul, ih', hcard]
  have hfin := key L.card L (Finset.Subset.refl L) rfl
  have hle : ((P.filter (fun p => (L.filter (I p)).Nonempty)).card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ P)
  have hmul := mul_le_mul_of_nonneg_right hle hd
  linarith
