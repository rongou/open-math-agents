import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H1.R2
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- Split {1, ..., N} into q blocks of length M by (x - 1) / M; the part of S in block i, shifted down by M i, is a k-AP-free subset of {1, ..., M} (shifting a progression keeps it a progression), so each block holds at most r k M points.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2.H1 := by
  intro k q M N _ hN
  refine csSup_le' ?_
  rintro _ ⟨S, hS, f, rfl⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · aesop
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (x - 1) / M) (t := Finset.range q) fun x hx => ?_]
  · refine (Finset.sum_le_card_nsmul _ _ (Erdos142.r k M) fun i _ => ?_).trans (by simp)
    have hF : ∀ x ∈ S, (x - 1) / M = i → M * i < x ∧ x ≤ M * i + M := fun x hx e => by
      have h3 := Nat.div_add_mod (x - 1) M
      have h4 := Nat.mod_lt (x - 1) hM
      grind
    refine (Finset.card_image_of_injOn (f := (· - M * i)) fun x hx y hy h => ?_).symm.trans_le
      (le_csSup ⟨M, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩ ⟨_, fun y hy => ?_, ?_, rfl⟩)
    · grind
    · grind
    · rintro t ht ⟨a, d, hc, he⟩
      refine f ((· + M * i) '' t) ?_ ⟨a + M * i, d, (add_left_injective _).injOn.encard_image.trans hc,
        by rw [he]; ext; simp [add_right_comm]⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (ht hy)
      have := hF x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      simp only at e ⊢
      rw [show y + M * i = x by omega]
      exact (Finset.mem_filter.1 hx).1
  · have := Finset.mem_Icc.1 (hS hx)
    exact Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hM).2 (by omega))
