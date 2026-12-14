import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H1_R1


open Finset Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H1_R1.H2 := by
  intro N q S hN _ hS h
  have hs : S.card ≤ N := by simpa using card_le_card hS
  have hlt : N * (2 * N - S.card) ^ q < (2 * N) ^ q := by
    have hsr : (S.card : ℝ) ≤ N := by exact_mod_cast hs
    have hm : (0 : ℝ) < 2 * N := by positivity
    have hd : (0 : ℝ) < 2 * N - S.card := by linarith
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast [Nat.cast_sub (by omega : S.card ≤ 2*N)]
    apply (log_lt_log_iff (by positivity) (by positivity)).1
    rw [log_mul (by exact_mod_cast hN : (0 : ℝ) < N).ne' (pow_pos hd q).ne', log_pow, log_pow]
    apply (mul_lt_mul_iff_right₀ hm).1
    have hb := log_le_sub_one_of_pos (div_pos hd hm)
    rw [log_div hd.ne' hm.ne', le_sub_iff_add_le, le_div_iff₀ hm] at hb
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg q)]
  let A x := range (2 * N) \ S.image (x + N - ·)
  let P (B : Finset ℕ) := Fintype.piFinset fun _ : Fin q => B
  have hU : ((Icc 1 N).biUnion (P ∘ A)).card < (P (range (2 * N))).card := calc
    _ ≤ (Icc 1 N).card * (2 * N - S.card) ^ q :=
      card_biUnion_le_card_mul _ _ _ fun x hx => by
        have hsub : S.image (x + N - ·) ⊆ range (2 * N) := by grind
        have hcard : (S.image (x + N - ·)).card = S.card :=
          card_image_of_injOn fun b hb b' hb' e => by grind
        simp [P, A, card_sdiff_of_subset hsub, hcard]
    _ < _ := by simpa [P] using hlt
  obtain ⟨f, hf, hfu⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨f, fun x hx => ?_⟩
  simp [P, A] at hf hfu
  grind [mem_Icc]
