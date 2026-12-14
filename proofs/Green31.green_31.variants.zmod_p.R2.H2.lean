-- Credit: @longvvy
import OMAReductions.R_Green31_green_31_variants_zmod_p_R2

/-!
# Upper bound for Sidon sets in `ZMod p`

Any Sidon subset `T` of `ZMod p` (for prime `p`) satisfies `|T| ≤ √p + 1`, proved via the
injectivity of the nonzero difference map `(a, b) ↦ a - b` on `T.offDiag`.
-/

theorem OMA.solution : OMA.R_Green31_green_31_variants_zmod_p_R2.H2 := by
  classical
  intro p hp T hT
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h0 : T.card = 0
  · rw [h0]
    have : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
    push_cast
    linarith
  · have hdiff_sub : T.offDiag.image (fun x : ZMod p × ZMod p => x.1 - x.2) ⊆
        (Finset.univ : Finset (ZMod p)).erase 0 := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_offDiag] at hab
      rw [Finset.mem_erase]
      exact ⟨sub_ne_zero.mpr hab.2.2, Finset.mem_univ _⟩
    have hdiff_inj : Set.InjOn (fun x : ZMod p × ZMod p => x.1 - x.2) (T.offDiag : Set _) := by
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hEq
      simp only [Finset.mem_coe, Finset.mem_offDiag] at hab hcd
      dsimp only at hEq
      have hsum : a + d = c + b := by
        have := congrArg (fun z => z + (b + d)) hEq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rcases hT a hab.1 c hcd.1 d hcd.2.1 b hab.2.1 hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd rfl hab.2.2
    have hcard_le : T.offDiag.card ≤ ((Finset.univ : Finset (ZMod p)).erase 0).card := by
      rw [← Finset.card_image_of_injOn hdiff_inj]
      exact Finset.card_le_card hdiff_sub
    rw [Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card] at hcard_le
    have hsq_nat : (T.card - 1) ^ 2 ≤ p := by
      have h1 : (T.card - 1) ^ 2 ≤ T.card * T.card - T.card := by
        cases hc : T.card with
        | zero => omega
        | succ k =>
          have : (k + 1) * (k + 1) - (k + 1) = k * (k + 1) := by
            have : (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := by ring
            omega
          rw [this, show k + 1 - 1 = k by omega, pow_two]
          exact Nat.mul_le_mul_left k (Nat.le_succ k)
      omega
    have hsq_real : ((T.card : ℝ) - 1) ^ 2 ≤ (p : ℝ) := by
      have hcast : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hsq_nat
    have hsqrt : (T.card : ℝ) - 1 ≤ Real.sqrt (p : ℝ) := by
      have hnn : 0 ≤ (T.card : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
        linarith
      calc (T.card : ℝ) - 1
          = Real.sqrt (((T.card : ℝ) - 1) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hsq_real
    linarith
