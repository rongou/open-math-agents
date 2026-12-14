import OMAReductions.R_wpc_smale_6_central_configurations_R2_H2_R1

-- Step wpc-smale-6-central-configurations.R2.H2.R1.H1: gauge fixing + degenerate exclusion.
-- Credit: @Tister

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R2_H2_R1.H1 := by
  constructor
  · intro n m x y hxy p hp
    dsimp only
    intro hac
    have hc : p y - p x ≠ 0 := sub_ne_zero.mpr (hp.ne hxy.symm)
    let q : Fin n → ℂ := fun u => (p u - p x) / (p y - p x)
    have hq : ∀ u v, ‖q u - q v‖ = ‖p u - p v‖ / ‖p x - p y‖ := by
      intro u v
      dsimp only [q]
      rw [← sub_div, sub_sub_sub_cancel_right, norm_div, norm_sub_rev (p y) (p x)]
    have hxy0 : ‖p x - p y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.ne hxy))
    have hqx : q x = 0 := by dsimp only [q]; rw [sub_self, zero_div]
    have hqy : q y = 1 := by dsimp only [q]; exact div_self hc
    have hqinj : Function.Injective q := by
      intro u v huv
      have hmul := congrArg (· * (p y - p x)) huv
      dsimp only [q] at hmul
      rw [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at hmul
      exact hp (sub_left_inj.mp hmul)
    refine ⟨q, hqinj, hqx, hqy, hq, fun u v => ?_⟩
    have hstep := hac u v
    simp only [hq] at hstep ⊢
    rw [div_self hxy0, one_pow] at hstep ⊢
    rw [mul_one] at hstep
    exact hstep
  · intro n x y i j l r hxy hlr hdeg
    have hex : ∀ a : ℝ, ∃ t ∈ Set.Ioo l r, t ≠ a := by
      intro a
      by_cases h : (l + r) / 2 = a
      · exact ⟨(l + (l + r) / 2) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨(l + r) / 2, ⟨by linarith, by linarith⟩, h⟩
    have hne0 : ∀ p : Fin n → ℂ, Function.Injective p → ‖p x - p y‖ ≠ 0 :=
      fun p hp => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.ne hxy))
    rcases hdeg with hr0 | rfl | ⟨hix, hjy⟩ | ⟨hiy, hjx⟩
    · refine ⟨(l + r) / 2, ⟨by linarith, by linarith⟩, fun p _ h => ?_⟩
      have hnn : 0 ≤ ‖p i - p j‖ / ‖p x - p y‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
      linarith
    · obtain ⟨t, ht, ht0⟩ := hex 0
      exact ⟨t, ht, fun p _ h => ht0 (by simpa using h.symm)⟩
    · obtain ⟨t, ht, ht1⟩ := hex 1
      exact ⟨t, ht, fun p hp h => ht1 (by rw [hix, hjy, div_self (hne0 p hp)] at h; exact h.symm)⟩
    · obtain ⟨t, ht, ht1⟩ := hex 1
      exact ⟨t, ht, fun p hp h => ht1 (by rw [hiy, hjx, norm_sub_rev (p y) (p x), div_self (hne0 p hp)] at h; exact h.symm)⟩