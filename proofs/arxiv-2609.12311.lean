import OMAStatements.S_arxiv_2609_12311
import Mathlib

/-!
Write `v = A r` and `-v = A r'` with `r, r' ∈ R`; then `w = r + r' ∈ R` and `A w = 0`, so the whole ray
`s₀ + t • w` (`t ≥ 0`) lies in the bounded cutoff set. Boundedness forces `w = 0`, i.e. `r' = -r`, and the
sign conditions for `r` and `-r` give `coord r = 0`, hence `r = 0` and `v = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12311.main := by
  intro _ _ _ _ R coord coord_inj inverted add_mem smul_mem signs _ _ _ A _ _ _ _ nice
    inhabitedCutoff v hv hnv
  obtain ⟨r, hr, rfl⟩ := hv
  obtain ⟨r', hr', hr'v⟩ := hnv
  obtain ⟨s₀, hs₀, hs₀d⟩ := inhabitedCutoff
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp nice
  have hw : r + r' ∈ R := add_mem hr hr'
  have hAw : A (r + r') = 0 := by rw [map_add, hr'v, add_neg_cancel]
  have hmem : ∀ t : ℝ, 0 ≤ t → ‖s₀ + t • (r + r')‖ ≤ C := by
    intro t ht
    apply hC
    show _ ∧ _
    refine ⟨?_, ?_⟩
    · rw [add_sub_right_comm]
      exact add_mem hs₀ (smul_mem t ht hw)
    · rw [map_add, map_smul, hAw, smul_zero, add_zero]
      exact hs₀d
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hmem 0 le_rfl)
  have hbound : ∀ t : ℝ, 0 ≤ t → t * ‖r + r'‖ ≤ C + ‖s₀‖ := by
    intro t ht
    have h1 : ‖t • (r + r')‖ = t * ‖r + r'‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
    have h2 : t • (r + r') = (s₀ + t • (r + r')) - s₀ := by abel
    have h3 := norm_sub_le (s₀ + t • (r + r')) s₀
    rw [← h2, h1] at h3
    linarith [hmem t ht]
  have hw0 : r + r' = 0 := by
    by_contra hne
    have hpos : 0 < ‖r + r'‖ := norm_pos_iff.mpr hne
    have h := hbound ((C + ‖s₀‖ + 1) / ‖r + r'‖)
      (div_nonneg (by linarith [norm_nonneg s₀]) hpos.le)
    rw [div_mul_cancel₀ _ hpos.ne'] at h
    linarith
  have hr'r : r' = -r := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hw0)
  have hcoord : coord r = 0 := by
    funext e
    have h1 := signs r hr e
    have h2 := signs r' hr' e
    rw [hr'r, map_neg, Pi.neg_apply] at h2
    rw [Pi.zero_apply]
    by_cases hi : inverted e = true
    · rw [if_pos hi] at h1 h2
      linarith
    · rw [if_neg hi] at h1 h2
      linarith
  have hr0 : r = 0 := coord_inj (by rw [hcoord, map_zero])
  rw [hr0, map_zero]
