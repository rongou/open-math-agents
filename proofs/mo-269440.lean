import OMAStatements.S_mo_269440

open OMA.S_mo_269440

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_269440.main := by
  have hae : ∀ᵐ t : ℝ, t ≠ 1/2 := by
    rw [ae_iff]; simp
  refine ⟨fun t => if t = 1/2 then 1 else 0, ?_, ?_, ?_, ?_⟩
  · exact And.intro (Measurable.ite measurableSet_eq measurable_const measurable_const)
      (fun t => by
        by_cases h : t = 1/2
        · exact Or.inr (if_pos h)
        · exact Or.inl (if_neg h))
  · intro v hv
    obtain ⟨_, hv2⟩ := hv
    have h0 : (∫ t in (0:ℝ)..1, (if t = 1/2 then (1:ℝ) else 0)) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
      · simp
      · filter_upwards [hae] with t ht _
        exact if_neg ht
    rw [h0]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    rcases hv2 t with h | h <;> rw [h] <;> norm_num
  · intro κ hκ
    apply ae_restrict_of_ae
    filter_upwards [hae] with t ht
    show ∀ v : ℝ, (v = 0 ∨ v = 1) → -κ * v ≤ -κ * (if t = 1/2 then (1:ℝ) else 0)
    intro v hv
    rw [if_neg ht]
    rcases hv with h | h <;> rw [h] <;> linarith
  · intro κ hκ
    refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro h
    have h2 : -κ * 0 ≤ -κ * (if (1/2:ℝ) = 1/2 then (1:ℝ) else 0) := h 0 (Or.inl rfl)
    rw [if_pos rfl] at h2
    linarith
