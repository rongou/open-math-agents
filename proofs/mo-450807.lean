import OMAStatements.S_mo_450807

namespace OMA.Mo450807

theorem map_rat_value (f : ℝ →ₗ[ℚ] ℝ) (q : ℚ) :
    f (q : ℝ) = (q : ℝ) * f 1 := by
  simpa only [Rat.smul_def, mul_one] using f.map_smul q (1 : ℝ)

end OMA.Mo450807

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  constructor
  · intro f hf x
    have hc : 0 ≤ f 1 := by simpa using hf (show (0 : ℝ) ≤ 1 by norm_num)
    rcases hc.eq_or_lt with hc | hc
    · rw [← hc, mul_zero]
      obtain ⟨p, hp⟩ := exists_rat_lt x
      obtain ⟨q, hq⟩ := exists_rat_gt x
      have hlo := hf hp.le
      have hhi := hf hq.le
      rw [OMA.Mo450807.map_rat_value, ← hc, mul_zero] at hlo hhi
      exact le_antisymm hhi hlo
    · have h : f x / f 1 = x := by
        apply le_antisymm
        · apply le_of_forall_lt_rat_imp_le
          intro q hq
          exact (div_le_iff₀ hc).2 (by simpa only [OMA.Mo450807.map_rat_value] using hf hq.le)
        · apply le_of_forall_rat_lt_imp_le
          intro q hq
          exact (le_div_iff₀ hc).2 (by simpa only [OMA.Mo450807.map_rat_value] using hf hq.le)
      exact (div_eq_iff hc.ne').mp h
  · have hs : Real.sqrt 2 ∉ Submodule.span ℚ ({1} : Set ℝ) := by
      intro h
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
      exact irrational_sqrt_two ⟨q, by simpa only [Rat.smul_def, mul_one] using hq⟩
    obtain ⟨l, hl, hspan⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
    refine ⟨(Algebra.linearMap ℚ ℝ).comp l, 0, ?_, ?_⟩
    · intro q
      have hq : (q : ℝ) ∈ Submodule.span ℚ ({1} : Set ℝ) :=
        Submodule.mem_span_singleton.mpr ⟨q, by simp only [Rat.smul_def, mul_one]⟩
      have h := Submodule.mem_map_of_mem (f := l) hq
      rw [hspan, Submodule.mem_bot] at h
      simp [h]
    · simpa using hl
