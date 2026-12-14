import OMAStatements.S_mo_277841

open OMA.S_mo_277841
open MeasureTheory Filter Asymptotics
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_277841.main := by
  classical
  let Q0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let Q1 : Measure ℝ := volume.restrict (Set.Icc (2 : ℝ) 3)
  refine ⟨fun t => if t = 0 then Q0 else Q1, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · simp only [ht, if_true]
      refine ⟨⟨?_⟩, Measure.absolutelyContinuous_of_le Measure.restrict_le_self, ?_⟩
      · simp [Q0, Real.volume_Icc]
      · rw [Measure.restrict_apply measurableSet_Icc.compl]
        have : (Set.Icc (0 : ℝ) 3)ᶜ ∩ Set.Icc 0 1 = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc,
            Set.mem_empty_iff_false, iff_false]
          intro ⟨h1, h2, h3⟩; exact h1 ⟨h2, by linarith⟩
        rw [this, measure_empty]
    · simp only [ht, if_false]
      refine ⟨⟨?_⟩, Measure.absolutelyContinuous_of_le Measure.restrict_le_self, ?_⟩
      · simp [Q1, Real.volume_Icc]
        norm_num
      · rw [Measure.restrict_apply measurableSet_Icc.compl]
        have : (Set.Icc (0 : ℝ) 3)ᶜ ∩ Set.Icc 2 3 = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc,
            Set.mem_empty_iff_false, iff_false]
          intro ⟨h1, h2, h3⟩; exact h1 ⟨by linarith, h3⟩
        rw [this, measure_empty]
  · simp only [one_ne_zero, if_false, if_true]
    intro h
    have h1 : Q1 (Set.Icc 0 1) = Q0 (Set.Icc 0 1) := by rw [h]
    have e1 : Q0 (Set.Icc 0 1) = 1 := by
      simp [Q0, Measure.restrict_apply measurableSet_Icc, Real.volume_Icc]
    have e2 : Q1 (Set.Icc 0 1) = 0 := by
      simp only [Q1]
      rw [Measure.restrict_apply measurableSet_Icc]
      have : Set.Icc (0 : ℝ) 1 ∩ Set.Icc 2 3 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false]
        intro ⟨⟨_, h2⟩, h3, _⟩; linarith
      rw [this, measure_empty]
    rw [e1, e2] at h1; exact zero_ne_one h1
  · intro D h0 h1
    set f : ℝ → ℝ := fun t => D (if t = 0 then Q0 else Q1) (if (0:ℝ) = 0 then Q0 else Q1)
      with hf
    have hc : D Q1 Q0 ≠ 0 := by simpa using h1
    have hD0 : D Q0 Q0 = 0 := by simpa using h0
    have key : ¬ Tendsto f (𝓝 0) (𝓝 0) := by
      intro hT
      have hT' : Tendsto f (𝓝[≠] 0) (𝓝 0) := hT.mono_left nhdsWithin_le_nhds
      have hE : f =ᶠ[𝓝[≠] 0] fun _ => D Q1 Q0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        simp [hf, ht']
      have hT2 : Tendsto f (𝓝[≠] 0) (𝓝 (D Q1 Q0)) :=
        (tendsto_congr' hE).2 tendsto_const_nhds
      exact hc (tendsto_nhds_unique hT2 hT')
    refine ⟨?_, ?_⟩
    · intro hC
      apply key
      have h00 : f 0 = 0 := by simp [hf, hD0]
      have hCt := hC.tendsto
      rwa [h00] at hCt
    · rintro ⟨a, b, hab⟩
      apply key
      have hg := hab.trans_tendsto (by
        have : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) :=
          (continuous_pow 2).tendsto 0
        simpa using this)
      have hp : Tendsto (fun t : ℝ => a * t + b * t ^ 2) (𝓝 0) (𝓝 (a * 0 + b * 0 ^ 2)) :=
        ((continuous_const.mul continuous_id).add
          (continuous_const.mul (continuous_pow 2))).tendsto 0
      have := hg.add hp
      simp only [zero_add, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero] at this
      refine this.congr' (Eventually.of_forall fun t => ?_)
      simp only [hf, if_true, hD0]
      ring
