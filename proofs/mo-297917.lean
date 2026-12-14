import OMAStatements.S_mo_297917
import Mathlib

open Filter MeasureTheory Metric Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297917.main) := by
  intro h
  have hnl : ¬ LocallyCompactSpace ℚ := by
    intro hl
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (0:ℚ)
    have := mem_interior_iff_mem_nhds.mpr hKn
    rw [Rat.interior_compact_eq_empty hK] at this
    exact this
  obtain ⟨μ, hμ, S, hS, hbad⟩ := h ℚ hnl
  apply hbad
  have hN : μ {x | μ {x} = 0} = 0 := by
    have e : {x : ℚ | μ {x} = 0} = ⋃ x ∈ {x : ℚ | μ {x} = 0}, {x} := by ext y; simp
    rw [e, measure_biUnion_null_iff (Set.to_countable _)]
    exact fun x hx => hx
  have : ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
    rw [ae_iff]; simpa using hN
  filter_upwards [this] with x hx hxS
  obtain ⟨r0, hr0, hfin⟩ := (μ.finiteAt_nhds x).exists_mem_basis nhds_basis_closedBall
  have hbi : ∀ T : Set ℚ, T = S ∨ T = univ → x ∈ T →
      Tendsto (fun r : ℝ => μ (closedBall x r ∩ T)) (𝓝[>] 0) (𝓝 (μ {x})) := by
    intro T hT hxT
    have hTm : MeasurableSet T := by rcases hT with rfl | rfl <;> simp [*]
    have := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ => closedBall x r ∩ T) (a := 0)
      (fun r _ => (measurableSet_closedBall.inter hTm).nullMeasurableSet)
      (fun i j _ hij => inter_subset_inter_left _ (closedBall_subset_closedBall hij))
      ⟨r0, hr0, (lt_of_le_of_lt (measure_mono inter_subset_left) hfin).ne⟩
    have e : (⋂ r > (0:ℝ), closedBall x r ∩ T) = {x} := by
      ext y
      simp only [mem_iInter, mem_inter_iff, mem_closedBall, mem_singleton_iff]
      constructor
      · intro hy
        by_contra hne
        have hp := dist_pos.mpr hne
        have := (hy (dist y x / 2) (by positivity)).1
        linarith
      · rintro rfl
        intro r hr
        exact ⟨by simp [le_of_lt hr], hxT⟩
    rw [e] at this
    exact this
  have h1 := hbi S (Or.inl rfl) hxS
  have h2 := hbi univ (Or.inr rfl) (mem_univ x)
  simp only [inter_univ] at h2
  have hfx : μ {x} ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (singleton_subset_iff.mpr (mem_closedBall_self hr0.le))) hfin).ne
  have := ENNReal.Tendsto.div h1 (Or.inl hx) h2 (Or.inl hfx)
  rwa [ENNReal.div_self hx hfx] at this
