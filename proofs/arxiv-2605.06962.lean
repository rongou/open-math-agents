import OMAStatements.S_arxiv_2605_06962

open OMA.S_arxiv_2605_06962 Filter MeasureTheory Set
open scoped Topology

private theorem half_ne_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  rw [zsmul_eq_mul, mul_one] at hm
  have hlo : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < (1 : ℝ) by linarith)
  omega

private theorem double_half : doubling (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = 0 := by
  rw [doubling, ← AddCircle.coe_zsmul]
  convert AddCircle.coe_period (1 : ℝ) using 2
  norm_num [zsmul_eq_mul]

private theorem selector_limit {η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)}
    {x y : AddCircle (1 : ℝ)}
    (hη : ∀ t, doubling (η t) = t) (hc : ContinuousAt η x)
    (hy : doubling y = x) (hm : y ∈ closure (range η)) : η x = y := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hm
  have hd : Continuous doubling := continuous_id.zsmul (2 : ℤ)
  have ht : Tendsto (fun z => η (doubling z)) (𝓝[range η] y) (𝓝 (η x)) :=
    hc.tendsto.comp (hy ▸ hd.continuousAt.continuousWithinAt.tendsto)
  apply tendsto_nhds_unique_of_eventuallyEq ht continuousWithinAt_id.tendsto
  filter_upwards [self_mem_nhdsWithin (a := y) (s := range η)] with z hz
  obtain ⟨t, rfl⟩ := hz
  simp only [hη, id_eq]

/-- With zero coefficients the Haar probability measure also maximizes. Its support is the
whole circle, whereas even one point of continuity forces a selector's closure to omit a point. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_06962.main) := by
  classical
  intro h
  let μ := (AddCircle.measureSpace (1 : ℝ)).volume
  have hinv : InvariantProbability μ := by
    refine ⟨?_, ?_⟩
    · constructor
      simp [μ]
    · exact (AddCircle.ergodic_zsmul (T := 1) (n := 2) (by norm_num)).toMeasurePreserving
  have hmax : Maximizes (observable 1 (fun _ => 0) (fun _ => 0)) μ := by
    intro ν _
    simp [observable]
  obtain ⟨F, ⟨η, jumps, hcard, hη, _, hc, rfl⟩, hs⟩ :=
    h 1 (by decide) (by decide) _ _ μ hinv hmax
  obtain ⟨x, hx⟩ : ∃ x : AddCircle (1 : ℝ), x ∉ jumps := by
    by_contra! hall
    exact half_ne_zero (Finset.card_le_one.mp hcard _ (hall _) _ (hall 0))
  let y : AddCircle (1 : ℝ) := η x + (((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
  have hy : doubling y = x := by
    change doubling (η x + (((1 / 2 : ℝ) : AddCircle (1 : ℝ)))) = x
    calc
      _ = doubling (η x) + doubling (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) := smul_add ..
      _ = x := by rw [hη, double_half, add_zero]
  have hm : y ∈ closure (range η) := hs (by simp [μ, Measure.support_eq_univ])
  have heq := selector_limit hη (hc x hx) hy hm
  apply half_ne_zero
  exact (add_left_cancel ((add_zero (η x)).trans heq)).symm
