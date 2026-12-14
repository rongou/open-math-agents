import OMAStatements.S_mo_219186

open OMA.S_mo_219186

open MeasureTheory Filter Set

namespace OMA.P_mo_219186

lemma mem_part_iff (n : ℕ) (k : Fin (n + 1)) (x : ℝ) :
    x ∈ part n k ↔ (k.val : ℝ) ≤ x * ((n : ℝ) + 1) ∧ x * ((n : ℝ) + 1) < (k.val : ℝ) + 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold part
  rw [mem_Ico, div_le_iff₀ hpos, lt_div_iff₀ hpos]

lemma avg_eq (n : ℕ) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : averages n x = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx0 : 0 ≤ x * ((n : ℝ) + 1) := mul_nonneg hx.1 hpos.le
  have hm : ⌊x * ((n : ℝ) + 1)⌋₊ < n + 1 := by
    rw [Nat.floor_lt hx0]
    push_cast
    nlinarith [hx.2]
  have key : ∀ k : Fin (n + 1), x ∈ part n k ↔ k = ⟨_, hm⟩ := by
    intro k
    rw [mem_part_iff, Fin.ext_iff]
    simp only
    rw [eq_comm, Nat.floor_eq_iff hx0]
  unfold averages
  rw [Finset.sum_eq_single (⟨_, hm⟩ : Fin (n + 1))]
  · unfold u
    rw [indicator_of_mem ((key _).2 rfl)]
    field_simp
  · intro b _ hb
    unfold u
    rw [indicator_of_notMem (fun h => hb ((key b).1 h))]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end OMA.P_mo_219186

theorem OMA.solution : type_of% @OMA.S_mo_219186.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold u part
    exact measurable_const.indicator measurableSet_Ico
  · intro ε hε
    have hup : Tendsto (fun i : Index => ENNReal.ofReal (1 / ((i.1 : ℝ) + 1)))
        (comap Sigma.fst atTop) (nhds 0) := by
      have := (ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).comp
        (tendsto_comap : Tendsto (Sigma.fst : Index → ℕ) (comap Sigma.fst atTop) atTop)
      rw [ENNReal.ofReal_zero] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => bot_le) ?_
    intro i
    have hsub : { x | ε ≤ edist (u i x) ((fun _ => (0 : ℝ)) x) } ⊆ part i.1 i.2 := by
      intro x hx
      by_contra hn
      simp only [mem_ofPred_eq] at hx
      unfold u at hx
      rw [indicator_of_notMem hn, edist_self] at hx
      exact absurd hx (not_le.2 hε)
    refine (measure_mono hsub).trans ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_))
    unfold part
    rw [Real.volume_Ico]
    congr 1
    field_simp
    ring
  · exact OMA.P_mo_219186.avg_eq
  · intro J l _ j h
    have h1 := h (1 / 2) (by norm_num)
    obtain ⟨i, hi⟩ := (h1.eventually (Iio_mem_nhds zero_lt_one)).exists
    apply (not_lt.2 _) hi
    have hsub : Ico (0 : ℝ) 1 ⊆
        { x | (1 / 2 : ENNReal) ≤ edist (averages (j i) x) ((fun _ => (0 : ℝ)) x) } := by
      intro x hx
      simp only [mem_ofPred_eq]
      rw [OMA.P_mo_219186.avg_eq _ _ hx, edist_dist, Real.dist_eq]
      norm_num
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    unfold unitMeasure
    rw [Measure.restrict_apply_self, Real.volume_Ico]
    simp
