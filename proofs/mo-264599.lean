import OMAStatements.S_mo_264599

open Cardinal MeasureTheory Set
open scoped ENNReal Pointwise Topology

private lemma pick_inj {ι : Type} (s : ι → Set ℝ) (hs : ∀ i, #ι ≤ #(s i)) :
    ∃ f : ι → ℝ, Function.Injective f ∧ ∀ i, f i ∈ s i := by
  classical
  obtain ⟨r, w, hord⟩ := exists_ord_eq_type_lt ι
  let := r
  let := w
  have hex (i : ι) (prev : ∀ j, j < i → ℝ) :
      ∃ x, x ∈ s i ∧ x ∉ range (fun j : Iio i ↦ prev j j.2) := by
    by_contra! hn
    have hsub : s i ⊆ range (fun j : Iio i ↦ prev j j.2) := fun x hx => hn x hx
    exact ((mk_range_le.trans_lt (mk_Iio_lt i hord)).trans_le (hs i)).not_ge (mk_le_mk_of_subset hsub)
  let f : ι → ℝ := wellFounded_lt.fix fun i prev => Classical.choose (hex i prev)
  have hf (i : ι) : f i ∈ s i ∧ f i ∉ range (fun j : Iio i ↦ f j) := by
    rw [show f i = Classical.choose (hex i fun j _ => f j) from wellFounded_lt.fix_eq _ i]
    exact Classical.choose_spec (hex i fun j _ => f j)
  exact ⟨f, fun i j h => (lt_trichotomy i j).elim (fun h' => ((hf j).2 ⟨⟨i, h'⟩, h⟩).elim)
    fun h' => h'.elim id fun h' => ((hf i).2 ⟨⟨j, h'⟩, h.symm⟩).elim, fun i => (hf i).1⟩

theorem OMA.solution : type_of% @OMA.S_mo_264599.main := by
  classical
  let PC := {K : Set ℝ // K ⊆ Icc 0 1 ∧ IsCompact K ∧ 0 < volume K}
  have h1 : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hcardK (K : PC) : 𝔠 ≤ #K.1 := by
    have hfin : volume K.1 ≠ ∞ := ((measure_mono K.2.1).trans_lt (h1 ▸ ENNReal.one_lt_top)).ne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume K.1 K.2.2.1.measurableSet K.2.2.2 hfin)
    have hsub : Ioo (-ε) ε ⊆ range (fun p : K.1 × K.1 ↦ (p.1 : ℝ) - p.2) := fun x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp (hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hx))
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    have hinf : ℵ₀ ≤ #K.1 := by
      by_contra! h; exact K.2.2.2.ne' ((le_aleph0_iff_set_countable.mp h.le).measure_zero volume)
    have hc := (mk_le_mk_of_subset hsub).trans mk_range_le
    simpa [mk_Ioo_real (by linarith : -ε < ε), mk_prod, mul_eq_self hinf] using hc
  let ι := Icc (0 : ℝ) 1 × PC
  have hcard : #ι ≤ 𝔠 := by
    obtain ⟨b, hb, hgen⟩ := (inferInstance : MeasurableSpace.CountablyGenerated ℝ).isCountablyGenerated
    have hPC : #PC ≤ 𝔠 := (mk_le_of_injective (f := fun K : PC ↦ (⟨K.1, K.2.2.1.measurableSet⟩ :
        {S : Set ℝ | MeasurableSet S})) fun _ _ h =>
        Subtype.ext (congrArg (fun S : {S : Set ℝ | MeasurableSet S} => S.1) h)).trans <| by
      rw [hgen]; exact MeasurableSpace.cardinal_measurableSet_le_continuum
        ((le_aleph0_iff_set_countable.mpr hb).trans aleph0_lt_continuum.le)
    simp only [ι, mk_prod, lift_id, mk_Icc_real (by norm_num : (0 : ℝ) < 1)]
    calc 𝔠 * #PC ≤ 𝔠 * 𝔠 := by gcongr
      _ = 𝔠 := mul_eq_self aleph0_lt_continuum.le
  obtain ⟨pick, hinj, hpick⟩ := pick_inj (fun i : ι => i.2.1) fun i => hcard.trans (hcardK i.2)
  have : Nonempty ι := ⟨(⟨0, le_rfl, zero_le_one⟩, ⟨Icc 0 1, Subset.rfl, isCompact_Icc, by rw [h1]; exact zero_lt_one⟩)⟩
  let A (i : Icc (0 : ℝ) 1) : Set ℝ := {x ∈ Icc 0 1 | (Function.invFun pick x).1 = i}
  refine ⟨A, fun i j hij => disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2),
    Set.ext fun x => ⟨fun hx => let ⟨_, hi⟩ := mem_iUnion.mp hx; hi.1,
      fun hx => mem_iUnion.mpr ⟨_, hx, rfl⟩⟩, fun i => ?_⟩
  refine le_antisymm (h1 ▸ measure_mono fun _ hx => hx.1) ?_
  by_contra! hlt
  obtain ⟨T, hAT, hT, hvolT⟩ := exists_measurable_superset volume (A i)
  have hBpos : 0 < volume (Icc (0 : ℝ) 1 \ T) := by
    by_contra! hn
    have h := measure_inter_add_sdiff (μ := (volume : Measure ℝ)) (Icc (0 : ℝ) 1) hT
    rw [le_antisymm hn bot_le, add_zero, h1] at h
    exact hlt.not_ge (hvolT ▸ h ▸ measure_mono inter_subset_right)
  obtain ⟨K, hKB, hK, hKpos⟩ := (measurableSet_Icc.diff hT).exists_lt_isCompact_of_ne_top
    ((measure_mono sdiff_subset).trans_lt (h1 ▸ ENNReal.one_lt_top)).ne hBpos
  let idx : ι := (i, ⟨K, hKB.trans sdiff_subset, hK, hKpos⟩)
  exact (hKB (hpick idx)).2 (hAT ⟨hKB.trans sdiff_subset (hpick idx),
    congrArg Prod.fst (Function.leftInverse_invFun hinj idx)⟩)
