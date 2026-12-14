import OMAStatements.S_mo_13538

open scoped NNReal ENNReal Topology MeasureTheory
open Set Filter Metric MeasureTheory TopologicalSpace

namespace OMA.P_mo_13538

universe u


/-! ### Part 1: `s = 0` counting measure and non-uniqueness by truncation -/

lemma hausdorffMeasure_zero_finset {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (t : Finset X) :
    (Measure.hausdorffMeasure (0 : ℝ) : Measure X) (t : Set X) = t.card := by
  have hU : (t : Set X) = ⋃ x ∈ t, ({x} : Set X) := by
    ext y; simp
  rw [hU, measure_biUnion_finset (fun x _ y _ hxy => disjoint_singleton.mpr hxy)
    (fun x _ => measurableSet_singleton x)]
  simp [Measure.hausdorffMeasure_zero_singleton]

lemma hausdorffMeasure_zero_eq_count {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (Measure.hausdorffMeasure (0 : ℝ) : Measure X) = Measure.count := by
  ext s hs
  by_cases hfin : s.Finite
  · rw [Measure.count_apply hs, hfin.encard_eq_coe_toFinset_card]
    have hEq := hausdorffMeasure_zero_finset hfin.toFinset
    rwa [hfin.coe_toFinset] at hEq
  · rw [Measure.count_apply hs, Set.Infinite.encard_eq hfin]
    refine eq_top_iff.mpr (le_of_forall_lt fun c hc => ?_)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne
    obtain ⟨t, hts, htcard⟩ := Set.Infinite.exists_subset_card_eq hfin n
    have ht_eq : (Measure.hausdorffMeasure (0 : ℝ) : Measure X) (t : Set X) = n := by
      rw [hausdorffMeasure_zero_finset, htcard]
    exact lt_of_lt_of_le hn (ht_eq ▸ measure_mono hts)

/-- Truncated metric `min (dist x y) c` for `c > 0`, inducing the same topology. -/
def truncMetric {X : Type u} (m : MetricSpace X) {c : ℝ} (hc : 0 < c) : MetricSpace X :=
  @MetricSpace.ofDistTopology X
    m.toUniformSpace.toTopologicalSpace
    (fun x y => min (@dist X m.toDist x y) c)
    (fun x => by simp [hc.le])
    (fun x y => by simp [@dist_comm X m.toPseudoMetricSpace x y])
    (fun x y z => by
      have htri := @dist_triangle X m.toPseudoMetricSpace x y z
      have h1 : 0 ≤ @dist X m.toDist x y := @dist_nonneg X m.toPseudoMetricSpace x y
      have h2 : 0 ≤ @dist X m.toDist y z := @dist_nonneg X m.toPseudoMetricSpace y z
      rcases le_or_gt c (@dist X m.toDist x y) with hxy | hxy
      · calc min (@dist X m.toDist x z) c ≤ c := min_le_right _ _
          _ ≤ min (@dist X m.toDist x y) c + min (@dist X m.toDist y z) c := by
            rw [min_eq_right hxy]
            exact le_add_of_nonneg_right (le_min h2 hc.le)
      · rcases le_or_gt c (@dist X m.toDist y z) with hyz | hyz
        · calc min (@dist X m.toDist x z) c ≤ c := min_le_right _ _
            _ ≤ min (@dist X m.toDist x y) c + min (@dist X m.toDist y z) c := by
              rw [min_eq_right hyz]
              exact le_add_of_nonneg_left (le_min h1 hc.le)
        · rw [min_eq_left hxy.le, min_eq_left hyz.le]
          exact le_trans (min_le_left _ _) htri)
    (fun s => by
      let : MetricSpace X := m
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        refine ⟨min ε c, lt_min hε hc, fun y hy => hball ?_⟩
        simp only [Metric.mem_ball]
        have hlt_c : min (dist x y) c < c := lt_of_lt_of_le hy (min_le_right _ _)
        have hdxy : dist x y < c := by
          by_contra h
          push Not at h
          rw [min_eq_right h] at hlt_c
          exact lt_irrefl _ hlt_c
        rw [min_eq_left hdxy.le] at hy
        rw [dist_comm]
        exact lt_of_lt_of_le hy (min_le_left _ _)
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        refine ⟨ε, hε, fun y hy => hball y ?_⟩
        simp only [Metric.mem_ball] at hy
        rw [dist_comm] at hy
        exact lt_of_le_of_lt (min_le_left _ _) hy)
    (fun x y h => by
      let : MetricSpace X := m
      have hne : dist x y < c := by
        by_contra hge
        push Not at hge
        rw [min_eq_right hge] at h
        exact hc.ne' h
      rw [min_eq_left hne.le] at h
      exact dist_eq_zero.mp h)

lemma truncMetric_dist {X : Type u} (m : MetricSpace X) {c : ℝ} (hc : 0 < c) (x y : X) :
    @dist X (truncMetric m hc).toDist x y = min (@dist X m.toDist x y) c :=
  rfl

lemma truncMetric_hausdorffMeasure {X : Type u} (m : MetricSpace X) {c : ℝ} (hc : 0 < c)
    [MeasurableSpace X] (hb : @BorelSpace X m.toUniformSpace.toTopologicalSpace _)
    (s : ℝ) :
    @Measure.hausdorffMeasure X (truncMetric m hc).toEMetricSpace _ hb s =
      @Measure.hausdorffMeasure X m.toEMetricSpace _ hb s := by
  let m' := truncMetric m hc
  have hed : ∀ x y : X,
      @edist X m'.toEMetricSpace.toEDist x y =
        min (@edist X m.toEMetricSpace.toEDist x y) (ENNReal.ofReal c) := by
    intro x y
    rw [@edist_dist X m'.toPseudoMetricSpace, @edist_dist X m.toPseudoMetricSpace, truncMetric_dist]
    apply le_antisymm
    · exact le_min (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    · rcases le_total (@dist X m.toDist x y) c with h | h
      · rw [min_eq_left h]; exact min_le_left _ _
      · rw [min_eq_right h]; exact min_le_right _ _
  have hediam_eq : ∀ A : Set X,
      @Metric.ediam X m'.toPseudoEMetricSpace A ≤ ENNReal.ofReal (c / 2) ∨
      @Metric.ediam X m.toPseudoEMetricSpace A ≤ ENNReal.ofReal (c / 2) →
      @Metric.ediam X m'.toPseudoEMetricSpace A =
        @Metric.ediam X m.toPseudoEMetricSpace A := by
    intro A hA
    have hc2_lt : ENNReal.ofReal (c / 2) < ENNReal.ofReal c :=
      (ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc)
    have hxy_eq : ∀ x ∈ A, ∀ y ∈ A,
        @edist X m'.toEMetricSpace.toEDist x y = @edist X m.toEMetricSpace.toEDist x y := by
      intro x hx y hy
      rw [hed x y]
      rcases hA with hA' | hA'
      · have h1 : min (@edist X m.toEMetricSpace.toEDist x y) (ENNReal.ofReal c) < ENNReal.ofReal c := by
          rw [← hed x y]
          let : MetricSpace X := m'
          exact lt_of_le_of_lt (Metric.edist_le_ediam_of_mem hx hy) (lt_of_le_of_lt hA' hc2_lt)
        have h2 : @edist X m.toEMetricSpace.toEDist x y < ENNReal.ofReal c := by
          by_contra hge
          push Not at hge
          rw [min_eq_right hge] at h1
          exact lt_irrefl _ h1
        exact min_eq_left h2.le
      · have h2 : @edist X m.toEMetricSpace.toEDist x y < ENNReal.ofReal c := by
          let : MetricSpace X := m
          exact lt_of_le_of_lt (Metric.edist_le_ediam_of_mem hx hy) (lt_of_le_of_lt hA' hc2_lt)
        exact min_eq_left h2.le
    simp only [Metric.ediam]
    refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
    exact hxy_eq x hx y hy
  have hc2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c / 2) :=
    ENNReal.ofReal_pos.mpr (half_pos hc)
  ext A _
  rw [@Measure.hausdorffMeasure_apply X m'.toEMetricSpace _ hb,
      @Measure.hausdorffMeasure_apply X m.toEMetricSpace _ hb]
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    let r' := min r (ENNReal.ofReal (c / 2))
    have hr' : 0 < r' := lt_min hr hc2_pos
    refine le_trans ?_ (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
      ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, @Metric.ediam X m.toPseudoEMetricSpace (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, (@Metric.ediam X m.toPseudoEMetricSpace (t n)) ^ s) r' hr')
    refine le_iInf₂ fun t hAt => le_iInf fun htr => ?_
    have heq : ∀ n, @Metric.ediam X m'.toPseudoEMetricSpace (t n) =
        @Metric.ediam X m.toPseudoEMetricSpace (t n) := fun n =>
      hediam_eq (t n) (Or.inr ((htr n).trans (min_le_right _ _)))
    refine iInf₂_le_of_le t hAt (iInf_le_of_le (fun n => ?_) ?_)
    · rw [heq n]; exact (htr n).trans (min_le_left _ _)
    · exact le_of_eq (tsum_congr fun n => by rw [heq n])
  · refine iSup₂_le fun r hr => ?_
    let r' := min r (ENNReal.ofReal (c / 2))
    have hr' : 0 < r' := lt_min hr hc2_pos
    refine le_trans ?_ (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
      ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, @Metric.ediam X m'.toPseudoEMetricSpace (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, (@Metric.ediam X m'.toPseudoEMetricSpace (t n)) ^ s) r' hr')
    refine le_iInf₂ fun t hAt => le_iInf fun htr => ?_
    have heq : ∀ n, @Metric.ediam X m'.toPseudoEMetricSpace (t n) =
        @Metric.ediam X m.toPseudoEMetricSpace (t n) := fun n =>
      hediam_eq (t n) (Or.inl ((htr n).trans (min_le_right _ _)))
    refine iInf₂_le_of_le t hAt (iInf_le_of_le (fun n => ?_) ?_)
    · rw [← heq n]; exact (htr n).trans (min_le_left _ _)
    · exact le_of_eq (tsum_congr fun n => by rw [heq n])

lemma part3_nonuniqueness {X : Type u} [t : TopologicalSpace X]
    [Nontrivial X] [MeasurableSpace X] [hb : BorelSpace X]
    (s : ℝ) (μ : Measure X) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = t)
    (hμ : @Measure.hausdorffMeasure X m.toEMetricSpace _ (hm.symm ▸ hb) s = μ) :
    ∃ (m' : MetricSpace X) (hm' : m'.toUniformSpace.toTopologicalSpace = t),
      (∃ x y : X, @dist X m.toDist x y ≠ @dist X m'.toDist x y) ∧
      @Measure.hausdorffMeasure X m'.toEMetricSpace _ (hm'.symm ▸ hb) s = μ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let : MetricSpace X := m
  have hdpos : 0 < dist x y := dist_pos.mpr hxy
  have hc : 0 < dist x y / 2 := half_pos hdpos
  refine ⟨truncMetric m hc, hm, ⟨x, y, ?_⟩, ?_⟩
  · rw [truncMetric_dist, min_eq_right (half_le_self hdpos.le)]
    exact ne_of_gt (half_lt_self hdpos)
  · rw [← hμ]
    exact truncMetric_hausdorffMeasure m hc (hm.symm ▸ hb) s

/-! ### Part 2: Forward direction (Szpilrajn's theorem) -/

lemma exists_sphere_hausdorffMeasure_zero_of_succ {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    (hzero : (Measure.hausdorffMeasure ((n + 1 : ℕ) : ℝ) : Measure X) Set.univ = 0)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Set.Ioo (0 : ℝ) ε,
      (Measure.hausdorffMeasure (n : ℝ) : Measure X) (Metric.sphere x r) = 0 := by
  classical
  let f : X → ℝ := fun y => dist x y
  have hf_lip : LipschitzWith 1 f := LipschitzWith.dist_right x
  cases n with
  | zero =>
    have hvol0 : volume (f '' Set.univ) = 0 := by
      have h1 := hf_lip.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one Set.univ
      rw [MeasureTheory.hausdorffMeasure_real] at h1
      simp only [zero_add, Nat.cast_one] at hzero
      simp [hzero] at h1
      simpa [Set.image_univ] using h1
    have hvol_pos : 0 < volume (Set.Ioo (0 : ℝ) ε) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hnot_sub : ¬ Set.Ioo (0 : ℝ) ε ⊆ f '' Set.univ := by
      intro hsub
      have := measure_mono (μ := volume) hsub
      rw [hvol0] at this
      exact (lt_of_lt_of_le hvol_pos this).false
    obtain ⟨r, hr_mem, hr_not⟩ := Set.not_subset.mp hnot_sub
    refine ⟨r, hr_mem, ?_⟩
    have hemp : Metric.sphere x r = ∅ := by
      ext y
      simp only [Metric.mem_sphere, mem_empty_iff_false, iff_false]
      intro hdist
      exact hr_not ⟨y, mem_univ y, by simpa [f, dist_comm] using hdist⟩
    simp [hemp]
  | succ m =>
    set d : ℕ := m + 1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hcover : ∀ k : ℕ, ∃ t : ℕ → Set X,
        Set.univ ⊆ ⋃ i, t i ∧
        (∀ i, Metric.ediam (t i) ≤ (1 : ℝ≥0∞) / (k + 1 : ℕ)) ∧
        (∑' i, (Metric.ediam (t i)) ^ (d + 1)) < (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      have hδ : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (k + 1 : ℕ) :=
        ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)
      have hinf0 : (⨅ (t : ℕ → Set X) (_ : Set.univ ⊆ ⋃ i, t i)
          (_ : ∀ i, Metric.ediam (t i) ≤ (1 : ℝ≥0∞) / (k + 1 : ℕ)),
          ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ ((d + 1 : ℕ) : ℝ)) = 0 := by
        have hle := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
          ⨅ (t : ℕ → Set X) (_ : Set.univ ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ r),
            ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ ((d + 1 : ℕ) : ℝ))
          ((1 : ℝ≥0∞) / (k + 1 : ℕ)) hδ
        have happly := Measure.hausdorffMeasure_apply (X := X) ((d + 1 : ℕ) : ℝ) Set.univ
        rw [hzero] at happly
        exact le_antisymm (hle.trans happly.symm.le) zero_le
      have hpow_pos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ k :=
        ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k
      have hlt : (⨅ (t : ℕ → Set X) (_ : Set.univ ⊆ ⋃ i, t i)
          (_ : ∀ i, Metric.ediam (t i) ≤ (1 : ℝ≥0∞) / (k + 1 : ℕ)),
          ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ ((d + 1 : ℕ) : ℝ)) <
          (2⁻¹ : ℝ≥0∞) ^ k := by
        rwa [hinf0]
      rcases iInf_lt_iff.mp hlt with ⟨t, ht1⟩
      rcases iInf_lt_iff.mp ht1 with ⟨hsub, ht2⟩
      rcases iInf_lt_iff.mp ht2 with ⟨hdiam, hsum⟩
      refine ⟨t, hsub, hdiam, ?_⟩
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hsum
      by_cases hne : (t i).Nonempty
      · simp only [hne, ciSup_pos, ENNReal.rpow_natCast, le_rfl]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp
    choose t ht_sub ht_diam ht_sum using hcover
    let I : ℕ → ℕ → Set ℝ := fun k i =>
      if (t k i).Nonempty then Set.Icc (sInf (f '' t k i)) (sSup (f '' t k i)) else ∅
    have hI_meas : ∀ k i, MeasurableSet (I k i) := by
      intro k i
      dsimp only [I]
      split_ifs
      · exact measurableSet_Icc
      · exact MeasurableSet.empty
    have hI_sub : ∀ k i, f '' t k i ⊆ I k i := by
      intro k i y hy
      rcases hy with ⟨z, hz, rfl⟩
      have hne : (t k i).Nonempty := ⟨z, hz⟩
      dsimp only [I]
      rw [if_pos hne]
      have hfin : Metric.ediam (t k i) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
          (ht_diam k i)
      have hbdd : Bornology.IsBounded (t k i) := Metric.isBounded_iff_ediam_ne_top.mpr hfin
      have hfbdd : Bornology.IsBounded (f '' t k i) := hf_lip.isBounded_image hbdd
      exact ⟨csInf_le hfbdd.bddBelow ⟨z, hz, rfl⟩, le_csSup hfbdd.bddAbove ⟨z, hz, rfl⟩⟩
    have hI_vol : ∀ k i, volume (I k i) ≤ Metric.ediam (t k i) := by
      intro k i
      dsimp only [I]
      split_ifs with hne
      · rw [Real.volume_Icc]
        have hfin : Metric.ediam (t k i) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
            (ht_diam k i)
        have hbdd : Bornology.IsBounded (t k i) := Metric.isBounded_iff_ediam_ne_top.mpr hfin
        have hfbdd : Bornology.IsBounded (f '' t k i) := hf_lip.isBounded_image hbdd
        have hfne : (f '' t k i).Nonempty := hne.image f
        have hdiff : sSup (f '' t k i) - sInf (f '' t k i) ≤ Metric.diam (t k i) := by
          rw [sub_le_iff_le_add]
          refine csSup_le hfne ?_
          rintro _ ⟨y, hy, rfl⟩
          rw [← sub_le_iff_le_add']
          refine le_csInf hfne ?_
          rintro _ ⟨z, hz, rfl⟩
          have h1 : f y - f z ≤ dist (f y) (f z) := by
            rw [Real.dist_eq]; exact le_abs_self _
          have h2 : dist (f y) (f z) ≤ dist y z := by
            simpa using hf_lip.dist_le_mul y z
          have h3 : dist y z ≤ Metric.diam (t k i) := Metric.dist_le_diam_of_mem hbdd hy hz
          linarith
        calc ENNReal.ofReal (sSup (f '' t k i) - sInf (f '' t k i))
            ≤ ENNReal.ofReal (Metric.diam (t k i)) := ENNReal.ofReal_le_ofReal hdiff
          _ = Metric.ediam (t k i) := by
            rw [Metric.diam, ENNReal.ofReal_toReal hfin]
      · simp
    let g : ℕ → ℝ → ℝ≥0∞ := fun k r =>
      ∑' i, (I k i).indicator (fun _ => (Metric.ediam (t k i)) ^ d) r
    have hg_meas : ∀ k, Measurable (g k) := fun k =>
      Measurable.tsum fun i => measurable_const.indicator (hI_meas k i)
    have hg_int : ∀ k, ∫⁻ r, g k r ∂volume < (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      calc ∫⁻ r, g k r ∂volume
          = ∑' i, ∫⁻ r, (I k i).indicator (fun _ => (Metric.ediam (t k i)) ^ d) r ∂volume :=
            lintegral_tsum fun i => (measurable_const.indicator (hI_meas k i)).aemeasurable
        _ = ∑' i, (Metric.ediam (t k i)) ^ d * volume (I k i) := by
            congr 1; ext i
            rw [lintegral_indicator (hI_meas k i), setLIntegral_const]
        _ ≤ ∑' i, (Metric.ediam (t k i)) ^ d * Metric.ediam (t k i) :=
            ENNReal.tsum_le_tsum fun i => by gcongr; exact hI_vol k i
        _ = ∑' i, (Metric.ediam (t k i)) ^ (d + 1) := by
            congr 1; ext i; rw [← pow_succ]
        _ < (2⁻¹ : ℝ≥0∞) ^ k := ht_sum k
    let G : ℝ → ℝ≥0∞ := fun r => ∑' k, g k r
    have hG_int : ∫⁻ r, G r ∂volume ≠ ⊤ := by
      rw [lintegral_tsum fun k => (hg_meas k).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hg_int k).le)
      rw [ENNReal.tsum_geometric]
      have hne : (1 : ℝ≥0∞) - 2⁻¹ ≠ 0 := by
        intro h
        have := tsub_eq_zero_iff_le.mp h
        norm_num at this
      exact ENNReal.inv_ne_top.mpr hne
    have hG_ae : ∀ᵐ r ∂volume, G r < ⊤ := ae_lt_top (Measurable.tsum hg_meas) hG_int
    have hvol_pos : 0 < volume (Set.Ioo (0 : ℝ) ε) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hnot_sub : ¬ Set.Ioo (0 : ℝ) ε ⊆ {r | G r = ⊤} := by
      intro hsub
      have h0 : volume {r | G r = ⊤} = 0 := by
        rw [ae_iff] at hG_ae
        convert hG_ae using 2
        ext r; simp [lt_top_iff_ne_top]
      have := measure_mono (μ := volume) hsub
      rw [h0] at this
      exact (lt_of_lt_of_le hvol_pos this).false
    obtain ⟨r, hr_mem, hr_fin⟩ := Set.not_subset.mp hnot_sub
    have hG_ne_top : (∑' k, g k r) ≠ ⊤ := hr_fin
    have hg_tendsto : Tendsto (fun k => g k r) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hG_ne_top
    refine ⟨r, hr_mem, le_antisymm ?_ zero_le⟩
    let u : ℕ → ℕ → Set X := fun k i => if r ∈ I k i then t k i else ∅
    have hr_tendsto : Tendsto (fun k : ℕ => (1 : ℝ≥0∞) / (k + 1 : ℕ)) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, one_div] using h
    have hu_diam : ∀ᶠ k in atTop, ∀ i, Metric.ediam (u k i) ≤ (1 : ℝ≥0∞) / (k + 1 : ℕ) := by
      refine Eventually.of_forall fun k i => ?_
      dsimp only [u]
      split_ifs
      · exact ht_diam k i
      · simp
    have hu_sub : ∀ᶠ k in atTop, Metric.sphere x r ⊆ ⋃ i, u k i := by
      refine Eventually.of_forall fun k y hy => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ht_sub k (mem_univ y))
      refine mem_iUnion.mpr ⟨i, ?_⟩
      have hry : r ∈ I k i := by
        apply hI_sub k i
        refine ⟨y, hi, ?_⟩
        simpa [f, Metric.mem_sphere, dist_comm] using hy
      dsimp only [u]
      rw [if_pos hry]
      exact hi
    have hle := Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) (Metric.sphere x r)
      (fun k : ℕ => (1 : ℝ≥0∞) / (k + 1 : ℕ)) hr_tendsto u hu_diam hu_sub
    have hsum_le : ∀ k, (∑' i, (Metric.ediam (u k i)) ^ (d : ℝ)) ≤ g k r := by
      intro k
      refine ENNReal.tsum_le_tsum fun i => ?_
      dsimp only [u]
      split_ifs with hri
      · rw [Set.indicator_of_mem hri, ENNReal.rpow_natCast]
      · rw [Set.indicator_of_notMem hri, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hd_pos]
    calc Measure.hausdorffMeasure (d : ℝ) (Metric.sphere x r)
        ≤ liminf (fun k => ∑' i, (Metric.ediam (u k i)) ^ (d : ℝ)) atTop := hle
      _ ≤ liminf (fun k => g k r) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum_le) (by isBoundedDefault) (by isBoundedDefault)
      _ = 0 := hg_tendsto.liminf_eq

lemma hasSmallInductiveDimensionLT_of_hausdorffMeasure_eq_zero :
    ∀ (n : ℕ) {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
      (Measure.hausdorffMeasure (n : ℝ) : Measure X) Set.univ = 0 →
      HasSmallInductiveDimensionLT X n := by
  intro n
  induction n with
  | zero =>
    intro X _ _ _ hzero
    rw [hasSmallInductiveDimensionLT_zero_iff]
    refine ⟨fun x => ?_⟩
    have h1 : (1 : ℝ≥0∞) ≤ (Measure.hausdorffMeasure (0 : ℝ) : Measure X) Set.univ := by
      calc (1 : ℝ≥0∞) = Measure.hausdorffMeasure (0 : ℝ) ({x} : Set X) :=
            (Measure.hausdorffMeasure_zero_singleton x).symm
        _ ≤ Measure.hausdorffMeasure (0 : ℝ) Set.univ := measure_mono (subset_univ _)
    simp only [Nat.cast_zero] at hzero
    rw [hzero] at h1
    exact not_le_of_gt zero_lt_one h1
  | succ n ih =>
    intro X _ _ _ hzero
    let B : Set (Set X) :=
      {U | ∃ (x : X) (r : ℝ), 0 < r ∧ U = Metric.ball x r ∧
        (Measure.hausdorffMeasure (n : ℝ) : Measure X) (frontier U) = 0}
    have hB : IsTopologicalBasis B := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro U ⟨x, r, _, rfl, _⟩
        exact Metric.isOpen_ball
      · intro x O hxO hO
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hxO
        obtain ⟨r, ⟨hr0, hrε⟩, hsph⟩ :=
          exists_sphere_hausdorffMeasure_zero_of_succ hzero x hε
        refine ⟨Metric.ball x r, ⟨x, r, hr0, rfl, ?_⟩, Metric.mem_ball_self hr0,
          (Metric.ball_subset_ball hrε.le).trans hball⟩
        exact measure_mono_null (frontier_ball_subset_sphere) hsph
    refine HasSmallInductiveDimensionLT.succ n B hB ?_
    rintro U ⟨x, r, _, rfl, hfr⟩
    have hsub_zero : (Measure.hausdorffMeasure (n : ℝ) : Measure (frontier (Metric.ball x r)))
        Set.univ = 0 := by
      have hiso : Isometry (Subtype.val : frontier (Metric.ball x r) → X) := isometry_subtype_coe
      have himg := hiso.hausdorffMeasure_image (d := (n : ℝ)) (Or.inl (Nat.cast_nonneg n)) Set.univ
      rw [Subtype.coe_image_univ] at himg
      rw [← himg, hfr]
    exact ih hsub_zero

lemma forward_pos {X : Type u} [t : TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [hb : BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (h : ∃ s : ℝ, 0 < s ∧ OMA.S_mo_13538.IsCompatibleHausdorffMeasure s μ) :
    smallInductiveDimension X < ⊤ ∧ NullSingletonClass μ := by
  rcases h with ⟨s, hs, m, hm, hμ⟩
  have hb' : @BorelSpace X m.toUniformSpace.toTopologicalSpace _ := hm.symm ▸ hb
  constructor
  · let n : ℕ := Nat.floor s + 1
    have hsn : s < (n : ℝ) := by
      dsimp only [n]; push_cast; exact Nat.lt_floor_add_one s
    have hfin : @Measure.hausdorffMeasure X m.toEMetricSpace _ hb' s Set.univ ≠ ⊤ := by
      rw [hμ]; exact measure_ne_top μ Set.univ
    have hzero : @Measure.hausdorffMeasure X m.toEMetricSpace _ hb' (n : ℝ) Set.univ = 0 := by
      rcases @Measure.hausdorffMeasure_zero_or_top X m.toEMetricSpace _ hb' s (n : ℝ) hsn Set.univ
        with h0 | htop
      · exact h0
      · exact (hfin htop).elim
    have hlt_m : @HasSmallInductiveDimensionLT X m.toUniformSpace.toTopologicalSpace n :=
      @hasSmallInductiveDimensionLT_of_hausdorffMeasure_eq_zero n X m _ hb' hzero
    have hlt : HasSmallInductiveDimensionLT X n := hm ▸ hlt_m
    have h1 : smallInductiveDimension X < (n : WithBot ℕ∞) := smallInductiveDimension_lt X n
    exact lt_of_lt_of_le h1 le_top
  · rw [← hμ]
    exact @Measure.nullSingletonClass_hausdorff X m.toEMetricSpace _ hb' s hs

/-! ### Part 3: Covering dimension and Menger-Nöbeling embedding -/

/-- Amalgamated finite covering dimension `≤ n`: every finite open cover `U : Fin m → Set X` has an
open refinement `V : Fin m → Set X` with `V i ⊆ U i` and order `≤ n + 1`. -/
def HasCovDimLE (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Set X),
    (∀ i, IsOpen (U i)) → (⋃ i, U i = Set.univ) →
    ∃ V : Fin m → Set X,
      (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i = Set.univ) ∧
      (∀ (x : X) (S : Finset (Fin m)), (∀ i ∈ S, x ∈ V i) → S.card ≤ n + 1)

lemma hasCovDimLE_of_closed_subset {X : Type u} [TopologicalSpace X] {n : ℕ}
    (hX : HasCovDimLE X n) {A : Set X} (hA : IsClosed A) :
    HasCovDimLE A n := by
  intro m UA hUA_open hUA_cov
  have hopen : ∀ i : Fin m, ∃ U : Set X, IsOpen U ∧ (Subtype.val ⁻¹' U : Set A) = UA i :=
    fun i => isOpen_induced_iff.mp (hUA_open i)
  choose U hU_open hU_eq using hopen
  let U' : Fin (m + 1) → Set X := Fin.snoc U Aᶜ
  have hU'_open : ∀ j : Fin (m + 1), IsOpen (U' j) := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [U'] using hA.isOpen_compl
    · intro i; simpa [U'] using hU_open i
  have hU'_cov : ⋃ j, U' j = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ∈ A
    · have : (⟨x, hx⟩ : A) ∈ ⋃ i, UA i := by rw [hUA_cov]; exact mem_univ _
      rcases mem_iUnion.mp this with ⟨i, hi⟩
      refine ⟨i.castSucc, ?_⟩
      simpa [U', ← hU_eq i] using hi
    · exact ⟨Fin.last m, by simpa [U'] using hx⟩
  obtain ⟨V', hV'_open, hV'_sub, hV'_cov, hV'_ord⟩ := hX (m + 1) U' hU'_open hU'_cov
  refine ⟨fun i => Subtype.val ⁻¹' (V' i.castSucc), ?_, ?_, ?_, ?_⟩
  · intro i; exact (hV'_open i.castSucc).preimage continuous_subtype_val
  · intro i x hx
    rw [← hU_eq i]
    have hsub : V' i.castSucc ⊆ U i := by simpa [U'] using hV'_sub i.castSucc
    exact hsub hx
  · ext ⟨x, hx⟩
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    have : x ∈ ⋃ j, V' j := by rw [hV'_cov]; exact mem_univ _
    rcases mem_iUnion.mp this with ⟨j, hj⟩
    refine Fin.lastCases ?_ (fun i hi => ⟨i, hi⟩) j hj
    intro hlast
    have : x ∈ Aᶜ := by simpa [U'] using hV'_sub (Fin.last m) hlast
    exact (this hx).elim
  · intro ⟨x, hx⟩ S hS
    calc S.card = (S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩).card := (Finset.card_map _).symm
      _ ≤ n + 1 := hV'_ord x (S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) (by
          intro j hj
          rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
          exact hS i hi)

/-- Shrinking lemma on compact Hausdorff (hence normal) spaces. -/
lemma shrinking_lemma_fin {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {m : ℕ} (V : Fin m → Set X) (hV_open : ∀ i, IsOpen (V i)) (hV_cov : ⋃ i, V i = Set.univ) :
    ∃ K : Fin m → Set X,
      (∀ i, IsClosed (K i)) ∧ (∀ i, K i ⊆ V i) ∧ (⋃ i, K i = Set.univ) := by
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ W : Fin m → Set X,
        (∀ i : Fin m, IsOpen (W i)) ∧
        (∀ i : Fin m, i.1 < k → closure (W i) ⊆ V i) ∧
        (∀ i : Fin m, W i ⊆ V i) ∧
        (⋃ i, W i = Set.univ) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨V, hV_open, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ => Subset.rfl, hV_cov⟩
    | succ k ih =>
      obtain ⟨W, hW_open, hW_cl, hW_sub, hW_cov⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩
      let rest : Set X := ⋃ (i : Fin m) (_ : i ≠ idx), W i
      have hrest_open : IsOpen rest := isOpen_iUnion fun i => isOpen_iUnion fun _ => hW_open i
      have hC_sub : restᶜ ⊆ W idx := by
        intro x hx
        have : x ∈ ⋃ i, W i := by rw [hW_cov]; exact mem_univ x
        rcases mem_iUnion.mp this with ⟨i, hi⟩
        by_cases hix : i = idx
        · rwa [← hix]
        · exact (hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hix, hi⟩⟩)).elim
      obtain ⟨O, hO_open, hC_O, hO_cl⟩ := normal_exists_closure_subset hrest_open.isClosed_compl
        (hW_open idx) hC_sub
      let W' : Fin m → Set X := Function.update W idx O
      refine ⟨W', ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hix : i = idx
        · subst hix; simpa [W'] using hO_open
        · simpa [W', hix] using hW_open i
      · intro i hi
        by_cases hix : i = idx
        · subst hix
          simpa [W'] using hO_cl.trans (hW_sub idx)
        · have hik : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => hix (Fin.ext h))
          simpa [W', hix] using hW_cl i hik
      · intro i
        by_cases hix : i = idx
        · subst hix
          simpa [W'] using subset_closure.trans (hO_cl.trans (hW_sub idx))
        · simpa [W', hix] using hW_sub i
      · ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hx : x ∈ rest
        · rcases mem_iUnion.mp hx with ⟨i, hi⟩
          rcases mem_iUnion.mp hi with ⟨hix, hxi⟩
          exact ⟨i, by simpa [W', hix] using hxi⟩
        · exact ⟨idx, by simpa [W'] using hC_O hx⟩
  obtain ⟨W, _, hW_cl, _, hW_cov⟩ := hstep m le_rfl
  refine ⟨fun i => closure (W i), fun _ => isClosed_closure, fun i => hW_cl i i.2, ?_⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have : x ∈ ⋃ i, W i := by rw [hW_cov]; exact mem_univ x
  rcases mem_iUnion.mp this with ⟨i, hi⟩
  exact ⟨i, subset_closure hi⟩

/-- Kuratowski fattening lemma: closed sets of order `≤ n + 1` inside open sets can be fattened to
open sets of the same order `≤ n + 1` on a compact metric space. -/
lemma fattening_lemma {X : Type u} [MetricSpace X] [CompactSpace X]
    {m n : ℕ} (U K : Fin m → Set X)
    (hU_open : ∀ i, IsOpen (U i)) (hK_cl : ∀ i, IsClosed (K i))
    (hKU : ∀ i, K i ⊆ U i)
    (hord : ∀ (x : X) (S : Finset (Fin m)), (∀ i ∈ S, x ∈ K i) → S.card ≤ n + 1) :
    ∃ V : Fin m → Set X,
      (∀ i, IsOpen (V i)) ∧ (∀ i, K i ⊆ V i) ∧ (∀ i, V i ⊆ U i) ∧
      (∀ (x : X) (S : Finset (Fin m)), (∀ i ∈ S, x ∈ V i) → S.card ≤ n + 1) := by
  classical
  by_cases hX : IsEmpty X
  · refine ⟨fun _ => ∅, fun _ => isOpen_empty, fun i x hx => (hX.false x).elim,
      fun _ => empty_subset _, fun x => (hX.false x).elim⟩
  have : Nonempty X := not_isEmpty_iff.mp hX
  have hε_sub : ∀ i : Fin m, ∃ ε : ℝ, 0 < ε ∧ Metric.thickening ε (K i) ⊆ U i := by
    intro i
    by_cases hne : (K i).Nonempty
    · have hK_cpt : IsCompact (K i) := (hK_cl i).isCompact
      exact hK_cpt.exists_thickening_subset_open (hU_open i) (hKU i)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨1, zero_lt_one, by simp⟩
  choose ε_sub hε_sub_pos hε_sub_ok using hε_sub
  let Bad := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = n + 2)
  have hδ_bad : ∀ S ∈ Bad, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : X, (∀ i ∈ S, (K i).Nonempty) → ∃ i ∈ S, δ ≤ Metric.infDist x (K i) := by
    intro S hS
    have hScard : S.card = n + 2 := (Finset.mem_filter.mp hS).2
    by_cases hall : ∀ i ∈ S, (K i).Nonempty
    · let f : X → ℝ := fun x => ∑ i ∈ S, Metric.infDist x (K i)
      have hf_cont : Continuous f :=
        continuous_finsetSum S fun i _ => Metric.continuous_infDist_pt (K i)
      have hf_pos : ∀ x : X, 0 < f x := by
        intro x
        have hnotall : ¬ ∀ i ∈ S, x ∈ K i := by
          intro hmem
          have hle := hord x S hmem
          omega
        push Not at hnotall
        obtain ⟨i₀, hi₀S, hi₀not⟩ := hnotall
        have hpos₀ : 0 < Metric.infDist x (K i₀) :=
          ((hK_cl i₀).notMem_iff_infDist_pos (hall i₀ hi₀S)).mp hi₀not
        exact lt_of_lt_of_le hpos₀
          (Finset.single_le_sum (fun i _ => Metric.infDist_nonneg) hi₀S)
      obtain ⟨x₀, _, hx₀min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
      have hm_pos : 0 < f x₀ := hf_pos x₀
      refine ⟨f x₀ / (n + 2 : ℝ), div_pos hm_pos (by positivity), fun x _ => ?_⟩
      by_contra hlt
      push Not at hlt
      have hsum_lt : f x < f x₀ := by
        calc f x = ∑ i ∈ S, Metric.infDist x (K i) := rfl
          _ < ∑ _i ∈ S, f x₀ / (n + 2 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty ?_ (fun i hi => hlt i hi)
            exact Finset.card_pos.mp (by omega)
          _ = (S.card : ℝ) * (f x₀ / (n + 2 : ℝ)) := by simp
          _ = f x₀ := by rw [hScard]; push_cast; field_simp
      exact not_lt_of_ge (hx₀min (mem_univ x)) hsum_lt
    · exact ⟨1, zero_lt_one, fun _ h => (hall h).elim⟩
  let δ_fn : Finset (Fin m) → ℝ := fun S =>
    if hS : S ∈ Bad then (hδ_bad S hS).choose else 1
  have hδ_fn_pos : ∀ S, 0 < δ_fn S := by
    intro S
    dsimp only [δ_fn]
    split_ifs with hS
    · exact (hδ_bad S hS).choose_spec.1
    · exact zero_lt_one
  let vals : Finset ℝ := ({1} : Finset ℝ) ∪ Finset.univ.image ε_sub ∪ Bad.image δ_fn
  have hvals_ne : vals.Nonempty := ⟨1, by simp [vals]⟩
  let ε : ℝ := vals.min' hvals_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro y hy
    simp only [vals, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hy
    rcases hy with (rfl | ⟨i, _, rfl⟩) | ⟨S, _, rfl⟩
    · exact zero_lt_one
    · exact hε_sub_pos i
    · exact hδ_fn_pos S
  have hε_le_sub : ∀ i, ε ≤ ε_sub i := fun i =>
    Finset.min'_le vals _ (by simp [vals])
  have hε_le_bad : ∀ S ∈ Bad, ε ≤ δ_fn S := fun S hS =>
    Finset.min'_le vals _ (Finset.mem_union_right _ (Finset.mem_image_of_mem δ_fn hS))
  let V : Fin m → Set X := fun i => if (K i).Nonempty then Metric.thickening ε (K i) else ∅
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [V]
    split_ifs
    · exact Metric.isOpen_thickening
    · exact isOpen_empty
  · intro i x hx
    dsimp only [V]
    rw [if_pos ⟨x, hx⟩]
    exact Metric.self_subset_thickening hε_pos (K i) hx
  · intro i
    dsimp only [V]
    split_ifs
    · exact (Metric.thickening_mono (hε_le_sub i) (K i)).trans (hε_sub_ok i)
    · exact empty_subset _
  · intro x S hSmem
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
    have hTBad : T ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTcard⟩
    have hTmem : ∀ i ∈ T, x ∈ V i := fun i hi => hSmem i (hTsub hi)
    have hTne : ∀ i ∈ T, (K i).Nonempty := by
      intro i hi
      have hxV := hTmem i hi
      dsimp only [V] at hxV
      split_ifs at hxV with hne
      · exact hne
      · exact (notMem_empty x hxV).elim
    obtain ⟨i, hiT, hge⟩ := (hδ_bad T hTBad).choose_spec.2 x hTne
    have hε_le : ε ≤ (hδ_bad T hTBad).choose := by
      have := hε_le_bad T hTBad
      simpa [δ_fn, hTBad] using this
    have hxV := hTmem i hiT
    dsimp only [V] at hxV
    rw [if_pos (hTne i hiT), Metric.mem_thickening_iff_infDist_lt (hTne i hiT)] at hxV
    linarith

/-- Extending a finite open refinement on a closed subset `A ⊆ X` to open sets in `X` of the same
order `≤ n + 1`. -/
lemma extend_covDim_from_closed {X : Type u} [MetricSpace X] [CompactSpace X]
    {A : Set X} (hA : IsClosed A) {m n : ℕ} (hAdim : HasCovDimLE A n)
    (U : Fin m → Set X) (hU_open : ∀ i, IsOpen (U i)) (hU_cov : A ⊆ ⋃ i, U i) :
    ∃ V : Fin m → Set X,
      (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (A ⊆ ⋃ i, V i) ∧
      (∀ (x : X) (S : Finset (Fin m)), (∀ i ∈ S, x ∈ V i) → S.card ≤ n + 1) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let UA : Fin m → Set A := fun i => Subtype.val ⁻¹' (U i)
  have hUA_open : ∀ i, IsOpen (UA i) := fun i => (hU_open i).preimage continuous_subtype_val
  have hUA_cov : ⋃ i, UA i = Set.univ := by
    ext ⟨x, hx⟩
    simp only [UA, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hU_cov hx)
  obtain ⟨VA, hVA_open, hVA_sub, hVA_cov, hVA_ord⟩ := hAdim m UA hUA_open hUA_cov
  obtain ⟨KA, hKA_cl, hKA_sub, hKA_cov⟩ := shrinking_lemma_fin VA hVA_open hVA_cov
  let K : Fin m → Set X := fun i => Subtype.val '' (KA i)
  have hK_cl : ∀ i, IsClosed (K i) := fun i =>
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hKA_cl i)
  have hKU : ∀ i, K i ⊆ U i := by
    rintro i _ ⟨⟨x, hxA⟩, hxKA, rfl⟩
    exact hVA_sub i (hKA_sub i hxKA)
  have hK_ord : ∀ (x : X) (S : Finset (Fin m)), (∀ i ∈ S, x ∈ K i) → S.card ≤ n + 1 := by
    intro x S hS
    by_cases hxA : x ∈ A
    · refine hVA_ord ⟨x, hxA⟩ S fun i hi => ?_
      rcases hS i hi with ⟨⟨y, hyA⟩, hyKA, hyx⟩
      have : (⟨y, hyA⟩ : A) = ⟨x, hxA⟩ := Subtype.ext hyx
      rw [← this]
      exact hKA_sub i hyKA
    · by_cases hSne : S.Nonempty
      · obtain ⟨i, hi⟩ := hSne
        rcases hS i hi with ⟨⟨y, hyA⟩, _, rfl⟩
        exact (hxA hyA).elim
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  obtain ⟨V, hV_open, hKV, hVU, hV_ord⟩ := fattening_lemma U K hU_open hK_cl hKU hK_ord
  refine ⟨V, hV_open, hVU, ?_, hV_ord⟩
  intro x hxA
  have : (⟨x, hxA⟩ : A) ∈ ⋃ i, KA i := by rw [hKA_cov]; exact mem_univ _
  rcases mem_iUnion.mp this with ⟨i, hi⟩
  exact mem_iUnion.mpr ⟨i, hKV i ⟨⟨x, hxA⟩, hi, rfl⟩⟩

/-- Finite closed sum theorem for covering dimension on a compact metric space. -/
lemma hasCovDimLE_union_closed {X : Type u} [MetricSpace X] [CompactSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {n : ℕ}
    (hAdim : HasCovDimLE A n) (hBdim : HasCovDimLE B n)
    (hAB : A ∪ B = Set.univ) :
    HasCovDimLE X n := by
  intro m U hU_open hU_cov
  obtain ⟨V, hV_open, hVU, hAV, hV_ord⟩ :=
    extend_covDim_from_closed hA hAdim U hU_open (hU_cov ▸ subset_univ A)
  obtain ⟨O, hO_open, hAO, hO_cl⟩ :=
    normal_exists_closure_subset hA (isOpen_iUnion hV_open) hAV
  let U' : Fin m → Set X := fun i => V i ∪ (U i \ closure O)
  have hU'_open : ∀ i, IsOpen (U' i) := fun i =>
    (hV_open i).union ((hU_open i).sdiff isClosed_closure)
  have hU'_cov : B ⊆ ⋃ i, U' i := by
    intro x _
    by_cases hxO : x ∈ closure O
    · rcases mem_iUnion.mp (hO_cl hxO) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
    · have : x ∈ ⋃ i, U i := by rw [hU_cov]; exact mem_univ x
      rcases mem_iUnion.mp this with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i, Or.inr ⟨hi, hxO⟩⟩
  obtain ⟨H, hH_open, hHU', hBH, hH_ord⟩ :=
    extend_covDim_from_closed hB hBdim U' hU'_open hU'_cov
  let Z : Fin m → Set X := fun i => (V i ∩ O) ∪ H i
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · intro i; exact ((hV_open i).inter hO_open).union (hH_open i)
  · intro i
    refine union_subset (inter_subset_left.trans (hVU i)) ((hHU' i).trans ?_)
    exact union_subset (hVU i) sdiff_subset
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hxAB : x ∈ A ∪ B := by rw [hAB]; exact mem_univ x
    rcases hxAB with hxA | hxB
    · rcases mem_iUnion.mp (hAV hxA) with ⟨i, hi⟩
      exact ⟨i, Or.inl ⟨hi, hAO hxA⟩⟩
    · rcases mem_iUnion.mp (hBH hxB) with ⟨i, hi⟩
      exact ⟨i, Or.inr hi⟩
  · intro x S hS
    by_cases hxO : x ∈ O
    · refine hV_ord x S fun i hi => ?_
      rcases hS i hi with ⟨hV, _⟩ | hH
      · exact hV
      · rcases hHU' i hH with hV | ⟨_, hnotO⟩
        · exact hV
        · exact (hnotO (subset_closure hxO)).elim
    · refine hH_ord x S fun i hi => ?_
      rcases hS i hi with ⟨_, hO⟩ | hH
      · exact (hxO hO).elim
      · exact hH

/-- Finite closed sum theorem for a finite indexed family of closed subsets of a compact metric space. -/
lemma hasCovDimLE_biUnion_finset {X : Type u} [MetricSpace X] [CompactSpace X]
    {ι : Type*} (s : Finset ι) (F : ι → Set X) (n : ℕ)
    (hF_cl : ∀ j ∈ s, IsClosed (F j))
    (hF_dim : ∀ j ∈ s, HasCovDimLE (F j) n) :
    HasCovDimLE (⋃ j ∈ s, F j : Set X) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m U _ _
    refine ⟨fun _ => ∅, fun _ => isOpen_empty, fun _ => empty_subset _, ?_, ?_⟩
    · ext ⟨x, hx⟩; simp at hx
    · intro ⟨x, hx⟩; simp at hx
  | insert a s ha ih =>
    have hUcl : IsClosed (⋃ j ∈ insert a s, F j) :=
      isClosed_biUnion_finset fun j hj => hF_cl j hj
    have : CompactSpace (⋃ j ∈ insert a s, F j : Set X) :=
      isCompact_iff_compactSpace.mp hUcl.isCompact
    let Y := (⋃ j ∈ insert a s, F j : Set X)
    let A : Set Y := Subtype.val ⁻¹' (F a)
    let B : Set Y := Subtype.val ⁻¹' (⋃ j ∈ s, F j)
    have hA_cl : IsClosed A := (hF_cl a (Finset.mem_insert_self a s)).preimage continuous_subtype_val
    have hB_cl : IsClosed B :=
      (isClosed_biUnion_finset fun j hj => hF_cl j (Finset.mem_insert_of_mem hj)).preimage
        continuous_subtype_val
    have hAB : A ∪ B = Set.univ := by
      ext ⟨x, hx⟩
      simp only [A, B, mem_union, mem_preimage, mem_univ, iff_true]
      rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact Or.inl hxj
      · exact Or.inr (mem_biUnion hjs hxj)
    have eA : A ≃ₜ F a :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, mem_biUnion (Finset.mem_insert_self a s) x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk
          fun x => mem_biUnion (Finset.mem_insert_self a s) x.2).subtype_mk _ }
    have eB : B ≃ₜ (⋃ j ∈ s, F j : Set X) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, by
            rcases mem_iUnion₂.mp x.2 with ⟨j, hj, hxj⟩
            exact mem_biUnion (Finset.mem_insert_of_mem hj) hxj⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk fun x => by
          rcases mem_iUnion₂.mp x.2 with ⟨j, hj, hxj⟩
          exact mem_biUnion (Finset.mem_insert_of_mem hj) hxj).subtype_mk _ }
    have hdim_homeo : ∀ {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q],
        (P ≃ₜ Q) → HasCovDimLE Q n → HasCovDimLE P n := by
      intro P Q _ _ e hQ m U hU_open hU_cov
      obtain ⟨V, hV_open, hVU, hV_cov, hV_ord⟩ := hQ m (fun i => e.symm ⁻¹' U i)
        (fun i => (hU_open i).preimage e.symm.continuous)
        (by ext y; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
            have : e.symm y ∈ ⋃ i, U i := by rw [hU_cov]; exact mem_univ _
            exact mem_iUnion.mp this)
      refine ⟨fun i => e ⁻¹' V i, fun i => (hV_open i).preimage e.continuous, ?_, ?_, ?_⟩
      · intro i x hx; simpa using hVU i hx
      · ext x; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
        have : e x ∈ ⋃ i, V i := by rw [hV_cov]; exact mem_univ _
        exact mem_iUnion.mp this
      · intro x; exact hV_ord (e x)
    have hAdim : HasCovDimLE A n := hdim_homeo eA (hF_dim a (Finset.mem_insert_self a s))
    have hBdim : HasCovDimLE B n := hdim_homeo eB (ih (fun j hj => hF_cl j (Finset.mem_insert_of_mem hj))
      (fun j hj => hF_dim j (Finset.mem_insert_of_mem hj)))
    exact hasCovDimLE_union_closed hA_cl hB_cl hAdim hBdim hAB

/-- On a compact metric space, `HasSmallInductiveDimensionLT X (n + 1)` implies `HasCovDimLE X n`. -/
lemma hasCovDimLE_of_hasSmallInductiveDimensionLT :
    ∀ (n : ℕ) {X : Type u} [MetricSpace X] [CompactSpace X],
      HasSmallInductiveDimensionLT X (n + 1) → HasCovDimLE X n := by
  intro n
  induction n with
  | zero =>
    intro X _ _ hdim m U hU_open hU_cov
    rw [hasSmallInductiveDimensionLT_one_iff] at hdim
    have hpt : ∀ x : X, ∃ (i : Fin m) (C : Set X), IsClopen C ∧ x ∈ C ∧ C ⊆ U i := by
      intro x
      have : x ∈ ⋃ i, U i := by rw [hU_cov]; exact mem_univ x
      rcases mem_iUnion.mp this with ⟨i, hi⟩
      obtain ⟨C, hC_clopen, hxC, hCU⟩ := hdim.mem_nhds_iff.mp ((hU_open i).mem_nhds hi)
      exact ⟨i, C, hC_clopen, hxC, hCU⟩
    choose idx C hC_clopen hxC hCU using hpt
    obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover C (fun x => (hC_clopen x).isOpen)
      (fun x _ => mem_iUnion.mpr ⟨x, hxC x⟩)
    let W : Fin m → Set X := fun i => ⋃ (x ∈ t) (_ : idx x = i), C x
    have hW_clopen : ∀ i, IsClopen (W i) := fun i =>
      isClopen_biUnion_finset fun x _ => isClopen_iUnion_of_finite fun _ => hC_clopen x
    have hWU : ∀ i, W i ⊆ U i := by
      intro i y hy
      rcases mem_iUnion₂.mp hy with ⟨x, _, hy'⟩
      rcases mem_iUnion.mp hy' with ⟨hxi, hyC⟩
      rw [← hxi]; exact hCU x hyC
    have hW_cov : ⋃ i, W i = Set.univ := by
      ext y; simp only [mem_iUnion, mem_univ, iff_true]
      rcases mem_iUnion₂.mp (ht_cov (mem_univ y)) with ⟨x, hxt, hyx⟩
      exact ⟨idx x, mem_biUnion hxt (mem_iUnion.mpr ⟨rfl, hyx⟩)⟩
    let V : Fin m → Set X := fun i => W i \ ⋃ (j : Fin m) (_ : j.1 < i.1), W j
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · intro i
      refine (hW_clopen i).isOpen.sdiff ?_
      exact isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (hW_clopen j).isClosed
    · intro i; exact sdiff_subset.trans (hWU i)
    · ext y; simp only [mem_iUnion, mem_univ, iff_true]
      have hex : ∃ k : ℕ, ∃ hk : k < m, y ∈ W ⟨k, hk⟩ := by
        have : y ∈ ⋃ i, W i := by rw [hW_cov]; exact mem_univ y
        rcases mem_iUnion.mp this with ⟨i, hi⟩
        exact ⟨i.1, i.2, hi⟩
      classical
      let k := Nat.find hex
      obtain ⟨hk, hyk⟩ := Nat.find_spec hex
      refine ⟨⟨k, hk⟩, hyk, ?_⟩
      intro hprev
      rcases mem_iUnion₂.mp hprev with ⟨j, hjk, hyj⟩
      exact Nat.find_min hex hjk ⟨j.2, hyj⟩
    · intro x S hS
      refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      have hxi := hS i hi
      have hxj := hS j hj
      dsimp only [V] at hxi hxj
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact (hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)).elim
      · exact Fin.ext heq
      · exact (hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)).elim
  | succ n ih =>
    intro X _ _ hdim m U hU_open hU_cov
    cases hdim with
    | succ _ B hB hB_fr =>
      have hpt : ∀ x : X, ∃ (i : Fin m) (O : Set X),
          O ∈ B ∧ x ∈ O ∧ closure O ⊆ U i := by
        intro x
        have : x ∈ ⋃ i, U i := by rw [hU_cov]; exact mem_univ x
        rcases mem_iUnion.mp this with ⟨i, hi⟩
        obtain ⟨O', hO'_open, hxO', hO'_cl⟩ :=
          normal_exists_closure_subset isClosed_singleton (hU_open i) (singleton_subset_iff.mpr hi)
        obtain ⟨O, hOB, hxO, hOO'⟩ := hB.mem_nhds_iff.mp (hO'_open.mem_nhds (hxO' rfl))
        exact ⟨i, O, hOB, hxO, (closure_mono hOO').trans hO'_cl⟩
      choose α O hOB hxO hOcl using hpt
      obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover O (fun x => hB.isOpen (hOB x))
        (fun x _ => mem_iUnion.mpr ⟨x, hxO x⟩)
      classical
      let r := t.card
      let e : Fin r ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
      let Ob : Fin r → Set X := fun j => O (e j).1
      let αb : Fin r → Fin m := fun j => α (e j).1
      have hOb_open : ∀ j, IsOpen (Ob j) := fun j => hB.isOpen (hOB (e j).1)
      have hOb_cl : ∀ j, closure (Ob j) ⊆ U (αb j) := fun j => hOcl (e j).1
      have hOb_cov : ⋃ j, Ob j = Set.univ := by
        ext x; simp only [mem_iUnion, mem_univ, iff_true]
        rcases mem_iUnion₂.mp (ht_cov (mem_univ x)) with ⟨y, hyt, hxy⟩
        exact ⟨e.symm ⟨y, hyt⟩, by simpa [Ob] using hxy⟩
      let W : Fin r → Set X := fun j => Ob j \ ⋃ (l : Fin r) (_ : l.1 < j.1), closure (Ob l)
      have hW_open : ∀ j, IsOpen (W j) := fun j =>
        (hOb_open j).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure)
      have hW_sub : ∀ j, W j ⊆ U (αb j) := fun j =>
        sdiff_subset.trans (subset_closure.trans (hOb_cl j))
      have hW_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (W j₁) (W j₂) := by
        intro j₁ j₂ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hx₂.2 (mem_iUnion₂.mpr ⟨j₁, hlt, subset_closure hx₁.1⟩)
        · exact hx₁.2 (mem_iUnion₂.mpr ⟨j₂, hgt, subset_closure hx₂.1⟩)
      let F : Set X := (⋃ j, W j)ᶜ
      have hF_cl : IsClosed F := (isOpen_iUnion hW_open).isClosed_compl
      have hF_sub : F ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin r)), frontier (Ob j) := by
        intro x hxF
        have hex : ∃ k : ℕ, ∃ hk : k < r, x ∈ closure (Ob ⟨k, hk⟩) := by
          have : x ∈ ⋃ j, Ob j := by rw [hOb_cov]; exact mem_univ x
          rcases mem_iUnion.mp this with ⟨j, hj⟩
          exact ⟨j.1, j.2, subset_closure hj⟩
        let k := Nat.find hex
        obtain ⟨hk, hxk⟩ := Nat.find_spec hex
        have hnotprev : x ∉ ⋃ (l : Fin r) (_ : l.1 < k), closure (Ob l) := by
          intro hprev
          rcases mem_iUnion₂.mp hprev with ⟨l, hlk, hxl⟩
          exact Nat.find_min hex hlk ⟨l.2, hxl⟩
        have hnotOb : x ∉ Ob ⟨k, hk⟩ := fun hxOb =>
          hxF (mem_iUnion.mpr ⟨⟨k, hk⟩, hxOb, hnotprev⟩)
        refine mem_biUnion (Finset.mem_univ ⟨k, hk⟩) ?_
        rw [(hOb_open ⟨k, hk⟩).frontier_eq]
        exact ⟨hxk, hnotOb⟩
      have hfr_dim : ∀ j ∈ (Finset.univ : Finset (Fin r)), HasCovDimLE (frontier (Ob j)) n := by
        intro j _
        have : CompactSpace (frontier (Ob j)) :=
          isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
        exact ih (hB_fr (Ob j) (hOB (e j).1))
      have hUfr_dim : HasCovDimLE (⋃ j ∈ (Finset.univ : Finset (Fin r)), frontier (Ob j) : Set X) n :=
        hasCovDimLE_biUnion_finset Finset.univ (fun j => frontier (Ob j)) n
          (fun _ _ => isClosed_frontier) hfr_dim
      have hF_dim : HasCovDimLE F n := by
        let A : Set (⋃ j ∈ (Finset.univ : Finset (Fin r)), frontier (Ob j) : Set X) :=
          Subtype.val ⁻¹' F
        have hA_cl : IsClosed A := hF_cl.preimage continuous_subtype_val
        have hA_dim : HasCovDimLE A n := hasCovDimLE_of_closed_subset hUfr_dim hA_cl
        let eF : F ≃ₜ A :=
          { toFun := fun x => ⟨⟨x.1, hF_sub x.2⟩, x.2⟩
            invFun := fun x => ⟨x.1.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
            continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
        intro m' U' hU'_open hU'_cov
        obtain ⟨V', hV'_open, hV'U', hV'_cov, hV'_ord⟩ := hA_dim m' (fun i => eF.symm ⁻¹' U' i)
          (fun i => (hU'_open i).preimage eF.symm.continuous)
          (by ext y; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
              have : eF.symm y ∈ ⋃ i, U' i := by rw [hU'_cov]; exact mem_univ _
              exact mem_iUnion.mp this)
        refine ⟨fun i => eF ⁻¹' V' i, fun i => (hV'_open i).preimage eF.continuous,
          fun i x hx => by simpa using hV'U' i hx, ?_, fun x => hV'_ord (eF x)⟩
        ext x; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
        have : eF x ∈ ⋃ i, V' i := by rw [hV'_cov]; exact mem_univ _
        exact mem_iUnion.mp this
      obtain ⟨V, hV_open, hVU, hFV, hV_ord⟩ :=
        extend_covDim_from_closed hF_cl hF_dim U hU_open (hU_cov ▸ subset_univ F)
      let W' : Fin m → Set X := fun i => ⋃ (j : Fin r) (_ : αb j = i), W j
      have hW'_open : ∀ i, IsOpen (W' i) := fun i =>
        isOpen_iUnion fun j => isOpen_iUnion fun _ => hW_open j
      have hW'_sub : ∀ i, W' i ⊆ U i := by
        intro i x hx
        rcases mem_iUnion₂.mp hx with ⟨j, rfl, hxj⟩
        exact hW_sub j hxj
      have hW'_ord : ∀ (x : X) (S : Finset (Fin m)), (∀ i ∈ S, x ∈ W' i) → S.card ≤ 1 := by
        intro x S hS
        refine Finset.card_le_one.mpr ?_
        intro i₁ hi₁ i₂ hi₂
        rcases mem_iUnion₂.mp (hS i₁ hi₁) with ⟨j₁, rfl, hxj₁⟩
        rcases mem_iUnion₂.mp (hS i₂ hi₂) with ⟨j₂, rfl, hxj₂⟩
        by_contra hne
        have hjne : j₁ ≠ j₂ := fun h => hne (congrArg αb h)
        exact Set.disjoint_left.mp (hW_disj j₁ j₂ hjne) hxj₁ hxj₂
      let Z : Fin m → Set X := fun i => V i ∪ W' i
      refine ⟨Z, fun i => (hV_open i).union (hW'_open i),
        fun i => union_subset (hVU i) (hW'_sub i), ?_, ?_⟩
      · ext x; simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hxF : x ∈ F
        · rcases mem_iUnion.mp (hFV hxF) with ⟨i, hi⟩
          exact ⟨i, Or.inl hi⟩
        · have hxW : x ∈ ⋃ j, W j := by
            by_contra h; exact hxF h
          rcases mem_iUnion.mp hxW with ⟨j, hxj⟩
          exact ⟨αb j, Or.inr (mem_iUnion₂.mpr ⟨j, rfl, hxj⟩)⟩
      · intro x S hS
        let SV := S.filter (fun i => x ∈ V i)
        let SW := S.filter (fun i => x ∈ W' i)
        calc S.card ≤ (SV ∪ SW).card := by
              refine Finset.card_le_card fun i hi => ?_
              rcases hS i hi with hV | hW
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hV⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hW⟩)
          _ ≤ SV.card + SW.card := Finset.card_union_le _ _
          _ ≤ (n + 1) + 1 := Nat.add_le_add
              (hV_ord x SV fun i hi => (Finset.mem_filter.mp hi).2)
              (hW'_ord x SW fun i hi => (Finset.mem_filter.mp hi).2)

/-- Avoiding a finite collection of proper affine hyperplanes inside an open ball in `Fin N → ℝ`. -/
lemma exists_in_ball_avoiding_hyperplanes {N : ℕ}
    (L : List (((Fin N → ℝ) →ₗ[ℝ] ℝ) × ℝ))
    (hL : ∀ p ∈ L, p.1 ≠ 0) (q : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ v ∈ Metric.ball q r, ∀ p ∈ L, p.1 v ≠ p.2 := by
  induction L generalizing q r with
  | nil => exact ⟨q, Metric.mem_ball_self hr, by simp⟩
  | cons hd tl ih =>
    have hhd : hd.1 ≠ 0 := hL hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 ≠ 0 := fun p hp => hL p (List.mem_cons_of_mem hd hp)
    obtain ⟨w, hw⟩ : ∃ w : Fin N → ℝ, hd.1 w ≠ 0 := by
      by_contra h
      push Not at h
      exact hhd (LinearMap.ext h)
    have hw_ne : w ≠ 0 := fun h0 => hw (by rw [h0, map_zero])
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let t : ℝ := if hd.1 q = hd.2 then r / (4 * ‖w‖) else 0
    let c' : Fin N → ℝ := q + t • w
    have hc'_dist : dist c' q < r / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      dsimp only [t]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity))]
        have : r / (4 * ‖w‖) * ‖w‖ = r / 4 := by field_simp
        rw [this]; linarith
      · simp [half_pos hr]
    have hc'_ne : hd.1 c' ≠ hd.2 := by
      dsimp only [c', t]
      split_ifs with heq
      · rw [map_add, map_smul, smul_eq_mul, heq]
        intro h
        have hmul : r / (4 * ‖w‖) * hd.1 w = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact (div_pos hr (by positivity)).ne' h1
        · exact hw h2
      · simpa using heq
    have hopen : IsOpen {v : Fin N → ℝ | hd.1 v ≠ hd.2} :=
      isOpen_ne.preimage hd.1.continuous_of_finiteDimensional
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen c' hc'_ne
    let ρ' := min ρ (r / 2)
    have hρ'_pos : 0 < ρ' := lt_min hρ_pos (half_pos hr)
    obtain ⟨v, hv_ball, hv_tl⟩ := ih htl c' hρ'_pos
    refine ⟨v, ?_, ?_⟩
    · rw [Metric.mem_ball] at hv_ball ⊢
      calc dist v q ≤ dist v c' + dist c' q := dist_triangle _ _ _
        _ < ρ' + r / 2 := add_lt_add hv_ball hc'_dist
        _ ≤ r / 2 + r / 2 := add_le_add_left (min_le_right _ _) _
        _ = r := add_halves r
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hptl
      · exact hρ_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hv_ball) (min_le_left _ _)))
      · exact hv_tl p hptl

/-- General position lemma: given `m` target points `q : Fin m → (Fin N → ℝ)` and `r > 0`, there
exist points `p : Fin m → (Fin N → ℝ)` with `dist (p i) (q i) < r` such that every subset of size
`≤ N + 1` is affinely independent over `ℝ`. -/
lemma exists_general_position (N m : ℕ) (q : Fin m → (Fin N → ℝ)) {r : ℝ} (hr : 0 < r) :
    ∃ p : Fin m → (Fin N → ℝ),
      (∀ i, dist (p i) (q i) < r) ∧
      ∀ (S : Finset (Fin m)) (w : Fin m → ℝ),
        S.card ≤ N + 1 → (∑ i ∈ S, w i = 0) → (∑ i ∈ S, w i • p i = 0) →
        ∀ i ∈ S, w i = 0 := by
  classical
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun _ _ _ _ _ i _ => i.elim0⟩
  | succ m ih =>
    obtain ⟨p₀, hp₀_dist, hp₀_ind⟩ := ih (fun i : Fin m => q i.castSucc)
    let Ts : Finset (Finset (Fin m)) :=
      Finset.univ.filter (fun T : Finset (Fin m) => T.Nonempty ∧ T.card ≤ N)
    have hhyp : ∀ T ∈ Ts, ∃ (ℓ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (a : ℝ),
        ℓ ≠ 0 ∧ ∀ (c : Fin m → ℝ), (∑ i ∈ T, c i = 1) → ℓ (∑ i ∈ T, c i • p₀ i) = a := by
      intro T hT
      obtain ⟨hTne, hTcard⟩ := (Finset.mem_filter.mp hT).2
      obtain ⟨i₀, hi₀T⟩ := hTne
      let s : Finset (Fin N → ℝ) := (T.erase i₀).image (fun i => p₀ i - p₀ i₀)
      let W : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (s : Set (Fin N → ℝ))
      have hW_lt : W < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have h1 : Module.finrank ℝ W ≤ s.card := by
          simpa using finrank_span_le_card (R := ℝ) (s : Set (Fin N → ℝ))
        have h2 : s.card ≤ (T.erase i₀).card := Finset.card_image_le
        have h3 : (T.erase i₀).card = T.card - 1 := Finset.card_erase_of_mem hi₀T
        have h4 : Module.finrank ℝ W = N := by
          rw [htop, finrank_top, Module.finrank_fin_fun]
        have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i₀, hi₀T⟩
        omega
      obtain ⟨ℓ, hℓ_ne, hW_ker⟩ := Submodule.exists_le_ker_of_lt_top W hW_lt
      refine ⟨ℓ, ℓ (p₀ i₀), hℓ_ne, fun c hc => ?_⟩
      have hdiff : (∑ i ∈ T, c i • p₀ i) - p₀ i₀ ∈ W := by
        have hrew : (∑ i ∈ T, c i • p₀ i) - p₀ i₀ =
            ∑ i ∈ T.erase i₀, c i • (p₀ i - p₀ i₀) := by
          have h1 : (∑ i ∈ T, c i • p₀ i) - p₀ i₀ = ∑ i ∈ T, c i • (p₀ i - p₀ i₀) := by
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc, one_smul]
          rw [h1, ← Finset.add_sum_erase _ _ hi₀T]
          simp
        rw [hrew]
        refine Submodule.sum_mem W fun i hi => Submodule.smul_mem W (c i) ?_
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      have h0 : ℓ ((∑ i ∈ T, c i • p₀ i) - p₀ i₀) = 0 := hW_ker hdiff
      rw [map_sub] at h0
      linarith
    let L : List (((Fin N → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
      Ts.toList.map fun T =>
        if hT : T ∈ Ts then ((hhyp T hT).choose, (hhyp T hT).choose_spec.choose) else (0, 0)
    have hL_ne : ∀ pair ∈ L, pair.1 ≠ 0 := by
      intro pair hpair
      rcases List.mem_map.mp hpair with ⟨T, hTlist, rfl⟩
      have hT : T ∈ Ts := Finset.mem_toList.mp hTlist
      rw [dif_pos hT]
      exact (hhyp T hT).choose_spec.choose_spec.1
    obtain ⟨v, hv_ball, hv_avoid⟩ := exists_in_ball_avoiding_hyperplanes L hL_ne (q (Fin.last m)) hr
    let p : Fin (m + 1) → (Fin N → ℝ) := Fin.snoc p₀ v
    refine ⟨p, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [p] using hv_ball
      · intro j; simpa [p] using hp₀_dist j
    · intro S w hScard hsum0 hlin0
      by_cases hlast : Fin.last m ∈ S
      · by_cases hwlast : w (Fin.last m) = 0
        · let T : Finset (Fin m) := Finset.univ.filter (fun j => j.castSucc ∈ S)
          have hTcard : T.card ≤ N + 1 := by
            calc T.card = (T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩).card := (Finset.card_map _).symm
              _ ≤ S.card := Finset.card_le_card fun i hi => by
                  rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
                  exact (Finset.mem_filter.mp hj).2
              _ ≤ N + 1 := hScard
          have hTsum0 : ∑ j ∈ T, w j.castSucc = 0 := by
            rw [← Finset.add_sum_erase _ _ hlast, hwlast, zero_add] at hsum0
            convert hsum0 using 1
            refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective m h
            · intro i hi
              obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
              refine ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.castSucc_castPred i hne⟩
              rwa [Fin.castSucc_castPred]
            · intro _ _; rfl
          have hTlin0 : ∑ j ∈ T, w j.castSucc • p₀ j = 0 := by
            rw [← Finset.add_sum_erase _ _ hlast, hwlast, zero_smul, zero_add] at hlin0
            convert hlin0 using 1
            refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective m h
            · intro i hi
              obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
              refine ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.castSucc_castPred i hne⟩
              rwa [Fin.castSucc_castPred]
            · intro j _; simp [p]
          have hTall0 := hp₀_ind T (fun j => w j.castSucc) hTcard hTsum0 hTlin0
          intro i hiS
          refine Fin.lastCases (fun _ => hwlast) (fun j hj => ?_) i hiS
          exact hTall0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        · exfalso
          let T : Finset (Fin m) := Finset.univ.filter (fun j => j.castSucc ∈ S)
          have hTmap : T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ = S.erase (Fin.last m) := by
            ext i
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase]
            constructor
            · rintro ⟨j, hj, rfl⟩
              exact ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩
            · rintro ⟨hne, hiS⟩
              refine ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Fin.castSucc_castPred i hne⟩
              rwa [Fin.castSucc_castPred]
          have hTcard : T.card ≤ N := by
            have h1 : T.card = (S.erase (Fin.last m)).card := by
              rw [← hTmap, Finset.card_map]
            rw [Finset.card_erase_of_mem hlast] at h1
            have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨Fin.last m, hlast⟩
            omega
          have hTsum : ∑ j ∈ T, w j.castSucc = -w (Fin.last m) := by
            have h1 : ∑ j ∈ T, w j.castSucc = ∑ i ∈ S.erase (Fin.last m), w i := by
              rw [← hTmap, Finset.sum_map]; rfl
            rw [← Finset.add_sum_erase _ _ hlast] at hsum0
            linarith
          have hTne : T.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.sum_empty] at hTsum
            exact hwlast (by linarith)
          have hTmem : T ∈ Ts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTne, hTcard⟩
          let c : Fin m → ℝ := fun j => -(w j.castSucc / w (Fin.last m))
          have hcsum : ∑ j ∈ T, c j = 1 := by
            dsimp only [c]
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, hTsum]
            field_simp [hwlast]
          have hclin : ∑ j ∈ T, c j • p₀ j = v := by
            have h1 : ∑ j ∈ T, w j.castSucc • p₀ j = ∑ i ∈ S.erase (Fin.last m), w i • p i := by
              rw [← hTmap, Finset.sum_map]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [p]
            rw [← Finset.add_sum_erase _ _ hlast] at hlin0
            have hv_eq : p (Fin.last m) = v := by simp [p]
            rw [hv_eq, ← h1] at hlin0
            have h2 : ∑ j ∈ T, c j • p₀ j = (- (w (Fin.last m))⁻¹) • ∑ j ∈ T, w j.castSucc • p₀ j := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [smul_smul]; congr 1; dsimp only [c]; ring
            rw [h2]
            have h3 : ∑ j ∈ T, w j.castSucc • p₀ j = -(w (Fin.last m) • v) :=
              eq_neg_of_add_eq_zero_right hlin0
            rw [h3, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hwlast, one_smul]
          have hpair : ((hhyp T hTmem).choose, (hhyp T hTmem).choose_spec.choose) ∈ L := by
            refine List.mem_map.mpr ⟨T, Finset.mem_toList.mpr hTmem, ?_⟩
            rw [dif_pos hTmem]
          have hne := hv_avoid _ hpair
          have heq := (hhyp T hTmem).choose_spec.choose_spec.2 c hcsum
          rw [hclin] at heq
          exact hne heq
      · let T : Finset (Fin m) := Finset.univ.filter (fun j => j.castSucc ∈ S)
        have hTmap : T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ = S := by
          ext i
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
          · intro hiS
            have hne : i ≠ Fin.last m := fun h => hlast (h ▸ hiS)
            refine ⟨i.castPred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Fin.castSucc_castPred i hne⟩
            rwa [Fin.castSucc_castPred]
        have hTcard : T.card ≤ N + 1 := by
          rwa [← hTmap, Finset.card_map] at hScard
        have hTsum0 : ∑ j ∈ T, w j.castSucc = 0 := by
          rw [← hTmap, Finset.sum_map] at hsum0; exact hsum0
        have hTlin0 : ∑ j ∈ T, w j.castSucc • p₀ j = 0 := by
          rw [← hTmap, Finset.sum_map] at hlin0
          convert hlin0 using 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [p]
        have hTall0 := hp₀_ind T (fun j => w j.castSucc) hTcard hTsum0 hTlin0
        intro i hiS
        have hne : i ≠ Fin.last m := fun h => hlast (h ▸ hiS)
        have := hTall0 (i.castPred hne) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Fin.castSucc_castPred]⟩)
        simpa [Fin.castSucc_castPred] using this

/-- Menger-Nöbeling embedding theorem: every compact metric space with `HasCovDimLE X n` admits a
continuous injection into `Fin (2 * n + 1) → ℝ`. -/
lemma menger_nobeling {X : Type u} [MetricSpace X] [CompactSpace X] {n : ℕ}
    (hdim : HasCovDimLE X n) :
    ∃ f : X → (Fin (2 * n + 1) → ℝ), Continuous f ∧ Function.Injective f := by
  classical
  let N := 2 * n + 1
  let E : ℕ → Set C(X, Fin N → ℝ) := fun k =>
    {f | ∀ x y : X, f x = f y → dist x y < 1 / ((k : ℝ) + 1)}
  have hE_open : ∀ k, IsOpen (E k) := by
    intro k
    rw [Metric.isOpen_iff]
    intro f hf
    let K : Set (X × X) := {p | 1 / ((k : ℝ) + 1) ≤ dist p.1 p.2}
    have hK_cl : IsClosed K :=
      isClosed_le continuous_const (continuous_fst.dist continuous_snd)
    have hK_cpt : IsCompact K := hK_cl.isCompact
    by_cases hKne : K.Nonempty
    · let φ : X × X → ℝ := fun p => dist (f p.1) (f p.2)
      have hφ_cont : Continuous φ :=
        (f.continuous.comp continuous_fst).dist (f.continuous.comp continuous_snd)
      obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_cpt.exists_isMinOn hKne hφ_cont.continuousOn
      have hφ_pos : 0 < φ p₀ := by
        rw [dist_pos]
        intro heq
        exact not_le_of_gt (hf p₀.1 p₀.2 heq) hp₀K
      refine ⟨φ p₀ / 2, half_pos hφ_pos, fun g hg x y hxy => ?_⟩
      by_contra hge
      push Not at hge
      have hdist_gf : dist g f < φ p₀ / 2 := hg
      have h1 : dist (g x) (f x) < φ p₀ / 2 :=
        lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hdist_gf
      have h2 : dist (g y) (f y) < φ p₀ / 2 :=
        lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist y) hdist_gf
      have h3 : φ p₀ ≤ dist (f x) (f y) := hp₀min (show (x, y) ∈ K from hge)
      have h4 : dist (f x) (f y) ≤ dist (f x) (g x) + dist (g y) (f y) := by
        calc dist (f x) (f y) ≤ dist (f x) (g x) + dist (g x) (f y) := dist_triangle _ _ _
          _ = dist (f x) (g x) + dist (g y) (f y) := by rw [hxy]
      rw [dist_comm (f x) (g x)] at h4
      linarith
    · refine ⟨1, zero_lt_one, fun g _ x y _ => ?_⟩
      by_contra hge
      push Not at hge
      exact hKne ⟨(x, y), hge⟩
  have hE_dense : ∀ k, Dense (E k) := by
    intro k
    rw [Metric.dense_iff]
    intro f η hη
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc (η / 2) (half_pos hη)
    let δ := min δ₀ (1 / ((k : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hk_pos
    obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X => Metric.ball x (δ / 2)) (fun _ => Metric.isOpen_ball)
      (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ_pos)⟩)
    let m := t.card
    let e : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let c : Fin m → X := fun i => (e i).1
    let U : Fin m → Set X := fun i => Metric.ball (c i) (δ / 2)
    have hU_open : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
    have hU_cov : ⋃ i, U i = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      rcases mem_iUnion₂.mp (ht_cov (mem_univ x)) with ⟨y, hyt, hxy⟩
      exact ⟨e.symm ⟨y, hyt⟩, by simpa [U, c] using hxy⟩
    obtain ⟨V, hV_open, hVU, hV_cov, hV_ord⟩ := hdim m U hU_open hU_cov
    let ψ : Fin m → X → ℝ := fun i x =>
      if (V i)ᶜ.Nonempty then Metric.infDist x (V i)ᶜ else 1
    have hψ_cont : ∀ i, Continuous (ψ i) := by
      intro i
      dsimp only [ψ]
      split_ifs
      · exact Metric.continuous_infDist_pt _
      · exact continuous_const
    have hψ_nonneg : ∀ i x, 0 ≤ ψ i x := by
      intro i x
      dsimp only [ψ]
      split_ifs
      · exact Metric.infDist_nonneg
      · exact zero_le_one
    have hψ_pos_iff : ∀ i x, 0 < ψ i x ↔ x ∈ V i := by
      intro i x
      dsimp only [ψ]
      split_ifs with hne
      · have hcl : IsClosed (V i)ᶜ := (hV_open i).isClosed_compl
        rw [← hcl.notMem_iff_infDist_pos hne, mem_compl_iff, not_not]
      · simp only [zero_lt_one, true_iff]
        by_contra hnot
        exact hne ⟨x, hnot⟩
    let S : X → ℝ := fun x => ∑ i : Fin m, ψ i x
    have hS_cont : Continuous S := continuous_finsetSum _ fun i _ => hψ_cont i
    have hS_pos : ∀ x, 0 < S x := by
      intro x
      have : x ∈ ⋃ i, V i := by rw [hV_cov]; exact mem_univ x
      rcases mem_iUnion.mp this with ⟨i, hi⟩
      exact lt_of_lt_of_le ((hψ_pos_iff i x).mpr hi)
        (Finset.single_le_sum (fun j _ => hψ_nonneg j x) (Finset.mem_univ i))
    let φ : Fin m → X → ℝ := fun i x => ψ i x / S x
    have hφ_cont : ∀ i, Continuous (φ i) := fun i =>
      (hψ_cont i).div hS_cont fun x => (hS_pos x).ne'
    have hφ_nonneg : ∀ i x, 0 ≤ φ i x := fun i x =>
      div_nonneg (hψ_nonneg i x) (hS_pos x).le
    have hφ_pos_iff : ∀ i x, 0 < φ i x ↔ x ∈ V i := fun i x => by
      dsimp only [φ]
      rw [div_pos_iff_of_pos_right (hS_pos x)]
      exact hψ_pos_iff i x
    have hφ_sum : ∀ x, ∑ i : Fin m, φ i x = 1 := fun x => by
      dsimp only [φ]
      rw [← Finset.sum_div, div_self (hS_pos x).ne']
    obtain ⟨p, hp_dist, hp_ind⟩ := exists_general_position N m (fun i => f (c i)) (half_pos hη)
    let g : C(X, Fin N → ℝ) :=
      ⟨fun x => ∑ i : Fin m, φ i x • p i,
       continuous_finsetSum _ fun i _ => (hφ_cont i).smul continuous_const⟩
    refine ⟨g, ?_, ?_⟩
    · rw [Metric.mem_ball]
      rw [ContinuousMap.dist_lt_iff hη]
      intro x
      have hgx : g x - f x = ∑ i : Fin m, φ i x • (p i - f x) := by
        simp only [g, ContinuousMap.coe_mk, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
          hφ_sum x, one_smul]
      rw [dist_eq_norm, hgx]
      have hterm : ∀ i : Fin m, ‖φ i x • (p i - f x)‖ ≤ φ i x * η := by
        intro i
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg i x)]
        by_cases hxi : x ∈ V i
        · have hxc : dist x (c i) < δ := lt_trans (hVU i hxi) (half_lt_self hδ_pos)
          have hfx : dist (f x) (f (c i)) < η / 2 :=
            hδ₀ (lt_of_lt_of_le hxc (min_le_left _ _))
          have hpx : dist (p i) (f x) < η := by
            calc dist (p i) (f x) ≤ dist (p i) (f (c i)) + dist (f (c i)) (f x) := dist_triangle _ _ _
              _ = dist (p i) (f (c i)) + dist (f x) (f (c i)) := by rw [dist_comm (f (c i)) (f x)]
              _ < η / 2 + η / 2 := add_lt_add (hp_dist i) hfx
              _ = η := add_halves η
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left hpx.le (hφ_nonneg i x)
        · have h0 : φ i x = 0 := le_antisymm
            (not_lt.mp (mt (hφ_pos_iff i x).mp hxi)) (hφ_nonneg i x)
          rw [h0]; simp
      have hstrict : ∃ i₀ : Fin m, ‖φ i₀ x • (p i₀ - f x)‖ < φ i₀ x * η := by
        have : x ∈ ⋃ i, V i := by rw [hV_cov]; exact mem_univ x
        rcases mem_iUnion.mp this with ⟨i₀, hi₀⟩
        refine ⟨i₀, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg i₀ x), ← dist_eq_norm]
        have hxc : dist x (c i₀) < δ := lt_trans (hVU i₀ hi₀) (half_lt_self hδ_pos)
        have hfx : dist (f x) (f (c i₀)) < η / 2 :=
          hδ₀ (lt_of_lt_of_le hxc (min_le_left _ _))
        have hpx : dist (p i₀) (f x) < η := by
          calc dist (p i₀) (f x) ≤ dist (p i₀) (f (c i₀)) + dist (f (c i₀)) (f x) := dist_triangle _ _ _
            _ = dist (p i₀) (f (c i₀)) + dist (f x) (f (c i₀)) := by rw [dist_comm (f (c i₀)) (f x)]
            _ < η / 2 + η / 2 := add_lt_add (hp_dist i₀) hfx
            _ = η := add_halves η
        exact mul_lt_mul_of_pos_left hpx ((hφ_pos_iff i₀ x).mpr hi₀)
      calc ‖∑ i : Fin m, φ i x • (p i - f x)‖
          ≤ ∑ i : Fin m, ‖φ i x • (p i - f x)‖ := norm_sum_le _ _
        _ < ∑ i : Fin m, φ i x * η :=
            Finset.sum_lt_sum (fun i _ => hterm i)
              (let ⟨i₀, hi₀⟩ := hstrict; ⟨i₀, Finset.mem_univ i₀, hi₀⟩)
        _ = (∑ i : Fin m, φ i x) * η := (Finset.sum_mul ..).symm
        _ = η := by rw [hφ_sum x, one_mul]
    · intro x y hgxy
      let Sx : Finset (Fin m) := Finset.univ.filter (fun i => x ∈ V i)
      let Sy : Finset (Fin m) := Finset.univ.filter (fun i => y ∈ V i)
      let Sxy : Finset (Fin m) := Sx ∪ Sy
      have hSxy_card : Sxy.card ≤ N + 1 := by
        calc Sxy.card ≤ Sx.card + Sy.card := Finset.card_union_le _ _
          _ ≤ (n + 1) + (n + 1) := Nat.add_le_add
              (hV_ord x Sx fun i hi => (Finset.mem_filter.mp hi).2)
              (hV_ord y Sy fun i hi => (Finset.mem_filter.mp hi).2)
          _ = N + 1 := by omega
      have hφx_zero : ∀ i ∉ Sxy, φ i x = 0 := fun i hi => by
        have hnotx : x ∉ V i := fun hx => hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
        exact le_antisymm (not_lt.mp (mt (hφ_pos_iff i x).mp hnotx)) (hφ_nonneg i x)
      have hφy_zero : ∀ i ∉ Sxy, φ i y = 0 := fun i hi => by
        have hnoty : y ∉ V i := fun hy => hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))
        exact le_antisymm (not_lt.mp (mt (hφ_pos_iff i y).mp hnoty)) (hφ_nonneg i y)
      let w : Fin m → ℝ := fun i => φ i x - φ i y
      have hw_sum : ∑ i ∈ Sxy, w i = 0 := by
        have h1 : ∑ i ∈ Sxy, φ i x = ∑ i : Fin m, φ i x :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hφx_zero i hi
        have h2 : ∑ i ∈ Sxy, φ i y = ∑ i : Fin m, φ i y :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hφy_zero i hi
        simp only [w, Finset.sum_sub_distrib, h1, h2, hφ_sum x, hφ_sum y, sub_self]
      have hw_lin : ∑ i ∈ Sxy, w i • p i = 0 := by
        have h1 : ∑ i ∈ Sxy, φ i x • p i = g x := by
          change ∑ i ∈ Sxy, φ i x • p i = ∑ i : Fin m, φ i x • p i
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hφx_zero i hi, zero_smul]
        have h2 : ∑ i ∈ Sxy, φ i y • p i = g y := by
          change ∑ i ∈ Sxy, φ i y • p i = ∑ i : Fin m, φ i y • p i
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hφy_zero i hi, zero_smul]
        simp only [w, sub_smul, Finset.sum_sub_distrib, h1, h2, hgxy, sub_self]
      have hw0 := hp_ind Sxy w hSxy_card hw_sum hw_lin
      have hx_mem : x ∈ ⋃ i, V i := by rw [hV_cov]; exact mem_univ x
      rcases mem_iUnion.mp hx_mem with ⟨i₀, hi₀x⟩
      have hi₀Sxy : i₀ ∈ Sxy := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀x⟩)
      have hφeq : φ i₀ x = φ i₀ y := sub_eq_zero.mp (hw0 i₀ hi₀Sxy)
      have hi₀y : y ∈ V i₀ := (hφ_pos_iff i₀ y).mp (hφeq ▸ (hφ_pos_iff i₀ x).mpr hi₀x)
      calc dist x y ≤ dist x (c i₀) + dist (c i₀) y := dist_triangle _ _ _
        _ = dist x (c i₀) + dist y (c i₀) := by rw [dist_comm (c i₀) y]
        _ < δ / 2 + δ / 2 := add_lt_add (hVU i₀ hi₀x) (hVU i₀ hi₀y)
        _ = δ := add_halves δ
        _ ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
  have hdense : Dense (⋂ k, E k) := dense_iInter_of_isOpen_nat hE_open hE_dense
  obtain ⟨f, hf⟩ := hdense.nonempty
  refine ⟨f, f.continuous, fun x y hxy => ?_⟩
  apply dist_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hfk : f ∈ E k := (mem_iInter.mp hf) k
  have hlt := hfk x y hxy
  linarith

/-- Every compact metrizable space of finite small inductive dimension admits a compatible metric `m`
and a positive dimension `s > 0` for which `μH[s]_m Set.univ = 0`. -/
lemma exists_compatible_metric_hausdorffMeasure_zero
    {X : Type u} [t : TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [hb : BorelSpace X]
    (hfin : smallInductiveDimension X < ⊤) :
    ∃ (s : ℝ) (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t),
      0 < s ∧ @Measure.hausdorffMeasure X m.toEMetricSpace _ (hm.symm ▸ hb) s Set.univ = 0 := by
  let m_init : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hm_init : m_init.toUniformSpace.toTopologicalSpace = t := rfl
  -- Extract `n : ℕ` with `HasSmallInductiveDimensionLT X (n + 1)`
  have hex : ∃ n : ℕ, HasSmallInductiveDimensionLT X (n + 1) := by
    have hlt_top : smallInductiveDimension X ≠ ⊤ := hfin.ne
    cases hval : smallInductiveDimension X with
    | bot =>
      have : IsEmpty X := smallInductiveDimension_eq_bot.mp hval
      exact ⟨0, inferInstance⟩
    | coe a =>
      cases a with
      | top => exact (hlt_top hval).elim
      | coe n =>
        refine ⟨n, smallInductiveDimension_le_iff.mp ?_⟩
        rw [hval]; exact le_rfl
  obtain ⟨n, hdim⟩ := hex
  have hdim_init : @HasSmallInductiveDimensionLT X m_init.toUniformSpace.toTopologicalSpace (n + 1) :=
    hm_init.symm ▸ hdim
  have hcpt_init : @CompactSpace X m_init.toUniformSpace.toTopologicalSpace :=
    hm_init.symm ▸ ‹CompactSpace X›
  have hcov : @HasCovDimLE X m_init.toUniformSpace.toTopologicalSpace n :=
    @hasCovDimLE_of_hasSmallInductiveDimensionLT n X m_init hcpt_init hdim_init
  obtain ⟨f, hf_cont, hf_inj⟩ := @menger_nobeling X m_init hcpt_init n hcov
  let m : MetricSpace X := MetricSpace.induced f hf_inj inferInstance
  have hm : m.toUniformSpace.toTopologicalSpace = t := by
    have hf_cont_t : @Continuous X (Fin (2 * n + 1) → ℝ) t _ f := hm_init ▸ hf_cont
    have hind : @Topology.IsInducing X (Fin (2 * n + 1) → ℝ) t _ f :=
      (hf_cont_t.isClosedEmbedding hf_inj).isInducing
    exact hind.eq_induced.symm
  have hb' : @BorelSpace X m.toUniformSpace.toTopologicalSpace _ := hm.symm ▸ hb
  let N := 2 * n + 1
  refine ⟨(N + 1 : ℕ), m, hm, Nat.cast_pos.mpr (Nat.succ_pos N), ?_⟩
  have hiso : @Isometry X (Fin N → ℝ) m.toPseudoEMetricSpace _ f := fun _ _ => rfl
  have hN_fin : @Measure.hausdorffMeasure X m.toEMetricSpace _ hb' (N : ℝ) Set.univ ≠ ⊤ := by
    have himg := @Isometry.hausdorffMeasure_image X (Fin N → ℝ) m.toEMetricSpace _
      _ hb' _ _ f (N : ℝ) hiso (Or.inl (Nat.cast_nonneg N)) Set.univ
    rw [← himg, Set.image_univ]
    have hvol : (Measure.hausdorffMeasure (N : ℝ) : Measure (Fin N → ℝ)) = volume := by
      simpa [N, Fintype.card_fin] using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin N))
    rw [hvol]
    have hf_cont_t : @Continuous X (Fin N → ℝ) t _ f := hm_init ▸ hf_cont
    exact (isCompact_range hf_cont_t).measure_lt_top.ne
  have hlt : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  rcases @Measure.hausdorffMeasure_zero_or_top X m.toEMetricSpace _ hb' (N : ℝ) ((N + 1 : ℕ) : ℝ)
      hlt Set.univ with h0 | htop
  · exact h0
  · exact (hN_fin htop).elim

/-! ### Part 4: Decomposition into 0-dimensional compacts, ultrametrics, and Whitney extension -/

/-- Any open interval `(u, v)` (`u < v`) contains a radius `r` whose sphere around `x` has zero
`μ`-measure, for a finite Borel measure `μ` on a metric space. -/
lemma exists_sphere_measure_zero {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) {u v : ℝ} (huv : u < v) :
    ∃ r ∈ Set.Ioo u v, μ (Metric.sphere x r) = 0 := by
  by_contra h
  push Not at h
  have hsub : Set.Ioo u v ⊆ ⋃ n : ℕ, {r ∈ Set.Ioo u v | (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ μ (Metric.sphere x r)} := by
    intro r hr
    have hpos : 0 < μ (Metric.sphere x r) := pos_iff_ne_zero.mpr (h r hr)
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    refine mem_iUnion.mpr ⟨n, hr, ?_⟩
    have hle : (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ (n : ℝ≥0∞)⁻¹ := by
      rw [one_div]
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.le_succ n))
    exact hle.trans hn.le
  have huncount : ¬ (Set.Ioo u v).Countable := by
    intro hc
    have hcard : Cardinal.mk (Set.Ioo u v) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hc
    have hIoo : Cardinal.mk (Set.Ioo u v) = Cardinal.continuum := Cardinal.mk_Ioo_real huv
    have : Cardinal.continuum ≤ Cardinal.aleph0 := hIoo ▸ hcard
    exact not_lt_of_ge this Cardinal.aleph0_lt_continuum
  have hex_inf : ∃ n : ℕ, ¬ ({r ∈ Set.Ioo u v | (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ μ (Metric.sphere x r)}).Finite := by
    by_contra hall
    push Not at hall
    have hc : (⋃ n : ℕ, {r ∈ Set.Ioo u v | (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ μ (Metric.sphere x r)}).Countable :=
      Set.countable_iUnion fun n => (hall n).countable
    exact huncount (hc.mono hsub)
  obtain ⟨n, hinf⟩ := hex_inf
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (measure_ne_top μ Set.univ)
  let N : ℕ := M * (n + 1)
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hdisj : (F : Set ℝ).PairwiseDisjoint (fun r => Metric.sphere x r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    exact hne (by rw [← Metric.mem_sphere.mp hy₁, Metric.mem_sphere.mp hy₂])
  have hsum_le : ∑ r ∈ F, μ (Metric.sphere x r) ≤ μ Set.univ := by
    rw [← measure_biUnion_finset hdisj (fun r _ => Metric.isClosed_sphere.measurableSet)]
    exact measure_mono (subset_univ _)
  have hsum_ge : (M : ℝ≥0∞) ≤ ∑ r ∈ F, μ (Metric.sphere x r) := by
    calc (M : ℝ≥0∞) = (N : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℕ)) := by
          dsimp only [N]
          rw [Nat.cast_mul, mul_one_div, ENNReal.mul_div_cancel_right
            (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top _)]
      _ = ∑ _r ∈ F, ((1 : ℝ≥0∞) / (n + 1 : ℕ)) := by simp [hFcard]
      _ ≤ ∑ r ∈ F, μ (Metric.sphere x r) :=
          Finset.sum_le_sum fun r hr => (hFsub hr).2
  exact not_lt_of_ge (hsum_ge.trans hsum_le) hM

/-- Decompose a compact metric space with a finite Borel measure into pairwise disjoint compact
zero-dimensional subsets covering full `μ`-measure. -/
lemma exists_disjoint_zeroDim_compacts {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ K : ℕ → Set X,
      (∀ k, IsCompact (K k)) ∧
      (∀ k, IsTopologicalBasis {C : Set (K k) | IsClopen C}) ∧
      Pairwise (Function.onFun Disjoint K) ∧
      μ (⋃ k, K k)ᶜ = 0 := by
  by_cases hX : IsEmpty X
  · refine ⟨fun _ => ∅, fun _ => isCompact_empty, fun _ => ?_, ?_, ?_⟩
    · refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hC => hC.isOpen) ?_
      intro ⟨x, hx⟩; exact hx.elim
    · intro _ _ _; exact disjoint_empty _
    · have : (⋃ _ : ℕ, (∅ : Set X))ᶜ = ∅ := by ext x; exact (hX.false x).elim
      rw [this, measure_empty]
  have : Nonempty X := not_isEmpty_iff.mp hX
  obtain ⟨a, ha_dense⟩ := TopologicalSpace.exists_dense_seq X
  have hr_ex : ∀ (m q : ℕ), ∃ r ∈ Set.Ioo (1 / ((q : ℝ) + 2)) (1 / ((q : ℝ) + 1)),
      μ (Metric.sphere (a m) r) = 0 := by
    intro m q
    apply exists_sphere_measure_zero μ (a m)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  choose r hr_mem hr_null using hr_ex
  let N : Set X := ⋃ m : ℕ, ⋃ q : ℕ, Metric.sphere (a m) (r m q)
  have hN_meas : MeasurableSet N :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun q => Metric.isClosed_sphere.measurableSet
  have hN_null : μ N = 0 := by
    refine measure_iUnion_null fun m => measure_iUnion_null fun q => hr_null m q
  let Y : Set X := Nᶜ
  have hY_meas : MeasurableSet Y := hN_meas.compl
  have hzeroDim : ∀ S : Set X, S ⊆ Y → IsTopologicalBasis {C : Set S | IsClopen C} := by
    intro S hSY
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hC => hC.isOpen) ?_
    intro ⟨x, hxS⟩ O hxO hO
    obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hxO
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (half_pos hε)
    have hq2 : 2 / ((q : ℝ) + 1) < ε := by linarith [show 2 / ((q : ℝ) + 1) = 2 * (1 / ((q : ℝ) + 1)) by ring]
    have hq_pos : (0 : ℝ) < 1 / ((q : ℝ) + 2) := by positivity
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp ha_dense x (1 / ((q : ℝ) + 2)) hq_pos
    let C : Set S := Subtype.val ⁻¹' Metric.ball (a m) (r m q)
    have hC_open : IsOpen C := Metric.isOpen_ball.preimage continuous_subtype_val
    have hC_eq_cl : C = Subtype.val ⁻¹' Metric.closedBall (a m) (r m q) := by
      ext ⟨y, hyS⟩
      simp only [C, mem_preimage, Metric.mem_ball, Metric.mem_closedBall]
      constructor
      · exact le_of_lt
      · intro hle
        refine lt_of_le_of_ne hle fun heq => ?_
        have hyN : y ∈ N := mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨q, heq⟩⟩
        exact hSY hyS hyN
    have hC_clopen : IsClopen C := ⟨hC_eq_cl ▸ Metric.isClosed_closedBall.preimage continuous_subtype_val, hC_open⟩
    refine ⟨C, hC_clopen, ?_, ?_⟩
    · simp only [C, mem_preimage, Metric.mem_ball]
      exact lt_trans hm (hr_mem m q).1
    · rintro ⟨y, hyS⟩ hyC
      simp only [C, mem_preimage, Metric.mem_ball] at hyC
      apply hball
      rw [Metric.mem_ball]
      calc dist y x ≤ dist y (a m) + dist (a m) x := dist_triangle _ _ _
        _ = dist y (a m) + dist x (a m) := by rw [dist_comm (a m) x]
        _ < r m q + 1 / ((q : ℝ) + 2) := add_lt_add hyC hm
        _ < 1 / ((q : ℝ) + 1) + 1 / ((q : ℝ) + 1) := by
            have h12 : 1 / ((q : ℝ) + 2) < 1 / ((q : ℝ) + 1) :=
              one_div_lt_one_div_of_lt (by positivity) (by linarith)
            exact add_lt_add (hr_mem m q).2 h12
        _ = 2 / ((q : ℝ) + 1) := by ring
        _ < ε := hq2
  have hstep : ∀ (A : Set X) (hA : MeasurableSet A) (k : ℕ),
      ∃ K : Set X, IsCompact K ∧ K ⊆ A ∧ μ (A \ K) < (2⁻¹ : ℝ≥0∞) ^ k := by
    intro A hA k
    have hε : (2⁻¹ : ℝ≥0∞) ^ k ≠ 0 :=
      (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k).ne'
    obtain ⟨K, hKA, hKcpt, hdiff⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ A) hε
    exact ⟨K, hKcpt, hKA, hdiff⟩
  -- Build `buildSeq (k : ℕ) : (Fin (k + 1) → Set X)` directly!
  let buildSeq : ∀ k : ℕ,
      {f : Fin (k + 1) → Set X //
        (∀ i, IsCompact (f i)) ∧ (∀ i, f i ⊆ Y) ∧
        Pairwise (Function.onFun Disjoint f) ∧
        μ (Y \ ⋃ i, f i) < (2⁻¹ : ℝ≥0∞) ^ k} :=
    Nat.rec
      (let h := hstep Y hY_meas 0
       ⟨fun _ => h.choose, fun _ => h.choose_spec.1, fun _ => h.choose_spec.2.1,
        fun i j hij => (hij (Fin.ext (by have hi := i.2; have hj := j.2; dsimp at hi hj; omega))).elim,
        by rw [iUnion_const]; exact h.choose_spec.2.2⟩)
      (fun k prev =>
        let U := ⋃ i : Fin (k + 1), prev.1 i
        have hU_meas : MeasurableSet U :=
          MeasurableSet.iUnion fun i => (prev.2.1 i).measurableSet
        let R := Y \ U
        have hR_meas : MeasurableSet R := hY_meas.diff hU_meas
        let h := hstep R hR_meas (k + 1)
        let f' : Fin (k + 2) → Set X := Fin.snoc prev.1 h.choose
        ⟨f',
         fun j => Fin.lastCases (by simpa [f'] using h.choose_spec.1)
           (fun i => by simpa [f'] using prev.2.1 i) j,
         fun j => Fin.lastCases (by simpa [f'] using h.choose_spec.2.1.trans sdiff_subset)
           (fun i => by simpa [f'] using prev.2.2.1 i) j,
         by
           intro j₁ j₂ hne
           refine Fin.lastCases (fun j₂ hne => ?_) (fun i₁ j₂ hne => ?_) j₁ j₂ hne
           · refine Fin.lastCases (fun h' => (h' rfl).elim) (fun i₂ _ => ?_) j₂ hne
             rw [Function.onFun, Set.disjoint_left]
             intro x hx₁ hx₂
             have hxR : x ∈ R := h.choose_spec.2.1 (by simpa [f'] using hx₁)
             have hxU : x ∈ U := mem_iUnion.mpr ⟨i₂, by simpa [f'] using hx₂⟩
             exact hxR.2 hxU
           · refine Fin.lastCases (fun _ => ?_) (fun i₂ hne' => ?_) j₂ hne
             · rw [Function.onFun, Set.disjoint_left]
               intro x hx₁ hx₂
               have hxR : x ∈ R := h.choose_spec.2.1 (by simpa [f'] using hx₂)
               have hxU : x ∈ U := mem_iUnion.mpr ⟨i₁, by simpa [f'] using hx₁⟩
               exact hxR.2 hxU
             · have hi_ne : i₁ ≠ i₂ := fun heq => hne' (congrArg Fin.castSucc heq)
               simpa [f', Function.onFun] using prev.2.2.2.1 hi_ne,
         by
           have hEq : Y \ ⋃ j : Fin (k + 2), f' j = R \ h.choose := by
             ext x
             simp only [R, U, Set.mem_sdiff, mem_iUnion, not_exists]
             constructor
             · rintro ⟨hxY, hnot⟩
               refine ⟨⟨hxY, fun i => ?_⟩, ?_⟩
               · simpa [f'] using hnot i.castSucc
               · simpa [f'] using hnot (Fin.last (k + 1))
             · rintro ⟨⟨hxY, hnot⟩, hnot2⟩
               refine ⟨hxY, fun j => ?_⟩
               refine Fin.lastCases ?_ ?_ j
               · simpa [f'] using hnot2
               · intro i; simpa [f'] using hnot i
           rw [hEq]
           exact h.choose_spec.2.2⟩)
  have hbuild_agree : ∀ (k : ℕ) (i : Fin (k + 1)), (buildSeq (k + 1)).1 i.castSucc = (buildSeq k).1 i := by
    intro k i; simp [buildSeq]
  have hbuild_le : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin (k₁ + 1)),
      (buildSeq k₂).1 ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) h)⟩ =
        (buildSeq k₁).1 i := by
    intro k₁ k₂ h
    induction h with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      exact (hbuild_agree m ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hm)⟩).trans (ih i)
  let K : ℕ → Set X := fun k => (buildSeq k).1 (Fin.last k)
  refine ⟨K, fun k => (buildSeq k).2.1 (Fin.last k),
    fun k => hzeroDim (K k) ((buildSeq k).2.2.1 (Fin.last k)), ?_, ?_⟩
  · intro k₁ k₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : K k₁ = (buildSeq k₂).1 ⟨k₁, Nat.lt_succ_of_lt hlt⟩ :=
        (hbuild_le hlt.le (Fin.last k₁)).symm
      rw [Function.onFun, h1]
      exact (buildSeq k₂).2.2.2.1 (show (⟨k₁, Nat.lt_succ_of_lt hlt⟩ : Fin (k₂ + 1)) ≠ Fin.last k₂ from
        Fin.ne_of_val_ne hlt.ne)
    · have h2 : K k₂ = (buildSeq k₁).1 ⟨k₂, Nat.lt_succ_of_lt hgt⟩ :=
        (hbuild_le hgt.le (Fin.last k₂)).symm
      rw [Function.onFun, h2]
      exact (buildSeq k₁).2.2.2.1 (show Fin.last k₁ ≠ (⟨k₂, Nat.lt_succ_of_lt hgt⟩ : Fin (k₁ + 1)) from
        Fin.ne_of_val_ne hgt.ne')
  · have hsub : (⋃ k, K k)ᶜ ⊆ N ∪ (Y \ ⋃ k, K k) := by
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl hxN
      · exact Or.inr ⟨hxN, hx⟩
    have hYdiff0 : μ (Y \ ⋃ k, K k) = 0 := by
      refine le_antisymm ?_ zero_le
      have hle_k : ∀ k : ℕ, μ (Y \ ⋃ n, K n) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
        intro k
        have hsubk : Y \ ⋃ n, K n ⊆ Y \ ⋃ i : Fin (k + 1), (buildSeq k).1 i := by
          intro x ⟨hxY, hnot⟩
          refine ⟨hxY, fun hmem => hnot ?_⟩
          rcases mem_iUnion.mp hmem with ⟨i, hi⟩
          refine mem_iUnion.mpr ⟨i.1, ?_⟩
          have heq : (buildSeq k).1 i = K i.1 := by
            have := hbuild_le (Nat.lt_succ_iff.mp i.2) (Fin.last i.1)
            exact this
          rwa [← heq]
        exact (measure_mono hsubk).trans (buildSeq k).2.2.2.2.le
      have htend : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
          rw [ENNReal.inv_lt_one]; norm_num)
      exact ge_of_tendsto' htend hle_k
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hN_null, hYdiff0, add_zero]))) zero_le

/-- Power inequality `(a + b) ^ s ≤ 2 ^ s * (a ^ s + b ^ s)` for `a, b : ℝ≥0∞` and `0 < s`. -/
lemma ennreal_add_rpow_le {a b : ℝ≥0∞} {s : ℝ} (hs : 0 < s) :
    (a + b) ^ s ≤ (2 : ℝ≥0∞) ^ s * (a ^ s + b ^ s) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ s ≤ (2 * max a b) ^ s := ENNReal.rpow_le_rpow h1 hs.le
    _ = (2 : ℝ≥0∞) ^ s * (max a b) ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs.le
    _ ≤ (2 : ℝ≥0∞) ^ s * (a ^ s + b ^ s) := by
        gcongr
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact le_add_self
        · rw [max_eq_left hba]; exact le_self_add

/-- On a compact 0-dimensional subset `K` of a metric space with `μH[s] K = 0`, any nonempty clopen
piece `C ⊆ K` can be partitioned into finitely many nonempty clopen subsets of `K` with small
diameter and arbitrarily small sum of `s`-th powers of diameters. -/
lemma zeroDim_clopen_partition_step {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s)
    {K : Set X} (hK_cpt : IsCompact K)
    (hK_basis : IsTopologicalBasis {C : Set K | IsClopen C})
    (hK_zero : (Measure.hausdorffMeasure s : Measure X) K = 0)
    {C : Set K} (hC_clopen : IsClopen C) (_hC_ne : C.Nonempty)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ P : Finset (Set K),
      (∀ D ∈ P, D.Nonempty ∧ IsClopen D ∧ D ⊆ C) ∧
      (P : Set (Set K)).PairwiseDisjoint id ∧
      (⋃ D ∈ P, D = C) ∧
      (∀ D ∈ P, Metric.ediam (Subtype.val '' D) ≤ ENNReal.ofReal δ) ∧
      (∑ D ∈ P, (Metric.ediam (Subtype.val '' D)) ^ s < ENNReal.ofReal η) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have hC_zero : (Measure.hausdorffMeasure s : Measure X) (Subtype.val '' C) = 0 :=
    measure_mono_null (Subtype.coe_image_subset K C) hK_zero
  let c2 : ℝ := (2 : ℝ) ^ s
  have hc2_pos : 0 < c2 := Real.rpow_pos_of_pos zero_lt_two s
  let η' : ℝ := η / (3 * c2)
  have hη'_pos : 0 < η' := div_pos hη (by positivity)
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ
  -- Extract a countable cover of `Subtype.val '' C` with `ediam ≤ ofReal δ'` and sum `< ofReal η'`
  have hcov : ∃ t : ℕ → Set X,
      Subtype.val '' C ⊆ ⋃ i, t i ∧
      (∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal δ') ∧
      (∑' i, (Metric.ediam (t i)) ^ s) < ENNReal.ofReal η' := by
    have hinf0 : (⨅ (t : ℕ → Set X) (_ : Subtype.val '' C ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal δ'),
        ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ s) = 0 := by
      have hle := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
        ⨅ (t : ℕ → Set X) (_ : Subtype.val '' C ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ r),
          ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ s)
        (ENNReal.ofReal δ') (ENNReal.ofReal_pos.mpr hδ'_pos)
      have happly := Measure.hausdorffMeasure_apply (X := X) s (Subtype.val '' C)
      rw [hC_zero] at happly
      exact le_antisymm (hle.trans happly.symm.le) zero_le
    have hlt : (⨅ (t : ℕ → Set X) (_ : Subtype.val '' C ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal δ'),
        ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ s) < ENNReal.ofReal η' := by
      rw [hinf0]; exact ENNReal.ofReal_pos.mpr hη'_pos
    rcases iInf_lt_iff.mp hlt with ⟨t, ht1⟩
    rcases iInf_lt_iff.mp ht1 with ⟨hsub, ht2⟩
    rcases iInf_lt_iff.mp ht2 with ⟨hdiam, hsum⟩
    refine ⟨t, hsub, hdiam, lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hsum⟩
    by_cases hne : (t i).Nonempty
    · simp only [hne, ciSup_pos, le_rfl]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs]
      exact zero_le
  obtain ⟨t, ht_sub, ht_diam, ht_sum⟩ := hcov
  -- Thicken each `t i` slightly to an open set `O i`
  let τ : ℕ → ℝ := fun i => min (δ' / 2) ((η' * (2⁻¹ : ℝ) ^ (i + 1)) ^ (1 / s) / 2)
  have hτ_pos : ∀ i, 0 < τ i := fun i =>
    lt_min (half_pos hδ'_pos) (div_pos (Real.rpow_pos_of_pos (by positivity) _) zero_lt_two)
  have hτ_le_δ : ∀ i, 2 * τ i ≤ δ' := fun i => by
    have h1 : τ i ≤ δ' / 2 := min_le_left _ _
    linarith
  have hτ_pow : ∀ i, (ENNReal.ofReal (2 * τ i)) ^ s ≤ ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1)) := by
    intro i
    have h2τ : 2 * τ i ≤ (η' * (2⁻¹ : ℝ) ^ (i + 1)) ^ (1 / s) := by
      have h1 : τ i ≤ (η' * (2⁻¹ : ℝ) ^ (i + 1)) ^ (1 / s) / 2 := min_le_right _ _
      linarith
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos zero_lt_two (hτ_pos i))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 * τ i) ^ s ≤ ((η' * (2⁻¹ : ℝ) ^ (i + 1)) ^ (1 / s)) ^ s :=
          Real.rpow_le_rpow (by linarith [hτ_pos i]) h2τ hs.le
      _ = η' * (2⁻¹ : ℝ) ^ (i + 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
  let O : ℕ → Set X := fun i => Metric.thickening (τ i) (t i)
  have hO_diam : ∀ i, Metric.ediam (O i) ≤ Metric.ediam (t i) + ENNReal.ofReal (2 * τ i) := by
    intro i
    rw [Metric.ediam_le_iff]
    intro x hx y hy
    obtain ⟨x', hx', hxx'⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨y', hy', hyy'⟩ := Metric.mem_thickening_iff.mp hy
    calc edist x y ≤ edist x x' + edist x' y' + edist y' y := by
          calc edist x y ≤ edist x y' + edist y' y := edist_triangle _ _ _
            _ ≤ (edist x x' + edist x' y') + edist y' y := by gcongr; exact edist_triangle _ _ _
      _ ≤ ENNReal.ofReal (τ i) + Metric.ediam (t i) + ENNReal.ofReal (τ i) := by
          gcongr
          · rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxx'.le
          · exact Metric.edist_le_ediam_of_mem hx' hy'
          · rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal hyy'.le
      _ = Metric.ediam (t i) + (ENNReal.ofReal (τ i) + ENNReal.ofReal (τ i)) := by ring
      _ = Metric.ediam (t i) + ENNReal.ofReal (2 * τ i) := by
          rw [← ENNReal.ofReal_add (hτ_pos i).le (hτ_pos i).le, two_mul]
  have hO_diam_le : ∀ i, Metric.ediam (O i) ≤ ENNReal.ofReal δ := by
    intro i
    calc Metric.ediam (O i) ≤ Metric.ediam (t i) + ENNReal.ofReal (2 * τ i) := hO_diam i
      _ ≤ ENNReal.ofReal δ' + ENNReal.ofReal δ' :=
          add_le_add (ht_diam i) (ENNReal.ofReal_le_ofReal (hτ_le_δ i))
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add hδ'_pos.le hδ'_pos.le]; congr 1; dsimp only [δ']; ring
  have hC_cpt : IsCompact (Subtype.val '' C) := (hC_clopen.isClosed.isCompact).image continuous_subtype_val
  obtain ⟨F, hF_cov⟩ := hC_cpt.elim_finite_subcover O (fun _ => Metric.isOpen_thickening)
    (ht_sub.trans (iUnion_mono fun i => Metric.self_subset_thickening (hτ_pos i) (t i)))
  -- Shrink each `O i` (`i ∈ F`) to a clopen subset `U i` of `C`
  have hpt : ∀ x ∈ C, ∃ (i : ℕ) (_ : i ∈ F) (B : Set K),
      IsClopen B ∧ x ∈ B ∧ B ⊆ Subtype.val ⁻¹' (O i) := by
    intro x hxC
    rcases mem_iUnion₂.mp (hF_cov ⟨x, hxC, rfl⟩) with ⟨i, hiF, hxi⟩
    have hopen : IsOpen (Subtype.val ⁻¹' (O i) : Set K) :=
      Metric.isOpen_thickening.preimage continuous_subtype_val
    obtain ⟨B, hB_clopen, hxB, hBO⟩ := hK_basis.mem_nhds_iff.mp (hopen.mem_nhds hxi)
    exact ⟨i, hiF, B, hB_clopen, hxB, hBO⟩
  have hC_cpt_K : IsCompact C := hC_clopen.isClosed.isCompact
  let Bcov : K → Set K := fun x =>
    if hx : x ∈ C then (hpt x hx).choose_spec.choose_spec.choose else ∅
  let Icov : K → ℕ := fun x =>
    if hx : x ∈ C then (hpt x hx).choose else 0
  have hBcov_open : ∀ x, IsOpen (Bcov x) := by
    intro x; dsimp only [Bcov]; split_ifs with hx
    · exact (hpt x hx).choose_spec.choose_spec.choose_spec.1.isOpen
    · exact isOpen_empty
  obtain ⟨S, hS_cov⟩ := hC_cpt_K.elim_finite_subcover Bcov hBcov_open (fun x hx => by
    refine mem_iUnion.mpr ⟨x, ?_⟩
    simp only [Bcov, dif_pos hx]
    exact (hpt x hx).choose_spec.choose_spec.choose_spec.2.1)
  let U : ℕ → Set K := fun i => C ∩ ⋃ (x ∈ S) (_ : x ∈ C ∧ Icov x = i), Bcov x
  have hU_clopen : ∀ i, IsClopen (U i) := by
    intro i
    refine hC_clopen.inter (isClopen_biUnion_finset fun x _ => isClopen_iUnion_of_finite fun hx => ?_)
    simp only [Bcov, dif_pos hx.1]
    exact (hpt x hx.1).choose_spec.choose_spec.choose_spec.1
  have hU_sub : ∀ i, U i ⊆ C ∩ Subtype.val ⁻¹' (O i) := by
    intro i y ⟨hyC, hyU⟩
    refine ⟨hyC, ?_⟩
    rcases mem_iUnion₂.mp hyU with ⟨x, _, hy'⟩
    rcases mem_iUnion.mp hy' with ⟨⟨hxC, hIx⟩, hyB⟩
    simp only [Icov, dif_pos hxC] at hIx
    simp only [Bcov, dif_pos hxC] at hyB
    rw [← hIx]
    exact (hpt x hxC).choose_spec.choose_spec.choose_spec.2.2 hyB
  have hU_cov : ⋃ i ∈ F, U i = C := by
    apply Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_left)
    intro y hyC
    rcases mem_iUnion₂.mp (hS_cov hyC) with ⟨x, hxS, hyx⟩
    have hxC : x ∈ C := by
      by_contra hnot
      simp [Bcov, dif_neg hnot] at hyx
    have hIxF : Icov x ∈ F := by
      simp only [Icov, dif_pos hxC]
      exact (hpt x hxC).choose_spec.choose
    exact mem_biUnion hIxF ⟨hyC, mem_biUnion hxS (mem_iUnion.mpr ⟨⟨hxC, rfl⟩, hyx⟩)⟩
  -- Disjointify `U i` over `i ∈ F`
  let m := F.card
  let e : Fin m ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let D : Fin m → Set K := fun k => U (e k).1 \ ⋃ (l : Fin m) (_ : l.1 < k.1), U (e l).1
  have hD_clopen : ∀ k, IsClopen (D k) := fun k =>
    (hU_clopen (e k).1).diff
      (isClopen_iUnion_of_finite fun l => isClopen_iUnion_of_finite fun _ => hU_clopen (e l).1)
  have hD_sub_C : ∀ k, D k ⊆ C := fun k => sdiff_subset.trans inter_subset_left
  have hD_sub_O : ∀ k, Subtype.val '' (D k) ⊆ O (e k).1 := by
    rintro k _ ⟨y, hyD, rfl⟩
    exact (hU_sub (e k).1 hyD.1).2
  have hD_disj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (D k₁) (D k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hy₂.2 (mem_iUnion₂.mpr ⟨k₁, hlt, hy₁.1⟩)
    · exact hy₁.2 (mem_iUnion₂.mpr ⟨k₂, hgt, hy₂.1⟩)
  have hD_cov : ⋃ k : Fin m, D k = C := by
    apply Subset.antisymm (iUnion_subset hD_sub_C)
    intro y hyC
    have hex : ∃ a : ℕ, ∃ ha : a < m, y ∈ U (e ⟨a, ha⟩).1 := by
      have : y ∈ ⋃ i ∈ F, U i := hU_cov.symm ▸ hyC
      rcases mem_iUnion₂.mp this with ⟨i, hiF, hyi⟩
      let k := e.symm ⟨i, hiF⟩
      exact ⟨k.1, k.2, by simpa [k] using hyi⟩
    let a := Nat.find hex
    obtain ⟨ha, hya⟩ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨⟨a, ha⟩, hya, ?_⟩
    intro hprev
    rcases mem_iUnion₂.mp hprev with ⟨l, hla, hyl⟩
    exact Nat.find_min hex hla ⟨l.2, hyl⟩
  let Kidx : Finset (Fin m) := Finset.univ.filter (fun k => (D k).Nonempty)
  let P : Finset (Set K) := Kidx.image D
  have hD_inj : Set.InjOn D (Kidx : Set (Fin m)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hk₁).2
    exact Set.disjoint_left.mp (hD_disj k₁ k₂ hne) hy (heq ▸ hy)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
    exact ⟨(Finset.mem_filter.mp hk).2, hD_clopen k, hD_sub_C k⟩
  · intro A₁ hA₁ A₂ hA₂ hne
    rcases Finset.mem_image.mp hA₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨k₂, _, rfl⟩
    exact hD_disj k₁ k₂ (fun h => hne (congrArg D h))
  · apply Subset.antisymm (iUnion₂_subset fun A hA => by
      rcases Finset.mem_image.mp hA with ⟨k, _, rfl⟩; exact hD_sub_C k)
    intro y hyC
    have : y ∈ ⋃ k, D k := hD_cov.symm ▸ hyC
    rcases mem_iUnion.mp this with ⟨k, hyk⟩
    have hk : k ∈ Kidx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hyk⟩⟩
    exact mem_biUnion (Finset.mem_image_of_mem D hk) hyk
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨k, _, rfl⟩
    exact (Metric.ediam_mono (hD_sub_O k)).trans (hO_diam_le (e k).1)
  · rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq => hD_inj hk₁ hk₂ heq)]
    have hsum_le_F : ∑ k ∈ Kidx, (Metric.ediam (Subtype.val '' D k)) ^ s ≤
        ∑ i ∈ F, (Metric.ediam (O i)) ^ s := by
      calc ∑ k ∈ Kidx, (Metric.ediam (Subtype.val '' D k)) ^ s
          ≤ ∑ k : Fin m, (Metric.ediam (O (e k).1)) ^ s :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _) |>.trans
              (Finset.sum_le_sum fun k _ => ENNReal.rpow_le_rpow (Metric.ediam_mono (hD_sub_O k)) hs.le)
        _ = ∑ i ∈ F, (Metric.ediam (O i)) ^ s := by
            rw [← Finset.sum_attach F]
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hsum_O : ∑ i ∈ F, (Metric.ediam (O i)) ^ s < ENNReal.ofReal η := by
      have hterm : ∀ i, (Metric.ediam (O i)) ^ s ≤
          (2 : ℝ≥0∞) ^ s * ((Metric.ediam (t i)) ^ s + ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1))) := by
        intro i
        calc (Metric.ediam (O i)) ^ s
            ≤ (Metric.ediam (t i) + ENNReal.ofReal (2 * τ i)) ^ s :=
              ENNReal.rpow_le_rpow (hO_diam i) hs.le
          _ ≤ (2 : ℝ≥0∞) ^ s * ((Metric.ediam (t i)) ^ s + (ENNReal.ofReal (2 * τ i)) ^ s) :=
              ennreal_add_rpow_le hs
          _ ≤ (2 : ℝ≥0∞) ^ s * ((Metric.ediam (t i)) ^ s + ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1))) := by
              gcongr; exact hτ_pow i
      have htsum_tau : ∑' i : ℕ, ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1)) = ENNReal.ofReal η' := by
        have hgeom : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
          have : (fun i : ℕ => (2⁻¹ : ℝ≥0∞) ^ (i + 1)) = fun i => (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ i := by
            ext i; rw [pow_succ']
          rw [this, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          have hsub1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
            apply ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
            rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
          rw [hsub1, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
            (ENNReal.inv_ne_top.mpr two_ne_zero)]
        calc ∑' i : ℕ, ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1))
            = ∑' i : ℕ, ENNReal.ofReal η' * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
              congr 1; ext i
              rw [ENNReal.ofReal_mul hη'_pos.le, ENNReal.ofReal_pow (by positivity),
                ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          _ = ENNReal.ofReal η' * ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) := ENNReal.tsum_mul_left
          _ = ENNReal.ofReal η' := by rw [hgeom, mul_one]
      have h2s : (2 : ℝ≥0∞) ^ s = ENNReal.ofReal c2 := by
        dsimp only [c2]
        rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      calc ∑ i ∈ F, (Metric.ediam (O i)) ^ s
          ≤ ∑' i : ℕ, (Metric.ediam (O i)) ^ s := ENNReal.sum_le_tsum F
        _ ≤ ∑' i : ℕ, (2 : ℝ≥0∞) ^ s * ((Metric.ediam (t i)) ^ s + ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1))) :=
            ENNReal.tsum_le_tsum hterm
        _ = (2 : ℝ≥0∞) ^ s * ((∑' i : ℕ, (Metric.ediam (t i)) ^ s) + ∑' i : ℕ, ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1))) := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
        _ = ENNReal.ofReal c2 * ((∑' i : ℕ, (Metric.ediam (t i)) ^ s) + ENNReal.ofReal η') := by
            rw [h2s, htsum_tau]
        _ ≤ ENNReal.ofReal c2 * (ENNReal.ofReal η' + ENNReal.ofReal η') := by
            gcongr
        _ = ENNReal.ofReal (c2 * (η' + η')) := by
            rw [← ENNReal.ofReal_add hη'_pos.le hη'_pos.le, ← ENNReal.ofReal_mul hc2_pos.le]
        _ < ENNReal.ofReal η := by
            apply (ENNReal.ofReal_lt_ofReal_iff hη).mpr
            dsimp only [η']
            have : c2 * (η / (3 * c2) + η / (3 * c2)) = 2 / 3 * η := by
              have hne : c2 ≠ 0 := hc2_pos.ne'
              field_simp; ring
            linarith
    exact lt_of_le_of_lt hsum_le_F hsum_O

/-- Nested clopen partition sequence on a nonempty compact 0-dimensional subset `K` with
`μH[s] K = 0`. -/
lemma zeroDim_nested_partitions {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s)
    {K : Set X} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    (hK_basis : IsTopologicalBasis {C : Set K | IsClopen C})
    (hK_zero : (Measure.hausdorffMeasure s : Measure X) K = 0)
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ P : ℕ → Finset (Set K),
      (∀ m, (P m).Nonempty) ∧
      (∀ m, ∀ D ∈ P m, D.Nonempty ∧ IsClopen D) ∧
      (∀ m, (P m : Set (Set K)).PairwiseDisjoint id) ∧
      (∀ m, ⋃ D ∈ P m, D = Set.univ) ∧
      (∀ m, ∀ D ∈ P (m + 1), ∃ C ∈ P m, D ⊆ C) ∧
      (∀ m, (P m).card ≤ (P (m + 1)).card) ∧
      (∀ m, ∀ D ∈ P m, Metric.ediam (Subtype.val '' D) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m)) ∧
      (∀ m, ∑ D ∈ P m, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ m) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have : Nonempty K := hK_ne.to_subtype
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let refinePart (Q : Finset (Set K)) (hQ_ne : Q.Nonempty)
      (hQ_clopen : ∀ C ∈ Q, C.Nonempty ∧ IsClopen C)
      (hQ_disj : (Q : Set (Set K)).PairwiseDisjoint id)
      (hQ_cov : ⋃ C ∈ Q, C = Set.univ) (m : ℕ) :
      {P' : Finset (Set K) //
        P'.Nonempty ∧
        (∀ D ∈ P', D.Nonempty ∧ IsClopen D) ∧
        (P' : Set (Set K)).PairwiseDisjoint id ∧
        (⋃ D ∈ P', D = Set.univ) ∧
        (∀ D ∈ P', ∃ C ∈ Q, D ⊆ C) ∧
        Q.card ≤ P'.card ∧
        (∀ D ∈ P', Metric.ediam (Subtype.val '' D) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 1))) ∧
        (∑ D ∈ P', (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ (m + 1))} := by
    let δ : ℝ := (2⁻¹ : ℝ) ^ (m + 1)
    let η : ℝ := (2⁻¹ : ℝ) ^ (m + 1) / (Q.card * L ^ s)
    have hQcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ_ne)
    have hLs_pos : 0 < L ^ s := Real.rpow_pos_of_pos hL_pos s
    have hδ_pos : 0 < δ := by positivity
    have hη_pos : 0 < η := div_pos (by positivity) (mul_pos hQcard_pos hLs_pos)
    have hpiece : ∀ C ∈ Q, ∃ PC : Finset (Set K),
        (∀ D ∈ PC, D.Nonempty ∧ IsClopen D ∧ D ⊆ C) ∧
        (PC : Set (Set K)).PairwiseDisjoint id ∧
        (⋃ D ∈ PC, D = C) ∧
        (∀ D ∈ PC, Metric.ediam (Subtype.val '' D) ≤ ENNReal.ofReal δ) ∧
        (∑ D ∈ PC, (Metric.ediam (Subtype.val '' D)) ^ s < ENNReal.ofReal η) :=
      fun C hC => zeroDim_clopen_partition_step hs hK_cpt hK_basis hK_zero
        (hQ_clopen C hC).2 (hQ_clopen C hC).1 hδ_pos hη_pos
    let subP : Set K → Finset (Set K) := fun C => if hC : C ∈ Q then (hpiece C hC).choose else ∅
    let P' : Finset (Set K) := Q.biUnion subP
    have hsubP_ne : ∀ C ∈ Q, (subP C).Nonempty := by
      intro C hC
      simp only [subP, dif_pos hC]
      obtain ⟨x, hxC⟩ := (hQ_clopen C hC).1
      have : x ∈ ⋃ D ∈ (hpiece C hC).choose, D := (hpiece C hC).choose_spec.2.2.1.symm ▸ hxC
      rcases mem_iUnion₂.mp this with ⟨D, hD, _⟩
      exact ⟨D, hD⟩
    have hsubP_disj_sets : ∀ C₁ ∈ Q, ∀ C₂ ∈ Q, C₁ ≠ C₂ → Disjoint (subP C₁) (subP C₂) := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Finset.disjoint_left]
      intro D hD₁ hD₂
      simp only [subP, dif_pos hC₁] at hD₁
      simp only [subP, dif_pos hC₂] at hD₂
      obtain ⟨x, hxD⟩ := ((hpiece C₁ hC₁).choose_spec.1 D hD₁).1
      exact Set.disjoint_left.mp (hQ_disj hC₁ hC₂ hne)
        (((hpiece C₁ hC₁).choose_spec.1 D hD₁).2.2 hxD)
        (((hpiece C₂ hC₂).choose_spec.1 D hD₂).2.2 hxD)
    refine ⟨P', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hQ_ne
      obtain ⟨D, hD⟩ := hsubP_ne C hC
      exact ⟨D, Finset.mem_biUnion.mpr ⟨C, hC, hD⟩⟩
    · intro D hD
      rcases Finset.mem_biUnion.mp hD with ⟨C, hC, hDC⟩
      simp only [subP, dif_pos hC] at hDC
      have hspec := (hpiece C hC).choose_spec.1 D hDC
      exact ⟨hspec.1, hspec.2.1⟩
    · intro D₁ hD₁ D₂ hD₂ hne
      rcases Finset.mem_biUnion.mp hD₁ with ⟨C₁, hC₁, hD₁C⟩
      rcases Finset.mem_biUnion.mp hD₂ with ⟨C₂, hC₂, hD₂C⟩
      simp only [subP, dif_pos hC₁] at hD₁C
      simp only [subP, dif_pos hC₂] at hD₂C
      by_cases hCeq : C₁ = C₂
      · subst hCeq
        exact (hpiece C₁ hC₁).choose_spec.2.1 hD₁C hD₂C hne
      · exact (hQ_disj hC₁ hC₂ hCeq).mono
          ((hpiece C₁ hC₁).choose_spec.1 D₁ hD₁C).2.2
          ((hpiece C₂ hC₂).choose_spec.1 D₂ hD₂C).2.2
    · apply Subset.antisymm (subset_univ _)
      intro x _
      have : x ∈ ⋃ C ∈ Q, C := hQ_cov.symm ▸ mem_univ x
      rcases mem_iUnion₂.mp this with ⟨C, hC, hxC⟩
      have : x ∈ ⋃ D ∈ (hpiece C hC).choose, D := (hpiece C hC).choose_spec.2.2.1.symm ▸ hxC
      rcases mem_iUnion₂.mp this with ⟨D, hDC, hxD⟩
      exact mem_biUnion (Finset.mem_biUnion.mpr ⟨C, hC, by simpa [subP, dif_pos hC] using hDC⟩) hxD
    · intro D hD
      rcases Finset.mem_biUnion.mp hD with ⟨C, hC, hDC⟩
      simp only [subP, dif_pos hC] at hDC
      exact ⟨C, hC, ((hpiece C hC).choose_spec.1 D hDC).2.2⟩
    · calc Q.card = ∑ _C ∈ Q, 1 := by simp
        _ ≤ ∑ C ∈ Q, (subP C).card :=
            Finset.sum_le_sum fun C hC => Finset.card_pos.mpr (hsubP_ne C hC)
        _ = P'.card := (Finset.card_biUnion fun C₁ hC₁ C₂ hC₂ hne =>
            hsubP_disj_sets C₁ hC₁ C₂ hC₂ hne).symm
    · intro D hD
      rcases Finset.mem_biUnion.mp hD with ⟨C, hC, hDC⟩
      simp only [subP, dif_pos hC] at hDC
      exact (hpiece C hC).choose_spec.2.2.2.1 D hDC
    · rw [Finset.sum_biUnion fun C₁ hC₁ C₂ hC₂ hne => hsubP_disj_sets C₁ hC₁ C₂ hC₂ hne]
      have hCbound : ∀ C ∈ Q,
          ∑ D ∈ subP C, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s ≤
            ENNReal.ofReal (L ^ s * η) := by
        intro C hC
        simp only [subP, dif_pos hC]
        calc ∑ D ∈ (hpiece C hC).choose, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s
            = ∑ D ∈ (hpiece C hC).choose, (ENNReal.ofReal L) ^ s * (Metric.ediam (Subtype.val '' D)) ^ s := by
              refine Finset.sum_congr rfl fun D _ => ENNReal.mul_rpow_of_nonneg _ _ hs.le
          _ = (ENNReal.ofReal L) ^ s * ∑ D ∈ (hpiece C hC).choose, (Metric.ediam (Subtype.val '' D)) ^ s := by
              rw [← Finset.mul_sum]
          _ ≤ (ENNReal.ofReal L) ^ s * ENNReal.ofReal η := by
              gcongr; exact (hpiece C hC).choose_spec.2.2.2.2.le
          _ = ENNReal.ofReal (L ^ s * η) := by
              rw [ENNReal.ofReal_rpow_of_pos hL_pos, ← ENNReal.ofReal_mul hLs_pos.le]
      calc ∑ C ∈ Q, ∑ D ∈ subP C, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s
          ≤ ∑ _C ∈ Q, ENNReal.ofReal (L ^ s * η) := Finset.sum_le_sum hCbound
        _ = (Q.card : ℝ≥0∞) * ENNReal.ofReal (L ^ s * η) := by simp
        _ = ENNReal.ofReal ((Q.card : ℝ) * (L ^ s * η)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 1)) := by
            congr 1; dsimp only [η]; field_simp [hQcard_pos.ne', hLs_pos.ne']
        _ = (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hP0_ex := zeroDim_clopen_partition_step hs hK_cpt hK_basis hK_zero
    isClopen_univ Set.univ_nonempty zero_lt_one (div_pos zero_lt_one (Real.rpow_pos_of_pos hL_pos s))
  let P0 : Finset (Set K) := hP0_ex.choose
  have hP0_ne : P0.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty K›
    have : x ∈ ⋃ D ∈ P0, D := hP0_ex.choose_spec.2.2.1.symm ▸ mem_univ x
    rcases mem_iUnion₂.mp this with ⟨D, hD, _⟩
    exact ⟨D, hD⟩
  have hP0_sum : ∑ D ∈ P0, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ 0 := by
    calc ∑ D ∈ P0, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s
        = (ENNReal.ofReal L) ^ s * ∑ D ∈ P0, (Metric.ediam (Subtype.val '' D)) ^ s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ENNReal.mul_rpow_of_nonneg _ _ hs.le
      _ ≤ (ENNReal.ofReal L) ^ s * ENNReal.ofReal (1 / L ^ s) := by
          gcongr; exact hP0_ex.choose_spec.2.2.2.2.le
      _ = ENNReal.ofReal (L ^ s * (1 / L ^ s)) := by
          rw [ENNReal.ofReal_rpow_of_pos hL_pos, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hL_pos s).le]
      _ = 1 := by
          rw [mul_one_div_cancel (Real.rpow_pos_of_pos hL_pos s).ne', ENNReal.ofReal_one]
      _ = (2⁻¹ : ℝ≥0∞) ^ 0 := by simp
  let Part : ∀ m : ℕ,
      {Q : Finset (Set K) //
        Q.Nonempty ∧
        (∀ D ∈ Q, D.Nonempty ∧ IsClopen D) ∧
        (Q : Set (Set K)).PairwiseDisjoint id ∧
        (⋃ D ∈ Q, D = Set.univ) ∧
        (∀ D ∈ Q, Metric.ediam (Subtype.val '' D) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m)) ∧
        (∑ D ∈ Q, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ m)} :=
    Nat.rec
      ⟨P0, hP0_ne, fun D hD => ⟨(hP0_ex.choose_spec.1 D hD).1, (hP0_ex.choose_spec.1 D hD).2.1⟩,
        hP0_ex.choose_spec.2.1, hP0_ex.choose_spec.2.2.1,
        fun D hD => by simpa using hP0_ex.choose_spec.2.2.2.1 D hD, hP0_sum⟩
      (fun m prev =>
        let r := refinePart prev.1 prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2.1 m
        ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩)
  exact ⟨fun m => (Part m).1,
    fun m => (Part m).2.1,
    fun m => (Part m).2.2.1,
    fun m => (Part m).2.2.2.1,
    fun m => (Part m).2.2.2.2.1,
    fun m D hD => (refinePart (Part m).1 (Part m).2.1 (Part m).2.2.1 (Part m).2.2.2.1 (Part m).2.2.2.2.1 m).2.2.2.2.2.1 D hD,
    fun m => (refinePart (Part m).1 (Part m).2.1 (Part m).2.2.1 (Part m).2.2.2.1 (Part m).2.2.2.2.1 m).2.2.2.2.2.2.1,
    fun m => (Part m).2.2.2.2.2.1,
    fun m => (Part m).2.2.2.2.2.2⟩

/-- Ultrametric + clopen partition sequence on a nonempty compact 0-dimensional subset `K` with
`μH[s] K = 0`. -/
lemma zeroDim_ultrametric {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {s : ℝ} (hs : 0 < s)
    {K : Set X} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    (hK_basis : IsTopologicalBasis {C : Set K | IsClopen C})
    (hK_zero : (Measure.hausdorffMeasure s : Measure X) K = 0)
    {L r_cap : ℝ} (hL : 1 ≤ L) (hr_cap : 0 < r_cap) :
    ∃ (ρ : K → K → ℝ) (P : ℕ → Finset (Set K)),
      (∀ x, ρ x x = 0) ∧
      (∀ x y, ρ x y = ρ y x) ∧
      (∀ x y z, ρ x z ≤ ρ x y + ρ y z) ∧
      (∀ x y, 0 ≤ ρ x y ∧ ρ x y ≤ r_cap) ∧
      Continuous (Function.uncurry ρ) ∧
      -- Lower bound on small sets
      (∀ A : Set K, (∀ x ∈ A, ∀ y ∈ A, ρ x y ≤ r_cap / 2) →
        μ (Subtype.val '' A) ≤ (⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (ρ x y)) ^ s) ∧
      -- Upper bound via `P m`
      (∀ m, (∀ D ∈ P m, D.Nonempty ∧ IsClopen D) ∧ (⋃ D ∈ P m, D = Set.univ)) ∧
      Tendsto (fun m => ⨆ D ∈ P m, Metric.ediam (Subtype.val '' D)) atTop (𝓝 0) ∧
      Tendsto (fun m => ⨆ D ∈ P m, ⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) atTop (𝓝 0) ∧
      (∀ m, ∑ D ∈ P m, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ m) ∧
      (∀ m, ∑ D ∈ P m, (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) ^ s ≤ μ K + (2⁻¹ : ℝ≥0∞) ^ m) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have : Nonempty K := hK_ne.to_subtype
  obtain ⟨P, hP_ne, hP_clopen, hP_disj, hP_cov, hP_ref, hP_card_mono, hP_diam, hP_sum⟩ :=
    zeroDim_nested_partitions hs hK_cpt hK_ne hK_basis hK_zero hL
  have hP_ref_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ D ∈ P m₂, ∃ C ∈ P m₁, D ⊆ C := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro D hD; exact ⟨D, hD, Subset.rfl⟩
    | @step k _ ih =>
      intro D hD
      obtain ⟨C', hC', hDC'⟩ := hP_ref k D hD
      obtain ⟨C, hC, hC'C⟩ := ih C' hC'
      exact ⟨C, hC, hDC'.trans hC'C⟩
  have hP_card_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (P m₁).card ≤ (P m₂).card := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hP_card_mono k)
  -- Unique piece containing `x` at level `m`
  have hP_mem_ex : ∀ (m : ℕ) (x : K), ∃ D ∈ P m, x ∈ D := by
    intro m x
    have hxU : x ∈ ⋃ D ∈ P m, D := (hP_cov m).symm ▸ mem_univ x
    rcases mem_iUnion₂.mp hxU with ⟨D, hD, hxD⟩
    exact ⟨D, hD, hxD⟩
  let piece : ℕ → K → Set K := fun m x => (hP_mem_ex m x).choose
  have hpiece_mem : ∀ m x, piece m x ∈ P m := fun m x => (hP_mem_ex m x).choose_spec.1
  have hx_mem_piece : ∀ m x, x ∈ piece m x := fun m x => (hP_mem_ex m x).choose_spec.2
  have hpiece_eq : ∀ {m x D}, D ∈ P m → x ∈ D → piece m x = D := by
    intro m x D hD hxD
    by_contra hne
    exact Set.disjoint_left.mp (hP_disj m (hpiece_mem m x) hD hne) (hx_mem_piece m x) hxD
  have hpiece_anti : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ x, piece m₂ x ⊆ piece m₁ x := by
    intro m₁ m₂ hle x
    obtain ⟨C, hC, hsub⟩ := hP_ref_le hle (piece m₂ x) (hpiece_mem m₂ x)
    have hxC : x ∈ C := hsub (hx_mem_piece m₂ x)
    rwa [hpiece_eq hC hxC]
  -- Weights `w m D`
  let w : ℕ → Set K → ℝ := fun m D =>
    ((μ (Subtype.val '' D)).toReal + 1 / ((2 : ℝ) ^ m * (P m).card)) ^ (1 / s)
  have hw_pos : ∀ m D, 0 < w m D := by
    intro m D
    have hcard : (0 : ℝ) < (P m).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hP_ne m))
    exact Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)) _
  have hw_mono : ∀ {m₁ m₂ : ℕ} {D₁ D₂ : Set K}, m₁ ≤ m₂ → D₂ ⊆ D₁ → w m₂ D₂ ≤ w m₁ D₁ := by
    intro m₁ m₂ D₁ D₂ hle hsub
    have hcard1 : (0 : ℝ) < (P m₁).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hP_ne m₁))
    have hcard_le : ((P m₁).card : ℝ) ≤ ((P m₂).card : ℝ) := Nat.cast_le.mpr (hP_card_le hle)
    have hpow_le : (2 : ℝ) ^ m₁ ≤ (2 : ℝ) ^ m₂ := by gcongr; norm_num
    have hμ_le : (μ (Subtype.val '' D₂)).toReal ≤ (μ (Subtype.val '' D₁)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (image_mono hsub))
    have herr_le : 1 / ((2 : ℝ) ^ m₂ * (P m₂).card) ≤ 1 / ((2 : ℝ) ^ m₁ * (P m₁).card) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul hpow_le hcard_le hcard1.le (by positivity))
    exact Real.rpow_le_rpow (add_nonneg ENNReal.toReal_nonneg (by positivity))
      (add_le_add hμ_le herr_le) (by positivity)
  have hw_pow_s : ∀ m D, (ENNReal.ofReal (w m D)) ^ s =
      μ (Subtype.val '' D) + ENNReal.ofReal (1 / ((2 : ℝ) ^ m * (P m).card)) := by
    intro m D
    have hcard : (0 : ℝ) < (P m).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hP_ne m))
    rw [ENNReal.ofReal_rpow_of_pos (hw_pos m D)]
    dsimp only [w]
    rw [← Real.rpow_mul (add_nonneg ENNReal.toReal_nonneg (by positivity)),
      one_div_mul_cancel hs.ne', Real.rpow_one,
      ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  -- `sup_{D ∈ P m} w m D → 0` using compactness + atomlessness of `μ`
  have hw_tendsto : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ D ∈ P m, w m D < ε := by
    intro ε hε
    have hεs : 0 < ε ^ s := Real.rpow_pos_of_pos hε s
    have hball_small : ∀ x : K, ∃ δx : ℝ, 0 < δx ∧
        μ (Metric.ball x.1 δx) < ENNReal.ofReal (ε ^ s / 2) := by
      intro x
      have hInter : ⋂ k : ℕ, Metric.ball x.1 (1 / ((k : ℝ) + 1)) = {x.1} := by
        ext y; simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
        constructor
        · intro h
          apply dist_eq_zero.mp
          refine le_antisymm (le_of_forall_pos_le_add fun a ha => ?_) dist_nonneg
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha
          linarith [h k]
        · rintro rfl k; simp; positivity
      have hanti : Antitone (fun k : ℕ => Metric.ball x.1 (1 / ((k : ℝ) + 1))) := by
        intro i j hij
        refine Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) ?_)
        have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
        linarith
      have htend := MeasureTheory.tendsto_measure_iInter_atTop
        (s := fun k : ℕ => Metric.ball x.1 (1 / ((k : ℝ) + 1)))
        (fun k => (Metric.isOpen_ball (x := x.1) (ε := 1 / ((k : ℝ) + 1))).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩
      have hμ0 : μ (⋂ k : ℕ, Metric.ball x.1 (1 / ((k : ℝ) + 1))) = 0 := by
        rw [hInter, measure_singleton]
      rw [hμ0] at htend
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hεs)))).exists
      exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
    choose δx hδx_pos hδx_μ using hball_small
    obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : K => Subtype.val ⁻¹' Metric.ball x.1 (δx x / 2))
      (fun x => Metric.isOpen_ball.preimage continuous_subtype_val)
      (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hδx_pos x))⟩)
    have hS_ne : S.Nonempty := by
      obtain ⟨x⟩ := ‹Nonempty K›
      rcases mem_iUnion₂.mp (hS_cov (mem_univ x)) with ⟨y, hyS, _⟩
      exact ⟨y, hyS⟩
    let δ₀ : ℝ := (S.image fun x => δx x / 2).min' (hS_ne.image _)
    have hδ₀_pos : 0 < δ₀ := by
      rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact half_pos (hδx_pos x)
    obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one hδ₀_pos (show (2⁻¹ : ℝ) < 1 by norm_num)
    obtain ⟨M₂, hM₂⟩ := exists_pow_lt_of_lt_one (half_pos hεs) (show (2⁻¹ : ℝ) < 1 by norm_num)
    refine ⟨max M₁ M₂, fun m hm D hD => ?_⟩
    obtain ⟨y, hyD⟩ := (hP_clopen m D hD).1
    rcases mem_iUnion₂.mp (hS_cov (mem_univ y)) with ⟨x₀, hx₀S, hyx₀⟩
    have hδ₀_le : δ₀ ≤ δx x₀ / 2 :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx₀S)
    have hD_sub_ball : Subtype.val '' D ⊆ Metric.ball x₀.1 (δx x₀) := by
      rintro _ ⟨z, hzD, rfl⟩
      rw [Metric.mem_ball]
      have hz_img : z.1 ∈ Subtype.val '' D := ⟨z, hzD, rfl⟩
      have hy_img : y.1 ∈ Subtype.val '' D := ⟨y, hyD, rfl⟩
      have hzy_ed : edist z.1 y.1 ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) :=
        (Metric.edist_le_ediam_of_mem hz_img hy_img).trans (hP_diam m D hD)
      have hzy : dist z.1 y.1 ≤ (2⁻¹ : ℝ) ^ m := by
        rw [edist_dist] at hzy_ed
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hzy_ed
      have hm1 : (2⁻¹ : ℝ) ^ m < δ₀ :=
        lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_trans (le_max_left _ _) hm)) hM₁
      have hyx₀' : dist y.1 x₀.1 < δx x₀ / 2 := hyx₀
      calc dist z.1 x₀.1 ≤ dist z.1 y.1 + dist y.1 x₀.1 := dist_triangle _ _ _
        _ < δ₀ + δx x₀ / 2 := add_lt_add (lt_of_le_of_lt hzy hm1) hyx₀'
        _ ≤ δx x₀ / 2 + δx x₀ / 2 := add_le_add_left hδ₀_le _
        _ = δx x₀ := add_halves _
    have hμD : (μ (Subtype.val '' D)).toReal < ε ^ s / 2 := by
      have hlt := lt_of_le_of_lt (measure_mono hD_sub_ball) (hδx_μ x₀)
      have hto := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      rwa [ENNReal.toReal_ofReal (half_pos hεs).le] at hto
    have herr : 1 / ((2 : ℝ) ^ m * (P m).card) < ε ^ s / 2 := by
      have hcard1 : (1 : ℝ) ≤ (P m).card := Nat.one_le_cast.mpr (Finset.card_pos.mpr (hP_ne m))
      calc 1 / ((2 : ℝ) ^ m * (P m).card) ≤ 1 / (2 : ℝ) ^ m :=
            one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hcard1)
        _ = (2⁻¹ : ℝ) ^ m := by rw [inv_pow, one_div]
        _ ≤ (2⁻¹ : ℝ) ^ M₂ := pow_le_pow_of_le_one (by positivity) (by norm_num) (le_trans (le_max_right _ _) hm)
        _ < ε ^ s / 2 := hM₂
    have hsum_lt : (μ (Subtype.val '' D)).toReal + 1 / ((2 : ℝ) ^ m * (P m).card) < ε ^ s := by linarith
    have hcard_pos : (0 : ℝ) < (P m).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hP_ne m))
    calc w m D = ((μ (Subtype.val '' D)).toReal + 1 / ((2 : ℝ) ^ m * (P m).card)) ^ (1 / s) := rfl
      _ < (ε ^ s) ^ (1 / s) :=
          Real.rpow_lt_rpow (add_nonneg ENNReal.toReal_nonneg (by positivity)) hsum_lt (by positivity)
      _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hs.ne', Real.rpow_one]
  -- Define the ultrametric `ρ` (capped at `r_cap`)
  have hsep : ∀ x y : K, x ≠ y → ∃ m : ℕ, piece m x ≠ piece m y := by
    intro x y hxy
    have hdpos : 0 < dist x.1 y.1 := dist_pos.mpr (fun h => hxy (Subtype.ext h))
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hdpos (show (2⁻¹ : ℝ) < 1 by norm_num)
    refine ⟨m, fun heq => ?_⟩
    have hyD : y ∈ piece m x := heq ▸ hx_mem_piece m y
    have hx_img : x.1 ∈ Subtype.val '' piece m x := ⟨x, hx_mem_piece m x, rfl⟩
    have hy_img : y.1 ∈ Subtype.val '' piece m x := ⟨y, hyD, rfl⟩
    have hed : edist x.1 y.1 ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) :=
      (Metric.edist_le_ediam_of_mem hx_img hy_img).trans (hP_diam m (piece m x) (hpiece_mem m x))
    rw [edist_dist] at hed
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
    linarith
  -- For `x ≠ y`, if they share no piece at level 0, assign `r_cap`; else assign `min (w m D) r_cap`
  -- at the largest `m` where `piece m x = piece m y`.
  let ρ : K → K → ℝ := fun x y =>
    if h : x = y then 0
    else if h0 : piece 0 x = piece 0 y then
      let k := Nat.find (hsep x y h) - 1
      min (w k (piece k x)) r_cap
    else r_cap
  have hρ_le_w : ∀ (m : ℕ) {D : Set K} (hD : D ∈ P m) {x y : K},
      x ∈ D → y ∈ D → ρ x y ≤ min (w m D) r_cap := by
    intro m D hD x y hxD hyD
    by_cases hxy : x = y
    · simp only [ρ, dif_pos hxy]
      exact le_min (hw_pos m D).le hr_cap.le
    · have hpm : piece m x = D := hpiece_eq hD hxD
      have hpmy : piece m y = D := hpiece_eq hD hyD
      have hsame_m : piece m x = piece m y := hpm.trans hpmy.symm
      have hsame_0 : piece 0 x = piece 0 y := by
        have hx0 : x ∈ piece 0 x := hx_mem_piece 0 x
        have hy0 : y ∈ piece 0 x := hpiece_anti (Nat.zero_le m) x (hsame_m ▸ hx_mem_piece m y)
        exact (hpiece_eq (hpiece_mem 0 x) hy0).symm
      simp only [ρ, dif_neg hxy, dif_pos hsame_0]
      let n := Nat.find (hsep x y hxy)
      have hm_lt_n : m < n := by
        by_contra hge
        push Not at hge
        have hn_ne : piece n x ≠ piece n y := Nat.find_spec (hsep x y hxy)
        have hx_n : x ∈ piece n x := hx_mem_piece n x
        have hy_n : y ∈ piece n x := by
          have hsub : piece m x ⊆ piece n x := hpiece_anti hge x
          exact hsub (hsame_m ▸ hx_mem_piece m y)
        exact hn_ne (hpiece_eq (hpiece_mem n x) hy_n).symm
      have hm_le_k : m ≤ n - 1 := Nat.le_sub_one_of_lt hm_lt_n
      have hsub : piece (n - 1) x ⊆ D := hpm ▸ hpiece_anti hm_le_k x
      exact min_le_min_right r_cap (hw_mono hm_le_k hsub)
  have hρ_eq_find : ∀ {x y : K} (hxy : x ≠ y) (h0 : piece 0 x = piece 0 y),
      let k := Nat.find (hsep x y hxy) - 1
      piece k x = piece k y ∧ piece (k + 1) x ≠ piece (k + 1) y ∧
      ρ x y = min (w k (piece k x)) r_cap := by
    intro x y hxy h0
    let n := Nat.find (hsep x y hxy)
    have hn_pos : 0 < n := by
      by_contra hle
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hle
      have := Nat.find_spec (hsep x y hxy)
      rw [show Nat.find (hsep x y hxy) = 0 from hn0] at this
      exact this h0
    have hk_succ : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
    have hsame_k : piece (n - 1) x = piece (n - 1) y := by
      by_contra hne
      exact Nat.find_min (hsep x y hxy) (Nat.sub_lt hn_pos zero_lt_one) hne
    refine ⟨hsame_k, ?_, ?_⟩
    · rw [hk_succ]; exact Nat.find_spec (hsep x y hxy)
    · simp only [ρ, dif_neg hxy, dif_pos h0]
  have hρ_symm : ∀ x y, ρ x y = ρ y x := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [ρ]
    · have hyx : y ≠ x := Ne.symm hxy
      by_cases h0 : piece 0 x = piece 0 y
      · have h0' : piece 0 y = piece 0 x := h0.symm
        have hfind_eq : Nat.find (hsep x y hxy) = Nat.find (hsep y x hyx) := by
          congr 1; ext m; exact ne_comm
        obtain ⟨hsame, _, hval⟩ := hρ_eq_find hxy h0
        obtain ⟨_, _, hval'⟩ := hρ_eq_find hyx h0'
        rw [hval, hval', hfind_eq]
        have hsame' : piece (Nat.find (hsep y x hyx) - 1) x = piece (Nat.find (hsep y x hyx) - 1) y := by
          rwa [← hfind_eq]
        rw [hsame']
      · have h0' : piece 0 y ≠ piece 0 x := fun h => h0 h.symm
        simp only [ρ, dif_neg hxy, dif_neg hyx, dif_neg h0, dif_neg h0']
  have hρ_ultra : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z) := by
    intro x y z
    by_cases hxz : x = z
    · subst hxz
      simp only [ρ, dif_pos rfl]
      have hnonneg : 0 ≤ ρ x y := by
        by_cases hxy : x = y
        · simp [ρ, hxy]
        · simp only [ρ, dif_neg hxy]
          split_ifs
          · exact le_min (hw_pos _ _).le hr_cap.le
          · exact hr_cap.le
      exact le_max_of_le_left hnonneg
    · by_cases hxy : x = y
      · subst hxy; exact le_max_right _ _
      · by_cases hyz : y = z
        · subst hyz; exact le_max_left _ _
        · by_cases h0xy : piece 0 x = piece 0 y
          · by_cases h0yz : piece 0 y = piece 0 z
            · obtain ⟨hs1, _, hv1⟩ := hρ_eq_find hxy h0xy
              obtain ⟨hs2, _, hv2⟩ := hρ_eq_find hyz h0yz
              let k₁ := Nat.find (hsep x y hxy) - 1
              let k₂ := Nat.find (hsep y z hyz) - 1
              rcases le_total k₁ k₂ with hle | hle
              · have hD : piece k₁ x ∈ P k₁ := hpiece_mem k₁ x
                have hxD : x ∈ piece k₁ x := hx_mem_piece k₁ x
                have hzD : z ∈ piece k₁ x := by
                  have hyD : y ∈ piece k₁ x := hs1 ▸ hx_mem_piece k₁ y
                  have hsub : piece k₂ y ⊆ piece k₁ y := hpiece_anti hle y
                  rw [← hs1] at hsub
                  exact hsub (hs2 ▸ hx_mem_piece k₂ z)
                exact (hρ_le_w k₁ hD hxD hzD).trans (hv1 ▸ le_max_left _ _)
              · have hD : piece k₂ y ∈ P k₂ := hpiece_mem k₂ y
                have hzD : z ∈ piece k₂ y := hs2 ▸ hx_mem_piece k₂ z
                have hxD : x ∈ piece k₂ y := by
                  have hsub : piece k₁ y ⊆ piece k₂ y := hpiece_anti hle y
                  exact hsub (hs1.symm ▸ hx_mem_piece k₁ x)
                exact (hρ_le_w k₂ hD hxD hzD).trans (hv2 ▸ le_max_right _ _)
            · have hv2 : ρ y z = r_cap := by simp only [ρ, dif_neg hyz, dif_neg h0yz]
              have hle : ρ x z ≤ r_cap := by
                simp only [ρ, dif_neg hxz]
                split_ifs
                · exact min_le_right _ _
                · exact le_rfl
              exact hle.trans (hv2 ▸ le_max_right _ _)
          · have hv1 : ρ x y = r_cap := by simp only [ρ, dif_neg hxy, dif_neg h0xy]
            have hle : ρ x z ≤ r_cap := by
              simp only [ρ, dif_neg hxz]
              split_ifs
              · exact min_le_right _ _
              · exact le_rfl
            exact hle.trans (hv1 ▸ le_max_left _ _)
  have hρ_nonneg : ∀ x y, 0 ≤ ρ x y := fun x y => by
    by_cases hxy : x = y
    · simp [ρ, hxy]
    · simp only [ρ, dif_neg hxy]
      split_ifs
      · exact le_min (hw_pos _ _).le hr_cap.le
      · exact hr_cap.le
  have hρ_le_cap : ∀ x y, ρ x y ≤ r_cap := fun x y => by
    by_cases hxy : x = y
    · simp [ρ, hxy, hr_cap.le]
    · simp only [ρ, dif_neg hxy]
      split_ifs
      · exact min_le_right _ _
      · exact le_rfl
  have hρ_tri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z := fun x y z =>
    (hρ_ultra x y z).trans (max_le (le_add_of_nonneg_right (hρ_nonneg y z))
      (le_add_of_nonneg_left (hρ_nonneg x y)))
  have hρ_cont : Continuous (Function.uncurry ρ) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, y₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := hw_tendsto (ε / 2) (half_pos hε)
    have hOx : IsOpen (piece m x₀) := (hP_clopen m _ (hpiece_mem m x₀)).2.isOpen
    have hOy : IsOpen (piece m y₀) := (hP_clopen m _ (hpiece_mem m y₀)).2.isOpen
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hOx x₀ (hx_mem_piece m x₀)
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hOy y₀ (hx_mem_piece m y₀)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨x, y⟩ hxy
    have hx : x ∈ piece m x₀ := hB₁ (lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hxy (min_le_left _ _)))
    have hy : y ∈ piece m y₀ := hB₂ (lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hxy (min_le_right _ _)))
    have hxx₀ : ρ x x₀ < ε / 2 :=
      lt_of_le_of_lt ((hρ_le_w m (hpiece_mem m x₀) hx (hx_mem_piece m x₀)).trans (min_le_left _ _))
        (hm m le_rfl _ (hpiece_mem m x₀))
    have hyy₀ : ρ y y₀ < ε / 2 :=
      lt_of_le_of_lt ((hρ_le_w m (hpiece_mem m y₀) hy (hx_mem_piece m y₀)).trans (min_le_left _ _))
        (hm m le_rfl _ (hpiece_mem m y₀))
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, abs_lt]
    constructor
    · have h1 := hρ_tri x₀ x y₀
      have h2 := hρ_tri x y y₀
      rw [hρ_symm x₀ x] at h1
      have h3 : ρ x₀ y₀ ≤ ρ x x₀ + ρ x y + ρ y y₀ := by linarith
      linarith
    · have h1 := hρ_tri x x₀ y
      have h2 := hρ_tri x₀ y₀ y
      rw [hρ_symm y₀ y] at h2
      have h3 : ρ x y ≤ ρ x x₀ + ρ x₀ y₀ + ρ y y₀ := by linarith
      linarith
  refine ⟨ρ, P, fun x => by simp [ρ], hρ_symm, hρ_tri, fun x y => ⟨hρ_nonneg x y, hρ_le_cap x y⟩,
    hρ_cont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Lower bound on small sets `A`
    intro A hAsmall
    by_cases hsub : A.Subsingleton
    · rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · simp
      · simp [measure_singleton]
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨x₀, hx₀A, y₀, hy₀A, hxy₀⟩ := hsub
      -- All points of `A` must lie in the same piece of `P 0` (else `ρ x y = r_cap > r_cap / 2`)
      have hsame0 : ∀ x ∈ A, ∀ y ∈ A, piece 0 x = piece 0 y := by
        intro x hxA y hyA
        by_contra hne0
        have hxy : x ≠ y := fun h => hne0 (congrArg (piece 0) h)
        have hval : ρ x y = r_cap := by simp only [ρ, dif_neg hxy, dif_neg hne0]
        linarith [hAsmall x hxA y hyA]
      -- Find largest `m` such that `A` is contained in a single piece of `P m`
      have hnot_all : ∃ m : ℕ, ¬ ∀ x ∈ A, ∀ y ∈ A, piece m x = piece m y := by
        obtain ⟨m, hm⟩ := hsep x₀ y₀ hxy₀
        exact ⟨m, fun h => hm (h x₀ hx₀A y₀ hy₀A)⟩
      let n := Nat.find hnot_all
      have hn_pos : 0 < n := by
        by_contra hle
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos hle
        have := Nat.find_spec hnot_all
        rw [show Nat.find hnot_all = 0 from hn0] at this
        exact this hsame0
      let k := n - 1
      have hk_same : ∀ x ∈ A, ∀ y ∈ A, piece k x = piece k y := by
        by_contra hne
        exact Nat.find_min hnot_all (Nat.sub_lt hn_pos zero_lt_one) hne
      have hk1_not : ¬ ∀ x ∈ A, ∀ y ∈ A, piece (k + 1) x = piece (k + 1) y := by
        rw [Nat.sub_add_cancel hn_pos]
        exact Nat.find_spec hnot_all
      push Not at hk1_not
      obtain ⟨a, haA, b, hbA, hab_ne⟩ := hk1_not
      have hab : a ≠ b := fun h => hab_ne (congrArg (piece (k + 1)) h)
      have hfind_ab : Nat.find (hsep a b hab) = k + 1 := by
        apply le_antisymm
        · exact Nat.find_min' (hsep a b hab) hab_ne
        · by_contra hlt
          push Not at hlt
          have hle : Nat.find (hsep a b hab) ≤ k := Nat.lt_succ_iff.mp hlt
          have hsub_a := hpiece_anti hle a
          have hsub_b := hpiece_anti hle b
          have hspec := Nat.find_spec (hsep a b hab)
          have hba : b ∈ piece (Nat.find (hsep a b hab)) a :=
            hsub_a (hk_same a haA b hbA ▸ hx_mem_piece k b)
          exact hspec (hpiece_eq (hpiece_mem _ a) hba).symm
      have hρab : ρ a b = min (w k (piece k a)) r_cap := by
        simp only [ρ, dif_neg hab, dif_pos (hsame0 a haA b hbA), hfind_ab, Nat.add_sub_cancel]
      have hw_lt_cap : w k (piece k a) < r_cap := by
        have hle := hAsmall a haA b hbA
        rw [hρab] at hle
        by_contra hge
        push Not at hge
        rw [min_eq_right hge] at hle
        linarith
      have hρab_eq : ρ a b = w k (piece k a) := by
        rw [hρab, min_eq_left hw_lt_cap.le]
      have hA_sub : A ⊆ piece k a := fun x hxA => hk_same a haA x hxA ▸ hx_mem_piece k x
      calc μ (Subtype.val '' A)
          ≤ μ (Subtype.val '' piece k a) := measure_mono (image_mono hA_sub)
        _ ≤ μ (Subtype.val '' piece k a) + ENNReal.ofReal (1 / ((2 : ℝ) ^ k * (P k).card)) := le_self_add
        _ = (ENNReal.ofReal (w k (piece k a))) ^ s := (hw_pow_s k (piece k a)).symm
        _ = (ENNReal.ofReal (ρ a b)) ^ s := by rw [hρab_eq]
        _ ≤ (⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (ρ x y)) ^ s := by
            gcongr
            exact le_iSup₂_of_le a haA (le_iSup₂_of_le b hbA le_rfl)
  · intro m
    exact ⟨hP_clopen m, hP_cov m⟩
  · -- `sup_{D ∈ P m} ediam D → 0`
    have hle : ∀ m, (⨆ D ∈ P m, Metric.ediam (Subtype.val '' D)) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := fun m =>
      iSup₂_le fun D hD => hP_diam m D hD
    have htend : Tendsto (fun m : ℕ => ENNReal.ofReal ((2⁻¹ : ℝ) ^ m)) atTop (𝓝 0) := by
      have : (fun m : ℕ => ENNReal.ofReal ((2⁻¹ : ℝ) ^ m)) = fun m => (2⁻¹ : ℝ≥0∞) ^ m := by
        ext m; rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      rw [this]
      exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ => zero_le) hle
  · -- `sup_{D ∈ P m} ediam_ρ D → 0`
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · refine ⟨0, fun m _ => by simp [hεtop]⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      obtain ⟨M, hM⟩ := hw_tendsto ε.toReal hε_pos
      refine ⟨M, fun m hm => iSup₂_le fun D hD => iSup₂_le fun x hx => iSup₂_le fun y hy => ?_⟩
      have hle : ρ x y ≤ ε.toReal :=
        ((hρ_le_w m hD hx hy).trans (min_le_left _ _)).trans (hM m hm D hD).le
      exact (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_toReal_le)
  · intro m
    exact hP_sum m
  · intro m
    have hterm : ∀ D ∈ P m,
        (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) ^ s ≤
          μ (Subtype.val '' D) + ENNReal.ofReal (1 / ((2 : ℝ) ^ m * (P m).card)) := by
      intro D hD
      rw [← hw_pow_s m D]
      gcongr
      exact iSup₂_le fun x hx => iSup₂_le fun y hy =>
        ENNReal.ofReal_le_ofReal ((hρ_le_w m hD hx hy).trans (min_le_left _ _))
    have hdisj_img : (P m : Set (Set K)).PairwiseDisjoint (fun D => Subtype.val '' D) := by
      intro D₁ hD₁ D₂ hD₂ hne
      exact Set.disjoint_image_of_injective Subtype.val_injective (hP_disj m hD₁ hD₂ hne)
    have hsum_μ : ∑ D ∈ P m, μ (Subtype.val '' D) = μ K := by
      rw [← measure_biUnion_finset hdisj_img (fun D hD =>
        (hP_clopen m D hD).2.isClosed.isCompact.image continuous_subtype_val |>.measurableSet)]
      congr 1
      ext x
      simp only [mem_iUnion, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨D, _, hxK, _⟩; exact hxK
      · intro hxK
        have : (⟨x, hxK⟩ : K) ∈ ⋃ D ∈ P m, D := (hP_cov m).symm ▸ mem_univ _
        rcases mem_iUnion₂.mp this with ⟨D, hD, hxD⟩
        exact ⟨D, hD, hxK, hxD⟩
    have hcard_pos : (0 : ℝ) < (P m).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hP_ne m))
    calc ∑ D ∈ P m, (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) ^ s
        ≤ ∑ D ∈ P m, (μ (Subtype.val '' D) + ENNReal.ofReal (1 / ((2 : ℝ) ^ m * (P m).card))) :=
          Finset.sum_le_sum hterm
      _ = (∑ D ∈ P m, μ (Subtype.val '' D)) +
            ((P m).card : ℝ≥0∞) * ENNReal.ofReal (1 / ((2 : ℝ) ^ m * (P m).card)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = μ K + ENNReal.ofReal ((P m).card * (1 / ((2 : ℝ) ^ m * (P m).card))) := by
          rw [hsum_μ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = μ K + (2⁻¹ : ℝ≥0∞) ^ m := by
          congr 1
          have : ((P m).card : ℝ) * (1 / ((2 : ℝ) ^ m * (P m).card)) = (2⁻¹ : ℝ) ^ m := by
            rw [inv_pow, one_div, mul_inv, ← mul_assoc, mul_comm ((P m).card : ℝ),
              mul_assoc, mul_inv_cancel₀ hcard_pos.ne', mul_one]
          rw [this, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat]

/-- Whitney shell extension of a continuous pseudometric `ρ` on a compact nonempty subset `K ⊆ X`
(bounded by `r_cap`) to a continuous pseudometric `dK` on `X`, supported inside an open
neighborhood `W ⊇ K` and Lipschitz on every compact subset of `Kᶜ`. -/
lemma whitney_extension {X : Type u} [MetricSpace X] [CompactSpace X]
    {K W : Set X} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    (hW_open : IsOpen W) (hKW : K ⊆ W)
    {r_cap : ℝ} (hr_cap : 0 < r_cap)
    (ρ : K → K → ℝ)
    (hρ_self : ∀ x, ρ x x = 0)
    (hρ_symm : ∀ x y, ρ x y = ρ y x)
    (hρ_tri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hρ_bound : ∀ x y, 0 ≤ ρ x y ∧ ρ x y ≤ r_cap)
    (hρ_cont : Continuous (Function.uncurry ρ)) :
    ∃ dK : X → X → ℝ,
      (∀ x, dK x x = 0) ∧
      (∀ x y, dK x y = dK y x) ∧
      (∀ x y z, dK x z ≤ dK x y + dK y z) ∧
      (∀ x y, 0 ≤ dK x y ∧ dK x y ≤ 2 * r_cap) ∧
      Continuous (Function.uncurry dK) ∧
      (∀ (x y : K), dK x.1 y.1 = ρ x y) ∧
      (∀ x ∉ W, ∀ y ∉ W, dK x y = 0) ∧
      (∀ F : Set X, IsCompact F → Disjoint F K →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ F, ∀ y ∈ F, dK x y ≤ C * dist x y) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  rcases hK_ne with ⟨p₀, hp₀⟩
  have hK_ne' : K.Nonempty := ⟨p₀, hp₀⟩
  let p₀K : K := ⟨p₀, hp₀⟩
  -- Kuratowski map `ι : K → C(K, ℝ)`
  let ι : K → C(K, ℝ) := fun x =>
    ⟨fun z => ρ x z - ρ p₀K z,
     (hρ_cont.comp (continuous_const.prodMk continuous_id)).sub
       (hρ_cont.comp (continuous_const.prodMk continuous_id))⟩
  have hι_norm : ∀ x : K, ‖ι x‖ ≤ r_cap := fun x => by
    rw [ContinuousMap.norm_le _ hr_cap.le]
    intro z
    change |ρ x z - ρ p₀K z| ≤ r_cap
    rw [abs_le]
    have h1 := hρ_tri x p₀K z
    have h2 := hρ_tri p₀K x z
    rw [hρ_symm p₀K x] at h2
    have hb := (hρ_bound x p₀K).2
    constructor <;> linarith
  have hι_dist : ∀ x y : K, dist (ι x) (ι y) = ρ x y := by
    intro x y
    rw [dist_eq_norm]
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (hρ_bound x y).1]
      intro z
      change |ρ x z - ρ p₀K z - (ρ y z - ρ p₀K z)| ≤ ρ x y
      rw [sub_sub_sub_cancel_right, abs_le]
      have h1 := hρ_tri x y z
      have h2 := hρ_tri y x z
      rw [hρ_symm y x] at h2
      constructor <;> linarith
    · have h := ContinuousMap.norm_coe_le_norm (ι x - ι y) y
      change |ρ x y - ρ p₀K y - (ρ y y - ρ p₀K y)| ≤ ‖ι x - ι y‖ at h
      rw [sub_sub_sub_cancel_right, hρ_self y, sub_zero, abs_of_nonneg (hρ_bound x y).1] at h
      exact h
  have hι_cont : Continuous ι := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont_x₀ : Continuous (fun x : K => ρ x x₀) :=
      hρ_cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨δ, hδ, hδ_ok⟩ := Metric.continuousAt_iff.mp hcont_x₀.continuousAt ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rw [hι_dist x x₀]
    have h1 := hδ_ok hx
    rw [hρ_self x₀, Real.dist_eq, sub_zero, abs_of_nonneg (hρ_bound x x₀).1] at h1
    exact h1
  -- Whitney shell decomposition of `Kᶜ`
  let M : ℝ := Metric.diam (Set.univ : Set X) + 1
  have hM_pos : 0 < M := by linarith [Metric.diam_nonneg (s := (Set.univ : Set X))]
  have hinf_lt_M : ∀ x : X, Metric.infDist x K < M := by
    intro x
    have hle : Metric.infDist x K ≤ dist x p₀ := Metric.infDist_le_dist_of_mem hp₀
    have hd : dist x p₀ ≤ Metric.diam (Set.univ : Set X) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ p₀)
    linarith
  let shell : ℕ → Set X := fun n =>
    {x : X | M * (2⁻¹ : ℝ) ^ (n + 1) ≤ Metric.infDist x K ∧ Metric.infDist x K ≤ M * (2⁻¹ : ℝ) ^ n}
  have hshell_cpt : ∀ n, IsCompact (shell n) := fun n =>
    ((isClosed_le continuous_const (Metric.continuous_infDist_pt K)).inter
      (isClosed_le (Metric.continuous_infDist_pt K) continuous_const)).isCompact
  have hcov_shell : ∀ n : ℕ, ∃ S : Finset X,
      (∀ c ∈ S, c ∈ shell n) ∧
      shell n ⊆ ⋃ c ∈ S, Metric.ball c (M * (2⁻¹ : ℝ) ^ (n + 3)) := by
    intro n
    have hr_pos : 0 < M * (2⁻¹ : ℝ) ^ (n + 3) := by positivity
    obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := (hshell_cpt n).elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball)
      (fun x hx => mem_biUnion hx (Metric.mem_ball_self hr_pos))
    exact ⟨hS_fin.toFinset, fun c hc => hS_sub (hS_fin.mem_toFinset.mp hc), by
      intro x hx
      rcases mem_iUnion₂.mp (hS_cov hx) with ⟨c, hcS, hxc⟩
      exact mem_biUnion (hS_fin.mem_toFinset.mpr hcS) hxc⟩
  choose Sc hSc_mem hSc_cov using hcov_shell
  -- Nearest point in `K` for each `c : X`
  have hnear : ∀ c : X, ∃ p : K, dist c p.1 = Metric.infDist c K := by
    intro c
    obtain ⟨p, hpK, hp_eq⟩ := hK_cpt.exists_infDist_eq_dist hK_ne' c
    exact ⟨⟨p, hpK⟩, hp_eq.symm⟩
  choose nearP hnearP using hnear
  -- Bump functions `ψ n c x = max 0 (M * 2^{-(n+2)} - dist x c)`
  let ψ : ℕ → X → X → ℝ := fun n c x => max 0 (M * (2⁻¹ : ℝ) ^ (n + 2) - dist x c)
  have hψ_nonneg : ∀ n c x, 0 ≤ ψ n c x := fun _ _ _ => le_max_left _ _
  have hψ_lip : ∀ n c x y, |ψ n c x - ψ n c y| ≤ dist x y := by
    intro n c x y
    dsimp only [ψ]
    have h1 : |max (0 : ℝ) (M * (2⁻¹ : ℝ) ^ (n + 2) - dist x c) -
        max (0 : ℝ) (M * (2⁻¹ : ℝ) ^ (n + 2) - dist y c)| ≤
        |(M * (2⁻¹ : ℝ) ^ (n + 2) - dist x c) - (M * (2⁻¹ : ℝ) ^ (n + 2) - dist y c)| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |(M * (2⁻¹ : ℝ) ^ (n + 2) - dist x c) - (M * (2⁻¹ : ℝ) ^ (n + 2) - dist y c)| =
        |dist y c - dist x c| := by ring_nf
    calc |max (0 : ℝ) (M * (2⁻¹ : ℝ) ^ (n + 2) - dist x c) -
          max (0 : ℝ) (M * (2⁻¹ : ℝ) ^ (n + 2) - dist y c)|
        ≤ |dist y c - dist x c| := h2 ▸ h1
      _ ≤ dist y x := abs_dist_sub_le y x c
      _ = dist x y := dist_comm y x
  have hψ_pos_bounds : ∀ {n c x}, c ∈ Sc n → 0 < ψ n c x →
      M * (2⁻¹ : ℝ) ^ (n + 2) < Metric.infDist x K ∧
      Metric.infDist x K < M * (2⁻¹ : ℝ) ^ n + M * (2⁻¹ : ℝ) ^ (n + 2) := by
    intro n c x hc hpos
    have hd : dist x c < M * (2⁻¹ : ℝ) ^ (n + 2) := by
      dsimp only [ψ] at hpos
      have := lt_of_lt_of_le hpos (le_rfl)
      by_contra hge
      push Not at hge
      rw [max_eq_left (by linarith)] at hpos
      exact lt_irrefl _ hpos
    have hcmem := hSc_mem n c hc
    have htri1 : Metric.infDist c K ≤ dist c x + Metric.infDist x K := by
      linarith [Metric.infDist_le_infDist_add_dist (x := c) (y := x) (s := K)]
    have htri2 : Metric.infDist x K ≤ dist x c + Metric.infDist c K := by
      linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := c) (s := K)]
    rw [dist_comm c x] at htri1
    have hpow_eq : M * (2⁻¹ : ℝ) ^ (n + 1) = M * (2⁻¹ : ℝ) ^ (n + 2) + M * (2⁻¹ : ℝ) ^ (n + 2) := by
      ring
    constructor <;> linarith [hcmem.1, hcmem.2]
  -- Shell level sum `Slevel n x = ∑ c ∈ Sc n, ψ n c x`
  let Slevel : ℕ → X → ℝ := fun n x => ∑ c ∈ Sc n, ψ n c x
  let Nlevel : ℕ → X → C(K, ℝ) := fun n x => ∑ c ∈ Sc n, ψ n c x • ι (nearP c)
  have hSlevel_zero_of_lt : ∀ {n : ℕ} {x : X},
      Metric.infDist x K ≤ M * (2⁻¹ : ℝ) ^ (n + 2) → Slevel n x = 0 := by
    intro n x hle
    refine Finset.sum_eq_zero fun c hc => ?_
    refine le_antisymm (not_lt.mp fun hpos => ?_) (hψ_nonneg n c x)
    exact not_lt_of_ge hle (hψ_pos_bounds hc hpos).1
  have hSlevel_zero_of_gt : ∀ {n : ℕ} {x : X},
      M * (2⁻¹ : ℝ) ^ n + M * (2⁻¹ : ℝ) ^ (n + 2) ≤ Metric.infDist x K → Slevel n x = 0 := by
    intro n x hge
    refine Finset.sum_eq_zero fun c hc => ?_
    refine le_antisymm (not_lt.mp fun hpos => ?_) (hψ_nonneg n c x)
    exact not_lt_of_ge hge (hψ_pos_bounds hc hpos).2
  have hNlevel_zero_of_lt : ∀ {n : ℕ} {x : X},
      Metric.infDist x K ≤ M * (2⁻¹ : ℝ) ^ (n + 2) → Nlevel n x = 0 := by
    intro n x hle
    refine Finset.sum_eq_zero fun c hc => ?_
    have h0 : ψ n c x = 0 := le_antisymm (not_lt.mp fun hpos =>
      not_lt_of_ge hle (hψ_pos_bounds hc hpos).1) (hψ_nonneg n c x)
    rw [h0, zero_smul]
  have hNlevel_zero_of_gt : ∀ {n : ℕ} {x : X},
      M * (2⁻¹ : ℝ) ^ n + M * (2⁻¹ : ℝ) ^ (n + 2) ≤ Metric.infDist x K → Nlevel n x = 0 := by
    intro n x hge
    refine Finset.sum_eq_zero fun c hc => ?_
    have h0 : ψ n c x = 0 := le_antisymm (not_lt.mp fun hpos =>
      not_lt_of_ge hge (hψ_pos_bounds hc hpos).2) (hψ_nonneg n c x)
    rw [h0, zero_smul]
  -- Every `x ∉ K` belongs to some `shell n`, where `Slevel n x > M * 2^{-(n+3)}`
  have hex_shell : ∀ x ∉ K, ∃ n : ℕ, x ∈ shell n := by
    intro x hxK
    have hd_pos : 0 < Metric.infDist x K :=
      (hK_cpt.isClosed.notMem_iff_infDist_pos hK_ne').mp hxK
    have hex : ∃ n : ℕ, M * (2⁻¹ : ℝ) ^ n < Metric.infDist x K := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd_pos hM_pos) (show (2⁻¹ : ℝ) < 1 by norm_num)
      exact ⟨n, by rwa [lt_div_iff₀' hM_pos] at hn⟩
    let n := Nat.find hex
    have hn_pos : 0 < n := by
      by_contra hle
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hle
      have hspec := Nat.find_spec hex
      rw [show Nat.find hex = 0 from hn0, pow_zero, mul_one] at hspec
      exact not_lt_of_ge (hinf_lt_M x).le hspec
    refine ⟨n - 1, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hn_pos]
      exact (Nat.find_spec hex).le
    · by_contra hgt
      push Not at hgt
      exact Nat.find_min hex (Nat.sub_lt hn_pos zero_lt_one) hgt
  have hSlevel_pos_on_shell : ∀ {n : ℕ} {x : X}, x ∈ shell n →
      M * (2⁻¹ : ℝ) ^ (n + 3) < Slevel n x := by
    intro n x hxs
    rcases mem_iUnion₂.mp (hSc_cov n hxs) with ⟨c, hcS, hxc⟩
    have hψc : M * (2⁻¹ : ℝ) ^ (n + 3) < ψ n c x := by
      have h1 : M * (2⁻¹ : ℝ) ^ (n + 2) - dist x c > M * (2⁻¹ : ℝ) ^ (n + 3) := by
        have hlt : dist x c < M * (2⁻¹ : ℝ) ^ (n + 3) := hxc
        have heq : M * (2⁻¹ : ℝ) ^ (n + 2) = M * (2⁻¹ : ℝ) ^ (n + 3) + M * (2⁻¹ : ℝ) ^ (n + 3) := by ring
        linarith
      exact lt_of_lt_of_le h1 (le_max_right _ _)
    exact lt_of_lt_of_le hψc (Finset.single_le_sum (fun c' _ => hψ_nonneg n c' x) hcS)
  -- For any `N : ℕ` and any `x` with `M * 2^{-(N+1)} ≤ infDist x K`, `Slevel n x = 0` and `Nlevel n x = 0` for `n ≥ N + 2`!
  have hcutoff_hi : ∀ {N n : ℕ} {x : X},
      M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist x K → N + 2 ≤ n →
      Slevel n x = 0 ∧ Nlevel n x = 0 := by
    intro N n x hinf hn
    have hge : M * (2⁻¹ : ℝ) ^ n + M * (2⁻¹ : ℝ) ^ (n + 2) ≤ Metric.infDist x K := by
      have h1 : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ (N + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      have h2 : (2⁻¹ : ℝ) ^ (n + 2) ≤ (2⁻¹ : ℝ) ^ (N + 4) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hn 2)
      have h3 : M * (2⁻¹ : ℝ) ^ (N + 2) + M * (2⁻¹ : ℝ) ^ (N + 4) ≤ M * (2⁻¹ : ℝ) ^ (N + 1) := by
        have : M * (2⁻¹ : ℝ) ^ (N + 2) + M * (2⁻¹ : ℝ) ^ (N + 4) =
            (5 / 8) * (M * (2⁻¹ : ℝ) ^ (N + 1)) := by ring
        rw [this]
        nlinarith [show (0 : ℝ) < M * (2⁻¹ : ℝ) ^ (N + 1) by positivity]
      nlinarith
    exact ⟨hSlevel_zero_of_gt hge, hNlevel_zero_of_gt hge⟩
  -- Define `Φraw x` using `tsum` (which is a finite sum at every `x ∉ K`)
  let Stot : X → ℝ := fun x => ∑' n : ℕ, Slevel n x
  let Ntot : X → C(K, ℝ) := fun x => ∑' n : ℕ, Nlevel n x
  have htot_eq_fin : ∀ {N : ℕ} {x : X},
      M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist x K →
      Stot x = ∑ n ∈ Finset.range (N + 2), Slevel n x ∧
      Ntot x = ∑ n ∈ Finset.range (N + 2), Nlevel n x := by
    intro N x hinf
    constructor
    · exact tsum_eq_sum fun n hn => (hcutoff_hi hinf (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))).1
    · exact tsum_eq_sum fun n hn => (hcutoff_hi hinf (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))).2
  have hStot_pos : ∀ {x : X}, x ∉ K → 0 < Stot x := by
    intro x hxK
    obtain ⟨n, hxs⟩ := hex_shell x hxK
    rw [(htot_eq_fin hxs.1).1]
    have hn_mem : n ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le (lt_trans (by positivity) (hSlevel_pos_on_shell hxs))
      (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun c _ => hψ_nonneg m c x) hn_mem)
  let Φraw : X → C(K, ℝ) := fun x =>
    if hx : x ∈ K then ι ⟨x, hx⟩ else (Stot x)⁻¹ • Ntot x
  have hΦraw_norm : ∀ x : X, ‖Φraw x‖ ≤ r_cap := by
    intro x
    dsimp only [Φraw]
    split_ifs with hx
    · exact hι_norm ⟨x, hx⟩
    · obtain ⟨n₀, hxs⟩ := hex_shell x hx
      have hSpos : 0 < Stot x := hStot_pos hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hSpos),
        (htot_eq_fin hxs.1).1, (htot_eq_fin hxs.1).2]
      have hNle : ‖∑ n ∈ Finset.range (n₀ + 2), Nlevel n x‖ ≤
          (∑ n ∈ Finset.range (n₀ + 2), Slevel n x) * r_cap := by
        calc ‖∑ n ∈ Finset.range (n₀ + 2), Nlevel n x‖
            ≤ ∑ n ∈ Finset.range (n₀ + 2), ‖Nlevel n x‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range (n₀ + 2), Slevel n x * r_cap := by
              refine Finset.sum_le_sum fun n _ => ?_
              calc ‖∑ c ∈ Sc n, ψ n c x • ι (nearP c)‖
                  ≤ ∑ c ∈ Sc n, ‖ψ n c x • ι (nearP c)‖ := norm_sum_le _ _
                _ ≤ ∑ c ∈ Sc n, ψ n c x * r_cap := by
                    refine Finset.sum_le_sum fun c _ => ?_
                    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg n c x)]
                    exact mul_le_mul_of_nonneg_left (hι_norm _) (hψ_nonneg n c x)
                _ = Slevel n x * r_cap := (Finset.sum_mul ..).symm
          _ = (∑ n ∈ Finset.range (n₀ + 2), Slevel n x) * r_cap := (Finset.sum_mul ..).symm
      have hSpos' : 0 < ∑ n ∈ Finset.range (n₀ + 2), Slevel n x := by
        rwa [← (htot_eq_fin hxs.1).1]
      calc (∑ n ∈ Finset.range (n₀ + 2), Slevel n x)⁻¹ * ‖∑ n ∈ Finset.range (n₀ + 2), Nlevel n x‖
          ≤ (∑ n ∈ Finset.range (n₀ + 2), Slevel n x)⁻¹ * ((∑ n ∈ Finset.range (n₀ + 2), Slevel n x) * r_cap) :=
            mul_le_mul_of_nonneg_left hNle (inv_pos.mpr hSpos').le
        _ = r_cap := by rw [inv_mul_cancel_left₀ hSpos'.ne']
  -- Lipschitz on any set where `infDist x K ≥ M * 2^{-(N+1)}`
  have hΦraw_lip_away : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : X, M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist x K →
        M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist y K →
        dist (Φraw x) (Φraw y) ≤ C * dist x y := by
    intro N
    let Ksum : ℝ := ∑ n ∈ Finset.range (N + 2), ((Sc n).card : ℝ)
    have hKsum_nonneg : 0 ≤ Ksum := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    let c₀ : ℝ := M * (2⁻¹ : ℝ) ^ (N + 4)
    have hc₀_pos : 0 < c₀ := by positivity
    have hS_ge_c₀ : ∀ x : X, M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist x K → c₀ ≤ Stot x := by
      intro x hinf
      have hxK : x ∉ K := fun hx => by
        rw [Metric.infDist_zero_of_mem hx] at hinf
        linarith [show (0 : ℝ) < M * (2⁻¹ : ℝ) ^ (N + 1) by positivity]
      obtain ⟨n, hxs⟩ := hex_shell x hxK
      have hn_le : n ≤ N + 1 := by
        by_contra hgt
        push Not at hgt
        have h1 : (2⁻¹ : ℝ) ^ n < (2⁻¹ : ℝ) ^ (N + 1) :=
          pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hgt
        have h2 : M * (2⁻¹ : ℝ) ^ n < M * (2⁻¹ : ℝ) ^ (N + 1) :=
          mul_lt_mul_of_pos_left h1 hM_pos
        linarith [hxs.2]
      rw [(htot_eq_fin hinf).1]
      have hn_mem : n ∈ Finset.range (N + 2) := Finset.mem_range.mpr (by omega)
      have hc_le : c₀ ≤ M * (2⁻¹ : ℝ) ^ (n + 3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hM_pos.le
      exact (hc_le.trans (hSlevel_pos_on_shell hxs).le).trans
        (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun c _ => hψ_nonneg m c x) hn_mem)
    refine ⟨2 * Ksum * r_cap / c₀,
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hKsum_nonneg) hr_cap.le) hc₀_pos.le,
      fun x y hxinf hyinf => ?_⟩
    have hxK : x ∉ K := fun hx => by
      rw [Metric.infDist_zero_of_mem hx] at hxinf
      linarith [show (0 : ℝ) < M * (2⁻¹ : ℝ) ^ (N + 1) by positivity]
    have hyK : y ∉ K := fun hy => by
      rw [Metric.infDist_zero_of_mem hy] at hyinf
      linarith [show (0 : ℝ) < M * (2⁻¹ : ℝ) ^ (N + 1) by positivity]
    have hSx_ge : c₀ ≤ Stot x := hS_ge_c₀ x hxinf
    have hSy_ge : c₀ ≤ Stot y := hS_ge_c₀ y hyinf
    have hSx_pos : 0 < Stot x := lt_of_lt_of_le hc₀_pos hSx_ge
    have hSy_pos : 0 < Stot y := lt_of_lt_of_le hc₀_pos hSy_ge
    have hSdiff : |Stot x - Stot y| ≤ Ksum * dist x y := by
      rw [(htot_eq_fin hxinf).1, (htot_eq_fin hyinf).1, ← Finset.sum_sub_distrib]
      calc |∑ n ∈ Finset.range (N + 2), (Slevel n x - Slevel n y)|
          ≤ ∑ n ∈ Finset.range (N + 2), |Slevel n x - Slevel n y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range (N + 2), ((Sc n).card : ℝ) * dist x y := by
            refine Finset.sum_le_sum fun n _ => ?_
            dsimp only [Slevel]
            rw [← Finset.sum_sub_distrib]
            calc |∑ c ∈ Sc n, (ψ n c x - ψ n c y)|
                ≤ ∑ c ∈ Sc n, |ψ n c x - ψ n c y| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _c ∈ Sc n, dist x y := Finset.sum_le_sum fun c _ => hψ_lip n c x y
              _ = ((Sc n).card : ℝ) * dist x y := by simp
        _ = Ksum * dist x y := (Finset.sum_mul ..).symm
    have hNdiff : ‖Ntot x - Ntot y‖ ≤ Ksum * r_cap * dist x y := by
      rw [(htot_eq_fin hxinf).2, (htot_eq_fin hyinf).2, ← Finset.sum_sub_distrib]
      calc ‖∑ n ∈ Finset.range (N + 2), (Nlevel n x - Nlevel n y)‖
          ≤ ∑ n ∈ Finset.range (N + 2), ‖Nlevel n x - Nlevel n y‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range (N + 2), ((Sc n).card : ℝ) * (r_cap * dist x y) := by
            refine Finset.sum_le_sum fun n _ => ?_
            dsimp only [Nlevel]
            rw [← Finset.sum_sub_distrib]
            calc ‖∑ c ∈ Sc n, (ψ n c x • ι (nearP c) - ψ n c y • ι (nearP c))‖
                ≤ ∑ c ∈ Sc n, ‖ψ n c x • ι (nearP c) - ψ n c y • ι (nearP c)‖ := norm_sum_le _ _
              _ ≤ ∑ _c ∈ Sc n, (r_cap * dist x y) := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
                  calc |ψ n c x - ψ n c y| * ‖ι (nearP c)‖
                      ≤ dist x y * r_cap :=
                        mul_le_mul (hψ_lip n c x y) (hι_norm _) (norm_nonneg _) dist_nonneg
                    _ = r_cap * dist x y := mul_comm _ _
              _ = ((Sc n).card : ℝ) * (r_cap * dist x y) := by simp
        _ = Ksum * r_cap * dist x y := by rw [← Finset.sum_mul]; ring
    -- `Φraw x - Φraw y = (Stot x)⁻¹ • (Ntot x - Ntot y) + ((Stot x)⁻¹ - (Stot y)⁻¹) • Ntot y`
    -- and `‖(Stot y)⁻¹ • Ntot y‖ = ‖Φraw y‖ ≤ r_cap`, so
    -- `((Stot x)⁻¹ - (Stot y)⁻¹) • Ntot y = ((Stot y - Stot x) / Stot x) • Φraw y`!
    have hΦx : Φraw x = (Stot x)⁻¹ • Ntot x := by simp [Φraw, dif_neg hxK]
    have hΦy : Φraw y = (Stot y)⁻¹ • Ntot y := by simp [Φraw, dif_neg hyK]
    have hsplit : Φraw x - Φraw y =
        (Stot x)⁻¹ • (Ntot x - Ntot y) + ((Stot y - Stot x) / Stot x) • Φraw y := by
      rw [hΦx, hΦy, smul_sub, smul_smul]
      have hcoef : (Stot y - Stot x) / Stot x * (Stot y)⁻¹ = (Stot x)⁻¹ - (Stot y)⁻¹ := by
        field_simp [hSx_pos.ne', hSy_pos.ne']
      rw [hcoef, sub_smul]
      abel
    rw [dist_eq_norm, hsplit]
    calc ‖(Stot x)⁻¹ • (Ntot x - Ntot y) + ((Stot y - Stot x) / Stot x) • Φraw y‖
        ≤ ‖(Stot x)⁻¹ • (Ntot x - Ntot y)‖ + ‖((Stot y - Stot x) / Stot x) • Φraw y‖ :=
          norm_add_le _ _
      _ = (Stot x)⁻¹ * ‖Ntot x - Ntot y‖ + |Stot y - Stot x| / Stot x * ‖Φraw y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hSx_pos), abs_div, abs_of_pos hSx_pos]
      _ ≤ c₀⁻¹ * (Ksum * r_cap * dist x y) + (Ksum * dist x y) / c₀ * r_cap := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (inv_anti₀ hc₀_pos hSx_ge) hNdiff (norm_nonneg _) (inv_pos.mpr hc₀_pos).le
          · rw [abs_sub_comm]
            have hdiv : |Stot x - Stot y| / Stot x ≤ Ksum * dist x y / c₀ :=
              div_le_div₀ (mul_nonneg hKsum_nonneg dist_nonneg) hSdiff hc₀_pos hSx_ge
            exact mul_le_mul hdiv (hΦraw_norm y) (norm_nonneg _)
              (div_nonneg (mul_nonneg hKsum_nonneg dist_nonneg) hc₀_pos.le)
      _ = 2 * Ksum * r_cap / c₀ * dist x y := by ring
  -- Continuity of `Φraw` on all of `X`
  have hΦraw_cont : Continuous Φraw := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀K : x₀ ∈ K
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hι_cont.continuousAt (x := ⟨x₀, hx₀K⟩)) ε hε
      refine ⟨δ₁ / 6, by positivity, fun x hx => ?_⟩
      by_cases hxK : x ∈ K
      · simp only [Φraw, dif_pos hxK, dif_pos hx₀K]
        exact hδ₁ (lt_trans hx (by linarith))
      · obtain ⟨n₀, hxs⟩ := hex_shell x hxK
        have hSpos : 0 < Stot x := hStot_pos hxK
        have hSpos' : 0 < ∑ n ∈ Finset.range (n₀ + 2), Slevel n x := by
          rwa [← (htot_eq_fin hxs.1).1]
        have hdiff : Φraw x - Φraw x₀ =
            (Stot x)⁻¹ • ∑ n ∈ Finset.range (n₀ + 2),
              ∑ c ∈ Sc n, ψ n c x • (ι (nearP c) - ι ⟨x₀, hx₀K⟩) := by
          simp only [Φraw, dif_neg hxK, dif_pos hx₀K]
          rw [(htot_eq_fin hxs.1).2]
          have hsub_eq : (∑ n ∈ Finset.range (n₀ + 2), Nlevel n x) - Stot x • ι ⟨x₀, hx₀K⟩ =
              ∑ n ∈ Finset.range (n₀ + 2), ∑ c ∈ Sc n, ψ n c x • (ι (nearP c) - ι ⟨x₀, hx₀K⟩) := by
            rw [(htot_eq_fin hxs.1).1]
            simp only [Nlevel, Slevel, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
          rw [← hsub_eq, smul_sub, smul_smul, inv_mul_cancel₀ hSpos.ne', one_smul]
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hSpos)]
        have hinfx : Metric.infDist x K < δ₁ / 6 :=
          lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hx₀K) hx
        have hterm : ∀ n ∈ Finset.range (n₀ + 2), ∀ c ∈ Sc n,
            ‖ψ n c x • (ι (nearP c) - ι ⟨x₀, hx₀K⟩)‖ ≤ ψ n c x * ε := by
          intro n _ c hc
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg n c x)]
          by_cases hpos : 0 < ψ n c x
          · have hbd := hψ_pos_bounds hc hpos
            have hM2n : M * (2⁻¹ : ℝ) ^ n < 4 * (δ₁ / 6) := by
              have : M * (2⁻¹ : ℝ) ^ n = 4 * (M * (2⁻¹ : ℝ) ^ (n + 2)) := by ring
              linarith [hbd.1]
            have hxc : dist x c < M * (2⁻¹ : ℝ) ^ (n + 2) := by
              dsimp only [ψ] at hpos
              by_contra hge; push Not at hge
              rw [max_eq_left (by linarith)] at hpos; exact lt_irrefl _ hpos
            have hcp : dist c (nearP c).1 ≤ M * (2⁻¹ : ℝ) ^ n := by
              rw [hnearP c]; exact (hSc_mem n c hc).2
            have hpx₀ : dist (nearP c) ⟨x₀, hx₀K⟩ < δ₁ := by
              change dist (nearP c).1 x₀ < δ₁
              calc dist (nearP c).1 x₀ ≤ dist (nearP c).1 c + dist c x + dist x x₀ := by
                    calc dist (nearP c).1 x₀ ≤ dist (nearP c).1 x + dist x x₀ := dist_triangle _ _ _
                      _ ≤ (dist (nearP c).1 c + dist c x) + dist x x₀ := by gcongr; exact dist_triangle _ _ _
                _ = dist c (nearP c).1 + dist x c + dist x x₀ := by rw [dist_comm (nearP c).1 c, dist_comm c x]
                _ < 4 * (δ₁ / 6) + δ₁ / 6 + δ₁ / 6 := by linarith [hbd.1]
                _ = δ₁ := by ring
            have hdist_lt : ‖ι (nearP c) - ι ⟨x₀, hx₀K⟩‖ < ε := by
              rw [← dist_eq_norm]; exact hδ₁ hpx₀
            exact mul_le_mul_of_nonneg_left hdist_lt.le (hψ_nonneg n c x)
          · have h0 : ψ n c x = 0 := le_antisymm (not_lt.mp hpos) (hψ_nonneg n c x)
            rw [h0]; simp
        -- Strict inequality since some term has `ψ n c x > 0`
        have hstrict : ∃ n ∈ Finset.range (n₀ + 2), ∃ c ∈ Sc n,
            ‖ψ n c x • (ι (nearP c) - ι ⟨x₀, hx₀K⟩)‖ < ψ n c x * ε := by
          have hn₀_mem : n₀ ∈ Finset.range (n₀ + 2) := Finset.mem_range.mpr (by omega)
          have hS0 : 0 < Slevel n₀ x := lt_trans (by positivity) (hSlevel_pos_on_shell hxs)
          have hex_c : ∃ c ∈ Sc n₀, 0 < ψ n₀ c x := by
            by_contra hall
            push Not at hall
            have h0 : Slevel n₀ x = 0 := Finset.sum_eq_zero fun c hc =>
              le_antisymm (hall c hc) (hψ_nonneg n₀ c x)
            linarith
          obtain ⟨c, hc, hpos⟩ := hex_c
          refine ⟨n₀, hn₀_mem, c, hc, ?_⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg n₀ c x)]
          have hbd := hψ_pos_bounds hc hpos
          have hM2n : M * (2⁻¹ : ℝ) ^ n₀ < 4 * (δ₁ / 6) := by
            have : M * (2⁻¹ : ℝ) ^ n₀ = 4 * (M * (2⁻¹ : ℝ) ^ (n₀ + 2)) := by ring
            linarith [hbd.1]
          have hxc : dist x c < M * (2⁻¹ : ℝ) ^ (n₀ + 2) := by
            dsimp only [ψ] at hpos
            by_contra hge; push Not at hge
            rw [max_eq_left (by linarith)] at hpos; exact lt_irrefl _ hpos
          have hcp : dist c (nearP c).1 ≤ M * (2⁻¹ : ℝ) ^ n₀ := by
            rw [hnearP c]; exact (hSc_mem n₀ c hc).2
          have hpx₀ : dist (nearP c) ⟨x₀, hx₀K⟩ < δ₁ := by
            change dist (nearP c).1 x₀ < δ₁
            calc dist (nearP c).1 x₀ ≤ dist (nearP c).1 c + dist c x + dist x x₀ := by
                  calc dist (nearP c).1 x₀ ≤ dist (nearP c).1 x + dist x x₀ := dist_triangle _ _ _
                    _ ≤ (dist (nearP c).1 c + dist c x) + dist x x₀ := by gcongr; exact dist_triangle _ _ _
              _ = dist c (nearP c).1 + dist x c + dist x x₀ := by rw [dist_comm (nearP c).1 c, dist_comm c x]
              _ < 4 * (δ₁ / 6) + δ₁ / 6 + δ₁ / 6 := by linarith [hbd.1]
              _ = δ₁ := by ring
          exact mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact hδ₁ hpx₀) hpos
        obtain ⟨n₁, hn₁, c₁, hc₁, hlt₁⟩ := hstrict
        have hsum_lt : ‖∑ n ∈ Finset.range (n₀ + 2),
            ∑ c ∈ Sc n, ψ n c x • (ι (nearP c) - ι ⟨x₀, hx₀K⟩)‖ < Stot x * ε := by
          calc ‖∑ n ∈ Finset.range (n₀ + 2), ∑ c ∈ Sc n, ψ n c x • (ι (nearP c) - ι ⟨x₀, hx₀K⟩)‖
              ≤ ∑ n ∈ Finset.range (n₀ + 2), ∑ c ∈ Sc n, ‖ψ n c x • (ι (nearP c) - ι ⟨x₀, hx₀K⟩)‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
            _ < ∑ n ∈ Finset.range (n₀ + 2), ∑ c ∈ Sc n, ψ n c x * ε := by
                refine Finset.sum_lt_sum (fun n hn => Finset.sum_le_sum fun c hc => hterm n hn c hc) ?_
                exact ⟨n₁, hn₁, Finset.sum_lt_sum (fun c hc => hterm n₁ hn₁ c hc) ⟨c₁, hc₁, hlt₁⟩⟩
            _ = (∑ n ∈ Finset.range (n₀ + 2), Slevel n x) * ε := by
                simp_rw [← Finset.sum_mul]; rfl
            _ = Stot x * ε := by rw [← (htot_eq_fin hxs.1).1]
        calc (Stot x)⁻¹ * ‖∑ n ∈ Finset.range (n₀ + 2),
              ∑ c ∈ Sc n, ψ n c x • (ι (nearP c) - ι ⟨x₀, hx₀K⟩)‖
            < (Stot x)⁻¹ * (Stot x * ε) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hSpos)
          _ = ε := inv_mul_cancel_left₀ hSpos.ne' _
    · -- `x₀ ∉ K`: locally Lipschitz, hence continuous!
      have hd_pos : 0 < Metric.infDist x₀ K :=
        (hK_cpt.isClosed.notMem_iff_infDist_pos hK_ne').mp hx₀K
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hd_pos) hM_pos)
        (show (2⁻¹ : ℝ) < 1 by norm_num)
      have hN' : M * (2⁻¹ : ℝ) ^ (N + 1) < Metric.infDist x₀ K / 2 := by
        have h1 : M * (2⁻¹ : ℝ) ^ N < Metric.infDist x₀ K / 2 := by rwa [lt_div_iff₀' hM_pos] at hN
        have h2 : M * (2⁻¹ : ℝ) ^ (N + 1) ≤ M * (2⁻¹ : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)) hM_pos.le
        linarith
      obtain ⟨C, hC_nonneg, hC_lip⟩ := hΦraw_lip_away N
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (Metric.infDist x₀ K / 2) (ε / (C + 1)),
        lt_min (half_pos hd_pos) (div_pos hε (by linarith)), fun x hx => ?_⟩
      have hx_inf : M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist x K := by
        have htri : Metric.infDist x₀ K ≤ Metric.infDist x K + dist x₀ x :=
          Metric.infDist_le_infDist_add_dist
        rw [dist_comm x₀ x] at htri
        have hx1 : dist x x₀ < Metric.infDist x₀ K / 2 := lt_of_lt_of_le hx (min_le_left _ _)
        linarith
      have hx₀_inf : M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist x₀ K := by linarith
      calc dist (Φraw x) (Φraw x₀) ≤ C * dist x x₀ := hC_lip x x₀ hx_inf hx₀_inf
        _ ≤ (C + 1) * dist x x₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (C + 1) * (ε / (C + 1)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hx (min_le_right _ _)) (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
  -- Cutoff function `χ` supported inside `W`
  obtain ⟨η, hη_pos, hη_sub⟩ := hK_cpt.exists_thickening_subset_open hW_open hKW
  let χ : X → ℝ := fun x => max 0 (1 - Metric.infDist x K / η)
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt K).div_const η))
  have hχ_bounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg (Metric.infDist_nonneg (s := K) (x := x)) hη_pos.le])⟩
  have hχ_one : ∀ x ∈ K, χ x = 1 := fun x hx => by
    simp [χ, Metric.infDist_zero_of_mem hx]
  have hχ_zero : ∀ x ∉ W, χ x = 0 := fun x hxW => by
    have hge : η ≤ Metric.infDist x K := by
      by_contra hlt; push Not at hlt
      exact hxW (hη_sub ((Metric.mem_thickening_iff_infDist_lt hK_ne').mpr hlt))
    have hdiv : 1 ≤ Metric.infDist x K / η := (one_le_div hη_pos).mpr hge
    exact max_eq_left (by linarith)
  have hχ_lip : ∀ x y, |χ x - χ y| ≤ (1 / η) * dist x y := fun x y => by
    dsimp only [χ]
    have habs_inf : |Metric.infDist y K - Metric.infDist x K| ≤ dist y x := by
      rw [abs_le]
      constructor
      · have := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := K)
        rw [dist_comm x y] at this; linarith
      · linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := K)]
    calc |max (0 : ℝ) (1 - Metric.infDist x K / η) - max 0 (1 - Metric.infDist y K / η)|
        ≤ |(1 - Metric.infDist x K / η) - (1 - Metric.infDist y K / η)| := by
          rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
      _ = |Metric.infDist y K - Metric.infDist x K| / η := by
          rw [show (1 - Metric.infDist x K / η) - (1 - Metric.infDist y K / η) =
            (Metric.infDist y K - Metric.infDist x K) / η by ring, abs_div, abs_of_pos hη_pos]
      _ ≤ dist y x / η := div_le_div_of_nonneg_right habs_inf hη_pos.le
      _ = (1 / η) * dist x y := by rw [dist_comm y x, one_div_mul_eq_div]
  let Φ : X → C(K, ℝ) := fun x => χ x • Φraw x
  let dK : X → X → ℝ := fun x y => dist (Φ x) (Φ y)
  refine ⟨dK, fun x => dist_self _, fun x y => dist_comm _ _, fun x y z => dist_triangle _ _ _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨dist_nonneg, ?_⟩
    have hΦn : ∀ z, ‖Φ z‖ ≤ r_cap := fun z => by
      dsimp only [Φ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_bounds z).1]
      calc χ z * ‖Φraw z‖ ≤ 1 * r_cap := mul_le_mul (hχ_bounds z).2 (hΦraw_norm z) (norm_nonneg _) zero_le_one
        _ = r_cap := one_mul _
    calc dist (Φ x) (Φ y) = ‖Φ x - Φ y‖ := dist_eq_norm _ _
      _ ≤ ‖Φ x‖ + ‖Φ y‖ := norm_sub_le _ _
      _ ≤ r_cap + r_cap := add_le_add (hΦn x) (hΦn y)
      _ = 2 * r_cap := (two_mul r_cap).symm
  · exact ((hχ_cont.smul hΦraw_cont).comp continuous_fst).dist
      ((hχ_cont.smul hΦraw_cont).comp continuous_snd)
  · intro x y
    simp only [dK, Φ, hχ_one x.1 x.2, hχ_one y.1 y.2, one_smul, Φraw, dif_pos x.2, dif_pos y.2]
    exact hι_dist x y
  · intro x hx y hy
    simp [dK, Φ, hχ_zero x hx, hχ_zero y hy]
  · intro F hF_cpt hF_disj
    by_cases hFne : F.Nonempty
    · obtain ⟨x₀, hx₀F, hx₀min⟩ := hF_cpt.exists_isMinOn hFne (Metric.continuous_infDist_pt K).continuousOn
      have hx₀notK : x₀ ∉ K := Set.disjoint_left.mp hF_disj hx₀F
      have hc_pos : 0 < Metric.infDist x₀ K :=
        (hK_cpt.isClosed.notMem_iff_infDist_pos hK_ne').mp hx₀notK
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hc_pos hM_pos) (show (2⁻¹ : ℝ) < 1 by norm_num)
      have hN' : M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist x₀ K := by
        have h1 : M * (2⁻¹ : ℝ) ^ N < Metric.infDist x₀ K := by rwa [lt_div_iff₀' hM_pos] at hN
        have h2 : M * (2⁻¹ : ℝ) ^ (N + 1) ≤ M * (2⁻¹ : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)) hM_pos.le
        linarith
      obtain ⟨C, hC_nonneg, hC_lip⟩ := hΦraw_lip_away N
      refine ⟨C + r_cap / η, by positivity, fun x hxF y hyF => ?_⟩
      have hxinf : M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist x K := hN'.trans (hx₀min hxF)
      have hyinf : M * (2⁻¹ : ℝ) ^ (N + 1) ≤ Metric.infDist y K := hN'.trans (hx₀min hyF)
      have hsub : Φ x - Φ y = χ x • (Φraw x - Φraw y) + (χ x - χ y) • Φraw y := by
        simp only [Φ, smul_sub, sub_smul]; abel
      rw [show dK x y = ‖Φ x - Φ y‖ from dist_eq_norm _ _, hsub]
      calc ‖χ x • (Φraw x - Φraw y) + (χ x - χ y) • Φraw y‖
          ≤ ‖χ x • (Φraw x - Φraw y)‖ + ‖(χ x - χ y) • Φraw y‖ := norm_add_le _ _
        _ = χ x * dist (Φraw x) (Φraw y) + |χ x - χ y| * ‖Φraw y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hχ_bounds x).1, ← dist_eq_norm]
        _ ≤ 1 * (C * dist x y) + ((1 / η) * dist x y) * r_cap := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul (hχ_bounds x).2 (hC_lip x y hxinf hyinf) dist_nonneg zero_le_one
            · exact mul_le_mul (hχ_lip x y) (hΦraw_norm y) (norm_nonneg _) (by positivity)
        _ = (C + r_cap / η) * dist x y := by ring
    · exact ⟨0, le_rfl, fun x hxF => (hFne ⟨x, hxF⟩).elim⟩

/-! ### Part 5: Final assembly of the compatible metric and proof of `main` -/

/-- A compact subset `K` with `μH[s] K = 0` inside an open set `U` can be covered by finitely many
open subsets `B j ⊆ U` with `∑ j, (L * ediam (B j)) ^ s ≤ ofReal η`. -/
lemma compact_open_cover_small_rpow {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s)
    {K U : Set X} (hK_cpt : IsCompact K) (hU_open : IsOpen U) (hKU : K ⊆ U)
    (hK_zero : (Measure.hausdorffMeasure s : Measure X) K = 0)
    {L η : ℝ} (hL : 1 ≤ L) (hη : 0 < η) :
    ∃ (mB : ℕ) (B : Fin mB → Set X),
      (∀ j, IsOpen (B j) ∧ B j ⊆ U) ∧
      (K ⊆ ⋃ j, B j) ∧
      (∑ j : Fin mB, (ENNReal.ofReal L * Metric.ediam (B j)) ^ s ≤ ENNReal.ofReal η) := by
  classical
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hLs_pos : 0 < L ^ s := Real.rpow_pos_of_pos hL_pos s
  let c2 : ℝ := (2 : ℝ) ^ s
  have hc2_pos : 0 < c2 := Real.rpow_pos_of_pos zero_lt_two s
  let η' : ℝ := η / (3 * c2 * L ^ s)
  have hη'_pos : 0 < η' := div_pos hη (by positivity)
  have hcov : ∃ t : ℕ → Set X,
      K ⊆ ⋃ i, t i ∧
      (∀ i, Metric.ediam (t i) ≤ 1) ∧
      (∑' i, (Metric.ediam (t i)) ^ s) < ENNReal.ofReal η' := by
    have hinf0 : (⨅ (t : ℕ → Set X) (_ : K ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ 1),
        ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ s) = 0 := by
      have hle := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
        ⨅ (t : ℕ → Set X) (_ : K ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ r),
          ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ s) 1 zero_lt_one
      have happly := Measure.hausdorffMeasure_apply (X := X) s K
      rw [hK_zero] at happly
      exact le_antisymm (hle.trans happly.symm.le) zero_le
    have hlt : (⨅ (t : ℕ → Set X) (_ : K ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ 1),
        ∑' i, ⨆ _ : (t i).Nonempty, (Metric.ediam (t i)) ^ s) < ENNReal.ofReal η' := by
      rw [hinf0]; exact ENNReal.ofReal_pos.mpr hη'_pos
    rcases iInf_lt_iff.mp hlt with ⟨t, ht1⟩
    rcases iInf_lt_iff.mp ht1 with ⟨hsub, ht2⟩
    rcases iInf_lt_iff.mp ht2 with ⟨hdiam, hsum⟩
    refine ⟨t, hsub, hdiam, lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hsum⟩
    by_cases hne : (t i).Nonempty
    · simp only [hne, ciSup_pos, le_rfl]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs]
      exact zero_le
  obtain ⟨t, ht_sub, _, ht_sum⟩ := hcov
  let τ : ℕ → ℝ := fun i => (η' * (2⁻¹ : ℝ) ^ (i + 1)) ^ (1 / s) / 2
  have hτ_pos : ∀ i, 0 < τ i := fun i =>
    div_pos (Real.rpow_pos_of_pos (by positivity) _) zero_lt_two
  have hτ_pow : ∀ i, (ENNReal.ofReal (2 * τ i)) ^ s ≤ ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1)) := by
    intro i
    have h2τ : 2 * τ i = (η' * (2⁻¹ : ℝ) ^ (i + 1)) ^ (1 / s) := by dsimp only [τ]; ring
    rw [h2τ, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by positivity) _),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
  let O : ℕ → Set X := fun i => U ∩ Metric.thickening (τ i) (t i)
  have hO_diam : ∀ i, Metric.ediam (O i) ≤ Metric.ediam (t i) + ENNReal.ofReal (2 * τ i) := by
    intro i
    refine (Metric.ediam_mono inter_subset_right).trans ?_
    rw [Metric.ediam_le_iff]
    intro x hx y hy
    obtain ⟨x', hx', hxx'⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨y', hy', hyy'⟩ := Metric.mem_thickening_iff.mp hy
    calc edist x y ≤ edist x x' + edist x' y' + edist y' y := by
          calc edist x y ≤ edist x y' + edist y' y := edist_triangle _ _ _
            _ ≤ (edist x x' + edist x' y') + edist y' y := by gcongr; exact edist_triangle _ _ _
      _ ≤ ENNReal.ofReal (τ i) + Metric.ediam (t i) + ENNReal.ofReal (τ i) := by
          gcongr
          · rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxx'.le
          · exact Metric.edist_le_ediam_of_mem hx' hy'
          · rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal hyy'.le
      _ = Metric.ediam (t i) + (ENNReal.ofReal (τ i) + ENNReal.ofReal (τ i)) := by ring
      _ = Metric.ediam (t i) + ENNReal.ofReal (2 * τ i) := by
          rw [← ENNReal.ofReal_add (hτ_pos i).le (hτ_pos i).le, two_mul]
  obtain ⟨F, hF_cov⟩ := hK_cpt.elim_finite_subcover O
    (fun _ => hU_open.inter Metric.isOpen_thickening)
    (fun x hxK => by
      rcases mem_iUnion.mp (ht_sub hxK) with ⟨i, hxi⟩
      exact mem_iUnion.mpr ⟨i, hKU hxK, Metric.self_subset_thickening (hτ_pos i) (t i) hxi⟩)
  let mB := F.card
  let e : Fin mB ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  refine ⟨mB, fun j => O (e j).1, fun j => ⟨hU_open.inter Metric.isOpen_thickening, inter_subset_left⟩, ?_, ?_⟩
  · intro x hxK
    rcases mem_iUnion₂.mp (hF_cov hxK) with ⟨i, hiF, hxi⟩
    exact mem_iUnion.mpr ⟨e.symm ⟨i, hiF⟩, by simpa using hxi⟩
  · have hsum_F : ∑ j : Fin mB, (ENNReal.ofReal L * Metric.ediam (O (e j).1)) ^ s =
        (ENNReal.ofReal L) ^ s * ∑ i ∈ F, (Metric.ediam (O i)) ^ s := by
      calc ∑ j : Fin mB, (ENNReal.ofReal L * Metric.ediam (O (e j).1)) ^ s
          = ∑ j : Fin mB, (ENNReal.ofReal L) ^ s * (Metric.ediam (O (e j).1)) ^ s :=
            Finset.sum_congr rfl fun _ _ => ENNReal.mul_rpow_of_nonneg _ _ hs.le
        _ = (ENNReal.ofReal L) ^ s * ∑ j : Fin mB, (Metric.ediam (O (e j).1)) ^ s := by
            rw [← Finset.mul_sum]
        _ = (ENNReal.ofReal L) ^ s * ∑ i ∈ F, (Metric.ediam (O i)) ^ s := by
            congr 1
            rw [← Finset.sum_attach F]
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_F]
    have htsum_tau : ∑' i : ℕ, ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1)) = ENNReal.ofReal η' := by
      have hgeom : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
        have : (fun i : ℕ => (2⁻¹ : ℝ≥0∞) ^ (i + 1)) = fun i => (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ i := by
          ext i; rw [pow_succ']
        rw [this, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        have hsub1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
          apply ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
          rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
        rw [hsub1, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
          (ENNReal.inv_ne_top.mpr two_ne_zero)]
      calc ∑' i : ℕ, ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1))
          = ∑' i : ℕ, ENNReal.ofReal η' * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
            congr 1; ext i
            rw [ENNReal.ofReal_mul hη'_pos.le, ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal η' * ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal η' := by rw [hgeom, mul_one]
    have h2s : (2 : ℝ≥0∞) ^ s = ENNReal.ofReal c2 := by
      dsimp only [c2]
      rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hsum_O : ∑ i ∈ F, (Metric.ediam (O i)) ^ s ≤ ENNReal.ofReal (c2 * (η' + η')) := by
      calc ∑ i ∈ F, (Metric.ediam (O i)) ^ s
          ≤ ∑' i : ℕ, (Metric.ediam (O i)) ^ s := ENNReal.sum_le_tsum F
        _ ≤ ∑' i : ℕ, (2 : ℝ≥0∞) ^ s * ((Metric.ediam (t i)) ^ s + ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1))) := by
            refine ENNReal.tsum_le_tsum fun i => ?_
            calc (Metric.ediam (O i)) ^ s
                ≤ (Metric.ediam (t i) + ENNReal.ofReal (2 * τ i)) ^ s :=
                  ENNReal.rpow_le_rpow (hO_diam i) hs.le
              _ ≤ (2 : ℝ≥0∞) ^ s * ((Metric.ediam (t i)) ^ s + (ENNReal.ofReal (2 * τ i)) ^ s) :=
                  ennreal_add_rpow_le hs
              _ ≤ (2 : ℝ≥0∞) ^ s * ((Metric.ediam (t i)) ^ s + ENNReal.ofReal (η' * (2⁻¹ : ℝ) ^ (i + 1))) := by
                  gcongr; exact hτ_pow i
        _ = ENNReal.ofReal c2 * ((∑' i : ℕ, (Metric.ediam (t i)) ^ s) + ENNReal.ofReal η') := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, h2s, htsum_tau]
        _ ≤ ENNReal.ofReal c2 * (ENNReal.ofReal η' + ENNReal.ofReal η') := by gcongr
        _ = ENNReal.ofReal (c2 * (η' + η')) := by
            rw [← ENNReal.ofReal_add hη'_pos.le hη'_pos.le, ← ENNReal.ofReal_mul hc2_pos.le]
    calc (ENNReal.ofReal L) ^ s * ∑ i ∈ F, (Metric.ediam (O i)) ^ s
        ≤ ENNReal.ofReal (L ^ s) * ENNReal.ofReal (c2 * (η' + η')) := by
          rw [ENNReal.ofReal_rpow_of_pos hL_pos]
          gcongr
      _ = ENNReal.ofReal (L ^ s * (c2 * (η' + η'))) :=
          (ENNReal.ofReal_mul hLs_pos.le).symm
      _ ≤ ENNReal.ofReal η := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [η']
          have : L ^ s * (c2 * (η / (3 * c2 * L ^ s) + η / (3 * c2 * L ^ s))) = 2 / 3 * η := by
            have h1 : c2 ≠ 0 := hc2_pos.ne'
            have h2 : L ^ s ≠ 0 := hLs_pos.ne'
            field_simp; ring
          linarith

/-- Data constructed at stage `k` of the inductive metric construction. -/
structure Stage (X : Type u) [MetricSpace X] [MeasurableSpace X]
    (K : ℕ → Set X) (μ : Measure X) (s : ℝ) (k : ℕ) where
  d : X → X → ℝ
  r : ℝ
  W : Set X
  mB : ℕ
  B : Fin mB → Set X
  L : ℝ
  hd_self : ∀ x, d x x = 0
  hd_symm : ∀ x y, d x y = d y x
  hd_tri : ∀ x y z, d x z ≤ d x y + d y z
  hd_bound : ∀ x y, 0 ≤ d x y ∧ d x y ≤ r
  hd_cont : Continuous (Function.uncurry d)
  hr_pos : 0 < r
  hr_le_pow : r ≤ (2⁻¹ : ℝ) ^ (k + 1)
  hL_ge : 1 ≤ L
  hW_open : IsOpen W
  hKW : K k ⊆ W
  hW_eq : W = ⋃ j : Fin mB, B j
  hB_open : ∀ j, IsOpen (B j)
  hW_disj : ∀ l < k, Disjoint (closure W) (K l)
  hd_zero_out : ∀ x ∉ W, ∀ y ∉ W, d x y = 0
  hd_lip_away : ∀ F : Set X, IsCompact F → Disjoint F (K k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ F, ∀ y ∈ F, d x y ≤ C * dist x y
  hB_sum : ∑ j : Fin mB, (ENNReal.ofReal L * Metric.ediam (B j)) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)
  hB_r : (mB : ℝ≥0∞) * (ENNReal.ofReal r) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)
  hlow : ∀ A : Set X, (∀ x ∈ A ∩ K k, ∀ y ∈ A ∩ K k, d x y ≤ r / 4) →
    μ (A ∩ K k) ≤ (⨆ x ∈ A ∩ K k, ⨆ y ∈ A ∩ K k, ENNReal.ofReal (d x y)) ^ s
  hup : ∀ (dm : X → X → ℝ),
    (∀ x ∈ K k, ∀ y ∈ K k, dm x y ≤ max (L * dist x y) (d x y)) →
    ∃ (P : ℕ → Finset (Set X)),
      (∀ m, K k ⊆ ⋃ D ∈ P m, D) ∧
      Tendsto (fun m => ⨆ D ∈ P m, ⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (dm x y)) atTop (𝓝 0) ∧
      (∀ m, ∑ D ∈ P m, (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (dm x y)) ^ s ≤
        μ (K k) + (2⁻¹ : ℝ≥0∞) ^ m + (2⁻¹ : ℝ≥0∞) ^ m)

/-- Inductive construction of stage `k` given all previous stages `0, ..., k - 1`. -/
lemma build_stage {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {s : ℝ} (hs : 0 < s)
    (hX_zero : (Measure.hausdorffMeasure s : Measure X) Set.univ = 0)
    (K : ℕ → Set X)
    (hK_cpt : ∀ k, IsCompact (K k))
    (hK_basis : ∀ k, IsTopologicalBasis {C : Set (K k) | IsClopen C})
    (hK_disj : Pairwise (Function.onFun Disjoint K))
    (k : ℕ) (prev : ∀ l : Fin k, Stage X K μ s l.1) :
    ∃ st : Stage X K μ s k,
      (∀ l : Fin k, st.r ≤ (prev l).r) ∧
      (∀ l : Fin k, ∀ x ∈ closure st.W, ∀ y ∈ closure st.W, (prev l).d x y ≤ st.L * dist x y) := by
  classical
  -- Step 1: Separate `K k` from `⋃ l < k, K l` by an open set `U` with `closure U` disjoint from `⋃ l < k, K l`
  let Fprev : Set X := ⋃ l : Fin k, K l.1
  have hFprev_cl : IsClosed Fprev := isClosed_iUnion_of_finite fun l => (hK_cpt l.1).isClosed
  have hK_sub_compl : K k ⊆ Fprevᶜ := by
    intro x hxK hxF
    rcases mem_iUnion.mp hxF with ⟨l, hxl⟩
    exact Set.disjoint_left.mp (hK_disj (ne_of_gt l.2)) hxK hxl
  obtain ⟨U, hU_open, hKU, hU_cl⟩ :=
    normal_exists_closure_subset (hK_cpt k).isClosed hFprev_cl.isOpen_compl hK_sub_compl
  have hV_cpt : IsCompact (closure U) := isClosed_closure.isCompact
  have hV_disj : ∀ l : Fin k, Disjoint (closure U) (K l.1) := by
    intro l
    rw [Set.disjoint_left]
    intro x hxV hxl
    exact hU_cl hxV (mem_iUnion.mpr ⟨l, hxl⟩)
  -- Step 2: Uniform Lipschitz constant `L ≥ 1` on `closure U` for all `(prev l).d`
  have hClip : ∀ l : Fin k, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ closure U, ∀ y ∈ closure U, (prev l).d x y ≤ C * dist x y :=
    fun l => (prev l).hd_lip_away (closure U) hV_cpt (hV_disj l)
  choose Cprev hCprev_nonneg hCprev_lip using hClip
  let L : ℝ := 1 + ∑ l : Fin k, Cprev l
  have hL_ge : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hCprev_nonneg l)
  have hL_ge_C : ∀ l : Fin k, Cprev l ≤ L := fun l =>
    le_trans (Finset.single_le_sum (fun j _ => hCprev_nonneg j) (Finset.mem_univ l))
      (le_add_of_nonneg_left zero_le_one)
  -- Step 3: Cover `K k` by finitely many open `B j ⊆ U` with small `s`-th power sum
  have hKk_zero : (Measure.hausdorffMeasure s : Measure X) (K k) = 0 :=
    measure_mono_null (subset_univ _) hX_zero
  obtain ⟨mB, B, hB_ok, hKB, hB_sum_real⟩ :=
    compact_open_cover_small_rpow hs (hK_cpt k) hU_open hKU hKk_zero hL_ge
      (show (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) by positivity)
  have hB_sum : ∑ j : Fin mB, (ENNReal.ofReal L * Metric.ediam (B j)) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    refine hB_sum_real.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  let W : Set X := ⋃ j : Fin mB, B j
  have hW_open : IsOpen W := isOpen_iUnion fun j => (hB_ok j).1
  have hW_sub_U : W ⊆ U := iUnion_subset fun j => (hB_ok j).2
  have hW_cl_sub : closure W ⊆ closure U := closure_mono hW_sub_U
  -- Step 4: Pick `r > 0` satisfying `r ≤ 2^{-(k+1)}`, `∀ l, r ≤ (prev l).r`, and `mB * r^s ≤ 2^{-(k+1)}`
  let r_bd : ℝ := (((2⁻¹ : ℝ) ^ (k + 1)) / ((mB : ℝ) + 1)) ^ (1 / s)
  have hr_bd_pos : 0 < r_bd := Real.rpow_pos_of_pos (by positivity) _
  let rvals : Finset ℝ :=
    {(2⁻¹ : ℝ) ^ (k + 1), r_bd} ∪ Finset.univ.image (fun l : Fin k => (prev l).r)
  have hrvals_ne : rvals.Nonempty := ⟨r_bd, by simp [rvals]⟩
  let r : ℝ := rvals.min' hrvals_ne
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]
    intro v hv
    simp only [rvals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hv
    rcases hv with (rfl | rfl) | ⟨l, _, rfl⟩
    · positivity
    · exact hr_bd_pos
    · exact (prev l).hr_pos
  have hr_le_pow : r ≤ (2⁻¹ : ℝ) ^ (k + 1) := Finset.min'_le rvals _ (by simp [rvals])
  have hr_le_bd : r ≤ r_bd := Finset.min'_le rvals _ (by simp [rvals])
  have hr_le_prev : ∀ l : Fin k, r ≤ (prev l).r := fun l =>
    Finset.min'_le rvals _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hB_r : (mB : ℝ≥0∞) * (ENNReal.ofReal r) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    have hrs : r ^ s ≤ (2⁻¹ : ℝ) ^ (k + 1) / ((mB : ℝ) + 1) := by
      calc r ^ s ≤ r_bd ^ s := Real.rpow_le_rpow hr_pos.le hr_le_bd hs.le
        _ = (2⁻¹ : ℝ) ^ (k + 1) / ((mB : ℝ) + 1) := by
            dsimp only [r_bd]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
    calc (mB : ℝ≥0∞) * (ENNReal.ofReal r) ^ s
        = ENNReal.ofReal ((mB : ℝ) * r ^ s) := by
          rw [ENNReal.ofReal_rpow_of_pos hr_pos, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (mB : ℝ) * r ^ s ≤ (mB : ℝ) * ((2⁻¹ : ℝ) ^ (k + 1) / ((mB : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg _)
            _ ≤ ((mB : ℝ) + 1) * ((2⁻¹ : ℝ) ^ (k + 1) / ((mB : ℝ) + 1)) := by
                gcongr; linarith
            _ = (2⁻¹ : ℝ) ^ (k + 1) := mul_div_cancel₀ _ (by positivity)
      _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  -- Step 5: Construct `d` on `X` (either `0` if `K k = ∅`, or via `zeroDim_ultrametric` + `whitney_extension`)
  by_cases hKne : (K k).Nonempty
  · obtain ⟨ρ, P, hρ_self, hρ_symm, hρ_tri, hρ_bd, hρ_cont, hρ_low, hP_cov, hP_diam_tend,
      hP_ρ_tend, hP_sum_d₀, hP_sum_ρ⟩ :=
      zeroDim_ultrametric μ hs (hK_cpt k) hKne (hK_basis k) hKk_zero hL_ge (half_pos hr_pos)
    obtain ⟨d, hd_self, hd_symm, hd_tri, hd_bd, hd_cont, hd_eq_ρ, hd_zero_out, hd_lip_away⟩ :=
      whitney_extension (hK_cpt k) hKne hW_open hKB (half_pos hr_pos)
        ρ hρ_self hρ_symm hρ_tri hρ_bd hρ_cont
    have hd_bd' : ∀ x y, 0 ≤ d x y ∧ d x y ≤ r := fun x y => by
      have := hd_bd x y
      exact ⟨this.1, by linarith [this.2]⟩
    refine ⟨{
      d := d, r := r, W := W, mB := mB, B := B, L := L,
      hd_self := hd_self, hd_symm := hd_symm, hd_tri := hd_tri,
      hd_bound := hd_bd', hd_cont := hd_cont, hr_pos := hr_pos, hr_le_pow := hr_le_pow,
      hL_ge := hL_ge, hW_open := hW_open, hKW := hKB, hW_eq := rfl,
      hB_open := fun j => (hB_ok j).1,
      hW_disj := fun l hl => (hV_disj ⟨l, hl⟩).mono_left hW_cl_sub,
      hd_zero_out := hd_zero_out, hd_lip_away := hd_lip_away,
      hB_sum := hB_sum, hB_r := hB_r,
      hlow := by
        intro A hAsmall
        let AK : Set (K k) := Subtype.val ⁻¹' A
        have hAK_img : Subtype.val '' AK = A ∩ K k := by
          ext x; simp [AK, and_comm]
        have hAK_small : ∀ x ∈ AK, ∀ y ∈ AK, ρ x y ≤ (r / 2) / 2 := by
          intro x hx y hy
          rw [← hd_eq_ρ x y]
          have := hAsmall x.1 ⟨hx, x.2⟩ y.1 ⟨hy, y.2⟩
          linarith
        rw [← hAK_img]
        refine (hρ_low AK hAK_small).trans ?_
        gcongr
        refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
        rw [← hd_eq_ρ x y]
        exact le_iSup₂_of_le x.1 ⟨x, hx, rfl⟩ (le_iSup₂_of_le y.1 ⟨y, hy, rfl⟩ le_rfl),
      hup := by
        intro dm hdm
        let PX : ℕ → Finset (Set X) := fun m => (P m).image (fun D => Subtype.val '' D)
        refine ⟨PX, ?_, ?_, ?_⟩
        · intro m x hxK
          have : (⟨x, hxK⟩ : K k) ∈ ⋃ D ∈ P m, D := (hP_cov m).2.symm ▸ mem_univ _
          rcases mem_iUnion₂.mp this with ⟨D, hD, hxD⟩
          exact mem_biUnion (Finset.mem_image_of_mem _ hD) ⟨⟨x, hxK⟩, hxD, rfl⟩
        · -- `sup_{E ∈ PX m} ediam_dm E → 0`
          have hle_m : ∀ m,
              (⨆ E ∈ PX m, ⨆ x ∈ E, ⨆ y ∈ E, ENNReal.ofReal (dm x y)) ≤
              max (ENNReal.ofReal L * ⨆ D ∈ P m, Metric.ediam (Subtype.val '' D))
                  (⨆ D ∈ P m, ⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) := by
            intro m
            refine iSup₂_le fun E hE => ?_
            rcases Finset.mem_image.mp hE with ⟨D, hD, rfl⟩
            refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
            rcases hx with ⟨x', hx'D, rfl⟩
            rcases hy with ⟨y', hy'D, rfl⟩
            have h1 : dm x'.1 y'.1 ≤ max (L * dist x'.1 y'.1) (ρ x' y') := by
              rw [← hd_eq_ρ x' y']; exact hdm x'.1 x'.2 y'.1 y'.2
            calc ENNReal.ofReal (dm x'.1 y'.1)
                ≤ ENNReal.ofReal (max (L * dist x'.1 y'.1) (ρ x' y')) := ENNReal.ofReal_le_ofReal h1
              _ ≤ max (ENNReal.ofReal (L * dist x'.1 y'.1)) (ENNReal.ofReal (ρ x' y')) := by
                  rcases le_total (L * dist x'.1 y'.1) (ρ x' y') with h | h
                  · rw [max_eq_right h]; exact le_max_right _ _
                  · rw [max_eq_left h]; exact le_max_left _ _
              _ ≤ max (ENNReal.ofReal L * ⨆ D ∈ P m, Metric.ediam (Subtype.val '' D))
                      (⨆ D ∈ P m, ⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) := by
                  refine max_le_max ?_ ?_
                  · rw [ENNReal.ofReal_mul (by linarith), ← edist_dist]
                    gcongr
                    exact le_iSup₂_of_le D hD (Metric.edist_le_ediam_of_mem ⟨x', hx'D, rfl⟩ ⟨y', hy'D, rfl⟩)
                  · exact le_iSup₂_of_le D hD (le_iSup₂_of_le x' hx'D (le_iSup₂_of_le y' hy'D le_rfl))
          have ht1 : Tendsto (fun m => ENNReal.ofReal L * ⨆ D ∈ P m, Metric.ediam (Subtype.val '' D))
              atTop (𝓝 0) := by
            simpa using ENNReal.Tendsto.const_mul hP_diam_tend (Or.inr ENNReal.ofReal_ne_top)
          have ht_max : Tendsto (fun m =>
              max (ENNReal.ofReal L * ⨆ D ∈ P m, Metric.ediam (Subtype.val '' D))
                  (⨆ D ∈ P m, ⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y))) atTop (𝓝 0) := by
            simpa using ht1.max hP_ρ_tend
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_max (fun _ => zero_le) hle_m
        · intro m
          have hinj : Set.InjOn (fun D : Set (K k) => Subtype.val '' D) (P m : Set (Set (K k))) :=
            fun _ _ _ _ heq => Set.image_injective.mpr Subtype.val_injective heq
          rw [Finset.sum_image (fun D₁ hD₁ D₂ hD₂ heq => hinj hD₁ hD₂ heq)]
          have hterm : ∀ D ∈ P m,
              (⨆ x ∈ Subtype.val '' D, ⨆ y ∈ Subtype.val '' D, ENNReal.ofReal (dm x y)) ^ s ≤
                (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s +
                (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) ^ s := by
            intro D hD
            have hle_sup : (⨆ x ∈ Subtype.val '' D, ⨆ y ∈ Subtype.val '' D, ENNReal.ofReal (dm x y)) ≤
                max (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D))
                    (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) := by
              refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
              rcases hx with ⟨x', hx'D, rfl⟩
              rcases hy with ⟨y', hy'D, rfl⟩
              have h1 : dm x'.1 y'.1 ≤ max (L * dist x'.1 y'.1) (ρ x' y') := by
                rw [← hd_eq_ρ x' y']; exact hdm x'.1 x'.2 y'.1 y'.2
              calc ENNReal.ofReal (dm x'.1 y'.1)
                  ≤ ENNReal.ofReal (max (L * dist x'.1 y'.1) (ρ x' y')) := ENNReal.ofReal_le_ofReal h1
                _ ≤ max (ENNReal.ofReal (L * dist x'.1 y'.1)) (ENNReal.ofReal (ρ x' y')) := by
                    rcases le_total (L * dist x'.1 y'.1) (ρ x' y') with h | h
                    · rw [max_eq_right h]; exact le_max_right _ _
                    · rw [max_eq_left h]; exact le_max_left _ _
                _ ≤ max (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D))
                        (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) := by
                    refine max_le_max ?_ ?_
                    · rw [ENNReal.ofReal_mul (by linarith), ← edist_dist]
                      gcongr
                      exact Metric.edist_le_ediam_of_mem ⟨x', hx'D, rfl⟩ ⟨y', hy'D, rfl⟩
                    · exact le_iSup₂_of_le x' hx'D (le_iSup₂_of_le y' hy'D le_rfl)
            calc (⨆ x ∈ Subtype.val '' D, ⨆ y ∈ Subtype.val '' D, ENNReal.ofReal (dm x y)) ^ s
                ≤ (max (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D))
                       (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y))) ^ s :=
                  ENNReal.rpow_le_rpow hle_sup hs.le
              _ ≤ (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s +
                  (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) ^ s := by
                  rcases le_total (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D))
                      (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) with h | h
                  · rw [max_eq_right h]; exact le_add_self
                  · rw [max_eq_left h]; exact le_self_add
          calc ∑ D ∈ P m, (⨆ x ∈ Subtype.val '' D, ⨆ y ∈ Subtype.val '' D, ENNReal.ofReal (dm x y)) ^ s
              ≤ ∑ D ∈ P m, ((ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s +
                  (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) ^ s) := Finset.sum_le_sum hterm
            _ = (∑ D ∈ P m, (ENNReal.ofReal L * Metric.ediam (Subtype.val '' D)) ^ s) +
                (∑ D ∈ P m, (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (ρ x y)) ^ s) := Finset.sum_add_distrib
            _ ≤ (2⁻¹ : ℝ≥0∞) ^ m + (μ (K k) + (2⁻¹ : ℝ≥0∞) ^ m) :=
                add_le_add (hP_sum_d₀ m) (hP_sum_ρ m)
            _ = μ (K k) + (2⁻¹ : ℝ≥0∞) ^ m + (2⁻¹ : ℝ≥0∞) ^ m := by ring
    }, hr_le_prev, fun l x hx y hy =>
      (hCprev_lip l x (hW_cl_sub hx) y (hW_cl_sub hy)).trans
        (mul_le_mul_of_nonneg_right (hL_ge_C l) dist_nonneg)⟩
  · -- `K k = ∅`: trivial stage with `d = 0`!
    have hKemp : K k = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    refine ⟨{
      d := fun _ _ => 0, r := r, W := W, mB := mB, B := B, L := L,
      hd_self := fun _ => rfl, hd_symm := fun _ _ => rfl, hd_tri := fun _ _ _ => by norm_num,
      hd_bound := fun _ _ => ⟨le_rfl, hr_pos.le⟩, hd_cont := continuous_const,
      hr_pos := hr_pos, hr_le_pow := hr_le_pow, hL_ge := hL_ge,
      hW_open := hW_open, hKW := hKB, hW_eq := rfl, hB_open := fun j => (hB_ok j).1,
      hW_disj := fun l hl => (hV_disj ⟨l, hl⟩).mono_left hW_cl_sub,
      hd_zero_out := fun _ _ _ _ => rfl,
      hd_lip_away := fun _ _ _ => ⟨0, le_rfl, fun _ _ _ _ => by simp⟩,
      hB_sum := hB_sum, hB_r := hB_r,
      hlow := fun A _ => by simp [hKemp],
      hup := fun _ _ => ⟨fun _ => ∅, fun _ => by simp [hKemp], by simp, fun _ => by simp [hKemp]⟩
    }, hr_le_prev, fun l x hx y hy =>
      (hCprev_lip l x (hW_cl_sub hx) y (hW_cl_sub hy)).trans
        (mul_le_mul_of_nonneg_right (hL_ge_C l) dist_nonneg)⟩

/-- Given a compact metric space `(X, d₀)` with `μH[s] Set.univ = 0` (`s > 0`) and a finite atomless
Borel measure `μ`, construct a compatible metric `m` with `μH[s]_m = μ`. -/
lemma realize_measure_given_zero_metric {X : Type u} [m₀ : MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [hb : BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {s : ℝ} (hs : 0 < s)
    (hX_zero : (Measure.hausdorffMeasure s : Measure X) Set.univ = 0) :
    ∃ (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = m₀.toUniformSpace.toTopologicalSpace),
      @Measure.hausdorffMeasure X m.toEMetricSpace _ (hm.symm ▸ hb) s = μ := by
  classical
  obtain ⟨K, hK_cpt, hK_basis, hK_disj, hK_full⟩ := exists_disjoint_zeroDim_compacts μ
  have hcast_r : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (s₁ : Stage X K μ s k₁), (h ▸ s₁).r = s₁.r := by
    intro k₁ k₂ h s₁; subst h; rfl
  have hcast_W : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (s₁ : Stage X K μ s k₁), (h ▸ s₁).W = s₁.W := by
    intro k₁ k₂ h s₁; subst h; rfl
  have hcast_L : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (s₁ : Stage X K μ s k₁), (h ▸ s₁).L = s₁.L := by
    intro k₁ k₂ h s₁; subst h; rfl
  -- Build the sequence of stages by recursion on `k`
  let StageSeq : ∀ k : ℕ,
      {f : ∀ i : Fin (k + 1), Stage X K μ s i.1 //
        (∀ (i j : Fin (k + 1)), i.1 < j.1 → (f j).r ≤ (f i).r) ∧
        (∀ (i j : Fin (k + 1)), i.1 < j.1 →
          ∀ x ∈ closure (f j).W, ∀ y ∈ closure (f j).W, (f i).d x y ≤ (f j).L * dist x y)} :=
    Nat.rec
      (let h0 := build_stage μ hs hX_zero K hK_cpt hK_basis hK_disj 0 (fun l => Fin.elim0 l)
       ⟨fun i => by
          have hi : 0 = i.1 := by have := i.2; dsimp at this; omega
          exact hi ▸ h0.choose,
        fun i j hij => by have := i.2; have := j.2; dsimp at *; omega,
        fun i j hij => by have := i.2; have := j.2; dsimp at *; omega⟩)
      (fun k prev =>
        let hstep := build_stage μ hs hX_zero K hK_cpt hK_basis hK_disj (k + 1) prev.1
        let f' : ∀ j : Fin (k + 2), Stage X K μ s j.1 := fun j =>
          if hj : j.1 < k + 1 then prev.1 ⟨j.1, hj⟩
          else (show k + 1 = j.1 by have := j.2; omega) ▸ hstep.choose
        ⟨f',
         by
           intro i j hij
           have hi : i.1 < k + 1 := by have := j.2; omega
           by_cases hj : j.1 < k + 1
           · simp only [f', dif_pos hi, dif_pos hj]
             exact prev.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
           · have hjeq : k + 1 = j.1 := by have := j.2; omega
             have hfj : (f' j).r = hstep.choose.r := by
               dsimp only [f']
               rw [dif_neg hj]
               exact hcast_r _ hstep.choose
             rw [hfj]
             simp only [f', dif_pos hi]
             exact hstep.choose_spec.1 ⟨i.1, hi⟩,
         by
           intro i j hij x hx y hy
           have hi : i.1 < k + 1 := by have := j.2; omega
           by_cases hj : j.1 < k + 1
           · simp only [f', dif_pos hi, dif_pos hj] at hx hy ⊢
             exact prev.2.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij x hx y hy
           · have hfj_W : (f' j).W = hstep.choose.W := by
               dsimp only [f']; rw [dif_neg hj]; exact hcast_W _ hstep.choose
             have hfj_L : (f' j).L = hstep.choose.L := by
               dsimp only [f']; rw [dif_neg hj]; exact hcast_L _ hstep.choose
             rw [hfj_W] at hx hy
             rw [hfj_L]
             simp only [f', dif_pos hi]
             exact hstep.choose_spec.2 ⟨i.1, hi⟩ x hx y hy⟩)
  have hStage_agree : ∀ (k : ℕ) (i : Fin (k + 1)),
      (StageSeq (k + 1)).1 i.castSucc = (StageSeq k).1 i := by
    intro k i
    change (if h : i.1 < k + 1 then (StageSeq k).1 ⟨i.1, h⟩ else _) = (StageSeq k).1 i
    rw [dif_pos i.2]
  have hStage_le : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin (k₁ + 1)),
      (StageSeq k₂).1 ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) h)⟩ =
        (StageSeq k₁).1 i := by
    intro k₁ k₂ h
    induction h with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      exact (hStage_agree m ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hm)⟩).trans (ih i)
  let st : ∀ k : ℕ, Stage X K μ s k := fun k => (StageSeq k).1 (Fin.last k)
  have hst_r_anti : ∀ {l k : ℕ}, l ≤ k → (st k).r ≤ (st l).r := by
    intro l k hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 : st l = (StageSeq k).1 ⟨l, Nat.lt_succ_of_lt hlt⟩ :=
        (hStage_le hlt.le (Fin.last l)).symm
      rw [h1]
      exact (StageSeq k).2.1 ⟨l, Nat.lt_succ_of_lt hlt⟩ (Fin.last k) hlt
  have hst_lip_prev : ∀ {l k : ℕ}, l < k →
      ∀ x ∈ closure (st k).W, ∀ y ∈ closure (st k).W, (st l).d x y ≤ (st k).L * dist x y := by
    intro l k hlt x hx y hy
    have h1 : st l = (StageSeq k).1 ⟨l, Nat.lt_succ_of_lt hlt⟩ :=
      (hStage_le hlt.le (Fin.last l)).symm
    rw [h1]
    exact (StageSeq k).2.2 ⟨l, Nat.lt_succ_of_lt hlt⟩ (Fin.last k) hlt x hx y hy
  -- Define the final distance `df x y = max (dist x y) (⨆ k, (st k).d x y)`
  have hbdd_d : ∀ x y : X, BddAbove (Set.range fun k : ℕ => (st k).d x y) := by
    intro x y
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc (st k).d x y ≤ (st k).r := ((st k).hd_bound x y).2
      _ ≤ (2⁻¹ : ℝ) ^ (k + 1) := (st k).hr_le_pow
      _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  let df : X → X → ℝ := fun x y => max (dist x y) (⨆ k : ℕ, (st k).d x y)
  have hdf_self : ∀ x, df x x = 0 := fun x => by
    simp [df, (st _).hd_self]
  have hdf_symm : ∀ x y, df x y = df y x := fun x y => by
    simp only [df, dist_comm x y]
    congr 1; exact iSup_congr fun k => (st k).hd_symm x y
  have hdf_tri : ∀ x y z, df x z ≤ df x y + df y z := by
    intro x y z
    have hnonneg_sup : ∀ a b, 0 ≤ ⨆ k : ℕ, (st k).d a b := fun a b =>
      le_trans ((st 0).hd_bound a b).1 (le_ciSup (hbdd_d a b) 0)
    have hsup_tri : (⨆ k : ℕ, (st k).d x z) ≤ (⨆ k : ℕ, (st k).d x y) + (⨆ k : ℕ, (st k).d y z) := by
      refine ciSup_le fun k => ?_
      exact ((st k).hd_tri x y z).trans (add_le_add (le_ciSup (hbdd_d x y) k) (le_ciSup (hbdd_d y z) k))
    exact max_le
      ((dist_triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (hsup_tri.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have hdf_ge_d₀ : ∀ x y, dist x y ≤ df x y := fun x y => le_max_left _ _
  have hdf_ge_k : ∀ k x y, (st k).d x y ≤ df x y := fun k x y =>
    (le_ciSup (hbdd_d x y) k).trans (le_max_right _ _)
  -- Continuity of `df` w.r.t. `m₀`: for any `ε > 0`, `∃ δ > 0, dist x y < δ → df x y < ε`
  have hdf_small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ → df x y < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (show (2⁻¹ : ℝ) < 1 by norm_num)
    have huc : ∀ l : Fin M, ∃ δl : ℝ, 0 < δl ∧ ∀ x y : X, dist x y < δl → (st l.1).d x y < ε := by
      intro l
      have huc_l : UniformContinuous (Function.uncurry (st l.1).d) :=
        CompactSpace.uniformContinuous_of_continuous (st l.1).hd_cont
      obtain ⟨δl, hδl_pos, hδl⟩ := Metric.uniformContinuous_iff.mp huc_l ε hε
      refine ⟨δl, hδl_pos, fun x y hxy => ?_⟩
      have h1 := hδl (a := (x, y)) (b := (x, x)) (by simpa [Prod.dist_eq, dist_comm] using hxy)
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, (st l.1).hd_self,
        Real.dist_eq, sub_zero, abs_of_nonneg ((st l.1).hd_bound x y).1] at h1
      exact h1
    choose δl hδl_pos hδl_ok using huc
    let vals : Finset ℝ := {ε} ∪ Finset.univ.image δl
    have hvals_ne : vals.Nonempty := ⟨ε, Finset.mem_union_left _ (Finset.mem_singleton_self ε)⟩
    let δ : ℝ := vals.min' hvals_ne
    have hδ_pos : 0 < δ := by
      refine (Finset.lt_min'_iff vals hvals_ne).mpr fun v hv => ?_
      simp only [vals, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hv
      rcases hv with rfl | ⟨l, _, rfl⟩
      · exact hε
      · exact hδl_pos l
    refine ⟨δ, hδ_pos, fun x y hxy => ?_⟩
    have hδ_le_ε : δ ≤ ε := Finset.min'_le vals _ (by simp [vals])
    refine max_lt (lt_of_lt_of_le hxy hδ_le_ε) ?_
    have hlt_k : ∀ k : ℕ, (st k).d x y ≤ max ((2⁻¹ : ℝ) ^ (M + 1))
        (if h : M = 0 then 0 else (Finset.univ.image fun l : Fin M => (st l.1).d x y).max'
          (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩))) := by
      intro k
      by_cases hk : k < M
      · have hMne : M ≠ 0 := by omega
        refine le_trans ?_ (le_max_right _ _)
        rw [dif_neg hMne]
        exact Finset.le_max' _ ((st k).d x y)
          (Finset.mem_image_of_mem (fun l : Fin M => (st l.1).d x y) (Finset.mem_univ (⟨k, hk⟩ : Fin M)))
      · refine le_trans ?_ (le_max_left _ _)
        have hge : M + 1 ≤ k + 1 := by omega
        calc (st k).d x y ≤ (st k).r := ((st k).hd_bound x y).2
          _ ≤ (2⁻¹ : ℝ) ^ (k + 1) := (st k).hr_le_pow
          _ ≤ (2⁻¹ : ℝ) ^ (M + 1) := pow_le_pow_of_le_one (by positivity) (by norm_num) hge
    have hsup_le := ciSup_le hlt_k
    refine lt_of_le_of_lt hsup_le (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ M)) hM
    · split_ifs with hM0
      · exact hε
      · rw [Finset.max'_lt_iff]
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
        have hδ_le_l : δ ≤ δl l :=
          Finset.min'_le vals _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
        exact hδl_ok l x y (lt_of_lt_of_le hxy hδ_le_l)
  -- Build the compatible `MetricSpace X` instance `m`
  let mBox : Unit → MetricSpace X := fun _ =>
    @MetricSpace.ofDistTopology X m₀.toUniformSpace.toTopologicalSpace df
      hdf_self hdf_symm hdf_tri
      (fun U => by
        rw [Metric.isOpen_iff]
        constructor
        · intro hU x hx
          obtain ⟨ε, hε, hball⟩ := hU x hx
          exact ⟨ε, hε, fun y hy => hball (lt_of_le_of_lt (by rw [dist_comm]; exact hdf_ge_d₀ x y) hy)⟩
        · intro hU x hx
          obtain ⟨ε, hε, hball⟩ := hU x hx
          obtain ⟨δ, hδ, hsmall⟩ := hdf_small ε hε
          exact ⟨δ, hδ, fun y hy => hball y (hsmall x y (by rw [dist_comm]; exact hy))⟩)
      (fun x y h => dist_eq_zero.mp (le_antisymm (h ▸ hdf_ge_d₀ x y) dist_nonneg))
  refine ⟨mBox (), rfl, ?_⟩
  -- Prove `@Measure.hausdorffMeasure X (mBox ()).toEMetricSpace _ hb s = μ`
  have hm_dist : ∀ x y : X, @dist X (mBox ()).toDist x y = df x y := fun _ _ => rfl
  have hm_edist : ∀ x y : X, @edist X (mBox ()).toEMetricSpace.toEDist x y = ENNReal.ofReal (df x y) := by
    intro x y
    rw [@edist_dist X (mBox ()).toPseudoMetricSpace, hm_dist]
  have hm_ediam : ∀ A : Set X,
      @Metric.ediam X (mBox ()).toPseudoEMetricSpace A = ⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (df x y) := by
    intro A
    simp only [Metric.ediam, hm_edist]
  let ν : Measure X := @Measure.hausdorffMeasure X (mBox ()).toEMetricSpace _ hb s
  -- Property B: `∀ k, μ.restrict (K k) ≤ ν`
  have hB_lower : ∀ k : ℕ, μ.restrict (K k) ≤ ν := by
    intro k
    have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((st k).r / 4) :=
      ENNReal.ofReal_pos.mpr (by linarith [(st k).hr_pos])
    refine @Measure.le_hausdorffMeasure X (mBox ()).toEMetricSpace _ hb s (μ.restrict (K k))
      (ENNReal.ofReal ((st k).r / 4)) hε_pos ?_
    intro A hAdiam
    rw [Measure.restrict_apply' (hK_cpt k).measurableSet]
    have hAsmall : ∀ x ∈ A ∩ K k, ∀ y ∈ A ∩ K k, (st k).d x y ≤ (st k).r / 4 := by
      intro x hx y hy
      have h1 : ENNReal.ofReal ((st k).d x y) ≤ ENNReal.ofReal ((st k).r / 4) := by
        calc ENNReal.ofReal ((st k).d x y) ≤ ENNReal.ofReal (df x y) :=
              ENNReal.ofReal_le_ofReal (hdf_ge_k k x y)
          _ ≤ @Metric.ediam X (mBox ()).toPseudoEMetricSpace A := by
              rw [hm_ediam]
              exact le_iSup₂_of_le x hx.1 (le_iSup₂_of_le y hy.1 le_rfl)
          _ ≤ ENNReal.ofReal ((st k).r / 4) := hAdiam
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith [(st k).hr_pos])).mp h1
    refine ((st k).hlow A hAsmall).trans ?_
    gcongr
    rw [hm_ediam]
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    exact (ENNReal.ofReal_le_ofReal (hdf_ge_k k x y)).trans
      (le_iSup₂_of_le x hx.1 (le_iSup₂_of_le y hy.1 le_rfl))
  -- Property C: `∀ k, ν (K k) ≤ μ (K k)`
  have hC_upper : ∀ k : ℕ, ν (K k) ≤ μ (K k) := by
    intro k
    have hdm_le : ∀ x ∈ K k, ∀ y ∈ K k, df x y ≤ max ((st k).L * dist x y) ((st k).d x y) := by
      intro x hx y hy
      refine max_le ?_ (ciSup_le fun l => ?_)
      · exact (le_mul_of_one_le_left dist_nonneg (st k).hL_ge).trans (le_max_left _ _)
      · rcases lt_trichotomy l k with hlt | rfl | hgt
        · exact (hst_lip_prev hlt x (subset_closure ((st k).hKW hx))
            y (subset_closure ((st k).hKW hy))).trans (le_max_left _ _)
        · exact le_max_right _ _
        · have hxnotW : x ∉ (st l).W := fun hxW =>
            Set.disjoint_left.mp ((st l).hW_disj k hgt) (subset_closure hxW) hx
          have hynotW : y ∉ (st l).W := fun hyW =>
            Set.disjoint_left.mp ((st l).hW_disj k hgt) (subset_closure hyW) hy
          rw [(st l).hd_zero_out x hxnotW y hynotW]
          exact (((st k).hd_bound x y).1).trans (le_max_right _ _)
    obtain ⟨P, hP_cov, hP_tend, hP_sum⟩ := (st k).hup df hdm_le
    let rad : ℕ → ℝ≥0∞ := fun n => ⨆ D ∈ P n, ⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (df x y)
    have hle := @Measure.hausdorffMeasure_le_liminf_sum X (mBox ()).toEMetricSpace _ hb ℕ (fun n => P n)
      (fun _ => inferInstance) s (K k) atTop rad hP_tend (fun n D => D.1)
      (Eventually.of_forall fun n D => by
        rw [hm_ediam]; exact le_iSup₂_of_le D.1 D.2 le_rfl)
      (Eventually.of_forall fun n => by
        intro x hxK
        rcases mem_iUnion₂.mp (hP_cov n hxK) with ⟨D, hD, hxD⟩
        exact mem_iUnion.mpr ⟨⟨D, hD⟩, hxD⟩)
    have hsum_le : ∀ n, (∑ D : P n, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace D.1) ^ s) ≤
        μ (K k) + (2⁻¹ : ℝ≥0∞) ^ n + (2⁻¹ : ℝ≥0∞) ^ n := by
      intro n
      have h1 : (∑ D : P n, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace D.1) ^ s) =
          ∑ D ∈ P n, (⨆ x ∈ D, ⨆ y ∈ D, ENNReal.ofReal (df x y)) ^ s := by
        rw [← Finset.sum_attach (P n)]
        exact Finset.sum_congr rfl fun D _ => by rw [hm_ediam]
      rw [h1]
      exact hP_sum n
    have htend_rhs : Tendsto (fun n : ℕ => μ (K k) + (2⁻¹ : ℝ≥0∞) ^ n + (2⁻¹ : ℝ≥0∞) ^ n)
        atTop (𝓝 (μ (K k))) := by
      have h0 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num)
      simpa using (tendsto_const_nhds.add h0).add h0
    calc ν (K k) ≤ liminf (fun n => ∑ D : P n, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace D.1) ^ s) atTop := hle
      _ ≤ liminf (fun n => μ (K k) + (2⁻¹ : ℝ≥0∞) ^ n + (2⁻¹ : ℝ≥0∞) ^ n) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum_le) (by isBoundedDefault) (by isBoundedDefault)
      _ = μ (K k) := htend_rhs.liminf_eq
  -- Combine Property B & C: `∀ k A, MeasurableSet A → ν (A ∩ K k) = μ (A ∩ K k)`
  have hBC_eq : ∀ k (A : Set X), MeasurableSet A → ν (A ∩ K k) = μ (A ∩ K k) := by
    intro k A hA
    have hle1 : μ (A ∩ K k) ≤ ν (A ∩ K k) := by
      have := Measure.le_iff'.mp (hB_lower k) (A ∩ K k)
      rwa [Measure.restrict_apply' (hK_cpt k).measurableSet, inter_assoc, inter_self] at this
    have hle2 : μ (Aᶜ ∩ K k) ≤ ν (Aᶜ ∩ K k) := by
      have := Measure.le_iff'.mp (hB_lower k) (Aᶜ ∩ K k)
      rwa [Measure.restrict_apply' (hK_cpt k).measurableSet, inter_assoc, inter_self] at this
    have hμ_add : μ (A ∩ K k) + μ (Aᶜ ∩ K k) = μ (K k) := by
      rw [← measure_union (disjoint_compl_right.mono inter_subset_left inter_subset_left)
        (hA.compl.inter (hK_cpt k).measurableSet), ← union_inter_distrib_right,
        union_compl_self, univ_inter]
    have hν_add : ν (A ∩ K k) + ν (Aᶜ ∩ K k) = ν (K k) := by
      rw [← measure_union (disjoint_compl_right.mono inter_subset_left inter_subset_left)
        (hA.compl.inter (hK_cpt k).measurableSet), ← union_inter_distrib_right,
        union_compl_self, univ_inter]
    have hν_le : ν (A ∩ K k) + ν (Aᶜ ∩ K k) ≤ μ (A ∩ K k) + μ (Aᶜ ∩ K k) := by
      rw [hν_add, hμ_add]; exact hC_upper k
    have hfin2 : μ (Aᶜ ∩ K k) ≠ ⊤ := measure_ne_top μ _
    have hfin1 : ν (Aᶜ ∩ K k) ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ (K k))
      ((measure_mono inter_subset_right).trans (hC_upper k))
    apply le_antisymm _ hle1
    have hsum_le' : ν (A ∩ K k) + μ (Aᶜ ∩ K k) ≤ μ (A ∩ K k) + μ (Aᶜ ∩ K k) :=
      (add_le_add le_rfl hle2).trans hν_le
    exact (ENNReal.add_le_add_iff_right hfin2).mp hsum_le'
  -- Property D: `ν ((⋃ k, K k)ᶜ) = 0`
  let E₀ : Set X := (⋃ k, K k)ᶜ
  let Elim : Set X := ⋂ N : ℕ, ⋃ k ≥ N, (st k).W
  let Efin : Set X := E₀ \ Elim
  have hElim_zero : ν Elim = 0 := by
    -- Cover `Elim` at level `N` by `Σ k : {k : ℕ // N ≤ k}, Fin (st k.1).mB`
    have hB_ediam_m : ∀ (k : ℕ) (j : Fin (st k).mB),
        @Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k).B j) ≤
          max (ENNReal.ofReal (st k).L * Metric.ediam ((st k).B j)) (ENNReal.ofReal (st k).r) := by
      intro k j
      rw [hm_ediam]
      refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
      have hxW : x ∈ closure (st k).W := subset_closure (by rw [(st k).hW_eq]; exact mem_iUnion.mpr ⟨j, hx⟩)
      have hyW : y ∈ closure (st k).W := subset_closure (by rw [(st k).hW_eq]; exact mem_iUnion.mpr ⟨j, hy⟩)
      have hdf_le : df x y ≤ max ((st k).L * dist x y) (st k).r := by
        refine max_le ?_ (ciSup_le fun l => ?_)
        · exact (le_mul_of_one_le_left dist_nonneg (st k).hL_ge).trans (le_max_left _ _)
        · rcases lt_or_ge l k with hlt | hge
          · exact (hst_lip_prev hlt x hxW y hyW).trans (le_max_left _ _)
          · exact (((st l).hd_bound x y).2.trans (hst_r_anti hge)).trans (le_max_right _ _)
      calc ENNReal.ofReal (df x y)
          ≤ ENNReal.ofReal (max ((st k).L * dist x y) (st k).r) := ENNReal.ofReal_le_ofReal hdf_le
        _ ≤ max (ENNReal.ofReal ((st k).L * dist x y)) (ENNReal.ofReal (st k).r) := by
            rcases le_total ((st k).L * dist x y) (st k).r with h | h
            · rw [max_eq_right h]; exact le_max_right _ _
            · rw [max_eq_left h]; exact le_max_left _ _
        _ ≤ max (ENNReal.ofReal (st k).L * Metric.ediam ((st k).B j)) (ENNReal.ofReal (st k).r) := by
            refine max_le_max ?_ le_rfl
            rw [ENNReal.ofReal_mul (by linarith [(st k).hL_ge]), ← edist_dist]
            gcongr
            exact Metric.edist_le_ediam_of_mem hx hy
    have hB_ediam_rad : ∀ (N k : ℕ) (_ : N ≤ k) (j : Fin (st k).mB),
        @Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k).B j) ≤
          max (((2⁻¹ : ℝ≥0∞) ^ (N + 1)) ^ (1 / s)) ((2⁻¹ : ℝ≥0∞) ^ (N + 1)) := by
      intro N k hNk j
      refine (hB_ediam_m k j).trans (max_le_max ?_ ?_)
      · have h1 : (ENNReal.ofReal (st k).L * Metric.ediam ((st k).B j)) ^ s ≤ (2⁻¹ : ℝ≥0∞) ^ (N + 1) := by
          calc (ENNReal.ofReal (st k).L * Metric.ediam ((st k).B j)) ^ s
              ≤ ∑ j' : Fin (st k).mB, (ENNReal.ofReal (st k).L * Metric.ediam ((st k).B j')) ^ s :=
                Finset.single_le_sum
                  (f := fun j' : Fin (st k).mB => (ENNReal.ofReal (st k).L * Metric.ediam ((st k).B j')) ^ s)
                  (fun _ _ => zero_le) (Finset.mem_univ j)
            _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := (st k).hB_sum
            _ ≤ (2⁻¹ : ℝ≥0∞) ^ (N + 1) :=
                pow_le_pow_of_le_one zero_le (by rw [ENNReal.inv_le_one]; norm_num) (by omega)
        calc ENNReal.ofReal (st k).L * Metric.ediam ((st k).B j)
            = ((ENNReal.ofReal (st k).L * Metric.ediam ((st k).B j)) ^ s) ^ (1 / s) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one]
          _ ≤ ((2⁻¹ : ℝ≥0∞) ^ (N + 1)) ^ (1 / s) := ENNReal.rpow_le_rpow h1 (by positivity)
      · calc ENNReal.ofReal (st k).r
            ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) := ENNReal.ofReal_le_ofReal (st k).hr_le_pow
          _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          _ ≤ (2⁻¹ : ℝ≥0∞) ^ (N + 1) :=
              pow_le_pow_of_le_one zero_le (by rw [ENNReal.inv_le_one]; norm_num) (by omega)
    let rad : ℕ → ℝ≥0∞ := fun N => max (((2⁻¹ : ℝ≥0∞) ^ (N + 1)) ^ (1 / s)) ((2⁻¹ : ℝ≥0∞) ^ (N + 1))
    have hrad_tend : Tendsto rad atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (2⁻¹ : ℝ≥0∞) ^ (N + 1)) atTop (𝓝 0) :=
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num)).comp
          (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun N : ℕ => ((2⁻¹ : ℝ≥0∞) ^ (N + 1)) ^ (1 / s)) atTop (𝓝 0) := by
        have hcomp := (ENNReal.continuous_rpow_const (y := 1 / s)).continuousAt.tendsto.comp h0
        rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hs)] at hcomp
        exact hcomp
      simpa [rad] using h1.max h0
    let ιN : ℕ → Type := fun N => Σ k : {k : ℕ // N ≤ k}, Fin (st k.1).mB
    let covN : ∀ N : ℕ, ιN N → Set X := fun _ p => (st p.1.1).B p.2
    have hle := @Measure.hausdorffMeasure_le_liminf_tsum X (mBox ()).toEMetricSpace _ hb ℕ ιN
      (fun _ => inferInstance) s Elim atTop rad hrad_tend covN
      (Eventually.of_forall fun N p => hB_ediam_rad N p.1.1 p.1.2 p.2)
      (Eventually.of_forall fun N x hx => by
        have hxN := mem_iInter.mp hx N
        rcases mem_iUnion₂.mp hxN with ⟨k, hNk, hxk⟩
        rw [(st k).hW_eq] at hxk
        rcases mem_iUnion.mp hxk with ⟨j, hxj⟩
        exact mem_iUnion.mpr ⟨⟨⟨k, hNk⟩, j⟩, hxj⟩)
    have hsum_le : ∀ N, (∑' p : ιN N, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace (covN N p)) ^ s) ≤
        2 * (2⁻¹ : ℝ≥0∞) ^ N := by
      intro N
      have hinner : ∀ k : {k : ℕ // N ≤ k},
          (∑ j : Fin (st k.1).mB, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k.1).B j)) ^ s) ≤
            (2⁻¹ : ℝ≥0∞) ^ k.1 := by
        intro k
        have hterm : ∀ j : Fin (st k.1).mB,
            (@Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k.1).B j)) ^ s ≤
              (ENNReal.ofReal (st k.1).L * Metric.ediam ((st k.1).B j)) ^ s +
              (ENNReal.ofReal (st k.1).r) ^ s := by
          intro j
          calc (@Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k.1).B j)) ^ s
              ≤ (max (ENNReal.ofReal (st k.1).L * Metric.ediam ((st k.1).B j)) (ENNReal.ofReal (st k.1).r)) ^ s :=
                ENNReal.rpow_le_rpow (hB_ediam_m k.1 j) hs.le
            _ ≤ (ENNReal.ofReal (st k.1).L * Metric.ediam ((st k.1).B j)) ^ s + (ENNReal.ofReal (st k.1).r) ^ s := by
                rcases le_total (ENNReal.ofReal (st k.1).L * Metric.ediam ((st k.1).B j)) (ENNReal.ofReal (st k.1).r) with h | h
                · rw [max_eq_right h]; exact le_add_self
                · rw [max_eq_left h]; exact le_self_add
        calc ∑ j : Fin (st k.1).mB, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k.1).B j)) ^ s
            ≤ ∑ j : Fin (st k.1).mB, ((ENNReal.ofReal (st k.1).L * Metric.ediam ((st k.1).B j)) ^ s +
                (ENNReal.ofReal (st k.1).r) ^ s) := Finset.sum_le_sum fun j _ => hterm j
          _ = (∑ j : Fin (st k.1).mB, (ENNReal.ofReal (st k.1).L * Metric.ediam ((st k.1).B j)) ^ s) +
              ((st k.1).mB : ℝ≥0∞) * (ENNReal.ofReal (st k.1).r) ^ s := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k.1 + 1) + (2⁻¹ : ℝ≥0∞) ^ (k.1 + 1) := add_le_add (st k.1).hB_sum (st k.1).hB_r
          _ = (2⁻¹ : ℝ≥0∞) ^ k.1 := by
              rw [← two_mul, pow_succ', ← mul_assoc,
                ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      calc (∑' p : ιN N, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace (covN N p)) ^ s)
          = ∑' k : {k : ℕ // N ≤ k}, ∑' j : Fin (st k.1).mB, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k.1).B j)) ^ s := by
            exact ENNReal.tsum_sigma
              (f := fun (k : {k : ℕ // N ≤ k}) (j : Fin (st k.1).mB) =>
                (@Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k.1).B j)) ^ s)
        _ = ∑' k : {k : ℕ // N ≤ k}, ∑ j : Fin (st k.1).mB, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace ((st k.1).B j)) ^ s := by
            congr 1; ext k; exact tsum_fintype _
        _ ≤ ∑' k : {k : ℕ // N ≤ k}, (2⁻¹ : ℝ≥0∞) ^ k.1 := ENNReal.tsum_le_tsum hinner
        _ = ∑' d : ℕ, (2⁻¹ : ℝ≥0∞) ^ (N + d) := by
            let e : ℕ ≃ {k : ℕ // N ≤ k} :=
              { toFun := fun d => ⟨N + d, Nat.le_add_right N d⟩
                invFun := fun k => k.1 - N
                left_inv := fun d => Nat.add_sub_cancel_left N d
                right_inv := fun k => Subtype.ext (Nat.add_sub_of_le k.2) }
            exact (e.tsum_eq fun k : {k : ℕ // N ≤ k} => (2⁻¹ : ℝ≥0∞) ^ k.1).symm
        _ = (2⁻¹ : ℝ≥0∞) ^ N * ∑' d : ℕ, (2⁻¹ : ℝ≥0∞) ^ d := by
            simp_rw [pow_add, ENNReal.tsum_mul_left]
        _ = 2 * (2⁻¹ : ℝ≥0∞) ^ N := by
            rw [ENNReal.tsum_geometric]
            have hsub1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              apply ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
              rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
            rw [hsub1, inv_inv, mul_comm]
    have htend0 : Tendsto (fun N : ℕ => 2 * (2⁻¹ : ℝ≥0∞) ^ N) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num))
        (Or.inr ENNReal.ofNat_ne_top)
    refine le_antisymm ?_ zero_le
    calc ν Elim
        ≤ liminf (fun N => ∑' p : ιN N, (@Metric.ediam X (mBox ()).toPseudoEMetricSpace (covN N p)) ^ s) atTop := hle
      _ ≤ liminf (fun N => 2 * (2⁻¹ : ℝ≥0∞) ^ N) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum_le) (by isBoundedDefault) (by isBoundedDefault)
      _ = 0 := htend0.liminf_eq
  have hEfin_zero : ν Efin = 0 := by
    let SN : ℕ → Set X := fun N => E₀ ∩ ⋂ k ≥ N, ((st k).W)ᶜ
    have hEfin_sub : Efin ⊆ ⋃ N : ℕ, SN N := by
      rintro x ⟨hxE₀, hxnotlim⟩
      simp only [Elim, mem_iInter, not_forall] at hxnotlim
      obtain ⟨N, hN⟩ := hxnotlim
      refine mem_iUnion.mpr ⟨N, hxE₀, ?_⟩
      simp only [mem_iInter] at hN ⊢
      intro k hNk hxkW
      exact hN (mem_iUnion₂.mpr ⟨k, hNk, hxkW⟩)
    refine measure_mono_null hEfin_sub (measure_iUnion_null fun N => ?_)
    let Uprev : Set X := ⋃ l : Fin N, K l.1
    have hUprev_cl : IsClosed Uprev := isClosed_iUnion_of_finite fun l => (hK_cpt l.1).isClosed
    let Fp : ℕ → Set X := fun p =>
      if Uprev.Nonempty then {x : X | 1 / ((p : ℝ) + 1) ≤ Metric.infDist x Uprev} else Set.univ
    have hFp_cpt : ∀ p, IsCompact (Fp p) := fun p => by
      dsimp only [Fp]
      split_ifs
      · exact (isClosed_le continuous_const (Metric.continuous_infDist_pt Uprev)).isCompact
      · exact isCompact_univ
    have hSN_sub : SN N ⊆ ⋃ p : ℕ, SN N ∩ Fp p := by
      intro x hx
      dsimp only [Fp]
      by_cases hUne : Uprev.Nonempty
      · have hxnotU : x ∉ Uprev := by
          intro hxU
          rcases mem_iUnion.mp hxU with ⟨l, hxl⟩
          exact hx.1 (mem_iUnion.mpr ⟨l.1, hxl⟩)
        have hpos : 0 < Metric.infDist x Uprev := (hUprev_cl.notMem_iff_infDist_pos hUne).mp hxnotU
        obtain ⟨p, hp⟩ := exists_nat_one_div_lt hpos
        refine mem_iUnion.mpr ⟨p, hx, ?_⟩
        rw [if_pos hUne]; exact hp.le
      · refine mem_iUnion.mpr ⟨0, hx, ?_⟩
        rw [if_neg hUne]; exact mem_univ x
    refine measure_mono_null hSN_sub (measure_iUnion_null fun p => ?_)
    have hFp_disj : ∀ l : Fin N, Disjoint (Fp p) (K l.1) := by
      intro l
      rw [Set.disjoint_left]
      intro x hxFp hxl
      have hUne : Uprev.Nonempty := ⟨x, mem_iUnion.mpr ⟨l, hxl⟩⟩
      simp only [Fp, if_pos hUne, Set.mem_ofPred_eq] at hxFp
      have h0 : Metric.infDist x Uprev = 0 := Metric.infDist_zero_of_mem (mem_iUnion.mpr ⟨l, hxl⟩)
      rw [h0] at hxFp
      linarith [show (0 : ℝ) < 1 / ((p : ℝ) + 1) by positivity]
    have hClip : ∀ l : Fin N, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ Fp p, ∀ y ∈ Fp p, (st l.1).d x y ≤ C * dist x y :=
      fun l => (st l.1).hd_lip_away (Fp p) (hFp_cpt p) (hFp_disj l)
    choose Cl hCl_nonneg hCl_lip using hClip
    let C : ℝ≥0 := ⟨1 + ∑ l : Fin N, Cl l,
      add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => hCl_nonneg l)⟩
    have hlip : @LipschitzOnWith X X m₀.toPseudoEMetricSpace (mBox ()).toPseudoEMetricSpace C id (SN N ∩ Fp p) := by
      intro x hx y hy
      dsimp only [id_eq]
      rw [hm_edist, @edist_dist X m₀.toPseudoMetricSpace, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hCl_nonneg l)
      refine max_le (le_mul_of_one_le_left dist_nonneg hC_ge1) (ciSup_le fun k => ?_)
      by_cases hk : k < N
      · have hCle : Cl ⟨k, hk⟩ ≤ (C : ℝ) :=
          le_trans (Finset.single_le_sum (fun l _ => hCl_nonneg l) (Finset.mem_univ (⟨k, hk⟩ : Fin N)))
            (le_add_of_nonneg_left zero_le_one)
        exact (hCl_lip ⟨k, hk⟩ x hx.2 y hy.2).trans (mul_le_mul_of_nonneg_right hCle dist_nonneg)
      · have hge : N ≤ k := Nat.le_of_not_lt hk
        have hxnotW : x ∉ (st k).W := mem_iInter₂.mp hx.1.2 k hge
        have hynotW : y ∉ (st k).W := mem_iInter₂.mp hy.1.2 k hge
        rw [(st k).hd_zero_out x hxnotW y hynotW]
        exact mul_nonneg C.2 dist_nonneg
    have himg := @LipschitzOnWith.hausdorffMeasure_image_le X X m₀.toEMetricSpace (mBox ()).toEMetricSpace
      _ hb _ hb C id (SN N ∩ Fp p) hlip s hs.le
    rw [Set.image_id] at himg
    have h0 : (Measure.hausdorffMeasure s : Measure X) (SN N ∩ Fp p) = 0 :=
      measure_mono_null (subset_univ _) hX_zero
    rw [h0, mul_zero] at himg
    exact le_antisymm himg zero_le
  have hE₀_zero : ν E₀ = 0 := by
    have hsub : E₀ ⊆ Elim ∪ Efin := fun x hx => by
      by_cases h : x ∈ Elim
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hElim_zero, hEfin_zero, add_zero]))) zero_le
  -- Final extensionality: `ν = μ`
  ext A hA
  have hdecomp : A = (A ∩ E₀) ∪ ⋃ k : ℕ, (A ∩ K k) := by
    ext x; simp only [E₀, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion]
    by_cases h : ∃ k, x ∈ K k <;> tauto
  have hdisj_E₀ : Disjoint (A ∩ E₀) (⋃ k : ℕ, A ∩ K k) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hxE₀⟩ hxU
    rcases mem_iUnion.mp hxU with ⟨k, _, hxk⟩
    exact hxE₀ (mem_iUnion.mpr ⟨k, hxk⟩)
  have hdisj_AK : Pairwise (Function.onFun Disjoint fun k => A ∩ K k) := fun k₁ k₂ hne =>
    (hK_disj hne).mono inter_subset_right inter_subset_right
  have hmeas_AK : ∀ k, MeasurableSet (A ∩ K k) := fun k => hA.inter (hK_cpt k).measurableSet
  rw [hdecomp, measure_union hdisj_E₀ (MeasurableSet.iUnion hmeas_AK),
    measure_union hdisj_E₀ (MeasurableSet.iUnion hmeas_AK),
    measure_iUnion hdisj_AK hmeas_AK, measure_iUnion hdisj_AK hmeas_AK,
    measure_mono_null inter_subset_right hE₀_zero,
    measure_mono_null inter_subset_right hK_full, zero_add, zero_add]
  exact tsum_congr fun k => hBC_eq k A hA

lemma reverse_pos {X : Type u} [t : TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [hb : BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (h : smallInductiveDimension X < ⊤ ∧ NullSingletonClass μ) :
    ∃ s : ℝ, 0 < s ∧ OMA.S_mo_13538.IsCompatibleHausdorffMeasure s μ := by
  obtain ⟨hfin, hatom⟩ := h
  obtain ⟨s, m₀, hm₀, hs, hzero⟩ := exists_compatible_metric_hausdorffMeasure_zero hfin
  have hcpt₀ : @CompactSpace X m₀.toUniformSpace.toTopologicalSpace := hm₀.symm ▸ ‹CompactSpace X›
  have hb₀ : @BorelSpace X m₀.toUniformSpace.toTopologicalSpace _ := hm₀.symm ▸ hb
  obtain ⟨m, hm, hμ⟩ := @realize_measure_given_zero_metric X m₀ hcpt₀ _ hb₀ μ _ hatom s hs hzero
  refine ⟨s, hs, m, hm.trans hm₀, ?_⟩
  convert hμ

theorem main_solution :
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
      [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ],
      (∃ s : ℝ, 0 < s ∧ OMA.S_mo_13538.IsCompatibleHausdorffMeasure s μ) ↔
        (smallInductiveDimension X < ⊤ ∧ MeasureTheory.NullSingletonClass μ)) ∧
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
      [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ],
      (∃ s : ℝ, 0 ≤ s ∧ OMA.S_mo_13538.IsCompatibleHausdorffMeasure s μ) ↔
        ((smallInductiveDimension X < ⊤ ∧ MeasureTheory.NullSingletonClass μ) ∨
          μ = MeasureTheory.Measure.count)) ∧
    (∀ (X : Type u) [t : TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
      [Nontrivial X] [MeasurableSpace X] [hb : BorelSpace X]
      (s : ℝ) (μ : MeasureTheory.Measure X) (m : MetricSpace X)
      (hm : m.toUniformSpace.toTopologicalSpace = t),
      0 ≤ s →
      @MeasureTheory.Measure.hausdorffMeasure X m.toEMetricSpace _ (hm.symm ▸ hb) s = μ →
      ∃ (m' : MetricSpace X) (hm' : m'.toUniformSpace.toTopologicalSpace = t),
        (∃ x y : X, @dist X m.toDist x y ≠ @dist X m'.toDist x y) ∧
        @MeasureTheory.Measure.hausdorffMeasure X m'.toEMetricSpace _ (hm'.symm ▸ hb) s = μ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ _ _ _ μ _
    exact ⟨forward_pos μ, reverse_pos μ⟩
  · intro X t _ _ _ hb μ _
    constructor
    · rintro ⟨s, hs, hreal⟩
      rcases hs.eq_or_lt with rfl | hs_pos
      · right
        rcases hreal with ⟨m, hm, hμ⟩
        rw [← hμ]
        exact @hausdorffMeasure_zero_eq_count X m _ (hm.symm ▸ hb)
      · left
        exact forward_pos μ ⟨s, hs_pos, hreal⟩
    · rintro (hpos | rfl)
      · obtain ⟨s, hs, hreal⟩ := reverse_pos μ hpos
        exact ⟨s, hs.le, hreal⟩
      · let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
        refine ⟨0, le_rfl, m, rfl, ?_⟩
        exact @hausdorffMeasure_zero_eq_count X m _ hb
  · intro X t _ _ _ _ hb s μ m hm _ hμ
    exact part3_nonuniqueness s μ m hm hμ

end OMA.P_mo_13538

theorem OMA.solution : type_of% @OMA.S_mo_13538.main :=
  OMA.P_mo_13538.main_solution
