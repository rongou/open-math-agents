import OMAStatements.S_mo_391839

open scoped NNReal ENNReal Topology
open Set Filter MeasureTheory Metric TopologicalSpace

namespace OMA.P_mo_391839


/-! ### Part 1: Szpilrajn's theorem (`μH[k] univ = 0 → HasSmallInductiveDimensionLT X k`) -/

/-- If `f : X → Y` is an isometry, then `μH[d] (f '' s) = μH[d] s` for `d ≥ 0`. -/
lemma hausdorffMeasure_image_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) {d : ℝ} (hd : 0 ≤ d) (s : Set X) :
    μH[d] (f '' s) = μH[d] s := by
  apply le_antisymm
  · simpa using hf.lipschitz.hausdorffMeasure_image_le hd s
  · have hanti : AntilipschitzWith 1 f := hf.antilipschitz
    have hpre := hanti.hausdorffMeasure_preimage_le hd (f '' s)
    rw [hf.injective.preimage_image] at hpre
    simpa using hpre

/-- Eilenberg zero-measure lemma: if `μH[k + 1] univ = 0` on `X` and `g : X → ℝ` is `1`-Lipschitz,
then for Lebesgue-a.e. `r : ℝ`, `μH[k] (g ⁻¹' {r}) = 0`. -/
lemma ae_hausdorffMeasure_preimage_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (k : ℕ)
    (hX : μH[(k + 1 : ℕ)] (Set.univ : Set X) = 0)
    {g : X → ℝ} (hg : LipschitzWith 1 g) :
    ∀ᵐ (r : ℝ) ∂volume, μH[(k : ℝ)] (g ⁻¹' {r}) = 0 := by
  classical
  rcases eq_or_ne k 0 with rfl | hk
  · have hvol : volume (g '' Set.univ) = 0 := by
      rw [← MeasureTheory.hausdorffMeasure_real]
      have h1 := hg.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one Set.univ
      simp only [zero_add, Nat.cast_one] at hX
      rw [hX] at h1
      simpa using h1
    have hae : ∀ᵐ r ∂volume, r ∉ g '' Set.univ := by
      rw [ae_iff]
      convert hvol using 2
      ext r
      simp
    filter_upwards [hae] with r hr
    have hemp : g ⁻¹' {r} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hgx
      exact hr ⟨x, mem_univ x, hgx⟩
    simp [hemp]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hcov : ∀ m : ℕ, ∃ t : ℕ → Set X,
        (Set.univ ⊆ ⋃ i, t i) ∧
        (∀ i, Metric.ediam (t i) ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) ∧
        (∑' i, Metric.ediam (t i) ^ ((k + 1 : ℕ) : ℝ) < (2⁻¹ : ℝ≥0∞) ^ m) := by
      intro m
      have hr_pos : (0 : ℝ≥0∞) < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_pos]
        exact ENNReal.natCast_ne_top (m + 1)
      have hle0 : (⨅ (t : ℕ → Set X) (_ : Set.univ ⊆ ⋃ i, t i)
          (_ : ∀ i, Metric.ediam (t i) ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹),
          ∑' i, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ ((k + 1 : ℕ) : ℝ)) = 0 := by
        rw [Measure.hausdorffMeasure_apply] at hX
        exact le_antisymm (le_trans (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
          ⨅ (t : ℕ → Set X) (_ : Set.univ ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ r),
          ∑' i, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ ((k + 1 : ℕ) : ℝ))
          ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ hr_pos) hX.le) zero_le
      have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ m := by
        apply ENNReal.pow_pos
        simp
      rw [← hle0] at hpos
      simp only [iInf_lt_iff] at hpos
      obtain ⟨t, ht_cov, ht_diam, ht_sum⟩ := hpos
      refine ⟨t, ht_cov, ht_diam, ?_⟩
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) ht_sum
      by_cases hne : (t i).Nonempty
      · simp [hne]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.ediam_empty,
          ENNReal.zero_rpow_of_pos hk1_pos]
        exact zero_le
    choose t ht_cov ht_diam ht_sum using hcov
    let J : ℕ → ℕ → Set ℝ := fun m i =>
      if (t m i).Nonempty then Icc (sInf (g '' t m i)) (sSup (g '' t m i)) else ∅
    have hJ_meas : ∀ m i, MeasurableSet (J m i) := by
      intro m i
      dsimp only [J]
      split_ifs
      · exact measurableSet_Icc
      · exact MeasurableSet.empty
    have hJ_sub : ∀ m i, g '' t m i ⊆ J m i := by
      intro m i
      dsimp only [J]
      split_ifs with hne
      · have hdiam_lt : Metric.ediam (t m i) < ⊤ :=
          lt_of_le_of_lt (ht_diam m i)
            (by rw [ENNReal.inv_lt_top]; exact Nat.cast_pos.mpr (Nat.succ_pos m))
        have hdiam_g : Metric.ediam (g '' t m i) ≤ Metric.ediam (t m i) := by
          simpa using hg.ediam_image_le (t m i)
        have hbdd : Bornology.IsBounded (g '' t m i) :=
          Metric.isBounded_iff_ediam_ne_top.mpr (lt_of_le_of_lt hdiam_g hdiam_lt).ne
        intro y hy
        exact ⟨csInf_le hbdd.bddBelow hy, le_csSup hbdd.bddAbove hy⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    have hJ_vol : ∀ m i, volume (J m i) ≤ Metric.ediam (t m i) := by
      intro m i
      dsimp only [J]
      split_ifs with hne
      · rw [Real.volume_Icc]
        have hdiam_lt : Metric.ediam (t m i) < ⊤ :=
          lt_of_le_of_lt (ht_diam m i)
            (by rw [ENNReal.inv_lt_top]; exact Nat.cast_pos.mpr (Nat.succ_pos m))
        have hsub_le : sSup (g '' t m i) - sInf (g '' t m i) ≤ (Metric.ediam (t m i)).toReal := by
          rw [sub_le_iff_le_add]
          apply csSup_le (hne.image g)
          rintro _ ⟨x, hx, rfl⟩
          rw [← sub_le_iff_le_add']
          apply le_csInf (hne.image g)
          rintro _ ⟨y, hy, rfl⟩
          have hdist : dist (g x) (g y) ≤ (Metric.ediam (t m i)).toReal := by
            have h1 : edist (g x) (g y) ≤ Metric.ediam (t m i) :=
              le_trans (by simpa using hg.edist_le_mul x y) (Metric.edist_le_ediam_of_mem hx hy)
            rw [← ENNReal.toReal_ofReal (dist_nonneg (x := g x) (y := g y)), ← edist_dist]
            exact ENNReal.toReal_mono hdiam_lt.ne h1
          have habs : |g x - g y| ≤ (Metric.ediam (t m i)).toReal := by
            rwa [Real.dist_eq] at hdist
          linarith [(abs_le.mp habs).2]
        calc ENNReal.ofReal (sSup (g '' t m i) - sInf (g '' t m i))
            ≤ ENNReal.ofReal (Metric.ediam (t m i)).toReal := ENNReal.ofReal_le_ofReal hsub_le
          _ = Metric.ediam (t m i) := ENNReal.ofReal_toReal hdiam_lt.ne
      · simp
    let F : ℕ → ℝ → ℝ≥0∞ := fun m r =>
      ∑' i, (J m i).indicator (fun _ => Metric.ediam (t m i) ^ (k : ℝ)) r
    have hF_meas : ∀ m, Measurable (F m) := by
      intro m
      exact Measurable.tsum fun i => measurable_const.indicator (hJ_meas m i)
    have hF_lint : ∀ m, ∫⁻ r, F m r ∂volume < (2⁻¹ : ℝ≥0∞) ^ m := by
      intro m
      dsimp only [F]
      rw [lintegral_tsum (fun i => (measurable_const.indicator (hJ_meas m i)).aemeasurable)]
      calc ∑' i, ∫⁻ r, (J m i).indicator (fun _ => Metric.ediam (t m i) ^ (k : ℝ)) r ∂volume
          = ∑' i, Metric.ediam (t m i) ^ (k : ℝ) * volume (J m i) := by
            congr 1; ext i; rw [lintegral_indicator_const (hJ_meas m i)]
        _ ≤ ∑' i, Metric.ediam (t m i) ^ (k : ℝ) * Metric.ediam (t m i) := by
            gcongr with i; exact hJ_vol m i
        _ = ∑' i, Metric.ediam (t m i) ^ ((k + 1 : ℕ) : ℝ) := by
            congr 1; ext i
            rw [Nat.cast_add, Nat.cast_one,
              ENNReal.rpow_add_of_nonneg (y := (k : ℝ)) (z := 1) (Nat.cast_nonneg k) zero_le_one,
              ENNReal.rpow_one]
        _ < (2⁻¹ : ℝ≥0∞) ^ m := ht_sum m
    have hsum_lt_top : ∫⁻ r, (∑' m, F m r) ∂volume < ⊤ := by
      rw [lintegral_tsum (fun m => (hF_meas m).aemeasurable)]
      calc ∑' m, ∫⁻ r, F m r ∂volume
          ≤ ∑' m, (2⁻¹ : ℝ≥0∞) ^ m := ENNReal.tsum_le_tsum fun m => (hF_lint m).le
        _ = (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric _
        _ < ⊤ := by
            rw [ENNReal.inv_lt_top]
            exact tsub_pos_of_lt (by norm_num)
    have hae_fin : ∀ᵐ r ∂volume, (∑' m, F m r) ≠ ⊤ :=
      ae_lt_top (Measurable.tsum hF_meas) hsum_lt_top.ne |>.mono fun r hr => hr.ne
    filter_upwards [hae_fin] with r hr
    have hF_tendsto : Tendsto (fun m => F m r) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hr
    let u : ℕ → ℕ → Set X := fun m i => if r ∈ J m i then t m i else ∅
    have hu_diam : ∀ᶠ m in atTop, ∀ i, Metric.ediam (u m i) ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      filter_upwards with m i
      dsimp only [u]
      split_ifs
      · exact ht_diam m i
      · simp
    have hu_cov : ∀ᶠ m in atTop, g ⁻¹' {r} ⊆ ⋃ i, u m i := by
      filter_upwards with m x hx
      have hx_cov : x ∈ ⋃ i, t m i := ht_cov m (mem_univ x)
      rw [mem_iUnion] at hx_cov ⊢
      obtain ⟨i, hi⟩ := hx_cov
      refine ⟨i, ?_⟩
      have hrJ : r ∈ J m i := hJ_sub m i ⟨x, hi, hx⟩
      simp [u, hrJ, hi]
    have hrad : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      refine ⟨N, fun m hm => le_trans ?_ hN.le⟩
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ_of_le hm)
    have hle := Measure.hausdorffMeasure_le_liminf_tsum (k : ℝ) (g ⁻¹' {r}) _ hrad u hu_diam hu_cov
    have hsum_le : ∀ m, (∑' i, Metric.ediam (u m i) ^ (k : ℝ)) ≤ F m r := by
      intro m
      refine ENNReal.tsum_le_tsum fun i => ?_
      dsimp only [u]
      split_ifs with hrJ
      · simp [Set.indicator_of_mem hrJ]
      · rw [Metric.ediam_empty, ENNReal.zero_rpow_of_pos hk_pos]
        exact zero_le
    have hliminf0 : liminf (fun m => ∑' i, Metric.ediam (u m i) ^ (k : ℝ)) atTop ≤ 0 := by
      calc liminf (fun m => ∑' i, Metric.ediam (u m i) ^ (k : ℝ)) atTop
          ≤ liminf (fun m => F m r) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall hsum_le)
        _ = 0 := hF_tendsto.liminf_eq
    exact le_antisymm (hle.trans hliminf0) zero_le

/-- Szpilrajn's theorem: if `μH[k] univ = 0` on a metric space `X`, then
`HasSmallInductiveDimensionLT X k` (i.e., `smallInductiveDimension X < k`). -/
theorem szpilrajn (k : ℕ) :
    ∀ (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
      μH[(k : ℝ)] (Set.univ : Set X) = 0 → HasSmallInductiveDimensionLT X k := by
  induction k with
  | zero =>
    intro X _ _ _ hX
    rw [hasSmallInductiveDimensionLT_zero_iff]
    by_contra hne
    rw [not_isEmpty_iff] at hne
    have h1 : (1 : ℝ≥0∞) ≤ μH[(0 : ℝ)] (Set.univ : Set X) :=
      Measure.one_le_hausdorffMeasure_zero_of_nonempty Set.univ_nonempty
    rw [Nat.cast_zero] at hX
    rw [hX] at h1
    exact absurd h1 (by simp)
  | succ k ih =>
    intro X _ _ _ hX
    let s : Set (Set X) :=
      { B | ∃ (x : X) (r : ℝ), 0 < r ∧ B = Metric.ball x r ∧ μH[(k : ℝ)] (Metric.sphere x r) = 0 }
    have hs_open : ∀ B ∈ s, IsOpen B := by
      rintro B ⟨x, r, _, rfl, _⟩
      exact Metric.isOpen_ball
    have hs_basis : IsTopologicalBasis s := by
      refine isTopologicalBasis_of_isOpen_of_nhds hs_open ?_
      intro x U hxU hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      have hg : LipschitzWith 1 (fun y : X => dist x y) := by
        refine LipschitzWith.of_dist_le_mul fun y z => ?_
        simp only [NNReal.coe_one, one_mul, Real.dist_eq]
        rw [dist_comm x y, dist_comm x z]
        exact abs_dist_sub_le y z x
      have hae := ae_hausdorffMeasure_preimage_eq_zero k hX hg
      have hpos : 0 < volume (Ioo (0 : ℝ) ε) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      have hne : (Ioo (0 : ℝ) ε ∩ {r : ℝ | μH[(k : ℝ)] ((fun y : X => dist x y) ⁻¹' {r}) = 0}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : Ioo (0 : ℝ) ε ⊆ {r : ℝ | μH[(k : ℝ)] ((fun y : X => dist x y) ⁻¹' {r}) ≠ 0} := by
          intro r hr hzero
          have : r ∈ Ioo (0 : ℝ) ε ∩ {r : ℝ | μH[(k : ℝ)] ((fun y : X => dist x y) ⁻¹' {r}) = 0} :=
            ⟨hr, hzero⟩
          rw [hemp] at this
          exact this
        have hzero : volume (Ioo (0 : ℝ) ε) = 0 :=
          measure_mono_null hsub (ae_iff.mp hae)
        exact hpos.ne' hzero
      obtain ⟨r, ⟨hr0, hrε⟩, hr_meas⟩ := hne
      simp only [mem_ofPred_eq] at hr_meas
      have hsphere : Metric.sphere x r = (fun y : X => dist x y) ⁻¹' {r} := by
        ext y
        simp [Metric.mem_sphere, dist_comm]
      rw [← hsphere] at hr_meas
      refine ⟨Metric.ball x r, ⟨x, r, hr0, rfl, hr_meas⟩, Metric.mem_ball_self hr0, ?_⟩
      exact (Metric.ball_subset_ball hrε.le).trans hball
    refine HasSmallInductiveDimensionLT.succ k s hs_basis ?_
    rintro B ⟨x, r, hr0, rfl, hsphere⟩
    have hfront_sub : frontier (Metric.ball x r) ⊆ Metric.sphere x r := by
      intro y hy
      have hcl : y ∈ Metric.closedBall x r :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hy.1
      have hnot : y ∉ Metric.ball x r := fun hmem =>
        hy.2 (by rwa [Metric.isOpen_ball.interior_eq])
      rw [Metric.mem_sphere]
      rw [Metric.mem_closedBall] at hcl
      rw [Metric.mem_ball, not_lt] at hnot
      exact le_antisymm hcl hnot
    have hfront_zero : μH[(k : ℝ)] (Set.univ : Set ↥(frontier (Metric.ball x r))) = 0 := by
      have hiso : Isometry (Subtype.val : ↥(frontier (Metric.ball x r)) → X) := isometry_subtype_coe
      rw [← hausdorffMeasure_image_of_isometry hiso (Nat.cast_nonneg k) Set.univ]
      rw [Subtype.coe_image_univ]
      exact measure_mono_null hfront_sub hsphere
    exact ih (↥(frontier (Metric.ball x r))) hfront_zero

/-- `μH[(n + 1 : ℕ)] univ = 0` on `EuclideanSpace ℝ (Fin n)`. -/
lemma hausdorffMeasure_succ_euclidean_eq_zero (n : ℕ) :
    μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv
  have hpi : ∀ r : ℕ, μH[((n + 1 : ℕ) : ℝ)] (Metric.ball (0 : Fin n → ℝ) r) = 0 := by
    intro r
    have hlt : μH[(n : ℝ)] (Metric.ball (0 : Fin n → ℝ) r) < ⊤ := by
      rw [show (n : ℝ) = (Fintype.card (Fin n) : ℝ) by simp, MeasureTheory.hausdorffMeasure_pi_real]
      exact measure_ball_lt_top
    have hcases := Measure.hausdorffMeasure_zero_or_top
      (d₁ := (n : ℝ)) (d₂ := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.lt_succ_self n)
      (Metric.ball (0 : Fin n → ℝ) r)
    rcases hcases with hzero | htop
    · exact hzero
    · exact absurd htop hlt.ne
  have hpi_univ : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set (Fin n → ℝ)) = 0 := by
    have huniv : (Set.univ : Set (Fin n → ℝ)) = ⋃ r : ℕ, Metric.ball (0 : Fin n → ℝ) r := by
      ext x
      simp only [mem_univ, mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
      exact exists_nat_gt ‖x‖
    rw [huniv]
    exact measure_iUnion_null hpi
  have hsymm := e.symm.lipschitz.hausdorffMeasure_image_le (d := ((n + 1 : ℕ) : ℝ)) (by positivity)
    (Set.univ : Set (Fin n → ℝ))
  rw [hpi_univ, mul_zero, nonpos_iff_eq_zero] at hsymm
  rwa [Set.image_univ, e.symm.surjective.range_eq] at hsymm

/-- For any surjective Lipschitz map `f : Ω → X` with `Ω ⊆ ℝⁿ`, we have
`smallInductiveDimension X ≤ n`. -/
lemma smallInductiveDimension_le_of_lipschitz_surj {n : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → X} {K : NNReal} (hf : LipschitzWith K f) (hsurj : Function.Surjective f) :
    smallInductiveDimension X ≤ (n : ℕ) := by
  rw [smallInductiveDimension_le_iff]
  apply szpilrajn (n + 1) X
  have hΩ : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set ↥Ω) = 0 := by
    have hiso : Isometry (Subtype.val : ↥Ω → EuclideanSpace ℝ (Fin n)) := isometry_subtype_coe
    rw [← hausdorffMeasure_image_of_isometry hiso (by positivity) Set.univ]
    exact measure_mono_null (subset_univ _) (hausdorffMeasure_succ_euclidean_eq_zero n)
  have hX := hf.hausdorffMeasure_image_le (d := ((n + 1 : ℕ) : ℝ)) (by positivity) (Set.univ : Set ↥Ω)
  rw [hΩ, mul_zero, nonpos_iff_eq_zero, Set.image_univ, hsurj.range_eq] at hX
  exact hX



/-! ### Part 2: Cubical Sperner Lemma (Kuhn triangulation) and Cube Partition Theorem -/

/-- Valid Sperner boundary coloring on the grid `{0, ..., m}^n` with colors `{0, ..., n}`. -/
def IsValidColoring (n m : ℕ) (c : (Fin n → Fin (m + 1)) → Fin (n + 1)) : Prop :=
  (∀ v (i : Fin n), (v i : ℕ) = 0 → (c v : ℕ) ≤ (i : ℕ)) ∧
  (∀ v (i : Fin n), (v i : ℕ) = m → (c v : ℕ) ≠ (i : ℕ))

/-- The `j`-th vertex of the Kuhn simplex `(a, π)` in `{0, ..., m}^n`. -/
def kuhnVertex {n m : ℕ} (a : Fin n → Fin m) (π : Equiv.Perm (Fin n)) (j : Fin (n + 1)) :
    Fin n → Fin (m + 1) :=
  fun i => ⟨(a i : ℕ) + if (π.symm i : ℕ) < (j : ℕ) then 1 else 0, by
    split_ifs <;> omega⟩

/-- Colors appearing on the simplex `(a, π)`. -/
def simplexColors {n m : ℕ} (c : (Fin n → Fin (m + 1)) → Fin (n + 1))
    (a : Fin n → Fin m) (π : Equiv.Perm (Fin n)) : Finset (Fin (n + 1)) :=
  Finset.univ.image (fun j => c (kuhnVertex a π j))

/-- Colors appearing on the `j`-th facet (omitting vertex `j`) of the simplex `(a, π)`. -/
def facetColors {n m : ℕ} (c : (Fin n → Fin (m + 1)) → Fin (n + 1))
    (a : Fin n → Fin m) (π : Equiv.Perm (Fin n)) (j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (Finset.univ.erase j).image (fun k => c (kuhnVertex a π k))

/-- Local mod-2 counting lemma: for any `g : Fin (d + 2) → Fin (d + 2)`, the number of `j`
such that `g '' (univ \ {j}) = univ \ {last}` is `1 mod 2` iff `g` is surjective. -/
lemma card_door_facets_mod_two (d : ℕ) (g : Fin (d + 2) → Fin (d + 2)) :
    (Finset.univ.filter fun j : Fin (d + 2) =>
      (Finset.univ.erase j).image g = Finset.univ.erase (Fin.last (d + 1))).card % 2 =
    if Finset.univ.image g = Finset.univ then 1 else 0 := by
  classical
  set S : Finset (Fin (d + 2)) := Finset.univ.erase (Fin.last (d + 1))
  set D : Finset (Fin (d + 2)) := Finset.univ.filter fun j => (Finset.univ.erase j).image g = S
  by_cases hsurj : Finset.univ.image g = Finset.univ
  · have hbij : Function.Bijective g := by
      refine (Fintype.bijective_iff_surjective_and_card g).mpr ⟨?_, rfl⟩
      intro y
      have hy : y ∈ Finset.univ.image g := by rw [hsurj]; exact Finset.mem_univ y
      simpa using hy
    obtain ⟨j₀, hj₀⟩ := hbij.2 (Fin.last (d + 1))
    have hD : D = {j₀} := by
      ext j
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        have hnot : g j ∉ (Finset.univ.erase j).image g := by
          intro hmem
          rw [Finset.mem_image] at hmem
          obtain ⟨k, hk, hkg⟩ := hmem
          exact (Finset.ne_of_mem_erase hk) (hbij.1 hkg)
        rw [hj] at hnot
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_ne_iff] at hnot
        exact hbij.1 (hnot.trans hj₀.symm)
      · rintro rfl
        ext y
        simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hk, rfl⟩
          intro hEq
          exact hk (hbij.1 (hEq.trans hj₀.symm))
        · intro hy
          obtain ⟨k, rfl⟩ := hbij.2 y
          refine ⟨k, fun hk => hy (hk ▸ hj₀), rfl⟩
    simp [hD, hsurj]
  · simp only [if_neg hsurj]
    by_cases hsub : S ⊆ Finset.univ.image g
    · have himg : Finset.univ.image g = S := by
        symm
        apply Finset.eq_of_subset_of_card_le hsub
        have hlt : (Finset.univ.image g).card < (Finset.univ : Finset (Fin (d + 2))).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hsurj⟩)
        have hS : S.card = d + 1 := by simp [S]
        have hu : (Finset.univ : Finset (Fin (d + 2))).card = d + 2 := by simp
        omega
      have hfiber_pos : ∀ y ∈ S, 1 ≤ (Finset.univ.filter fun k => g k = y).card := by
        intro y hy
        rw [← himg, Finset.mem_image] at hy
        obtain ⟨k, _, rfl⟩ := hy
        exact Finset.card_pos.mpr ⟨k, by simp⟩
      have hsum_card : ∑ y ∈ S, (Finset.univ.filter fun k => g k = y).card = d + 2 := by
        rw [← Finset.card_biUnion]
        · have hun : S.biUnion (fun y => Finset.univ.filter fun k => g k = y) = Finset.univ := by
            ext k
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ⟨g k, himg ▸ Finset.mem_image_of_mem g (Finset.mem_univ k), rfl⟩
          rw [hun]; simp
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          simp only [Finset.mem_filter] at hk₁ hk₂
          exact hne (hk₁.2.symm.trans hk₂.2)
      have hsum_sub : ∑ y ∈ S, ((Finset.univ.filter fun k => g k = y).card - 1) = 1 := by
        have h1 : ∑ y ∈ S, ((Finset.univ.filter fun k => g k = y).card - 1) +
            ∑ y ∈ S, 1 = ∑ y ∈ S, (Finset.univ.filter fun k => g k = y).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y hy => Nat.sub_add_cancel (hfiber_pos y hy)
        have hS : ∑ _y ∈ S, (1 : ℕ) = d + 1 := by simp [S]
        omega
      have hex : ∃ y₀ ∈ S, (Finset.univ.filter fun k => g k = y₀).card - 1 = 1 ∧
          ∀ y ∈ S, y ≠ y₀ → (Finset.univ.filter fun k => g k = y).card - 1 = 0 := by
        have hne0 : ∃ y₀ ∈ S, (Finset.univ.filter fun k => g k = y₀).card - 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          have := Finset.sum_eq_zero hall
          omega
        obtain ⟨y₀, hy₀S, hy₀ne⟩ := hne0
        have hsplit := Finset.add_sum_erase S (fun y => (Finset.univ.filter fun k => g k = y).card - 1) hy₀S
        have hle1 : (Finset.univ.filter fun k => g k = y₀).card - 1 ≤ 1 := by omega
        have heq1 : (Finset.univ.filter fun k => g k = y₀).card - 1 = 1 := by omega
        have hrest0 : ∑ y ∈ S.erase y₀, ((Finset.univ.filter fun k => g k = y).card - 1) = 0 := by omega
        refine ⟨y₀, hy₀S, heq1, fun y hy hne => ?_⟩
        exact Finset.sum_eq_zero_iff.mp hrest0 y (Finset.mem_erase.mpr ⟨hne, hy⟩)
      obtain ⟨y₀, hy₀S, hy₀_card, hrest⟩ := hex
      have hD : D = Finset.univ.filter (fun k => g k = y₀) := by
        ext j
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        have hgjS : g j ∈ S := himg ▸ Finset.mem_image_of_mem g (Finset.mem_univ j)
        constructor
        · intro hj
          by_contra hne
          have hcard1 : (Finset.univ.filter fun k => g k = g j).card = 1 := by
            have := hrest (g j) hgjS hne
            have := hfiber_pos (g j) hgjS
            omega
          have hmem : g j ∈ (Finset.univ.erase j).image g := hj.symm ▸ hgjS
          rw [Finset.mem_image] at hmem
          obtain ⟨k, hk, hkg⟩ := hmem
          have h2 : ({j, k} : Finset _).card ≤ (Finset.univ.filter fun x => g x = g j).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [hkg]
          have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
          rw [Finset.card_pair hjk] at h2
          omega
        · intro hgj
          apply Finset.Subset.antisymm
          · rw [← himg]
            exact Finset.image_subset_image (Finset.erase_subset j _)
          · intro y hyS
            rw [Finset.mem_image]
            by_cases hy : y = y₀
            · subst hy
              have hcard2 : (Finset.univ.filter fun k => g k = y).card = 2 := by
                have := hfiber_pos y hyS
                omega
              have hexk : ∃ k ∈ (Finset.univ.filter fun k => g k = y).erase j, True := by
                have hpos : 0 < ((Finset.univ.filter fun k => g k = y).erase j).card := by
                  rw [Finset.card_erase_of_mem (by simp [hgj]), hcard2]
                  omega
                obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
                exact ⟨k, hk, trivial⟩
              obtain ⟨k, hk, _⟩ := hexk
              rw [Finset.mem_erase, Finset.mem_filter] at hk
              exact ⟨k, Finset.mem_erase.mpr ⟨hk.1, Finset.mem_univ k⟩, hk.2.2⟩
            · rw [← himg, Finset.mem_image] at hyS
              obtain ⟨k, _, rfl⟩ := hyS
              exact ⟨k, Finset.mem_erase.mpr ⟨fun hkj => hy (hkj ▸ hgj), Finset.mem_univ k⟩, rfl⟩
      rw [hD]
      have := hfiber_pos y₀ hy₀S
      omega
    · have hD : D = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        apply hsub
        rw [← hj]
        exact Finset.image_subset_image (Finset.erase_subset j _)
      simp [hD]

/-- If a finite set has a fixed-point-free involution, its cardinality is even. -/
lemma card_mod_two_eq_zero_of_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : s.card % 2 = 0 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp at hn; omega
    · have hfx : f x ∈ s := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let s' := (s.erase x).erase (f x)
      have hcard_s' : s'.card + 2 = s.card := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one h1
        have h3 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hs'_mem : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        simp only [s', Finset.mem_erase] at hy ⊢
        refine ⟨fun h1 => hy.2.1 ?_, fun h2 => hy.1 ?_, hmem y hy.2.2⟩
        · rw [← hinv y hy.2.2, h1, hinv x hx]
        · rw [← hinv y hy.2.2, h2]
      have hs'_even : s'.card % 2 = 0 :=
        ih s'.card (by omega) s' hs'_mem
          (fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
          (fun y hy => hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))) rfl
      omega

/-- Cyclic shift permutation `0 ↦ 1 ↦ ... ↦ d ↦ 0` on `Fin (d + 1)`. -/
def cycleLeft (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun k := ⟨(k.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  invFun k := ⟨(k.val + d) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  left_inv k := by
    ext
    simp only
    have hk := k.isLt
    by_cases h : k.val + 1 < d + 1
    · rw [Nat.mod_eq_of_lt h]
      have : k.val + 1 + d = (d + 1) + k.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
    · have hk' : k.val = d := by omega
      rw [hk']
      simp
  right_inv k := by
    ext
    simp only
    have hk := k.isLt
    by_cases h : k.val = 0
    · simp [h]
    · have h1 : (k.val + d) % (d + 1) = k.val - 1 := by
        have : k.val + d = (d + 1) + (k.val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]

/-- Cubical Sperner lemma: for any `n`, `m > 0`, and valid coloring `c`, the number of
panchromatic Kuhn simplices is odd. -/
theorem card_panchromatic_mod_two (n m : ℕ) (hm : 0 < m) :
    ∀ c : (Fin n → Fin (m + 1)) → Fin (n + 1), IsValidColoring n m c →
      (Finset.univ.filter fun p : (Fin n → Fin m) × Equiv.Perm (Fin n) =>
        simplexColors c p.1 p.2 = Finset.univ).card % 2 = 1 := by
  induction n with
  | zero =>
    intro c _
    have hcard : (Finset.univ.filter fun p : (Fin 0 → Fin m) × Equiv.Perm (Fin 0) =>
        simplexColors c p.1 p.2 = Finset.univ).card = 1 := by
      have hun : (Finset.univ.filter fun p : (Fin 0 → Fin m) × Equiv.Perm (Fin 0) =>
          simplexColors c p.1 p.2 = Finset.univ) = Finset.univ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        ext y
        simp only [simplexColors, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        refine ⟨0, Fin.ext (by omega)⟩
      rw [hun]
      simp
    rw [hcard]
  | succ d ih =>
    intro c hc
    classical
    set S : Finset (Fin (d + 2)) := Finset.univ.erase (Fin.last (d + 1))
    let P := (Fin (d + 1) → Fin m) × Equiv.Perm (Fin (d + 1))
    let panN : Finset P :=
      Finset.univ.filter fun p : P => simplexColors c p.1 p.2 = Finset.univ
    let doors : Finset (P × Fin (d + 2)) :=
      Finset.univ.filter fun q => facetColors c q.1.1 q.1.2 q.2 = S
    have hpan_eq_doors : panN.card % 2 = doors.card % 2 := by
      have hdoors_sum : doors.card =
          ∑ p : P, (Finset.univ.filter fun j : Fin (d + 2) =>
            facetColors c p.1 p.2 j = S).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        congr 1; ext p
        rw [Finset.card_filter]
      have hpan_sum : panN.card =
          ∑ p : P, if simplexColors c p.1 p.2 = Finset.univ then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hdoors_sum, hpan_sum, Finset.sum_nat_mod]
      symm
      rw [Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      have hloc := card_door_facets_mod_two d (fun j => c (kuhnVertex p.1 p.2 j))
      change (Finset.univ.filter fun j : Fin (d + 2) =>
        facetColors c p.1 p.2 j = S).card % 2 =
        if simplexColors c p.1 p.2 = Finset.univ then 1 else 0 at hloc
      rw [hloc]
      split_ifs <;> rfl
    let isBottom (q : P × Fin (d + 2)) : Prop :=
      q.2 = Fin.last (d + 1) ∧ q.1.2 (Fin.last d) = Fin.last d ∧ (q.1.1 (Fin.last d) : ℕ) = 0
    let bottomDoors : Finset (P × Fin (d + 2)) := doors.filter isBottom
    let intDoors : Finset (P × Fin (d + 2)) := doors.filter (fun q => ¬ isBottom q)
    have hsplit : doors.card = bottomDoors.card + intDoors.card := by
      have hdisj : Disjoint bottomDoors intDoors :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext q
      by_cases h : isBottom q <;> simp [bottomDoors, intDoors, h]
    have hint_prop : ∀ (a : Fin (d + 1) → Fin m) (π : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 2)),
        ((a, π), j) ∈ intDoors →
        (0 < j.val ∧ j.val < d + 1) ∨
        (j.val = 0 ∧ (a (π 0) : ℕ) + 1 < m) ∨
        (j.val = d + 1 ∧ 0 < (a (π (Fin.last d)) : ℕ)) := by
      intro a π j hq
      simp only [intDoors, doors, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hdoor, hnotbot⟩ := hq
      by_cases hj0 : j.val = 0
      · right; left
        refine ⟨hj0, ?_⟩
        by_contra hge
        have hEqm : (a (π 0) : ℕ) + 1 = m := by have := (a (π 0)).isLt; omega
        have hmem : (π 0).castSucc ∈ facetColors c a π j := by
          rw [hdoor]
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
            Fin.val_castSucc, Fin.val_last]
          have := (π 0).isLt; omega
        rw [facetColors, Finset.mem_image] at hmem
        obtain ⟨k, hk, hck⟩ := hmem
        have hkpos : 0 < k.val := by
          have hne : k ≠ j := Finset.ne_of_mem_erase hk
          have : k.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        have hcoord : (kuhnVertex a π k (π 0) : ℕ) = m := by
          simp only [kuhnVertex, Equiv.symm_apply_apply, Fin.val_zero, hkpos, ↓reduceIte, hEqm]
        have hne_col := hc.2 (kuhnVertex a π k) (π 0) hcoord
        have : (c (kuhnVertex a π k) : ℕ) = (π 0 : ℕ) := by
          simpa using congrArg Fin.val hck
        exact hne_col this
      · by_cases hjl : j.val = d + 1
        · right; right
          refine ⟨hjl, ?_⟩
          by_contra hzero
          have ha0 : (a (π (Fin.last d)) : ℕ) = 0 := by omega
          have hne_last : π (Fin.last d) ≠ Fin.last d := by
            intro hπl
            apply hnotbot
            refine ⟨Fin.ext hjl, hπl, ?_⟩
            rwa [hπl] at ha0
          have hlt_d : (π (Fin.last d) : ℕ) < d := by
            have := (π (Fin.last d)).isLt
            have : (π (Fin.last d) : ℕ) ≠ d := fun h => hne_last (Fin.ext h)
            omega
          have hmem : (Fin.last d).castSucc ∈ facetColors c a π j := by
            rw [hdoor]
            simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
              Fin.val_castSucc, Fin.val_last]
            omega
          rw [facetColors, Finset.mem_image] at hmem
          obtain ⟨k, hk, hck⟩ := hmem
          have hklt : k.val < d + 1 := by
            have hne : k ≠ j := Finset.ne_of_mem_erase hk
            have : k.val ≠ j.val := fun h => hne (Fin.ext h)
            have := k.isLt
            omega
          have hcoord : (kuhnVertex a π k (π (Fin.last d)) : ℕ) = 0 := by
            simp only [kuhnVertex, Equiv.symm_apply_apply, Fin.val_last]
            have hnotlt : ¬ (d < k.val) := by omega
            simp [hnotlt, ha0]
          have hle_col := hc.1 (kuhnVertex a π k) (π (Fin.last d)) hcoord
          have : (c (kuhnVertex a π k) : ℕ) = d := by
            simpa using congrArg Fin.val hck
          omega
        · left
          have := j.isLt
          omega
    let twin : P × Fin (d + 2) → P × Fin (d + 2) := fun ⟨⟨a, π⟩, j⟩ =>
      if hmid : 0 < j.val ∧ j.val < d + 1 then
        ((a, π * Equiv.swap ⟨j.val - 1, by omega⟩ ⟨j.val, by omega⟩), j)
      else if h0 : j.val = 0 ∧ (a (π 0) : ℕ) + 1 < m then
        let i₀ := π 0
        let a' : Fin (d + 1) → Fin m := Function.update a i₀ ⟨(a i₀ : ℕ) + 1, h0.2⟩
        ((a', π * cycleLeft d), Fin.last (d + 1))
      else if hl : j.val = d + 1 ∧ 0 < (a (π (Fin.last d)) : ℕ) then
        let i₀ := π (Fin.last d)
        let a' : Fin (d + 1) → Fin m :=
          Function.update a i₀ ⟨(a i₀ : ℕ) - 1, by have := (a i₀).isLt; omega⟩
        ((a', π * (cycleLeft d).symm), 0)
      else
        ((a, π), j)
    have htwin_mid : ∀ (a : Fin (d + 1) → Fin m) (π : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 2))
        (hmid : 0 < j.val ∧ j.val < d + 1),
        twin ((a, π), j) = ((a, π * Equiv.swap ⟨j.val - 1, by omega⟩ ⟨j.val, by omega⟩), j) := by
      intro a π j hmid
      dsimp only [twin]
      rw [dif_pos hmid]
    have htwin_zero : ∀ (a : Fin (d + 1) → Fin m) (π : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 2))
        (h0 : j.val = 0 ∧ (a (π 0) : ℕ) + 1 < m),
        twin ((a, π), j) = ((Function.update a (π 0) ⟨(a (π 0) : ℕ) + 1, h0.2⟩, π * cycleLeft d), Fin.last (d + 1)) := by
      intro a π j h0
      dsimp only [twin]
      rw [dif_neg (by omega), dif_pos h0]
    have htwin_last : ∀ (a : Fin (d + 1) → Fin m) (π : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 2))
        (hl : j.val = d + 1 ∧ 0 < (a (π (Fin.last d)) : ℕ)),
        twin ((a, π), j) = ((Function.update a (π (Fin.last d))
          ⟨(a (π (Fin.last d)) : ℕ) - 1, by have := (a (π (Fin.last d))).isLt; omega⟩,
          π * (cycleLeft d).symm), 0) := by
      intro a π j hl
      dsimp only [twin]
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos hl]
    have htwin_facet : ∀ q ∈ intDoors,
        facetColors c (twin q).1.1 (twin q).1.2 (twin q).2 = facetColors c q.1.1 q.1.2 q.2 := by
      rintro ⟨⟨a, π⟩, j⟩ hq
      rcases hint_prop a π j hq with hmid | h0 | hl
      · rw [htwin_mid a π j hmid]
        ext col
        simp only [facetColors, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor <;> rintro ⟨k, hk, rfl⟩ <;> refine ⟨k, hk, ?_⟩ <;>
        · congr 1; funext i
          have hsymm : ((π * Equiv.swap (⟨j.val - 1, by omega⟩ : Fin (d + 1)) ⟨j.val, by omega⟩).symm i) =
              (Equiv.swap (⟨j.val - 1, by omega⟩ : Fin (d + 1)) ⟨j.val, by omega⟩) (π.symm i) := rfl
          have hiff : ((Equiv.swap (⟨j.val - 1, by omega⟩ : Fin (d + 1)) ⟨j.val, by omega⟩) (π.symm i)).val < k.val ↔
              (π.symm i).val < k.val := by
            have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
            by_cases h1 : π.symm i = ⟨j.val - 1, by omega⟩
            · rw [h1, Equiv.swap_apply_left]; simp only; omega
            · by_cases h2 : π.symm i = ⟨j.val, by omega⟩
              · rw [h2, Equiv.swap_apply_right]; simp only; omega
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          ext; dsimp only [kuhnVertex]
          simp only [hsymm, hiff]
      · rw [htwin_zero a π j h0]
        ext col
        simp only [facetColors, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hklt : k.val < d + 1 := by
            have : k.val ≠ d + 1 := fun h => hk (Fin.ext (by simp [h]))
            have := k.isLt; omega
          refine ⟨⟨k.val + 1, by omega⟩, fun h => by have hval := congrArg Fin.val h; dsimp at hval; have := h0.1; omega, ?_⟩
          congr 1; funext i
          have hsymm : (π * cycleLeft d).symm i = (cycleLeft d).symm (π.symm i) := rfl
          ext; dsimp only [kuhnVertex]
          rw [hsymm]
          by_cases hi : i = π 0
          · subst hi
            have hcl : (cycleLeft d).symm 0 = Fin.last d := by
              ext; simp [cycleLeft]
            simp only [Function.update_self, Equiv.symm_apply_apply, hcl, Fin.val_last, Fin.val_zero]
            have h1 : ¬ (d < k.val) := by omega
            have h2 : (0 : ℕ) < k.val + 1 := by omega
            simp [h1, h2]
          · have hπne : (π.symm i).val ≠ 0 := by
              intro hz
              apply hi
              have : π.symm i = 0 := Fin.ext hz
              simpa [this] using (π.apply_symm_apply i).symm
            have hcl : ((cycleLeft d).symm (π.symm i)).val = (π.symm i).val - 1 := by
              simp only [cycleLeft, Equiv.coe_fn_symm_mk]
              have := (π.symm i).isLt
              have hEq : (π.symm i).val + d = (d + 1) + ((π.symm i).val - 1) := by omega
              rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [Function.update_of_ne hi, hcl]
            have hiff : (π.symm i).val - 1 < k.val ↔ (π.symm i).val < k.val + 1 := by omega
            simp only [hiff]
        · rintro ⟨k, hk, rfl⟩
          have hkpos : 0 < k.val := by
            have : k.val ≠ j.val := fun h => hk (Fin.ext h)
            have := h0.1; omega
          refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩,
            fun h => by have hval := congrArg Fin.val h; simp only [Fin.val_last] at hval; have := k.isLt; omega, ?_⟩
          congr 1; funext i
          have hsymm : (π * cycleLeft d).symm i = (cycleLeft d).symm (π.symm i) := rfl
          ext; dsimp only [kuhnVertex]
          rw [hsymm]
          by_cases hi : i = π 0
          · subst hi
            have hcl : (cycleLeft d).symm 0 = Fin.last d := by
              ext; simp [cycleLeft]
            simp only [Function.update_self, Equiv.symm_apply_apply, hcl, Fin.val_last, Fin.val_zero]
            have h1 : ¬ (d < k.val - 1) := by have := k.isLt; omega
            simp [h1, hkpos]
          · have hπne : (π.symm i).val ≠ 0 := by
              intro hz
              apply hi
              have : π.symm i = 0 := Fin.ext hz
              simpa [this] using (π.apply_symm_apply i).symm
            have hcl : ((cycleLeft d).symm (π.symm i)).val = (π.symm i).val - 1 := by
              simp only [cycleLeft, Equiv.coe_fn_symm_mk]
              have := (π.symm i).isLt
              have hEq : (π.symm i).val + d = (d + 1) + ((π.symm i).val - 1) := by omega
              rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [Function.update_of_ne hi, hcl]
            have hiff : (π.symm i).val - 1 < k.val - 1 ↔ (π.symm i).val < k.val := by omega
            simp only [hiff]
      · rw [htwin_last a π j hl]
        ext col
        simp only [facetColors, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hkpos : 0 < k.val := by
            have : k.val ≠ 0 := fun h => hk (Fin.ext (by simp [h]))
            omega
          refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩,
            fun h => by have hval := congrArg Fin.val h; dsimp at hval; have := k.isLt; have := hl.1; omega, ?_⟩
          congr 1; funext i
          have hsymm : (π * (cycleLeft d).symm).symm i = (cycleLeft d) (π.symm i) := rfl
          ext; dsimp only [kuhnVertex]
          rw [hsymm]
          by_cases hi : i = π (Fin.last d)
          · subst hi
            have hcl : (cycleLeft d) (Fin.last d) = 0 := by
              ext; simp [cycleLeft]
            simp only [Function.update_self, Equiv.symm_apply_apply, hcl, Fin.val_zero, Fin.val_last]
            have h1 : ¬ (d < k.val - 1) := by have := k.isLt; omega
            have h2 := hl.2
            simp only [hkpos, ↓reduceIte, h1]; omega
          · have hπne : (π.symm i).val ≠ d := by
              intro hd
              apply hi
              have : π.symm i = Fin.last d := Fin.ext hd
              simpa [this] using (π.apply_symm_apply i).symm
            have hcl : ((cycleLeft d) (π.symm i)).val = (π.symm i).val + 1 := by
              simp only [cycleLeft, Equiv.coe_fn_mk]
              have := (π.symm i).isLt
              exact Nat.mod_eq_of_lt (by omega)
            rw [Function.update_of_ne hi, hcl]
            have hiff : (π.symm i).val + 1 < k.val ↔ (π.symm i).val < k.val - 1 := by omega
            simp only [hiff]
        · rintro ⟨k, hk, rfl⟩
          have hklt : k.val < d + 1 := by
            have : k.val ≠ j.val := fun h => hk (Fin.ext h)
            have := k.isLt; have := hl.1; omega
          refine ⟨⟨k.val + 1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this, ?_⟩
          congr 1; funext i
          have hsymm : (π * (cycleLeft d).symm).symm i = (cycleLeft d) (π.symm i) := rfl
          ext; dsimp only [kuhnVertex]
          rw [hsymm]
          by_cases hi : i = π (Fin.last d)
          · subst hi
            have hcl : (cycleLeft d) (Fin.last d) = 0 := by
              ext; simp [cycleLeft]
            simp only [Function.update_self, Equiv.symm_apply_apply, hcl, Fin.val_zero, Fin.val_last]
            have h1 : ¬ (d < k.val) := by omega
            have h2 : (0 : ℕ) < k.val + 1 := by omega
            have h3 := hl.2
            simp only [h2, ↓reduceIte, h1]; omega
          · have hπne : (π.symm i).val ≠ d := by
              intro hd
              apply hi
              have : π.symm i = Fin.last d := Fin.ext hd
              simpa [this] using (π.apply_symm_apply i).symm
            have hcl : ((cycleLeft d) (π.symm i)).val = (π.symm i).val + 1 := by
              simp only [cycleLeft, Equiv.coe_fn_mk]
              have := (π.symm i).isLt
              exact Nat.mod_eq_of_lt (by omega)
            rw [Function.update_of_ne hi, hcl]
            have hiff : (π.symm i).val + 1 < k.val + 1 ↔ (π.symm i).val < k.val := by omega
            simp only [hiff]
    have htwin_mem : ∀ q ∈ intDoors, twin q ∈ intDoors := by
      rintro ⟨⟨a, π⟩, j⟩ hq
      have hdoor_q : facetColors c a π j = S := by
        simp only [intDoors, doors, Finset.mem_filter] at hq
        exact hq.1.2
      have hdoor_t : facetColors c (twin ((a, π), j)).1.1 (twin ((a, π), j)).1.2 (twin ((a, π), j)).2 = S :=
        (htwin_facet ((a, π), j) hq).trans hdoor_q
      simp only [intDoors, doors, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hdoor_t, ?_⟩
      rcases hint_prop a π j hq with hmid | h0 | hl
      · rw [htwin_mid a π j hmid]
        rintro ⟨hj, _, _⟩
        have := congrArg Fin.val hj
        simp at this; omega
      · rw [htwin_zero a π j h0]
        rintro ⟨_, hπl, ha0⟩
        have hcl : cycleLeft d (Fin.last d) = 0 := by ext; simp [cycleLeft]
        have hπ0 : π 0 = Fin.last d := by simpa [Equiv.Perm.mul_apply, hcl] using hπl
        dsimp only at ha0
        rw [← hπ0, Function.update_self] at ha0
        simp at ha0
      · rw [htwin_last a π j hl]
        rintro ⟨hj, _, _⟩
        have := congrArg Fin.val hj
        simp at this
    have htwin_inv : ∀ q ∈ intDoors, twin (twin q) = q := by
      rintro ⟨⟨a, π⟩, j⟩ hq
      rcases hint_prop a π j hq with hmid | h0 | hl
      · rw [htwin_mid a π j hmid, htwin_mid _ _ _ hmid]
        refine Prod.ext (Prod.ext rfl ?_) rfl
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      · have hcl : cycleLeft d (Fin.last d) = 0 := by ext; simp [cycleLeft]
        have hπl' : (π * cycleLeft d) (Fin.last d) = π 0 := by
          simp [Equiv.Perm.mul_apply, hcl]
        have hl' : (Fin.last (d + 1)).val = d + 1 ∧
            0 < (Function.update a (π 0) ⟨(a (π 0) : ℕ) + 1, h0.2⟩ ((π * cycleLeft d) (Fin.last d)) : ℕ) := by
          rw [hπl', Function.update_self]
          simp
        rw [htwin_zero a π j h0, htwin_last _ _ _ hl']
        refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext h0.1.symm)
        · funext i
          ext
          dsimp only
          by_cases hi : i = π 0
          · subst hi
            simp only [Function.update_apply, if_pos hπl'.symm, if_pos hπl']
            simp
          · have hi' : i ≠ (π * cycleLeft d) (Fin.last d) := hπl'.symm ▸ hi
            rw [Function.update_of_ne hi', Function.update_of_ne hi]
        · ext i
          simp [Equiv.Perm.mul_apply]
      · have hcl : (cycleLeft d).symm 0 = Fin.last d := by ext; simp [cycleLeft]
        have hπ0' : (π * (cycleLeft d).symm) 0 = π (Fin.last d) := by
          simp [Equiv.Perm.mul_apply, hcl]
        have h0' : (0 : Fin (d + 2)).val = 0 ∧
            (Function.update a (π (Fin.last d))
              ⟨(a (π (Fin.last d)) : ℕ) - 1, by have := (a (π (Fin.last d))).isLt; omega⟩
              ((π * (cycleLeft d).symm) 0) : ℕ) + 1 < m := by
          rw [hπ0', Function.update_self]
          simp only [Fin.val_zero, true_and]
          have := (a (π (Fin.last d))).isLt
          have := hl.2
          omega
        rw [htwin_last a π j hl, htwin_zero _ _ _ h0']
        refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext (by simp [hl.1]))
        · funext i
          ext
          dsimp only
          by_cases hi : i = π (Fin.last d)
          · subst hi
            simp only [Function.update_apply, if_pos hπ0'.symm, if_pos hπ0']
            have := hl.2; omega
          · have hi' : i ≠ (π * (cycleLeft d).symm) 0 := hπ0'.symm ▸ hi
            rw [Function.update_of_ne hi', Function.update_of_ne hi]
        · ext i
          simp [Equiv.Perm.mul_apply]
    have htwin_ne : ∀ q ∈ intDoors, twin q ≠ q := by
      rintro ⟨⟨a, π⟩, j⟩ hq
      rcases hint_prop a π j hq with hmid | h0 | hl
      · rw [htwin_mid a π j hmid]
        intro hEq
        have hπ : π * Equiv.swap (⟨j.val - 1, by omega⟩ : Fin (d + 1)) ⟨j.val, by omega⟩ = π :=
          congrArg (fun x => x.1.2) hEq
        have hsw : Equiv.swap (⟨j.val - 1, by omega⟩ : Fin (d + 1)) ⟨j.val, by omega⟩ = 1 :=
          mul_eq_left.mp hπ
        have hval := congrArg (fun f : Equiv.Perm (Fin (d + 1)) => (f ⟨j.val, by omega⟩).val) hsw
        simp only [Equiv.swap_apply_right, Equiv.Perm.coe_one, id_eq] at hval
        omega
      · rw [htwin_zero a π j h0]
        intro hEq
        have := congrArg (fun x => x.2.val) hEq
        simp at this; omega
      · rw [htwin_last a π j hl]
        intro hEq
        have := congrArg (fun x => x.2.val) hEq
        simp at this; omega
    have hint_even : intDoors.card % 2 = 0 :=
      card_mod_two_eq_zero_of_involution intDoors twin htwin_mem htwin_inv htwin_ne
    let c' : (Fin d → Fin (m + 1)) → Fin (d + 1) := fun v =>
      ⟨(c (Fin.snoc v 0) : ℕ), by
        have hle := hc.1 (Fin.snoc v 0) (Fin.last d) (by simp)
        simp only [Fin.val_last] at hle
        omega⟩
    have hc' : IsValidColoring d m c' := by
      constructor
      · intro v i hi
        have h0 : ((Fin.snoc (α := fun _ => Fin (m + 1)) v 0 i.castSucc) : ℕ) = 0 := by
          simpa [Fin.snoc_castSucc] using hi
        simpa [c'] using hc.1 (Fin.snoc v 0) i.castSucc h0
      · intro v i hi
        have hm' : ((Fin.snoc (α := fun _ => Fin (m + 1)) v 0 i.castSucc) : ℕ) = m := by
          simpa [Fin.snoc_castSucc] using hi
        simpa [c'] using hc.2 (Fin.snoc v 0) i.castSucc hm'
    let panD : Finset ((Fin d → Fin m) × Equiv.Perm (Fin d)) :=
      Finset.univ.filter fun p => simplexColors c' p.1 p.2 = Finset.univ
    let liftPerm (π' : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) :=
      { toFun := fun i => Fin.lastCases (Fin.last d) (fun j => (π' j).castSucc) i
        invFun := fun i => Fin.lastCases (Fin.last d) (fun j => (π'.symm j).castSucc) i
        left_inv := fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
    let liftA (a' : Fin d → Fin m) : Fin (d + 1) → Fin m :=
      Fin.snoc a' ⟨0, hm⟩
    let Φ : ((Fin d → Fin m) × Equiv.Perm (Fin d)) → P × Fin (d + 2) :=
      fun ⟨a', π'⟩ => ((liftA a', liftPerm π'), Fin.last (d + 1))
    have hΦ_vertex : ∀ (a' : Fin d → Fin m) (π' : Equiv.Perm (Fin d)) (k : Fin (d + 1)),
        kuhnVertex (liftA a') (liftPerm π') k.castSucc = Fin.snoc (kuhnVertex a' π' k) 0 := by
      intro a' π' k
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [kuhnVertex, liftA, liftPerm, Fin.snoc_last, Fin.val_castSucc]
        have hnotlt : ¬ (d < k.val) := by omega
        ext; simp [hnotlt]
      · simp only [kuhnVertex, liftA, liftPerm, Fin.snoc_castSucc, Fin.val_castSucc]
        ext; simp
    have hcard_bot : bottomDoors.card = panD.card := by
      symm
      refine Finset.card_bij (fun p _ => Φ p) ?_ ?_ ?_
      · intro ⟨a', π'⟩ hp
        simp only [panD, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [bottomDoors, doors, Finset.mem_filter, Finset.mem_univ, true_and, Φ, isBottom]
        refine ⟨?_, by simp [liftPerm], by simp [liftA]⟩
        ext col
        simp only [facetColors, S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hklt : k.val < d + 1 := by
            have : k.val ≠ d + 1 := fun h => hk (Fin.ext h)
            have := k.isLt; omega
          have hkv : kuhnVertex (liftA a') (liftPerm π') k =
              Fin.snoc (kuhnVertex a' π' ⟨k.val, hklt⟩) 0 :=
            hΦ_vertex a' π' ⟨k.val, hklt⟩
          rw [hkv]
          intro hEq
          have hle := hc.1 (Fin.snoc (kuhnVertex a' π' ⟨k.val, hklt⟩) 0) (Fin.last d) (by simp)
          have hval := congrArg Fin.val hEq
          simp only [Fin.val_last] at hle hval
          omega
        · intro hne_last
          have hlt : col.val < d + 1 := by
            have : col.val ≠ d + 1 := fun h => hne_last (Fin.ext h)
            have := col.isLt; omega
          have hmem : (⟨col.val, hlt⟩ : Fin (d + 1)) ∈ simplexColors c' a' π' := by
            rw [hp]; exact Finset.mem_univ _
          rw [simplexColors, Finset.mem_image] at hmem
          obtain ⟨k, _, hk⟩ := hmem
          refine ⟨k.castSucc, fun h => by have := congrArg Fin.val h; simp at this; omega, ?_⟩
          rw [hΦ_vertex a' π' k]
          ext
          simpa [c'] using congrArg Fin.val hk
      · intro ⟨a₁, π₁⟩ _ ⟨a₂, π₂⟩ _ hEq
        have ha : liftA a₁ = liftA a₂ := congrArg (fun x => x.1.1) hEq
        have hπ : liftPerm π₁ = liftPerm π₂ := congrArg (fun x => x.1.2) hEq
        refine Prod.ext ?_ ?_
        · funext j
          have := congrFun ha j.castSucc
          simpa [liftA] using this
        · ext j
          have := congrArg (fun f : Equiv.Perm (Fin (d + 1)) => (f j.castSucc).val) hπ
          simpa [liftPerm] using this
      · intro ⟨⟨a, π⟩, j⟩ hq
        simp only [bottomDoors, doors, Finset.mem_filter, Finset.mem_univ, true_and, isBottom] at hq
        obtain ⟨hdoor, rfl, hπl, ha0⟩ := hq
        let a' : Fin d → Fin m := fun j => a j.castSucc
        have hπ_lt : ∀ j : Fin d, (π j.castSucc).val < d := by
          intro j
          have hne : π j.castSucc ≠ Fin.last d := by
            intro hEq
            have := π.injective (hEq.trans hπl.symm)
            have := congrArg Fin.val this
            simp at this; omega
          have := (π j.castSucc).isLt
          have : (π j.castSucc).val ≠ d := fun h => hne (Fin.ext h)
          omega
        have hπsymm_lt : ∀ j : Fin d, (π.symm j.castSucc).val < d := by
          intro j
          have hπsymm_l : π.symm (Fin.last d) = Fin.last d := by
            simpa [hπl] using π.symm_apply_apply (Fin.last d)
          have hne : π.symm j.castSucc ≠ Fin.last d := by
            intro hEq
            have := π.symm.injective (hEq.trans hπsymm_l.symm)
            have := congrArg Fin.val this
            simp at this; omega
          have := (π.symm j.castSucc).isLt
          have : (π.symm j.castSucc).val ≠ d := fun h => hne (Fin.ext h)
          omega
        let π' : Equiv.Perm (Fin d) :=
          { toFun := fun j => ⟨(π j.castSucc).val, hπ_lt j⟩
            invFun := fun j => ⟨(π.symm j.castSucc).val, hπsymm_lt j⟩
            left_inv := fun j => by
              ext; simp only
              have hcast : (⟨(π j.castSucc).val, hπ_lt j⟩ : Fin d).castSucc = π j.castSucc := by
                ext; simp
              rw [hcast, Equiv.symm_apply_apply]; simp
            right_inv := fun j => by
              ext; simp only
              have hcast : (⟨(π.symm j.castSucc).val, hπsymm_lt j⟩ : Fin d).castSucc = π.symm j.castSucc := by
                ext; simp
              rw [hcast, Equiv.apply_symm_apply]; simp }
        have ha_eq : liftA a' = a := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [liftA, Fin.ext_iff, ha0]
          · simp [liftA, a']
        have hπ_eq : liftPerm π' = π := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [liftPerm, hπl]
          · simp [liftPerm, π']
        refine ⟨(a', π'), ?_, by simp [Φ, ha_eq, hπ_eq]⟩
        simp only [panD, Finset.mem_filter, Finset.mem_univ, true_and]
        ext col
        simp only [simplexColors, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        have hmem : col.castSucc ∈ facetColors c a π (Fin.last (d + 1)) := by
          rw [hdoor]
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
            Fin.val_castSucc, Fin.val_last]
          have := col.isLt; omega
        rw [facetColors, Finset.mem_image] at hmem
        obtain ⟨k, hk, hck⟩ := hmem
        have hklt : k.val < d + 1 := by
          have : k.val ≠ d + 1 := fun h => Finset.ne_of_mem_erase hk (Fin.ext h)
          have := k.isLt; omega
        refine ⟨⟨k.val, hklt⟩, ?_⟩
        ext
        have hkv : kuhnVertex a π k = Fin.snoc (kuhnVertex a' π' ⟨k.val, hklt⟩) 0 := by
          rw [← ha_eq, ← hπ_eq]
          exact hΦ_vertex a' π' ⟨k.val, hklt⟩
        dsimp only [c']
        rw [← hkv]
        simpa using congrArg Fin.val hck
    have hih : panD.card % 2 = 1 := ih c' hc'
    change panN.card % 2 = 1
    omega

/-- Cube Partition Theorem: in `[0, 1]^n`, if `U i, V i` are disjoint open sets containing
opposite faces `x i = 0` and `x i = 1`, then `⋂ i, ([0, 1]^n \ (U i ∪ V i))` is nonempty. -/
theorem cube_partition_nonempty (n : ℕ)
    (U V : Fin n → Set (Fin n → ℝ))
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hdisj : ∀ i, Disjoint (U i) (V i))
    (hA : ∀ i, ∀ x ∈ Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1), x i = 0 → x ∈ U i)
    (hB : ∀ i, ∀ x ∈ Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1), x i = 1 → x ∈ V i) :
    (Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1) ∩
      ⋂ i : Fin n, (U i ∪ V i)ᶜ).Nonempty := by
  classical
  set Q : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1)
  have hex_seq : ∀ m : ℕ, ∃ (x : Fin (n + 1) → Fin n → ℝ),
      (∀ j, x j ∈ Q) ∧
      (∀ i : Fin n, x i.castSucc ∈ U i) ∧
      (∀ i : Fin n, x (Fin.last n) ∉ U i) ∧
      (∀ j k, dist (x j) (x k) ≤ 1 / ((m + 1 : ℕ) : ℝ)) := by
    intro m
    let M := m + 1
    have hM_pos : 0 < M := Nat.succ_pos m
    let gridPt (v : Fin n → Fin (M + 1)) : Fin n → ℝ :=
      fun i => (v i : ℝ) / (M : ℝ)
    have hgridQ : ∀ v, gridPt v ∈ Q := by
      intro v i _
      dsimp only [gridPt]
      have hle : (v i : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (v i).isLt
      constructor
      · positivity
      · exact div_le_one_of_le₀ hle (by positivity)
    let c (v : Fin n → Fin (M + 1)) : Fin (n + 1) :=
      if h : ∃ i : Fin n, gridPt v ∈ U i then
        let i₀ := Nat.find (show ∃ k : ℕ, ∃ hk : k < n, gridPt v ∈ U ⟨k, hk⟩ from
          let ⟨i, hi⟩ := h; ⟨i.val, i.isLt, hi⟩)
        have hi₀ : i₀ < n := (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < n, gridPt v ∈ U ⟨k, hk⟩ from
          let ⟨i, hi⟩ := h; ⟨i.val, i.isLt, hi⟩)).1
        ⟨i₀, by omega⟩
      else
        Fin.last n
    have hc_valid : IsValidColoring n M c := by
      constructor
      · intro v i hi
        have hmemU : gridPt v ∈ U i := hA i (gridPt v) (hgridQ v) (by simp [gridPt, hi])
        have hex : ∃ j : Fin n, gridPt v ∈ U j := ⟨i, hmemU⟩
        simp only [c, hex, ↓reduceDIte]
        exact Nat.find_min' _ ⟨i.isLt, hmemU⟩
      · intro v i hi
        have hmemV : gridPt v ∈ V i := hB i (gridPt v) (hgridQ v) (by
          simp only [gridPt, hi]
          exact div_self (Nat.cast_ne_zero.mpr hM_pos.ne'))
        have hnotU : gridPt v ∉ U i := Disjoint.notMem_of_mem_right (hdisj i) hmemV
        dsimp only [c]
        split_ifs with hex
        · intro hEq
          obtain ⟨hi₀_lt, hi₀_mem⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < n,
            gridPt v ∈ U ⟨k, hk⟩ from let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩)
          have hfin : (⟨Nat.find (show ∃ k : ℕ, ∃ hk : k < n, gridPt v ∈ U ⟨k, hk⟩ from
              let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩), hi₀_lt⟩ : Fin n) = i := Fin.ext hEq
          rw [hfin] at hi₀_mem
          exact hnotU hi₀_mem
        · simp only [Fin.val_last]
          omega
    have hodd := card_panchromatic_mod_two n M hM_pos c hc_valid
    have hne : (Finset.univ.filter fun p : (Fin n → Fin M) × Equiv.Perm (Fin n) =>
        simplexColors c p.1 p.2 = Finset.univ).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨⟨a, π⟩, hp⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hsurj : ∀ col : Fin (n + 1), ∃ j : Fin (n + 1), c (kuhnVertex a π j) = col := by
      intro col
      have hmem : col ∈ simplexColors c a π := by rw [hp]; exact Finset.mem_univ col
      simpa [simplexColors] using hmem
    choose idx hidx using hsurj
    refine ⟨fun col => gridPt (kuhnVertex a π (idx col)),
      fun col => hgridQ _, ?_, ?_, ?_⟩
    · intro i
      have hci := hidx i.castSucc
      dsimp only [c] at hci
      split_ifs at hci with hex
      · obtain ⟨hi₀_lt, hi₀_mem⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < n,
            gridPt (kuhnVertex a π (idx i.castSucc)) ∈ U ⟨k, hk⟩ from
          let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩)
        have hfin : (⟨Nat.find (show ∃ k : ℕ, ∃ hk : k < n,
            gridPt (kuhnVertex a π (idx i.castSucc)) ∈ U ⟨k, hk⟩ from
          let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩), hi₀_lt⟩ : Fin n) = i := by
          ext; simpa using congrArg Fin.val hci
        rw [hfin] at hi₀_mem
        exact hi₀_mem
      · have := congrArg Fin.val hci
        simp at this; omega
    · intro i hmemU
      have hcl := hidx (Fin.last n)
      dsimp only [c] at hcl
      have hex : ∃ j : Fin n, gridPt (kuhnVertex a π (idx (Fin.last n))) ∈ U j := ⟨i, hmemU⟩
      simp only [hex, ↓reduceDIte] at hcl
      have hspec := (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < n,
          gridPt (kuhnVertex a π (idx (Fin.last n))) ∈ U ⟨k, hk⟩ from
        let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩)).1
      have hval := congrArg Fin.val hcl
      simp only [Fin.val_last] at hval
      omega
    · intro j k
      rw [dist_pi_le_iff (by positivity)]
      intro i
      simp only [gridPt, kuhnVertex, Real.dist_eq]
      rw [← sub_div, abs_div,
        show |(M : ℝ)| = (M : ℝ) from abs_of_pos (Nat.cast_pos.mpr hM_pos)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      split_ifs <;> push_cast <;> norm_num
  choose x hxQ hxU hxnotU hxdist using hex_seq
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨p, hpQ, φ, hφ_mono, hp_tend⟩ := hQ_comp.tendsto_subseq (fun m => hxQ m (Fin.last n))
  refine ⟨p, hpQ, ?_⟩
  rw [mem_iInter]
  intro i
  have hxi_tend : Tendsto (fun m => x (φ m) i.castSucc) atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop] at hp_tend ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hp_tend (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 2)
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have h1 := hN₁ m (le_of_max_le_left hm)
    have h2 : dist (x (φ m) i.castSucc) (x (φ m) (Fin.last n)) < ε / 2 := by
      calc dist (x (φ m) i.castSucc) (x (φ m) (Fin.last n))
          ≤ 1 / ((φ m + 1 : ℕ) : ℝ) := hxdist (φ m) i.castSucc (Fin.last n)
        _ ≤ 1 / ((N₂ + 1 : ℕ) : ℝ) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.add_le_add_right ((le_of_max_le_right hm).trans (hφ_mono.id_le m)) 1
        _ < ε / 2 := by simpa using hN₂
    calc dist (x (φ m) i.castSucc) p
        ≤ dist (x (φ m) i.castSucc) (x (φ m) (Fin.last n)) + dist (x (φ m) (Fin.last n)) p :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := by ring
  have hp_notU : p ∉ U i := by
    have hclosed : IsClosed (U i)ᶜ := (hU i).isClosed_compl
    exact hclosed.mem_of_tendsto hp_tend (Eventually.of_forall fun m => hxnotU (φ m) i)
  have hp_notV : p ∉ V i := by
    have hclosed : IsClosed (V i)ᶜ := (hV i).isClosed_compl
    exact hclosed.mem_of_tendsto hxi_tend (Eventually.of_forall fun m =>
      Disjoint.notMem_of_mem_left (hdisj i) (hxU (φ m) i))
  simp [hp_notU, hp_notV]



/-! ### Part 3: Partition Theorem for `smallInductiveDimension` on separable metric spaces -/

/-- Transfer `HasSmallInductiveDimensionLT` across a homeomorphism. -/
lemma hasSmallInductiveDimensionLT_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {m : ℕ} (e : A ≃ₜ B) (hB : HasSmallInductiveDimensionLT B m) :
    HasSmallInductiveDimensionLT A m := by
  induction m generalizing A B with
  | zero =>
    rw [hasSmallInductiveDimensionLT_zero_iff] at hB ⊢
    exact ⟨fun a => hB.false (e a)⟩
  | succ m' ihm =>
    cases hB with
    | succ _ s hs hfs =>
      have hind : IsTopologicalBasis ((fun V => e ⁻¹' V) '' s) := by
        have h1 := hs.induced e
        rwa [← e.isInducing.eq_induced] at h1
      refine HasSmallInductiveDimensionLT.succ m' ((fun V => e ⁻¹' V) '' s) hind ?_
      rintro W ⟨V, hVs, rfl⟩
      have hfeq : frontier (e ⁻¹' V) = e ⁻¹' frontier V := (e.preimage_frontier V).symm
      let eF : ↥(frontier (e ⁻¹' V)) ≃ₜ ↥(frontier V) :=
        { toFun := fun a => ⟨e a.1, by rw [← mem_preimage, ← hfeq]; exact a.2⟩
          invFun := fun b => ⟨e.symm b.1, by rw [hfeq, mem_preimage, e.apply_symm_apply]; exact b.2⟩
          left_inv := fun a => by ext; simp
          right_inv := fun b => by ext; simp
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact ihm eF (hfs V hVs)

/-- Monotonicity of `HasSmallInductiveDimensionLT` for arbitrary subspaces. -/
theorem hasSmallInductiveDimensionLT_subtype {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hX : HasSmallInductiveDimensionLT X n) (S : Set X) :
    HasSmallInductiveDimensionLT S n := by
  induction n generalizing X with
  | zero =>
    rw [hasSmallInductiveDimensionLT_zero_iff] at hX ⊢
    exact ⟨fun x => hX.false x.1⟩
  | succ k ih =>
    cases hX with
    | succ _ B hB hfront =>
      let B' : Set (Set S) := (fun U : Set X => (Subtype.val : S → X) ⁻¹' U) '' B
      have hB' : IsTopologicalBasis B' := hB.induced Subtype.val
      refine HasSmallInductiveDimensionLT.succ k B' hB' ?_
      rintro V ⟨U, hUB, rfl⟩
      have hsub : frontier ((Subtype.val : S → X) ⁻¹' U) ⊆
          (Subtype.val : S → X) ⁻¹' (frontier U) := by
        intro x hx
        constructor
        · exact continuous_subtype_val.closure_preimage_subset U hx.1
        · intro hmem
          have hopen : IsOpen ((Subtype.val : S → X) ⁻¹' interior U) :=
            isOpen_interior.preimage continuous_subtype_val
          have hle : (Subtype.val : S → X) ⁻¹' interior U ⊆
              interior ((Subtype.val : S → X) ⁻¹' U) :=
            interior_maximal (preimage_mono interior_subset) hopen
          exact hx.2 (hle hmem)
      let T : Set (frontier U) :=
        { y | ∃ x : S, x ∈ frontier ((Subtype.val : S → X) ⁻¹' U) ∧ x.1 = y.1 }
      have hT : HasSmallInductiveDimensionLT T k := ih (hfront U hUB) T
      let e : ↥(frontier ((Subtype.val : S → X) ⁻¹' U)) ≃ₜ ↥T :=
        { toFun := fun x => ⟨⟨x.1.1, hsub x.2⟩, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            have hx : y.1.1 ∈ S := by rcases y.2 with ⟨x, _, hEq⟩; rw [← hEq]; exact x.2
            have hxf : (⟨y.1.1, hx⟩ : S) ∈ frontier ((Subtype.val : S → X) ⁻¹' U) := by
              rcases y.2 with ⟨x, hxf, hEq⟩
              have : (⟨y.1.1, hx⟩ : S) = x := Subtype.ext hEq.symm
              rwa [this]
            ⟨⟨y.1.1, hx⟩, hxf⟩
          left_inv := fun x => by ext; rfl
          right_inv := fun y => by ext; rfl
          continuous_toFun := by
            apply Continuous.subtype_mk
            apply Continuous.subtype_mk
            exact continuous_subtype_val.comp continuous_subtype_val
          continuous_invFun := by
            apply Continuous.subtype_mk
            apply Continuous.subtype_mk
            exact continuous_subtype_val.comp continuous_subtype_val }
      exact hasSmallInductiveDimensionLT_of_homeomorph e hT

/-- In a metric space, two separated sets (`closure A ∩ B = ∅` and `A ∩ closure B = ∅`) can be
separated by disjoint open sets. -/
lemma metric_separate_separated {X : Type*} [MetricSpace X] {A B : Set X}
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∧ B ⊆ V := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, empty_disjoint _, subset_rfl, subset_univ _⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, disjoint_empty _, subset_univ _, subset_rfl⟩
  refine ⟨{x | Metric.infDist x A < Metric.infDist x B},
    {x | Metric.infDist x B < Metric.infDist x A},
    isOpen_lt (Metric.continuous_infDist_pt A) (Metric.continuous_infDist_pt B),
    isOpen_lt (Metric.continuous_infDist_pt B) (Metric.continuous_infDist_pt A),
    ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxU hxV
    exact lt_asymm (show Metric.infDist x A < Metric.infDist x B from hxU) hxV
  · intro x hxA
    change Metric.infDist x A < Metric.infDist x B
    have h0 : Metric.infDist x A = 0 := Metric.infDist_zero_of_mem hxA
    rw [h0]
    have hnot : x ∉ closure B := Disjoint.notMem_of_mem_left hBA hxA
    have hne : Metric.infDist x B ≠ 0 := fun hz =>
      hnot ((Metric.mem_closure_iff_infDist_zero hBne).mpr hz)
    exact lt_of_le_of_ne Metric.infDist_nonneg hne.symm
  · intro x hxB
    change Metric.infDist x B < Metric.infDist x A
    have h0 : Metric.infDist x B = 0 := Metric.infDist_zero_of_mem hxB
    rw [h0]
    have hnot : x ∉ closure A := Disjoint.notMem_of_mem_right hAB hxB
    have hne : Metric.infDist x A ≠ 0 := fun hz =>
      hnot ((Metric.mem_closure_iff_infDist_zero hAne).mpr hz)
    exact lt_of_le_of_ne Metric.infDist_nonneg hne.symm

/-- In a metric space, two disjoint closed sets `C, D` admit open neighborhoods `U, V` and
disjoint closed sets `A', B'` with `C ⊆ U ⊆ A'` and `D ⊆ V ⊆ B'`. -/
lemma metric_strict_separate_closed {X : Type*} [MetricSpace X] {C D : Set X}
    (hC : IsClosed C) (hD : IsClosed D) (hCD : Disjoint C D) :
    ∃ U V A' B' : Set X,
      IsOpen U ∧ IsOpen V ∧ IsClosed A' ∧ IsClosed B' ∧
      Disjoint A' B' ∧ C ⊆ U ∧ U ⊆ A' ∧ D ⊆ V ∧ V ⊆ B' := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨∅, Set.univ, ∅, Set.univ, isOpen_empty, isOpen_univ, isClosed_empty, isClosed_univ,
      empty_disjoint _, subset_rfl, subset_rfl, subset_univ _, subset_rfl⟩
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · exact ⟨Set.univ, ∅, Set.univ, ∅, isOpen_univ, isOpen_empty, isClosed_univ, isClosed_empty,
      disjoint_empty _, subset_univ _, subset_rfl, subset_rfl, subset_rfl⟩
  refine ⟨{x | Metric.infDist x C < Metric.infDist x D / 2},
    {x | Metric.infDist x D < Metric.infDist x C / 2},
    {x | Metric.infDist x C ≤ Metric.infDist x D / 2},
    {x | Metric.infDist x D ≤ Metric.infDist x C / 2},
    isOpen_lt (Metric.continuous_infDist_pt C) ((Metric.continuous_infDist_pt D).div_const 2),
    isOpen_lt (Metric.continuous_infDist_pt D) ((Metric.continuous_infDist_pt C).div_const 2),
    isClosed_le (Metric.continuous_infDist_pt C) ((Metric.continuous_infDist_pt D).div_const 2),
    isClosed_le (Metric.continuous_infDist_pt D) ((Metric.continuous_infDist_pt C).div_const 2),
    ?_, ?_, fun _ h => le_of_lt (show Metric.infDist _ C < Metric.infDist _ D / 2 from h),
    ?_, fun _ h => le_of_lt (show Metric.infDist _ D < Metric.infDist _ C / 2 from h)⟩
  · rw [Set.disjoint_left]
    intro x hxA hxB
    change Metric.infDist x C ≤ Metric.infDist x D / 2 at hxA
    change Metric.infDist x D ≤ Metric.infDist x C / 2 at hxB
    have hC0 : Metric.infDist x C = 0 := by linarith [Metric.infDist_nonneg (x := x) (s := C)]
    have hD0 : Metric.infDist x D = 0 := by linarith [Metric.infDist_nonneg (x := x) (s := D)]
    have hxC : x ∈ C := hC.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero hCne).mpr hC0
    have hxD : x ∈ D := hD.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero hDne).mpr hD0
    exact Disjoint.notMem_of_mem_left hCD hxC hxD
  · intro x hxC
    change Metric.infDist x C < Metric.infDist x D / 2
    rw [Metric.infDist_zero_of_mem hxC]
    have hnotD : x ∉ closure D := hD.closure_eq.symm ▸ Disjoint.notMem_of_mem_left hCD hxC
    have hpos : 0 < Metric.infDist x D :=
      lt_of_le_of_ne Metric.infDist_nonneg
        (fun h => hnotD ((Metric.mem_closure_iff_infDist_zero hDne).mpr h.symm))
    linarith
  · intro x hxD
    change Metric.infDist x D < Metric.infDist x C / 2
    rw [Metric.infDist_zero_of_mem hxD]
    have hnotC : x ∉ closure C := hC.closure_eq.symm ▸ Disjoint.notMem_of_mem_right hCD hxD
    have hpos : 0 < Metric.infDist x C :=
      lt_of_le_of_ne Metric.infDist_nonneg
        (fun h => hnotC ((Metric.mem_closure_iff_infDist_zero hCne).mpr h.symm))
    linarith

/-- Interleaving lemma: given countable sequences of open sets `U_k, V_k` in `X` and a subset `Z`,
if `Z ⊆ ⋃ k, (U_k ∪ V_k)` and `∀ k, frontier (U_k) ∩ Z = ∅` and `∀ k, frontier (V_k) ∩ Z = ∅`,
then there exist disjoint open sets `U, V` with `U ⊆ ⋃ U_k`, `V ⊆ ⋃ V_k`, `Z ⊆ U ∪ V`,
and `(∀ k, Disjoint (closure (V_k)) A) → A ∩ ⋃ U_k ⊆ U`,
`(∀ k, Disjoint (closure (U_k)) B) → B ∩ ⋃ V_k ⊆ V`. -/
lemma interleave_open_cover {X : Type*} [TopologicalSpace X]
    (U_seq V_seq : ℕ → Set X) (hUo : ∀ k, IsOpen (U_seq k)) (hVo : ∀ k, IsOpen (V_seq k))
    (Z : Set X) (hZ_cov : Z ⊆ ⋃ k, (U_seq k ∪ V_seq k))
    (hZ_fU : ∀ k, Disjoint (frontier (U_seq k)) Z)
    (hZ_fV : ∀ k, Disjoint (frontier (V_seq k)) Z) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      U ⊆ ⋃ k, U_seq k ∧ V ⊆ ⋃ k, V_seq k ∧ Z ⊆ U ∪ V ∧
      (∀ x, (x ∈ ⋃ k, U_seq k) → (∀ k, x ∉ closure (V_seq k)) → x ∈ U) ∧
      (∀ x, (x ∈ ⋃ k, V_seq k) → (∀ k, x ∉ closure (U_seq k)) → x ∈ V) := by
  classical
  let U' : ℕ → Set X := fun k => U_seq k \ ⋃ j < k, closure (V_seq j)
  let V' : ℕ → Set X := fun k => V_seq k \ ⋃ j ≤ k, closure (U_seq j)
  let U : Set X := ⋃ k, U' k
  let V : Set X := ⋃ k, V' k
  have hU'_open : ∀ k, IsOpen (U' k) := fun k =>
    (hUo k).sdiff ((Set.finite_lt_nat k).isClosed_biUnion fun j _ => isClosed_closure)
  have hV'_open : ∀ k, IsOpen (V' k) := fun k =>
    (hVo k).sdiff ((Set.finite_le_nat k).isClosed_biUnion fun j _ => isClosed_closure)
  refine ⟨U, V, isOpen_iUnion hU'_open, isOpen_iUnion hV'_open, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxU hxV
    rw [mem_iUnion] at hxU hxV
    obtain ⟨k, hkU, hkNotV⟩ := hxU
    obtain ⟨m, hmV, hmNotU⟩ := hxV
    by_cases hmk : m < k
    · exact hkNotV (mem_biUnion hmk (subset_closure hmV))
    · have hkm : k ≤ m := le_of_not_gt hmk
      exact hmNotU (mem_biUnion hkm (subset_closure hkU))
  · exact iUnion_mono fun k => sdiff_subset
  · exact iUnion_mono fun k => sdiff_subset
  · intro x hxZ
    have hcov : ∃ k, x ∈ U_seq k ∪ V_seq k := by
      have := hZ_cov hxZ
      rwa [mem_iUnion] at this
    let m := Nat.find hcov
    have hm : x ∈ U_seq m ∪ V_seq m := Nat.find_spec hcov
    have hmin : ∀ j < m, x ∉ U_seq j ∪ V_seq j := fun j hj => Nat.find_min hcov hj
    have hclU : ∀ k, x ∈ closure (U_seq k) → x ∈ U_seq k := by
      intro k hcl
      by_contra hnot
      have hfr : x ∈ frontier (U_seq k) := ⟨hcl, by rwa [(hUo k).interior_eq]⟩
      exact Disjoint.notMem_of_mem_left (hZ_fU k) hfr hxZ
    have hclV : ∀ k, x ∈ closure (V_seq k) → x ∈ V_seq k := by
      intro k hcl
      by_contra hnot
      have hfr : x ∈ frontier (V_seq k) := ⟨hcl, by rwa [(hVo k).interior_eq]⟩
      exact Disjoint.notMem_of_mem_left (hZ_fV k) hfr hxZ
    rcases hm with hxUm | hxVm
    · left
      refine mem_iUnion.mpr ⟨m, hxUm, ?_⟩
      intro hmem
      rw [mem_iUnion₂] at hmem
      obtain ⟨j, hjm, hjcl⟩ := hmem
      exact hmin j hjm (Or.inr (hclV j hjcl))
    · by_cases hxUm : x ∈ U_seq m
      · left
        refine mem_iUnion.mpr ⟨m, hxUm, ?_⟩
        intro hmem
        rw [mem_iUnion₂] at hmem
        obtain ⟨j, hjm, hjcl⟩ := hmem
        exact hmin j hjm (Or.inr (hclV j hjcl))
      · right
        refine mem_iUnion.mpr ⟨m, hxVm, ?_⟩
        intro hmem
        rw [mem_iUnion₂] at hmem
        obtain ⟨j, hjm, hjcl⟩ := hmem
        have hjU := hclU j hjcl
        rcases eq_or_lt_of_le hjm with rfl | hjlt
        · exact hxUm hjU
        · exact hmin j hjlt (Or.inl hjU)
  · intro x hxU hxNotV
    rw [mem_iUnion] at hxU
    obtain ⟨k, hk⟩ := hxU
    refine mem_iUnion.mpr ⟨k, hk, ?_⟩
    intro hmem
    rw [mem_iUnion₂] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    exact hxNotV j hj
  · intro x hxV hxNotU
    rw [mem_iUnion] at hxV
    obtain ⟨k, hk⟩ := hxV
    refine mem_iUnion.mpr ⟨k, hk, ?_⟩
    intro hmem
    rw [mem_iUnion₂] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    exact hxNotU j hj

/-- In a separable metric space with `HasSmallInductiveDimensionLT X 1`, any two disjoint closed
sets `A, B` can be separated by a clopen set `U` (`A ⊆ U` and `Disjoint U B`). -/
lemma clopen_sep_of_dim_zero {X : Type*} [MetricSpace X] [SeparableSpace X]
    (hX : HasSmallInductiveDimensionLT X 1) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  classical
  have hbasis : IsTopologicalBasis { s : Set X | IsClopen s } :=
    hasSmallInductiveDimensionLT_one_iff.mp hX
  -- Every point has a clopen neighborhood disjoint from B or disjoint from A
  let family : Set (Set X) :=
    { W | IsClopen W ∧ (Disjoint W B ∨ Disjoint W A) }
  have hcov : Set.univ ⊆ ⋃ W ∈ family, W := by
    intro x _
    by_cases hxB : x ∈ B
    · have hxA : x ∉ A := Disjoint.notMem_of_mem_right hAB hxB
      obtain ⟨W, hWcl, hxW, hWsub⟩ :=
        hbasis.exists_subset_of_mem_open hxA hA.isOpen_compl
      refine mem_biUnion ⟨hWcl, Or.inr ?_⟩ hxW
      rw [Set.disjoint_left]
      intro y hyW hyA
      exact hWsub hyW hyA
    · obtain ⟨W, hWcl, hxW, hWsub⟩ :=
        hbasis.exists_subset_of_mem_open hxB hB.isOpen_compl
      refine mem_biUnion ⟨hWcl, Or.inl ?_⟩ hxW
      rw [Set.disjoint_left]
      intro y hyW hyB
      exact hWsub hyW hyB
  have hopen : ∀ W ∈ family, IsOpen W := fun W hW => hW.1.2
  -- Extract a countable subcover using second countability
  obtain ⟨c, hc_sub, hc_count, hc_cov⟩ :=
    TopologicalSpace.isOpen_biUnion_countable family id hopen
  simp only [id_eq] at hc_cov
  have huniv_cov : Set.univ ⊆ ⋃ W ∈ c, W := by
    rw [hc_cov]; exact hcov
  -- Enumerate `c` as `ℕ → Set X` (or handle empty `c`)
  rcases c.eq_empty_or_nonempty with rfl | hc_ne
  · -- X is empty
    refine ⟨∅, isClopen_empty, ?_, empty_disjoint _⟩
    intro x hxA
    have := huniv_cov (mem_univ x)
    simp at this
  · obtain ⟨seq, hseq⟩ := hc_count.exists_eq_range hc_ne
    let U_seq : ℕ → Set X := fun k => if Disjoint (seq k) B then seq k else ∅
    let V_seq : ℕ → Set X := fun k => if Disjoint (seq k) B then ∅ else seq k
    have hseq_fam : ∀ k, seq k ∈ family := fun k => hc_sub (hseq ▸ mem_range_self k)
    have hU_clopen : ∀ k, IsClopen (U_seq k) := fun k => by
      dsimp only [U_seq]; split_ifs
      · exact (hseq_fam k).1
      · exact isClopen_empty
    have hV_clopen : ∀ k, IsClopen (V_seq k) := fun k => by
      dsimp only [V_seq]; split_ifs
      · exact isClopen_empty
      · exact (hseq_fam k).1
    have hU_disjB : ∀ k, Disjoint (U_seq k) B := fun k => by
      dsimp only [U_seq]; split_ifs with h
      · exact h
      · exact empty_disjoint _
    have hV_disjA : ∀ k, Disjoint (V_seq k) A := fun k => by
      dsimp only [V_seq]; split_ifs with h
      · exact empty_disjoint _
      · exact (hseq_fam k).2.resolve_left h
    have hcov_seq : Set.univ ⊆ ⋃ k, (U_seq k ∪ V_seq k) := by
      intro x _
      have hx := huniv_cov (mem_univ x)
      rw [hseq, mem_iUnion₂] at hx
      obtain ⟨_, ⟨k, rfl⟩, hxk⟩ := hx
      refine mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [U_seq, V_seq]
      split_ifs <;> simp [hxk]
    obtain ⟨U, V, hUo, hVo, hUV_disj, hUsub, hVsub, huniv_UV, hAinU, _⟩ :=
      interleave_open_cover U_seq V_seq
        (fun k => (hU_clopen k).2) (fun k => (hV_clopen k).2)
        Set.univ hcov_seq
        (fun k => by rw [(hU_clopen k).frontier_eq]; exact empty_disjoint _)
        (fun k => by rw [(hV_clopen k).frontier_eq]; exact empty_disjoint _)
    have hUc : Uᶜ = V := by
      ext x
      constructor
      · intro hxU
        exact (huniv_UV (mem_univ x)).resolve_left hxU
      · intro hxV hxU
        exact Disjoint.notMem_of_mem_left hUV_disj hxU hxV
    have hUcl : IsClopen U := ⟨isOpen_compl_iff.mp (hUc.symm ▸ hVo), hUo⟩
    refine ⟨U, hUcl, ?_, ?_⟩
    · intro x hxA
      apply hAinU
      · have hx := hcov_seq (mem_univ x)
        rw [mem_iUnion] at hx ⊢
        obtain ⟨k, hkU | hkV⟩ := hx
        · exact ⟨k, hkU⟩
        · exact absurd hxA (Disjoint.notMem_of_mem_left (hV_disjA k) hkV)
      · intro k hcl
        rw [(hV_clopen k).1.closure_eq] at hcl
        exact Disjoint.notMem_of_mem_left (hV_disjA k) hcl hxA
    · rw [Set.disjoint_left]
      intro x hxU hxB
      have hx := hUsub hxU
      rw [mem_iUnion] at hx
      obtain ⟨k, hxk⟩ := hx
      exact Disjoint.notMem_of_mem_left (hU_disjB k) hxk hxB

/-- Countable Sum Theorem for `ind ≤ 0` (`HasSmallInductiveDimensionLT _ 1`) on separable metric spaces:
if `X = ⋃ k, F k` with each `F k` closed and `HasSmallInductiveDimensionLT (F k) 1`, then
`HasSmallInductiveDimensionLT X 1`. -/
theorem countable_sum_dim_zero {X : Type*} [MetricSpace X] [SeparableSpace X]
    (F : ℕ → Set X) (hF_closed : ∀ k, IsClosed (F k))
    (hF_cov : (⋃ k, F k) = Set.univ)
    (hF_dim : ∀ k, HasSmallInductiveDimensionLT (F k) 1) :
    HasSmallInductiveDimensionLT X 1 := by
  classical
  rw [hasSmallInductiveDimensionLT_one_iff]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2) ?_
  intro x G hxG hG
  -- Separate `{x}` and `Gᶜ` by a clopen set via recursive construction along `F k`
  have hstep : ∀ (k : ℕ) (A B : Set X), IsClosed A → IsClosed B → Disjoint A B →
      ∃ (U V A' B' : Set X),
        IsOpen U ∧ IsOpen V ∧ IsClosed A' ∧ IsClosed B' ∧ Disjoint A' B' ∧
        A ⊆ U ∧ U ⊆ A' ∧ B ⊆ V ∧ V ⊆ B' ∧ F k ⊆ U ∪ V := by
    intro k A B hA hB hAB
    let AF : Set (F k) := Subtype.val ⁻¹' A
    let BF : Set (F k) := Subtype.val ⁻¹' B
    have hAF : IsClosed AF := hA.preimage continuous_subtype_val
    have hBF : IsClosed BF := hB.preimage continuous_subtype_val
    have hABF : Disjoint AF BF := hAB.preimage Subtype.val
    have : SeparableSpace (F k) := inferInstance
    obtain ⟨PF, hPF_clopen, hAFsub, hPFdisj⟩ := clopen_sep_of_dim_zero (hF_dim k) hAF hBF hABF
    let P : Set X := Subtype.val '' PF
    let Q : Set X := Subtype.val '' PFᶜ
    have hP_closed : IsClosed P := (hF_closed k).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hPF_clopen.1
    have hQ_closed : IsClosed Q :=
      (hF_closed k).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hPF_clopen.2.isClosed_compl
    have hC_closed : IsClosed (A ∪ P) := hA.union hP_closed
    have hD_closed : IsClosed (B ∪ Q) := hB.union hQ_closed
    have hCD_disj : Disjoint (A ∪ P) (B ∪ Q) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      rcases hy1 with hyA | ⟨z, hzP, rfl⟩
      · rcases hy2 with hyB | ⟨z, hzQ, rfl⟩
        · exact Disjoint.notMem_of_mem_left hAB hyA hyB
        · exact hzQ (hAFsub hyA)
      · rcases hy2 with hyB | ⟨w, hwQ, hwz⟩
        · exact Disjoint.notMem_of_mem_left hPFdisj hzP hyB
        · have : w = z := Subtype.ext hwz
          exact hwQ (this ▸ hzP)
    obtain ⟨U, V, A', B', hUo, hVo, hA'c, hB'c, hA'B', hCU, hUA', hDV, hVB'⟩ :=
      metric_strict_separate_closed hC_closed hD_closed hCD_disj
    refine ⟨U, V, A', B', hUo, hVo, hA'c, hB'c, hA'B',
      subset_union_left.trans hCU, hUA', subset_union_left.trans hDV, hVB', ?_⟩
    intro y hyF
    by_cases hmem : (⟨y, hyF⟩ : F k) ∈ PF
    · exact Or.inl (hCU (Or.inr ⟨⟨y, hyF⟩, hmem, rfl⟩))
    · exact Or.inr (hDV (Or.inr ⟨⟨y, hyF⟩, hmem, rfl⟩))
  -- Build the recursive sequence of tuples `(A_k, B_k, U_k, V_k)`
  let State := { s : Set X × Set X // IsClosed s.1 ∧ IsClosed s.2 ∧ Disjoint s.1 s.2 }
  let next : ℕ → State → State × (Set X × Set X) := fun k st =>
    let h := hstep k st.1.1 st.1.2 st.2.1 st.2.2.1 st.2.2.2
    let U := Classical.choose h
    let h1 := Classical.choose_spec h
    let V := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let A' := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let B' := Classical.choose h3
    let h4 := Classical.choose_spec h3
    (⟨(A', B'), h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1⟩, (U, V))
  have hinit : IsClosed ({x} : Set X) ∧ IsClosed Gᶜ ∧ Disjoint ({x} : Set X) Gᶜ :=
    ⟨isClosed_singleton, hG.isClosed_compl, by simp [hxG]⟩
  let st : ℕ → State := Nat.rec ⟨({x}, Gᶜ), hinit⟩ (fun k s => (next k s).1)
  let U_seq : ℕ → Set X := fun k => (next k (st k)).2.1
  let V_seq : ℕ → Set X := fun k => (next k (st k)).2.2
  have hnext_spec : ∀ (k : ℕ) (s : State),
      IsOpen (next k s).2.1 ∧ IsOpen (next k s).2.2 ∧
      s.1.1 ⊆ (next k s).2.1 ∧ (next k s).2.1 ⊆ (next k s).1.1.1 ∧
      s.1.2 ⊆ (next k s).2.2 ∧ (next k s).2.2 ⊆ (next k s).1.1.2 ∧
      F k ⊆ (next k s).2.1 ∪ (next k s).2.2 := by
    intro k s
    dsimp only [next]
    generalize_proofs _
    set h := hstep k s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2
    set h1 := Classical.choose_spec h
    set h2 := Classical.choose_spec h1
    set h3 := Classical.choose_spec h2
    set h4 := Classical.choose_spec h3
    exact ⟨h4.1, h4.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1,
      h4.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2⟩
  have hstep_spec : ∀ k,
      IsOpen (U_seq k) ∧ IsOpen (V_seq k) ∧
      (st k).1.1 ⊆ U_seq k ∧ U_seq k ⊆ (st (k + 1)).1.1 ∧
      (st k).1.2 ⊆ V_seq k ∧ V_seq k ⊆ (st (k + 1)).1.2 ∧
      F k ⊆ U_seq k ∪ V_seq k := fun k => hnext_spec k (st k)
  have hA_mono : Monotone (fun k => (st k).1.1) :=
    monotone_nat_of_le_succ fun k => (hstep_spec k).2.2.1.trans (hstep_spec k).2.2.2.1
  have hB_mono : Monotone (fun k => (st k).1.2) :=
    monotone_nat_of_le_succ fun k => (hstep_spec k).2.2.2.2.1.trans (hstep_spec k).2.2.2.2.2.1
  let U : Set X := ⋃ k, U_seq k
  let V : Set X := ⋃ k, V_seq k
  have hUo : IsOpen U := isOpen_iUnion fun k => (hstep_spec k).1
  have hVo : IsOpen V := isOpen_iUnion fun k => (hstep_spec k).2.1
  have hUV_disj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro y hyU hyV
    rw [mem_iUnion] at hyU hyV
    obtain ⟨k, hky⟩ := hyU
    obtain ⟨m, hmy⟩ := hyV
    let N := max (k + 1) (m + 1)
    have h1 : y ∈ (st N).1.1 := hA_mono (le_max_left _ _) ((hstep_spec k).2.2.2.1 hky)
    have h2 : y ∈ (st N).1.2 := hB_mono (le_max_right _ _) ((hstep_spec m).2.2.2.2.2.1 hmy)
    exact Disjoint.notMem_of_mem_left (st N).2.2.2 h1 h2
  have hUV_univ : U ∪ V = Set.univ := by
    ext y
    simp only [mem_union, mem_univ, iff_true]
    have hy : y ∈ ⋃ k, F k := hF_cov.symm ▸ mem_univ y
    rw [mem_iUnion] at hy
    obtain ⟨k, hk⟩ := hy
    rcases (hstep_spec k).2.2.2.2.2.2 hk with h1 | h2
    · exact Or.inl (mem_iUnion.mpr ⟨k, h1⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k, h2⟩)
  have hUc : Uᶜ = V := by
    ext y
    constructor
    · intro hyU
      have : y ∈ U ∪ V := hUV_univ ▸ mem_univ y
      exact this.resolve_left hyU
    · intro hyV hyU
      exact Disjoint.notMem_of_mem_left hUV_disj hyU hyV
  have hU_clopen : IsClopen U := ⟨isOpen_compl_iff.mp (hUc.symm ▸ hVo), hUo⟩
  refine ⟨U, hU_clopen, ?_, ?_⟩
  · exact mem_iUnion.mpr ⟨0, (hstep_spec 0).2.2.1 (mem_singleton x)⟩
  · intro y hyU
    by_contra hyG
    have hyV : y ∈ V := mem_iUnion.mpr ⟨0, (hstep_spec 0).2.2.2.2.1 hyG⟩
    exact Disjoint.notMem_of_mem_left hUV_disj hyU hyV

/-- In a second-countable space, any topological basis contains a countable subbasis. -/
lemma exists_countable_subbasis {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    ∃ C ⊆ B, C.Countable ∧ IsTopologicalBasis C := by
  classical
  obtain ⟨D, hD_count, _, hD_basis⟩ := TopologicalSpace.exists_countable_basis X
  have hcov : ∀ V ∈ D, ∃ C_V ⊆ {U ∈ B | U ⊆ V}, C_V.Countable ∧ (⋃ U ∈ C_V, U) = V := by
    intro V hVD
    have hVopen : IsOpen V := hD_basis.isOpen hVD
    obtain ⟨C_V, hCV_sub, hCV_count, hCV_eq⟩ :=
      TopologicalSpace.isOpen_biUnion_countable {U ∈ B | U ⊆ V} id (fun U hU => hB.isOpen hU.1)
    simp only [id_eq] at hCV_eq
    refine ⟨C_V, hCV_sub, hCV_count, ?_⟩
    rw [hCV_eq]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨U, ⟨_, hUV⟩, hxU⟩; exact hUV hxU
    · intro hxV
      obtain ⟨U, hUB, hxU, hUV⟩ := hB.exists_subset_of_mem_open hxV hVopen
      exact ⟨U, ⟨hUB, hUV⟩, hxU⟩
  choose C_V hCV_sub hCV_count hCV_eq using hcov
  let C : Set (Set X) := ⋃ (V : Set X) (hV : V ∈ D), C_V V hV
  refine ⟨C, ?_, ?_, ?_⟩
  · intro U hU
    simp only [C, mem_iUnion] at hU
    obtain ⟨V, hVD, hUC⟩ := hU
    exact (hCV_sub V hVD hUC).1
  · exact hD_count.biUnion fun V hVD => hCV_count V hVD
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro U hU
      simp only [C, mem_iUnion] at hU
      obtain ⟨V, hVD, hUC⟩ := hU
      exact hB.isOpen (hCV_sub V hVD hUC).1
    · intro x G hxG hG
      obtain ⟨V, hVD, hxV, hVG⟩ := hD_basis.exists_subset_of_mem_open hxG hG
      rw [← hCV_eq V hVD] at hxV
      simp only [mem_iUnion, exists_prop] at hxV
      obtain ⟨U, hUC, hxU⟩ := hxV
      exact ⟨U, by simp only [C, mem_iUnion]; exact ⟨V, hVD, hUC⟩, hxU,
        (hCV_sub V hVD hUC).2.trans hVG⟩

/-- Decomposition Theorem: in a separable metric space `X`, `HasSmallInductiveDimensionLT X n`
implies `X` can be covered by `n` subsets of `ind ≤ 0` (`HasSmallInductiveDimensionLT _ 1`). -/
theorem decomposition_of_hasSmallInductiveDimensionLT {n : ℕ} :
    ∀ {X : Type*} [MetricSpace X] [SeparableSpace X],
      HasSmallInductiveDimensionLT X n →
      ∃ Z : Fin n → Set X, (⋃ i, Z i) = Set.univ ∧ ∀ i, HasSmallInductiveDimensionLT (Z i) 1 := by
  induction n with
  | zero =>
    intro X _ _ hX
    rw [hasSmallInductiveDimensionLT_zero_iff] at hX
    refine ⟨Fin.elim0, ?_, fun i => i.elim0⟩
    ext x
    exact (hX.false x).elim
  | succ k ih =>
    intro X _ _ hX
    classical
    cases hX with
    | succ _ B hB hfront =>
      obtain ⟨C, hCB, hC_count, hC_basis⟩ := exists_countable_subbasis hB
      rcases C.eq_empty_or_nonempty with rfl | hC_ne
      · -- Basis is empty ⇒ X is empty
        have hXemp : IsEmpty X := by
          refine ⟨fun x => ?_⟩
          obtain ⟨W, hW, _, _⟩ := hC_basis.exists_subset_of_mem_open (mem_univ x) isOpen_univ
          exact hW
        refine ⟨fun _ => ∅, ?_, fun _ => inferInstance⟩
        ext x; exact (hXemp.false x).elim
      · obtain ⟨W, hW_range⟩ := hC_count.exists_eq_range hC_ne
        have hW_inB : ∀ m, W m ∈ B := fun m => hCB (hW_range ▸ mem_range_self m)
        let F : ℕ → Set X := fun m => frontier (W m)
        let Y : Set X := ⋃ m, F m
        let Z₀ : Set X := Yᶜ
        -- `Z₀` has `HasSmallInductiveDimensionLT Z₀ 1` because `W m ∩ Z₀` is a clopen basis of `Z₀`
        have hZ₀ : HasSmallInductiveDimensionLT Z₀ 1 := by
          rw [hasSmallInductiveDimensionLT_one_iff]
          have hC_ind : IsTopologicalBasis ((fun U : Set X => (Subtype.val : Z₀ → X) ⁻¹' U) '' C) :=
            hC_basis.induced Subtype.val
          refine hC_ind.of_isOpen_of_subset (fun _ h => h.2) ?_
          rintro V ⟨U, hUC, rfl⟩
          rw [hW_range] at hUC
          obtain ⟨m, rfl⟩ := hUC
          refine ⟨?_, (hB.isOpen (hW_inB m)).preimage continuous_subtype_val⟩
          rw [← closure_subset_iff_isClosed]
          intro x hx
          have hcl : x.1 ∈ closure (W m) := continuous_subtype_val.closure_preimage_subset (W m) hx
          by_contra hnot
          have hfr : x.1 ∈ frontier (W m) :=
            ⟨hcl, by rwa [(hB.isOpen (hW_inB m)).interior_eq]⟩
          exact x.2 (mem_iUnion.mpr ⟨m, hfr⟩)
        -- Disjointify `F m` into `E m := F m \ ⋃ j < m, F j`
        let E : ℕ → Set X := fun m => F m \ ⋃ j < m, F j
        have hE_dim : ∀ m, HasSmallInductiveDimensionLT (E m) k := by
          intro m
          have hFm : HasSmallInductiveDimensionLT (F m) k := hfront (W m) (hW_inB m)
          let Em' : Set (F m) := Subtype.val ⁻¹' (E m)
          have hEm' : HasSmallInductiveDimensionLT Em' k :=
            hasSmallInductiveDimensionLT_subtype hFm Em'
          let e : ↥(E m) ≃ₜ ↥Em' :=
            { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
              invFun := fun y => ⟨y.1.1, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
              continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
          exact hasSmallInductiveDimensionLT_of_homeomorph e hEm'
        -- Apply IH to each `E m`
        have hE_decomp : ∀ m, ∃ A : Fin k → Set X,
            (∀ j, A j ⊆ E m) ∧ (⋃ j, A j) = E m ∧
            ∀ j, HasSmallInductiveDimensionLT (A j) 1 := by
          intro m
          have : SeparableSpace (E m) := inferInstance
          obtain ⟨A', hA'_cov, hA'_dim⟩ := ih (hE_dim m)
          refine ⟨fun j => Subtype.val '' (A' j), fun j => ?_, ?_, fun j => ?_⟩
          · rintro _ ⟨x, _, rfl⟩; exact x.2
          · ext x
            simp only [mem_iUnion, mem_image, Subtype.exists]
            constructor
            · rintro ⟨j, y, hyE, _, rfl⟩; exact hyE
            · intro hxE
              have : (⟨x, hxE⟩ : E m) ∈ ⋃ j, A' j := hA'_cov.symm ▸ mem_univ _
              rw [mem_iUnion] at this
              obtain ⟨j, hj⟩ := this
              exact ⟨j, x, hxE, hj, rfl⟩
          · let e : ↥(Subtype.val '' (A' j) : Set X) ≃ₜ ↥(A' j) :=
              { toFun := fun x =>
                  have hxE : x.1 ∈ E m := by rcases x.2 with ⟨y, _, hyx⟩; rw [← hyx]; exact y.2
                  have hxA : (⟨x.1, hxE⟩ : E m) ∈ A' j := by
                    rcases x.2 with ⟨y, hyA, hyx⟩
                    have : (⟨x.1, hxE⟩ : E m) = y := Subtype.ext hyx.symm
                    rwa [this]
                  ⟨⟨x.1, hxE⟩, hxA⟩
                invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
                left_inv := fun _ => by ext; rfl
                right_inv := fun _ => by ext; rfl
                continuous_toFun := by
                  apply Continuous.subtype_mk
                  apply Continuous.subtype_mk
                  exact continuous_subtype_val
                continuous_invFun := by
                  apply Continuous.subtype_mk
                  exact continuous_subtype_val.comp continuous_subtype_val }
            exact hasSmallInductiveDimensionLT_of_homeomorph e (hA'_dim j)
        choose A hA_sub hA_cov hA_dim using hE_decomp
        -- Set `Z (0) = Z₀`, `Z (j.succ) = ⋃ m, A m j`
        let Z : Fin (k + 1) → Set X := Fin.cons Z₀ (fun j => ⋃ m, A m j)
        refine ⟨Z, ?_, ?_⟩
        · ext x
          simp only [mem_iUnion, mem_univ, iff_true]
          by_cases hxY : x ∈ Y
          · have hex : ∃ m, x ∈ F m := by rwa [mem_iUnion] at hxY
            let m := Nat.find hex
            have hm : x ∈ E m := ⟨Nat.find_spec hex, by
              intro hmem; rw [mem_iUnion₂] at hmem
              obtain ⟨j, hjm, hjF⟩ := hmem
              exact Nat.find_min hex hjm hjF⟩
            rw [← hA_cov m, mem_iUnion] at hm
            obtain ⟨j, hj⟩ := hm
            exact ⟨j.succ, by simp only [Z, Fin.cons_succ]; exact mem_iUnion.mpr ⟨m, hj⟩⟩
          · exact ⟨0, by simp [Z, Z₀, hxY]⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · change HasSmallInductiveDimensionLT Z₀ 1
            exact hZ₀
          · simp only [Z]
            -- Write `⋃ m, A m j` as a countable union of closed subsets of `⋃ m, A m j`
            -- using that each `E m` is an F_σ set in `X` (`H m r` closed in `X`, `⋃ r, H m r = E m`).
            let U_prev : ℕ → Set X := fun m => (⋃ l < m, F l)ᶜ
            have hU_prev_open : ∀ m, IsOpen (U_prev m) := fun m =>
              ((Set.finite_lt_nat m).isClosed_biUnion fun _ _ => isClosed_frontier).isOpen_compl
            let H : ℕ → ℕ → Set X := fun m r =>
              if ((U_prev m)ᶜ : Set X).Nonempty then
                F m ∩ {x | (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ Metric.infDist x (U_prev m)ᶜ}
              else F m
            have hH_closed : ∀ m r, IsClosed (H m r) := fun m r => by
              dsimp only [H]
              split_ifs
              · exact isClosed_frontier.inter
                  (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
              · exact isClosed_frontier
            have hH_sub_E : ∀ m r, H m r ⊆ E m := by
              intro m r x hx
              dsimp only [H] at hx
              split_ifs at hx with hne
              · refine ⟨hx.1, fun hmem => ?_⟩
                have h0 : Metric.infDist x (U_prev m)ᶜ = 0 := by
                  apply Metric.infDist_zero_of_mem
                  simpa [U_prev] using hmem
                have hxdist : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ Metric.infDist x (U_prev m)ᶜ := hx.2
                rw [h0] at hxdist
                have hpos : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
                linarith
              · refine ⟨hx, fun hmem => ?_⟩
                rw [Set.not_nonempty_iff_eq_empty] at hne
                have : x ∈ (U_prev m)ᶜ := by simpa [U_prev] using hmem
                rw [hne] at this; exact this
            have hE_eq_H : ∀ m, E m = ⋃ r, H m r := by
              intro m
              ext x
              constructor
              · rintro ⟨hxF, hxnot⟩
                by_cases hne : ((U_prev m)ᶜ : Set X).Nonempty
                · have hnot : x ∉ closure (U_prev m)ᶜ := by
                    rw [(hU_prev_open m).isClosed_compl.closure_eq]
                    simpa [U_prev] using hxnot
                  have hpos : 0 < Metric.infDist x (U_prev m)ᶜ :=
                    lt_of_le_of_ne Metric.infDist_nonneg
                      (fun h => hnot ((Metric.mem_closure_iff_infDist_zero hne).mpr h.symm))
                  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hpos
                  exact mem_iUnion.mpr ⟨r, by
                    simp only [H, hne, ↓reduceIte]
                    exact ⟨hxF, by simpa [Nat.cast_add, Nat.cast_one] using hr.le⟩⟩
                · exact mem_iUnion.mpr ⟨0, by simp only [H, hne, ↓reduceIte]; exact hxF⟩
              · intro hx
                rw [mem_iUnion] at hx
                obtain ⟨r, hr⟩ := hx
                exact hH_sub_E m r hr
            -- Enumerate `ℕ × ℕ` via `Nat.unpair` to apply `countable_sum_dim_zero` on `Zj := ⋃ m, A m j`
            let Zj : Set X := ⋃ m, A m j
            let piece : ℕ → Set Zj := fun p =>
              Subtype.val ⁻¹' (H (Nat.unpair p).1 (Nat.unpair p).2)
            have hE_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (E m₁) (E m₂) := by
              intro m₁ m₂ hne
              rw [Set.disjoint_left]
              intro x hx₁ hx₂
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hx₂.2 (mem_biUnion hlt hx₁.1)
              · exact hx₁.2 (mem_biUnion hgt hx₂.1)
            have hpiece_closed : ∀ p, IsClosed (piece p) := fun p =>
              (hH_closed _ _).preimage continuous_subtype_val
            have hpiece_cov : (⋃ p, piece p) = Set.univ := by
              ext ⟨x, hxZj⟩
              simp only [mem_iUnion, mem_univ, iff_true]
              rw [mem_iUnion] at hxZj
              obtain ⟨m, hmA⟩ := hxZj
              have hmE : x ∈ E m := hA_sub m j hmA
              rw [hE_eq_H m, mem_iUnion] at hmE
              obtain ⟨r, hrH⟩ := hmE
              refine ⟨Nat.pair m r, ?_⟩
              simp only [piece, mem_preimage, Nat.unpair_pair]
              exact hrH
            have hpiece_dim : ∀ p, HasSmallInductiveDimensionLT (piece p) 1 := by
              intro p
              set m := (Nat.unpair p).1
              set r := (Nat.unpair p).2
              -- `piece p` embeds homeomorphically as a subset of `A m j`
              have hsubA : ∀ y : Zj, y ∈ piece p → y.1 ∈ A m j := by
                intro y hy
                have hyE : y.1 ∈ E m := hH_sub_E m r hy
                obtain ⟨m', hm'⟩ := mem_iUnion.mp y.2
                have hm'E : y.1 ∈ E m' := hA_sub m' j hm'
                have hmEq : m' = m := by
                  by_contra hne
                  exact Disjoint.notMem_of_mem_left (hE_disj m' m hne) hm'E hyE
                rwa [hmEq] at hm'
              let T : Set (A m j) := { z | z.1 ∈ H m r }
              have hT : HasSmallInductiveDimensionLT T 1 :=
                hasSmallInductiveDimensionLT_subtype (hA_dim m j) T
              let e : ↥(piece p) ≃ₜ ↥T :=
                { toFun := fun y => ⟨⟨y.1.1, hsubA y.1 y.2⟩, y.2⟩
                  invFun := fun z => ⟨⟨z.1.1, mem_iUnion.mpr ⟨m, z.1.2⟩⟩, z.2⟩
                  left_inv := fun _ => by ext; rfl
                  right_inv := fun _ => by ext; rfl
                  continuous_toFun :=
                    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
                  continuous_invFun :=
                    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _) }
              exact hasSmallInductiveDimensionLT_of_homeomorph e hT
            have : SeparableSpace Zj := inferInstance
            exact countable_sum_dim_zero piece hpiece_closed hpiece_cov hpiece_dim

/-- 0-Dimensional Subset Separation Lemma: in a separable metric space `X`, if `Z ⊆ X` has
`HasSmallInductiveDimensionLT Z 1`, and `A, B ⊆ X` are disjoint closed sets, then there exist
disjoint open sets `U, V ⊆ X` with `A ⊆ U`, `B ⊆ V`, and `Z ⊆ U ∪ V`. -/
theorem zero_dim_subset_separation {X : Type*} [MetricSpace X] [SeparableSpace X]
    {Z A B : Set X} (hZ : HasSmallInductiveDimensionLT Z 1)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∧ B ⊆ V ∧ Z ⊆ U ∪ V := by
  classical
  -- Step 1: Thicken `A, B` to open `A₁, B₁` inside disjoint closed `A₂, B₂`
  obtain ⟨A₁, B₁, A₂, B₂, hA₁o, hB₁o, hA₂c, hB₂c, hA₂B₂, hAA₁, hA₁A₂, hBB₁, hB₁B₂⟩ :=
    metric_strict_separate_closed hA hB hAB
  -- Step 2: Cover `Z` by open sets `G` in `X` with `frontier G ∩ Z = ∅` and
  -- (`closure G ∩ B₂ = ∅` or `closure G ∩ A₂ = ∅`)
  have hZ_basis : IsTopologicalBasis { s : Set Z | IsClopen s } :=
    hasSmallInductiveDimensionLT_one_iff.mp hZ
  have hpt : ∀ z ∈ Z, ∃ G : Set X, IsOpen G ∧ z ∈ G ∧ Disjoint (frontier G) Z ∧
      (Disjoint (closure G) B₂ ∨ Disjoint (closure G) A₂) := by
    intro z hzZ
    -- Helper: given a closed set `K` not containing `z`, find open `G` with `z ∈ G`,
    -- `Disjoint (frontier G) Z`, `Disjoint (closure G) K`.
    have hfor_closed : ∀ K : Set X, IsClosed K → z ∉ K →
        ∃ G : Set X, IsOpen G ∧ z ∈ G ∧ Disjoint (frontier G) Z ∧ Disjoint (closure G) K := by
      intro K hKc hzK
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hKc.isOpen_compl z hzK
      have hopenZ : IsOpen ((Subtype.val : Z → X) ⁻¹' Metric.ball z (ε / 3)) :=
        Metric.isOpen_ball.preimage continuous_subtype_val
      have hzmem : (⟨z, hzZ⟩ : Z) ∈ (Subtype.val : Z → X) ⁻¹' Metric.ball z (ε / 3) :=
        Metric.mem_ball_self (by linarith)
      obtain ⟨W, hWcl, hzW, hWsub⟩ := hZ_basis.exists_subset_of_mem_open hzmem hopenZ
      let W₁ : Set X := Subtype.val '' W
      let W₂ : Set X := Subtype.val '' Wᶜ
      have hsep1 : Disjoint (closure W₁) W₂ := by
        rw [Set.disjoint_left]
        rintro x hxcl ⟨y, hyW, rfl⟩
        have hycl : y ∈ closure W := by
          rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
          exact hxcl
        rw [hWcl.1.closure_eq] at hycl
        exact hyW hycl
      have hsep2 : Disjoint W₁ (closure W₂) := by
        rw [Set.disjoint_left]
        rintro x ⟨y, hyW, rfl⟩ hxcl
        have hycl : y ∈ closure Wᶜ := by
          rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
          exact hxcl
        rw [hWcl.2.isClosed_compl.closure_eq] at hycl
        exact hycl hyW
      obtain ⟨P, Q, hPo, hQo, hPQ, hW₁P, hW₂Q⟩ := metric_separate_separated hsep1 hsep2
      let G : Set X := P ∩ Metric.ball z (ε / 2)
      refine ⟨G, hPo.inter Metric.isOpen_ball, ⟨hW₁P ⟨⟨z, hzZ⟩, hzW, rfl⟩,
        Metric.mem_ball_self (by linarith)⟩, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro y hyfr hyZ
        have hyclG : y ∈ closure G := hyfr.1
        have hyclP : y ∈ closure P := closure_mono inter_subset_left hyclG
        have hyNotQ : y ∉ Q := by
          intro hyQ
          have hdisj : Disjoint (closure P) Q := hPQ.closure_left hQo
          exact Disjoint.notMem_of_mem_left hdisj hyclP hyQ
        have hyW : (⟨y, hyZ⟩ : Z) ∈ W := by
          by_contra hnotW
          exact hyNotQ (hW₂Q ⟨⟨y, hyZ⟩, hnotW, rfl⟩)
        have hyP : y ∈ P := hW₁P ⟨⟨y, hyZ⟩, hyW, rfl⟩
        have hyB : y ∈ Metric.ball z (ε / 2) :=
          Metric.ball_subset_ball (by linarith) (hWsub hyW)
        have hyG : y ∈ G := ⟨hyP, hyB⟩
        exact hyfr.2 (by rwa [(hPo.inter Metric.isOpen_ball).interior_eq])
      · have hclG : closure G ⊆ Metric.closedBall z (ε / 2) :=
          closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
            Metric.isClosed_closedBall
        rw [Set.disjoint_left]
        intro y hycl hyK
        have hyB : y ∈ Metric.ball z ε :=
          Metric.closedBall_subset_ball (by linarith) (hclG hycl)
        exact hball hyB hyK
    by_cases hzB₂ : z ∈ B₂
    · have hzA₂ : z ∉ A₂ := Disjoint.notMem_of_mem_right hA₂B₂ hzB₂
      obtain ⟨G, hGo, hzG, hfr, hdisj⟩ := hfor_closed A₂ hA₂c hzA₂
      exact ⟨G, hGo, hzG, hfr, Or.inr hdisj⟩
    · obtain ⟨G, hGo, hzG, hfr, hdisj⟩ := hfor_closed B₂ hB₂c hzB₂
      exact ⟨G, hGo, hzG, hfr, Or.inl hdisj⟩
  -- Extract a countable cover of `Z`
  let fam : Set (Set X) :=
    { G | IsOpen G ∧ Disjoint (frontier G) Z ∧ (Disjoint (closure G) B₂ ∨ Disjoint (closure G) A₂) }
  obtain ⟨c, hc_sub, hc_count, hc_eq⟩ :=
    TopologicalSpace.isOpen_biUnion_countable fam id (fun G hG => hG.1)
  simp only [id_eq] at hc_eq
  have hZ_sub_c : Z ⊆ ⋃ G ∈ c, G := by
    rw [hc_eq]
    intro z hz
    obtain ⟨G, hGo, hzG, hfr, hdisj⟩ := hpt z hz
    exact mem_biUnion ⟨hGo, hfr, hdisj⟩ hzG
  rcases c.eq_empty_or_nonempty with rfl | hc_ne
  · refine ⟨A₁, B₁, hA₁o, hB₁o, hA₂B₂.mono hA₁A₂ hB₁B₂, hAA₁, hBB₁, ?_⟩
    intro z hz
    have := hZ_sub_c hz
    simp at this
  · obtain ⟨seq, hseq⟩ := hc_count.exists_eq_range hc_ne
    have hseq_fam : ∀ k, seq k ∈ fam := fun k => hc_sub (hseq ▸ mem_range_self k)
    let U_seq : ℕ → Set X := fun k => if Disjoint (closure (seq k)) B₂ then seq k else ∅
    let V_seq : ℕ → Set X := fun k => if Disjoint (closure (seq k)) B₂ then ∅ else seq k
    have hUo : ∀ k, IsOpen (U_seq k) := fun k => by
      dsimp only [U_seq]; split_ifs
      · exact (hseq_fam k).1
      · exact isOpen_empty
    have hVo : ∀ k, IsOpen (V_seq k) := fun k => by
      dsimp only [V_seq]; split_ifs
      · exact isOpen_empty
      · exact (hseq_fam k).1
    have hU_disjB₂ : ∀ k, Disjoint (closure (U_seq k)) B₂ := fun k => by
      dsimp only [U_seq]; split_ifs with h
      · exact h
      · simp
    have hV_disjA₂ : ∀ k, Disjoint (closure (V_seq k)) A₂ := fun k => by
      dsimp only [V_seq]; split_ifs with h
      · simp
      · exact (hseq_fam k).2.2.resolve_left h
    have hZ_fU : ∀ k, Disjoint (frontier (U_seq k)) Z := fun k => by
      dsimp only [U_seq]; split_ifs
      · exact (hseq_fam k).2.1
      · simp
    have hZ_fV : ∀ k, Disjoint (frontier (V_seq k)) Z := fun k => by
      dsimp only [V_seq]; split_ifs
      · simp
      · exact (hseq_fam k).2.1
    have hZ_cov_seq : Z ⊆ ⋃ k, (U_seq k ∪ V_seq k) := by
      intro z hz
      have hzc := hZ_sub_c hz
      rw [hseq, mem_iUnion₂] at hzc
      obtain ⟨_, ⟨k, rfl⟩, hzk⟩ := hzc
      refine mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [U_seq, V_seq]
      split_ifs <;> simp [hzk]
    obtain ⟨U₀, V₀, hU₀o, hV₀o, hU₀V₀, hU₀sub, hV₀sub, hZ_sub_UV, _, _⟩ :=
      interleave_open_cover U_seq V_seq hUo hVo Z hZ_cov_seq hZ_fU hZ_fV
    refine ⟨U₀ ∪ A₁, V₀ ∪ B₁, hU₀o.union hA₁o, hV₀o.union hB₁o, ?_,
      hAA₁.trans subset_union_right, hBB₁.trans subset_union_right,
      hZ_sub_UV.trans (union_subset_union subset_union_left subset_union_left)⟩
    rw [Set.disjoint_left]
    intro x hxU hxV
    rcases hxU with hxU₀ | hxA₁
    · rcases hxV with hxV₀ | hxB₁
      · exact Disjoint.notMem_of_mem_left hU₀V₀ hxU₀ hxV₀
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp (hU₀sub hxU₀)
        exact Disjoint.notMem_of_mem_left (hU_disjB₂ k) (subset_closure hxk) (hB₁B₂ hxB₁)
    · rcases hxV with hxV₀ | hxB₁
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp (hV₀sub hxV₀)
        exact Disjoint.notMem_of_mem_left (hV_disjA₂ k) (subset_closure hxk) (hA₁A₂ hxA₁)
      · exact Disjoint.notMem_of_mem_left hA₂B₂ (hA₁A₂ hxA₁) (hB₁B₂ hxB₁)

/-- Partition Theorem for `HasSmallInductiveDimensionLT` on separable metric spaces:
if `HasSmallInductiveDimensionLT X n`, then any `n` pairs of disjoint closed sets `(C i, D i)`
can be separated by disjoint open sets `(U i, V i)` whose complement partitions have empty
common intersection `⋂ i, (U i ∪ V i)ᶜ = ∅`. -/
theorem partition_theorem_of_hasSmallInductiveDimensionLT {X : Type*} [MetricSpace X]
    [SeparableSpace X] {n : ℕ} (hX : HasSmallInductiveDimensionLT X n)
    (C D : Fin n → Set X) (hC : ∀ i, IsClosed (C i)) (hD : ∀ i, IsClosed (D i))
    (hCD : ∀ i, Disjoint (C i) (D i)) :
    ∃ U V : Fin n → Set X,
      (∀ i, IsOpen (U i)) ∧ (∀ i, IsOpen (V i)) ∧ (∀ i, Disjoint (U i) (V i)) ∧
      (∀ i, C i ⊆ U i) ∧ (∀ i, D i ⊆ V i) ∧ (⋂ i : Fin n, (U i ∪ V i)ᶜ) = ∅ := by
  obtain ⟨Z, hZ_cov, hZ_dim⟩ := decomposition_of_hasSmallInductiveDimensionLT hX
  have hex : ∀ i : Fin n, ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ C i ⊆ U ∧ D i ⊆ V ∧ Z i ⊆ U ∪ V :=
    fun i => zero_dim_subset_separation (hZ_dim i) (hC i) (hD i) (hCD i)
  choose U V hUo hVo hUV hCU hDV hZUV using hex
  refine ⟨U, V, hUo, hVo, hUV, hCU, hDV, ?_⟩
  ext x
  simp only [mem_iInter, mem_compl_iff, mem_union, mem_empty_iff_false, iff_false, not_forall]
  have hx : x ∈ ⋃ i, Z i := hZ_cov.symm ▸ mem_univ x
  rw [mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, not_not.mpr (hZUV i hi)⟩



/-! ### Part 4: Rademacher, 1D Metric Derivative, and Vitali Covering -/

/-- For a vector `e : Fin n → ℝ`, coordinate `i₀ : Fin n` with `|e i₀| = 1`, and `ε > 0`,
define the linear map `T(u) = u i₀ • e + ε • (u - u i₀ • Pi.single i₀ 1)`.
Its matrix has column `i₀` equal to `e` and column `j ≠ i₀` equal to `ε • δ_j`,
so its determinant is `e i₀ * ε ^ (n - 1)`. -/
def boxLinearMap {n : ℕ} (e : Fin n → ℝ) (i₀ : Fin n) (ε : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (Matrix.of fun i j => if j = i₀ then e i else if i = j then ε else 0)

lemma boxLinearMap_apply {n : ℕ} (e : Fin n → ℝ) (i₀ : Fin n) (ε : ℝ) (u : Fin n → ℝ) :
    boxLinearMap e i₀ ε u =
      u i₀ • e + ε • (fun i => if i = i₀ then 0 else u i) := by
  ext i
  simp only [boxLinearMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte, mul_comm (e i) (u i₀)]
  congr 1
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hne, hne.symm]
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j hj hji
      have hj0 : j ≠ i₀ := Finset.ne_of_mem_erase hj
      simp [hj0, Ne.symm hji]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hnot

lemma det_boxLinearMap {n : ℕ} (e : Fin n → ℝ) (i₀ : Fin n) (ε : ℝ) :
    LinearMap.det (boxLinearMap e i₀ ε) = e i₀ * ε ^ (n - 1) := by
  rw [boxLinearMap, LinearMap.det_toLin']
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    congr 1
    have hcard : (Finset.univ.erase i₀ : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    simp [hne]
  · intro σ _ hσ1
    have hex : ∃ j : Fin n, j ≠ i₀ ∧ σ j ≠ j := by
      by_contra hall
      push Not at hall
      apply hσ1
      refine Equiv.ext fun j => ?_
      change σ j = j
      by_cases hj : j = i₀
      · subst hj
        by_contra hne
        have h1 : σ (σ j) = σ j := hall (σ j) hne
        exact hne (σ.injective h1)
      · exact hall j hj
    obtain ⟨j, hj0, hσj⟩ := hex
    have hprod0 : ∏ k : Fin n,
        (if k = i₀ then e (σ k) else if σ k = k then ε else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hj0, hσj]
    simp [hprod0]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- Upper bound for the directional metric derivative along a fixed direction `v` for a.e. `x`. -/
lemma ae_dir_metric_deriv_upper {n : ℕ} (L : ℝ≥0)
    (g : ℕ → (Fin n → ℝ) → ℝ) (hg : ∀ k, LipschitzWith L (g k))
    (v : Fin n → ℝ) :
    let dtilde (x z : Fin n → ℝ) : ℝ := ⨆ k : ℕ, |g k x - g k z|
    let mv (x : Fin n → ℝ) : ℝ := ⨆ k : ℕ, |lineDeriv ℝ (g k) x v|
    ∀ᵐ x : Fin n → ℝ ∂volume,
      ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ → dtilde (x + t • v) x ≤ (mv x + ε) * |t| := by
  intro dtilde mv
  have hd_bdd : ∀ x z, BddAbove (range fun k : ℕ => |g k x - g k z|) := by
    intro x z
    refine ⟨(L : ℝ) * ‖x - z‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa [Real.dist_eq, dist_eq_norm] using (hg k).dist_le_mul x z
  have hd_lip : ∀ x z, dtilde x z ≤ (L : ℝ) * ‖x - z‖ := by
    intro x z
    exact ciSup_le fun k => by simpa [Real.dist_eq, dist_eq_norm] using (hg k).dist_le_mul x z
  have hd_tri : ∀ x y z, dtilde x z ≤ dtilde x y + dtilde y z := by
    intro x y z
    refine ciSup_le fun k => ?_
    calc |g k x - g k z| ≤ |g k x - g k y| + |g k y - g k z| := abs_sub_le _ _ _
      _ ≤ dtilde x y + dtilde y z :=
        add_le_add (le_ciSup (hd_bdd x y) k) (le_ciSup (hd_bdd y z) k)
  have hd_symm : ∀ x z, dtilde x z = dtilde z x := by
    intro x z
    simp only [dtilde, abs_sub_comm]
  have hd_cont_t : ∀ x, Continuous (fun t : ℝ => dtilde (x + t • v) x) := by
    intro x
    refine Metric.continuous_iff.mpr fun t ε hε => ?_
    refine ⟨ε / ((L : ℝ) * ‖v‖ + 1), by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have h1 : dtilde (x + s • v) x - dtilde (x + t • v) x ≤ dtilde (x + s • v) (x + t • v) := by
      linarith [hd_tri (x + s • v) (x + t • v) x]
    have h2 : dtilde (x + t • v) x - dtilde (x + s • v) x ≤ dtilde (x + s • v) (x + t • v) := by
      rw [hd_symm (x + s • v) (x + t • v)]
      linarith [hd_tri (x + t • v) (x + s • v) x]
    have h3 : dtilde (x + s • v) (x + t • v) ≤ (L : ℝ) * ‖v‖ * |s - t| := by
      calc dtilde (x + s • v) (x + t • v)
          ≤ (L : ℝ) * ‖(x + s • v) - (x + t • v)‖ := hd_lip _ _
        _ = (L : ℝ) * ‖(s - t) • v‖ := by congr 2; module
        _ = (L : ℝ) * ‖v‖ * |s - t| := by rw [norm_smul, Real.norm_eq_abs]; ring
    have habs : |dtilde (x + s • v) x - dtilde (x + t • v) x| ≤ (L : ℝ) * ‖v‖ * |s - t| :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |dtilde (x + s • v) x - dtilde (x + t • v) x|
        ≤ (L : ℝ) * ‖v‖ * |s - t| := habs
      _ < ((L : ℝ) * ‖v‖ + 1) * (ε / ((L : ℝ) * ‖v‖ + 1)) := by
          have hnn : 0 ≤ (L : ℝ) * ‖v‖ := by positivity
          have hst : 0 ≤ |s - t| := abs_nonneg _
          nlinarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hd_cont_x : ∀ q : ℚ, Continuous (fun x : Fin n → ℝ => dtilde (x + (q : ℝ) • v) x) := by
    intro q
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    refine ⟨ε / (2 * (L : ℝ) + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hy
    have h1 : dtilde (y + (q : ℝ) • v) y - dtilde (x + (q : ℝ) • v) x ≤ 2 * (L : ℝ) * ‖y - x‖ := by
      have ha1 := hd_tri (y + (q : ℝ) • v) (x + (q : ℝ) • v) y
      have ha2 := hd_tri (x + (q : ℝ) • v) x y
      have hb : dtilde (y + (q : ℝ) • v) (x + (q : ℝ) • v) ≤ (L : ℝ) * ‖y - x‖ := by
        simpa [add_sub_add_right_eq_sub] using hd_lip (y + (q : ℝ) • v) (x + (q : ℝ) • v)
      have hc : dtilde x y ≤ (L : ℝ) * ‖y - x‖ := by
        rw [hd_symm]; exact hd_lip y x
      linarith
    have h2 : dtilde (x + (q : ℝ) • v) x - dtilde (y + (q : ℝ) • v) y ≤ 2 * (L : ℝ) * ‖y - x‖ := by
      have ha1 := hd_tri (x + (q : ℝ) • v) (y + (q : ℝ) • v) x
      have ha2 := hd_tri (y + (q : ℝ) • v) y x
      have hb : dtilde (x + (q : ℝ) • v) (y + (q : ℝ) • v) ≤ (L : ℝ) * ‖y - x‖ := by
        rw [hd_symm]; simpa [add_sub_add_right_eq_sub] using hd_lip (y + (q : ℝ) • v) (x + (q : ℝ) • v)
      have hc : dtilde y x ≤ (L : ℝ) * ‖y - x‖ := hd_lip y x
      linarith
    have habs : |dtilde (y + (q : ℝ) • v) y - dtilde (x + (q : ℝ) • v) x| ≤ 2 * (L : ℝ) * ‖y - x‖ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hnn : 0 ≤ 2 * (L : ℝ) := by positivity
    have hyn : 0 ≤ ‖y - x‖ := norm_nonneg _
    have hmul : (2 * (L : ℝ) + 1) * (ε / (2 * (L : ℝ) + 1)) = ε :=
      mul_div_cancel₀ ε (by positivity)
    nlinarith
  have hmv_bdd : ∀ x, BddAbove (range fun k : ℕ => |lineDeriv ℝ (g k) x v|) := by
    intro x
    refine ⟨(L : ℝ) * ‖v‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa [Real.norm_eq_abs] using norm_lineDeriv_le_of_lipschitz ℝ (hg k)
  have hmv_le : ∀ x, mv x ≤ (L : ℝ) * ‖v‖ := fun x =>
    ciSup_le fun k => by simpa [Real.norm_eq_abs] using norm_lineDeriv_le_of_lipschitz ℝ (hg k)
  have hmv_nonneg : ∀ x, 0 ≤ mv x := fun x =>
    le_trans (abs_nonneg _) (le_ciSup (hmv_bdd x) 0)
  have hmv_meas : Measurable mv := by
    refine Measurable.iSup fun k => ?_
    exact (measurable_lineDeriv (hg k).continuous).norm
  let S : Set (Fin n → ℝ) :=
    ⋂ r : ℕ, ⋃ N : ℕ, ⋂ (q : ℚ) (_ : |(q : ℝ)| < 1 / ((N + 1 : ℕ) : ℝ)),
      {x | dtilde (x + (q : ℝ) • v) x ≤ (mv x + 1 / ((r + 1 : ℕ) : ℝ)) * |(q : ℝ)|}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iInter fun r => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (hd_cont_x q).measurable
      ((hmv_meas.add measurable_const).mul measurable_const)
  have hS_sub : ∀ x ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ → dtilde (x + t • v) x ≤ (mv x + ε) * |t| := by
    intro x hxS ε hε
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    have hx_r := mem_iInter.mp hxS r
    rw [mem_iUnion] at hx_r
    obtain ⟨N, hxN⟩ := hx_r
    refine ⟨1 / ((N + 1 : ℕ) : ℝ), by positivity, fun t ht => ?_⟩
    have hrat : ∀ q : ℚ, |(q : ℝ)| < 1 / ((N + 1 : ℕ) : ℝ) →
        dtilde (x + (q : ℝ) • v) x ≤ (mv x + 1 / ((r + 1 : ℕ) : ℝ)) * |(q : ℝ)| := by
      intro q hq
      exact mem_iInter.mp (mem_iInter.mp hxN q) hq
    have hclosed : IsClosed {s : ℝ | dtilde (x + s • v) x ≤ (mv x + 1 / ((r + 1 : ℕ) : ℝ)) * |s|} :=
      isClosed_le (hd_cont_t x) (continuous_const.mul continuous_abs)
    have ht_cl : t ∈ closure ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | |(q : ℝ)| < 1 / ((N + 1 : ℕ) : ℝ)}) := by
      rw [Metric.mem_closure_iff]
      intro η hη
      set δ := 1 / ((N + 1 : ℕ) : ℝ)
      have hlo : max (-δ) (t - η) < min δ (t + η) := by
        have hlt1 : -δ < t := (abs_lt.mp ht).1
        have hlt2 : t < δ := (abs_lt.mp ht).2
        simp only [lt_min_iff, max_lt_iff]
        constructor <;> constructor <;> linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
      refine ⟨(q : ℝ), ⟨q, ?_, rfl⟩, ?_⟩
      · rw [mem_ofPred_eq, abs_lt]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hq1, lt_of_lt_of_le hq2 (min_le_left _ _)⟩
      · rw [Real.dist_eq, abs_sub_comm, abs_lt]
        exact ⟨by linarith [le_max_right (-δ) (t - η)], by linarith [min_le_right δ (t + η)]⟩
    have ht_le : dtilde (x + t • v) x ≤ (mv x + 1 / ((r + 1 : ℕ) : ℝ)) * |t| := by
      have hsub_cl : ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | |(q : ℝ)| < 1 / ((N + 1 : ℕ) : ℝ)}) ⊆
          {s : ℝ | dtilde (x + s • v) x ≤ (mv x + 1 / ((r + 1 : ℕ) : ℝ)) * |s|} := by
        rintro _ ⟨q, hq, rfl⟩
        exact hrat q hq
      exact closure_minimal hsub_cl hclosed ht_cl
    calc dtilde (x + t • v) x
        ≤ (mv x + 1 / ((r + 1 : ℕ) : ℝ)) * |t| := ht_le
      _ ≤ (mv x + ε) * |t| := by
          gcongr
          simpa [Nat.cast_add, Nat.cast_one] using hr.le
  suffices haeS : ∀ᵐ x : Fin n → ℝ ∂volume, x ∈ S by
    filter_upwards [haeS] with x hx
    exact hS_sub x hx
  let Lmap : ℝ →ₗ[ℝ] (Fin n → ℝ) := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).toLinearMap
  refine MeasureTheory.ae_mem_of_ae_add_linearMap_mem Lmap volume volume hS_meas ?_
  intro p
  let f_mv : ℝ → ℝ := fun s => mv (p + s • v)
  have hf_mv_meas : Measurable f_mv :=
    hmv_meas.comp (measurable_const.add (measurable_id.smul_const v))
  have hf_mv_loc : LocallyIntegrable f_mv volume := by
    refine (memLp_top_of_bound hf_mv_meas.aestronglyMeasurable ((L : ℝ) * ‖v‖) ?_).locallyIntegrable le_top
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (hmv_nonneg _)]
    exact hmv_le _
  have hf_mv_int : ∀ a b : ℝ, IntervalIntegrable f_mv volume a b := fun a b =>
    intervalIntegrable_iff.mpr
      ((hf_mv_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hd_le_int : ∀ (a b : ℝ), a ≤ b → dtilde (p + b • v) (p + a • v) ≤ ∫ s in a..b, f_mv s := by
    intro a b hab
    refine ciSup_le fun k => ?_
    let φ : ℝ → ℝ := fun s => g k (p + s • v)
    have hφ_lip : LipschitzWith (L * ‖v‖₊) φ := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      calc dist (g k (p + s • v)) (g k (p + t • v))
          ≤ (L : ℝ) * dist (p + s • v) (p + t • v) := (hg k).dist_le_mul _ _
        _ = (L : ℝ) * ‖(s - t) • v‖ := by
            rw [dist_eq_norm]; congr 2; module
        _ = ((L * ‖v‖₊ : ℝ≥0) : ℝ) * dist s t := by
            rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq, NNReal.coe_mul, coe_nnnorm]; ring
    have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
      hφ_lip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hftc : ∫ s in a..b, deriv φ s = φ b - φ a := hφ_ac.integral_deriv_eq_sub
    have hderiv_le : ∀ᵐ s ∂volume, s ∈ Icc a b → |deriv φ s| ≤ f_mv s := by
      have hae_diff : ∀ᵐ s ∂volume, DifferentiableAt ℝ φ s := hφ_lip.ae_differentiableAt_real
      filter_upwards [hae_diff] with s hs _
      have hld : lineDeriv ℝ (g k) (p + s • v) v = deriv φ s := by
        have hcomp : HasLineDerivAt ℝ (g k) (deriv φ s) (p + s • v) v := by
          rw [HasLineDerivAt]
          have h1 : HasDerivAt (fun t : ℝ => s + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add s
          have hs' : HasDerivAt φ (deriv φ s) (s + 0) := by simpa using hs.hasDerivAt
          have h2 : HasDerivAt (fun t : ℝ => φ (s + t)) (deriv φ s * 1) 0 := hs'.comp 0 h1
          have hfun : (fun t : ℝ => g k (p + s • v + t • v)) = (fun t : ℝ => φ (s + t)) := by
            funext t; simp only [φ, add_smul, add_assoc]
          rw [hfun]
          simpa only [mul_one] using h2
        exact hcomp.lineDeriv
      rw [← hld]
      exact le_ciSup (hmv_bdd (p + s • v)) k
    have hnorm_le : |∫ s in a..b, deriv φ s| ≤ ∫ s in a..b, |deriv φ s| := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun s => deriv φ s) hab
      simpa only [Real.norm_eq_abs] using h1
    have hint_le : ∫ s in a..b, |deriv φ s| ≤ ∫ s in a..b, f_mv s := by
      refine intervalIntegral.integral_mono_ae_restrict hab
        (by simpa only [Real.norm_eq_abs] using hφ_ac.intervalIntegrable_deriv.norm)
        (hf_mv_int a b) ?_
      exact (ae_restrict_iff' measurableSet_Icc).mpr hderiv_le
    rw [← hftc]
    exact hnorm_le.trans hint_le
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf_mv_loc] with t ht
  have hderiv : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f_mv s) (f_mv t) t := ht 0
  have hslope := hderiv.tendsto_slope_zero
  simp only [S, mem_iInter, mem_iUnion, mem_ofPred_eq]
  intro r
  have hε : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
  have hev := Metric.tendsto_nhds.mp hslope (1 / ((r + 1 : ℕ) : ℝ)) hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun q hq => ?_⟩
  rcases eq_or_ne (q : ℝ) 0 with hq0 | hqne
  · simp [hq0, dtilde]
  · have hq_lt : |(q : ℝ)| < δ := lt_trans hq (by simpa [Nat.cast_add, Nat.cast_one] using hN)
    have hdist_slope := hball (y := (q : ℝ)) (by rwa [Real.dist_eq, sub_zero]) hqne
    rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div] at hdist_slope
    have hsub_int : (∫ s in (0 : ℝ)..(t + (q : ℝ)), f_mv s) - (∫ s in (0 : ℝ)..t, f_mv s) =
        ∫ s in t..(t + (q : ℝ)), f_mv s :=
      intervalIntegral.integral_interval_sub_left (hf_mv_int _ _) (hf_mv_int _ _)
    rw [hsub_int] at hdist_slope
    have hpt : (p + Lmap t) + (q : ℝ) • v = p + (t + (q : ℝ)) • v := by
      simp [Lmap, add_smul, add_assoc]
    have hpt0 : p + Lmap t = p + t • v := by simp [Lmap]
    rw [hpt, hpt0]
    rcases lt_or_gt_of_ne hqne with hq_neg | hq_pos
    · have hd_le : dtilde (p + (t + (q : ℝ)) • v) (p + t • v) ≤ ∫ s in (t + (q : ℝ))..t, f_mv s := by
        rw [hd_symm]; exact hd_le_int (t + (q : ℝ)) t (by linarith)
      have hflip : ∫ s in (t + (q : ℝ))..t, f_mv s = -(∫ s in t..(t + (q : ℝ)), f_mv s) :=
        intervalIntegral.integral_symm t (t + (q : ℝ))
      have hupper : (∫ s in t..(t + (q : ℝ)), f_mv s) / (q : ℝ) ≤
          f_mv t + 1 / ((r + 1 : ℕ) : ℝ) := by
        linarith [(abs_lt.mp hdist_slope).2]
      have hneg_abs : |(q : ℝ)| = -(q : ℝ) := abs_of_neg hq_neg
      have hmul : ∫ s in (t + (q : ℝ))..t, f_mv s ≤ (f_mv t + 1 / ((r + 1 : ℕ) : ℝ)) * |(q : ℝ)| := by
        rw [hflip, hneg_abs]
        have h1 := mul_le_mul_of_nonpos_right hupper hq_neg.le
        rw [div_mul_cancel₀ _ hqne] at h1
        linarith
      exact hd_le.trans hmul
    · have hd_le : dtilde (p + (t + (q : ℝ)) • v) (p + t • v) ≤ ∫ s in t..(t + (q : ℝ)), f_mv s :=
        hd_le_int t (t + (q : ℝ)) (by linarith)
      have hupper : (∫ s in t..(t + (q : ℝ)), f_mv s) / (q : ℝ) ≤
          f_mv t + 1 / ((r + 1 : ℕ) : ℝ) := by
        linarith [(abs_lt.mp hdist_slope).2]
      have hpos_abs : |(q : ℝ)| = (q : ℝ) := abs_of_pos hq_pos
      have hmul : ∫ s in t..(t + (q : ℝ)), f_mv s ≤ (f_mv t + 1 / ((r + 1 : ℕ) : ℝ)) * |(q : ℝ)| := by
        rw [hpos_abs]
        have h1 := mul_le_mul_of_nonneg_right hupper hq_pos.le
        rwa [div_mul_cancel₀ _ hqne] at h1
      exact hd_le.trans hmul

/-- Linear algebra helper: if a family `L : ℕ → (Fin n → ℝ) →L[ℝ] ℝ` separates all nonzero
vectors in `W ≤ Fin n → ℝ` with `finrank ℝ W ≤ m`, then `m` of them already do. -/
lemma exists_fin_injective_of_pointwise_nonzero {n : ℕ}
    (L : ℕ → (Fin n → ℝ) →L[ℝ] ℝ)
    (hsep : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ k : ℕ, L k v ≠ 0) :
    ∀ (m : ℕ) (W : Submodule ℝ (Fin n → ℝ)), Module.finrank ℝ W ≤ m →
      ∃ idx : Fin m → ℕ, ∀ v ∈ W, (∀ i : Fin m, L (idx i) v = 0) → v = 0 := by
  intro m
  induction m with
  | zero =>
    intro W hW
    refine ⟨Fin.elim0, fun v hv _ => ?_⟩
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    rw [hbot] at hv
    exact hv
  | succ k ih =>
    intro W hW
    by_cases hbot : W = ⊥
    · refine ⟨fun _ => 0, fun v hv _ => ?_⟩
      rw [hbot] at hv; exact hv
    · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨k₀, hk₀⟩ := hsep w hw0
      let W' : Submodule ℝ (Fin n → ℝ) := W ⊓ LinearMap.ker (L k₀).toLinearMap
      have hlt : W' < W := by
        refine lt_of_le_of_ne inf_le_left fun hEq => ?_
        have hw' : w ∈ W' := hEq.symm ▸ hwW
        exact hk₀ hw'.2
      have hfr : Module.finrank ℝ W' ≤ k := by
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      obtain ⟨idx', hidx'⟩ := ih W' hfr
      refine ⟨Fin.cons k₀ idx', fun v hvW hv0 => ?_⟩
      have hv_k0 : L k₀ v = 0 := by simpa using hv0 0
      have hvW' : v ∈ W' := ⟨hvW, hv_k0⟩
      exact hidx' v hvW' fun i => by simpa using hv0 i.succ

/-- Vitali covering zero-measure lemma: for `n ≥ 1`, if `Ω ⊆ Fin n → ℝ` is open, `f : Ω → X`
is `L`-Lipschitz and surjective, and `0 < μH[n] univ`, then there exists `x₀ ∈ Ω` and a dense
sequence `y : ℕ → X` and `n` indices `idx : Fin n → ℕ` such that the coordinate map
`x ↦ (dist (f x) (y (idx i)))_i` has invertible Fréchet derivative at `x₀`. -/
theorem exists_invertible_dist_fderiv {n : ℕ} (hn : 1 ≤ n)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {f : Ω → X} {L : ℝ≥0} (hf : LipschitzWith L f) (hsurj : Function.Surjective f)
    (hpos : 0 < μH[(n : ℝ)] (Set.univ : Set X)) :
    ∃ (x₀ : Fin n → ℝ) (_ : x₀ ∈ Ω) (y : Fin n → X)
      (G : (Fin n → ℝ) → (Fin n → ℝ)) (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
      (∀ x (hx : x ∈ Ω) (i : Fin n), G x i = dist (f ⟨x, hx⟩) (y i)) ∧
      HasFDerivAt G A.toContinuousLinearMap x₀ := by
  classical
  have hXne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : μH[(n : ℝ)] (Set.univ : Set X) = 0 := by
      rw [Set.univ_eq_empty_iff.mpr hemp, measure_empty]
    exact hpos.ne' h0
  have : Nonempty X := hXne
  have hXsep : SeparableSpace X :=
    TopologicalSpace.isSeparable_univ_iff.mp
      (hsurj.range_eq ▸ Set.image_univ (f := f) ▸
        (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance).image hf.continuous)
  obtain ⟨yseq, hyseq_dense⟩ := TopologicalSpace.exists_dense_seq X
  -- Step 2: For each `k : ℕ`, extend `x ↦ dist (f x) (yseq k)` from `Ω` to a globally `L`-Lipschitz
  -- function `g k : (Fin n → ℝ) → ℝ`.
  have hex_g : ∀ k : ℕ, ∃ gk : (Fin n → ℝ) → ℝ,
      LipschitzWith L gk ∧ ∀ x (hx : x ∈ Ω), gk x = dist (f ⟨x, hx⟩) (yseq k) := by
    intro k
    let g0 : (Fin n → ℝ) → ℝ := fun x => if h : x ∈ Ω then dist (f ⟨x, h⟩) (yseq k) else 0
    have hg0 : LipschitzOnWith L g0 Ω := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
      simp only [g0, hx, hz, ↓reduceDIte, Real.dist_eq]
      calc |dist (f ⟨x, hx⟩) (yseq k) - dist (f ⟨z, hz⟩) (yseq k)|
          ≤ dist (f ⟨x, hx⟩) (f ⟨z, hz⟩) := abs_dist_sub_le _ _ _
        _ ≤ (L : ℝ) * dist (⟨x, hx⟩ : Ω) (⟨z, hz⟩ : Ω) := hf.dist_le_mul _ _
        _ = (L : ℝ) * dist x z := rfl
    obtain ⟨gk, hgk_lip, hgk_eq⟩ := hg0.extend_real
    refine ⟨gk, hgk_lip, fun x hx => ?_⟩
    have := (hgk_eq hx).symm
    simpa [g0, hx] using this
  choose g hg_lip hg_eq using hex_g
  -- `dtilde x z := ⨆ k, |g k x - g k z|` equals `dist (f x) (f z)` on `Ω × Ω`
  let dtilde (x z : Fin n → ℝ) : ℝ := ⨆ k : ℕ, |g k x - g k z|
  have hd_bdd : ∀ x z, BddAbove (range fun k : ℕ => |g k x - g k z|) := by
    intro x z
    refine ⟨(L : ℝ) * ‖x - z‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa [Real.dist_eq, dist_eq_norm] using (hg_lip k).dist_le_mul x z
  have hd_lip : ∀ x z, dtilde x z ≤ (L : ℝ) * ‖x - z‖ := fun x z =>
    ciSup_le fun k => by simpa [Real.dist_eq, dist_eq_norm] using (hg_lip k).dist_le_mul x z
  have hd_tri : ∀ x y z, dtilde x z ≤ dtilde x y + dtilde y z := by
    intro x y z
    refine ciSup_le fun k => ?_
    calc |g k x - g k z| ≤ |g k x - g k y| + |g k y - g k z| := abs_sub_le _ _ _
      _ ≤ dtilde x y + dtilde y z :=
        add_le_add (le_ciSup (hd_bdd x y) k) (le_ciSup (hd_bdd y z) k)
  have hd_eq_dist : ∀ x (hx : x ∈ Ω) z (hz : z ∈ Ω), dtilde x z = dist (f ⟨x, hx⟩) (f ⟨z, hz⟩) := by
    intro x hx z hz
    apply le_antisymm
    · refine ciSup_le fun k => ?_
      rw [hg_eq k x hx, hg_eq k z hz]
      exact abs_dist_sub_le _ _ _
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
        Metric.mem_closure_iff.mp (hyseq_dense (f ⟨z, hz⟩)) (ε / 2) (by linarith)
      have h1 : dist (f ⟨x, hx⟩) (f ⟨z, hz⟩) - ε ≤ |g k x - g k z| := by
        rw [hg_eq k x hx, hg_eq k z hz]
        have htri : dist (f ⟨x, hx⟩) (f ⟨z, hz⟩) ≤ dist (f ⟨x, hx⟩) (yseq k) + dist (yseq k) (f ⟨z, hz⟩) :=
          dist_triangle _ _ _
        have hdist_sym : dist (yseq k) (f ⟨z, hz⟩) = dist (f ⟨z, hz⟩) (yseq k) := dist_comm _ _
        have hle := le_abs_self (dist (f ⟨x, hx⟩) (yseq k) - dist (f ⟨z, hz⟩) (yseq k))
        linarith
      linarith [le_ciSup (hd_bdd x z) k]
  -- Step 3: Collect the full-measure set `E ⊆ Fin n → ℝ` where:
  -- (a) every `g k` is Fréchet differentiable at `x`,
  -- (b) for every `v` in a countable dense subset `D` of `sphere 0 1`, the directional metric
  --     derivative upper bound holds at `x`.
  have hae_diff : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ k : ℕ, DifferentiableAt ℝ (g k) x :=
    ae_all_iff.mpr fun k => (hg_lip k).ae_differentiableAt
  -- Countable dense subset `D` of `sphere (0 : Fin n → ℝ) 1`
  have hsphere_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    simp [Finset.sup_const (Finset.univ_nonempty (α := Fin n))]
  have : Nonempty ↥(Metric.sphere (0 : Fin n → ℝ) 1) := hsphere_ne.to_subtype
  obtain ⟨Dseq, hD_dense⟩ := TopologicalSpace.exists_dense_seq ↥(Metric.sphere (0 : Fin n → ℝ) 1)
  have hae_dir : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ j : ℕ,
      ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        dtilde (x + t • (Dseq j).1) x ≤
          ((⨆ k : ℕ, |lineDeriv ℝ (g k) x (Dseq j).1|) + ε) * |t| :=
    ae_all_iff.mpr fun j => ae_dir_metric_deriv_upper L g hg_lip (Dseq j).1
  -- Define `Nx x v := ⨆ k, |fderiv ℝ (g k) x v|`
  let Nx (x v : Fin n → ℝ) : ℝ := ⨆ k : ℕ, |fderiv ℝ (g k) x v|
  have hNx_bdd : ∀ x v, BddAbove (range fun k : ℕ => |fderiv ℝ (g k) x v|) := by
    intro x v
    refine ⟨(L : ℝ) * ‖v‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : ‖fderiv ℝ (g k) x‖ ≤ (L : ℝ) := by
      by_cases hd : DifferentiableAt ℝ (g k) x
      · exact ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg L) fun w => by
          have := norm_lineDeriv_le_of_lipschitz ℝ (hg_lip k) (x₀ := x) (v := w)
          rwa [hd.lineDeriv_eq_fderiv] at this
      · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
        exact NNReal.coe_nonneg L
    calc |fderiv ℝ (g k) x v| = ‖fderiv ℝ (g k) x v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (g k) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L : ℝ) * ‖v‖ := by gcongr
  have hNx_le : ∀ x v, Nx x v ≤ (L : ℝ) * ‖v‖ := by
    intro x v
    refine ciSup_le fun k => ?_
    have h1 : ‖fderiv ℝ (g k) x‖ ≤ (L : ℝ) := by
      by_cases hd : DifferentiableAt ℝ (g k) x
      · exact ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg L) fun w => by
          have := norm_lineDeriv_le_of_lipschitz ℝ (hg_lip k) (x₀ := x) (v := w)
          rwa [hd.lineDeriv_eq_fderiv] at this
      · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
        exact NNReal.coe_nonneg L
    calc |fderiv ℝ (g k) x v| = ‖fderiv ℝ (g k) x v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (g k) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L : ℝ) * ‖v‖ := by gcongr
  have hNx_add : ∀ x u w, Nx x (u + w) ≤ Nx x u + Nx x w := by
    intro x u w
    refine ciSup_le fun k => ?_
    calc |fderiv ℝ (g k) x (u + w)| = |fderiv ℝ (g k) x u + fderiv ℝ (g k) x w| := by rw [map_add]
      _ ≤ |fderiv ℝ (g k) x u| + |fderiv ℝ (g k) x w| := abs_add_le _ _
      _ ≤ Nx x u + Nx x w := add_le_add (le_ciSup (hNx_bdd x u) k) (le_ciSup (hNx_bdd x w) k)
  have hNx_smul : ∀ x (c : ℝ) u, Nx x (c • u) = |c| * Nx x u := by
    intro x c u
    rcases eq_or_ne c 0 with rfl | hc
    · simp [Nx]
    · apply le_antisymm
      · refine ciSup_le fun k => ?_
        rw [map_smul, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (le_ciSup (hNx_bdd x u) k) (abs_nonneg c)
      · rw [← le_div_iff₀' (abs_pos.mpr hc)]
        refine ciSup_le fun k => ?_
        rw [le_div_iff₀' (abs_pos.mpr hc)]
        have h1 : |c| * |fderiv ℝ (g k) x u| = |fderiv ℝ (g k) x (c • u)| := by
          rw [map_smul, smul_eq_mul, abs_mul]
        rw [h1]
        exact le_ciSup (hNx_bdd x (c • u)) k
  -- Combine into the full-measure good set `Good`:
  let Good : Set (Fin n → ℝ) :=
    {x | (∀ k, DifferentiableAt ℝ (g k) x) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ u : Fin n → ℝ, ‖u‖ < δ → dtilde (x + u) x ≤ Nx x u + ε * ‖u‖}
  have hae_good : ∀ᵐ x : Fin n → ℝ ∂volume, x ∈ Good := by
    filter_upwards [hae_diff, hae_dir] with x hdiff hdir
    refine ⟨hdiff, fun ε hε => ?_⟩
    set η := ε / (2 * (L : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    -- Cover the compact unit sphere by finitely many η-balls around points of `Dseq`
    have hcov : Metric.sphere (0 : Fin n → ℝ) 1 ⊆ ⋃ j : ℕ, Metric.ball (Dseq j).1 η := by
      intro w hw
      have hw_cl : (⟨w, hw⟩ : Metric.sphere (0 : Fin n → ℝ) 1) ∈ closure (range Dseq) :=
        hD_dense ⟨w, hw⟩
      rw [Metric.mem_closure_iff] at hw_cl
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hw_cl η hη_pos
      rw [Subtype.dist_eq] at hj
      exact mem_iUnion.mpr ⟨j, by simpa [Metric.mem_ball, dist_comm] using hj⟩
    obtain ⟨F, hF_cov⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).elim_finite_subcover
      (fun j => Metric.ball (Dseq j).1 η) (fun _ => Metric.isOpen_ball) hcov
    -- For each `j ∈ F`, pick `δ_j > 0` from `hdir j η hη_pos`
    have hδj : ∀ j ∈ F, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        dtilde (x + t • (Dseq j).1) x ≤ (Nx x (Dseq j).1 + η) * |t| := by
      intro j _
      obtain ⟨δ, hδ, h⟩ := hdir j η hη_pos
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have heq : (⨆ k : ℕ, |lineDeriv ℝ (g k) x (Dseq j).1|) = Nx x (Dseq j).1 := by
        congr 1; ext k
        rw [(hdiff k).lineDeriv_eq_fderiv]
      rw [← heq]
      exact h t ht
    choose δfun hδ_pos hδ_le using hδj
    -- Take `δ = min` over `F` (or `1` if `F = ∅`)
    let δ : ℝ := if hF : F.Nonempty then F.inf' hF (fun j => if hj : j ∈ F then δfun j hj else 1) else 1
    have hδ_gt : 0 < δ := by
      dsimp only [δ]
      split_ifs with hF
      · rw [Finset.lt_inf'_iff]
        intro j hj
        simp only [hj, ↓reduceDIte]
        exact hδ_pos j hj
      · norm_num
    refine ⟨δ, hδ_gt, fun u hu => ?_⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [dtilde, Nx]
    · set ρ := ‖u‖
      have hρ_pos : 0 < ρ := norm_pos_iff.mpr hu0
      set w := ρ⁻¹ • u
      have hw_sph : w ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hρ_pos, inv_mul_cancel₀ hρ_pos.ne']
      have hu_eq : u = ρ • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hρ_pos.ne']
      have hw_in := hF_cov hw_sph
      rw [mem_iUnion₂] at hw_in
      obtain ⟨j, hjF, hjball⟩ := hw_in
      have hdist_w : ‖w - (Dseq j).1‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hjball
      have hρ_lt : |ρ| < δfun j hjF := by
        rw [abs_of_pos hρ_pos]
        have hFne : F.Nonempty := ⟨j, hjF⟩
        have hle_inf : δ ≤ δfun j hjF := by
          dsimp only [δ]
          rw [dif_pos hFne]
          have := Finset.inf'_le (f := fun j => if hj : j ∈ F then δfun j hj else 1) hjF
          simpa only [hjF, ↓reduceDIte] using this
        exact lt_of_lt_of_le hu hle_inf
      have h1 : dtilde (x + ρ • (Dseq j).1) x ≤ (Nx x (Dseq j).1 + η) * ρ := by
        simpa [abs_of_pos hρ_pos] using hδ_le j hjF ρ hρ_lt
      have h2 : dtilde (x + u) (x + ρ • (Dseq j).1) ≤ (L : ℝ) * η * ρ := by
        calc dtilde (x + u) (x + ρ • (Dseq j).1)
            ≤ (L : ℝ) * ‖(x + u) - (x + ρ • (Dseq j).1)‖ := hd_lip _ _
          _ = (L : ℝ) * ‖ρ • (w - (Dseq j).1)‖ := by
              rw [hu_eq]; congr 2; module
          _ = (L : ℝ) * ρ * ‖w - (Dseq j).1‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; ring
          _ ≤ (L : ℝ) * ρ * η := by gcongr
          _ = (L : ℝ) * η * ρ := by ring
      have h3 : Nx x (Dseq j).1 ≤ Nx x w + (L : ℝ) * η := by
        calc Nx x (Dseq j).1 = Nx x (w + ((Dseq j).1 - w)) := by congr 1; abel
          _ ≤ Nx x w + Nx x ((Dseq j).1 - w) := hNx_add x w _
          _ ≤ Nx x w + (L : ℝ) * ‖(Dseq j).1 - w‖ := by gcongr; exact hNx_le x _
          _ = Nx x w + (L : ℝ) * ‖w - (Dseq j).1‖ := by rw [norm_sub_rev]
          _ ≤ Nx x w + (L : ℝ) * η := by gcongr
      have hNx_u : Nx x u = ρ * Nx x w := by
        rw [hu_eq, hNx_smul, abs_of_pos hρ_pos]
      have htri := hd_tri (x + u) (x + ρ • (Dseq j).1) x
      have hη_eq : (2 * (L : ℝ) + 1) * η = ε := mul_div_cancel₀ ε (by positivity)
      nlinarith
  -- Step 4: Case split! Show there MUST exist `x₀ ∈ Good ∩ Ω` where `∀ v ≠ 0, ∃ k, fderiv ℝ (g k) x₀ v ≠ 0`.
  have hex_nondeg : ∃ x₀ ∈ Good ∩ Ω, ∀ v : Fin n → ℝ, v ≠ 0 → ∃ k : ℕ, fderiv ℝ (g k) x₀ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hnull_bad : volume (Ω \ Good) = 0 :=
      measure_mono_null (sdiff_subset_compl Ω Good) (ae_iff.mp hae_good)
    -- Cover `Ω ∩ Good` by countably many bounded balls `ball 0 R` (`R : ℕ`),
    -- and show `μH[n] (f '' (Subtype.val ⁻¹' (Good ∩ Ω ∩ ball 0 R))) = 0` for each `R`.
    have hzero_ball : ∀ R : ℕ, μH[(n : ℝ)] (f '' {z : Ω | z.1 ∈ Good ∩ Metric.ball 0 R}) = 0 := by
      intro R
      set ER : Set (Fin n → ℝ) := Good ∩ Ω ∩ Metric.ball 0 R
      -- Show `μH[n] (f '' {z : Ω | z.1 ∈ Good ∩ ball 0 R}) ≤ C * ε` for EVERY `ε ∈ (0, 1)`!
      suffices hle_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
          μH[(n : ℝ)] (f '' {z : Ω | z.1 ∈ Good ∩ Metric.ball 0 R}) ≤
            ENNReal.ofReal ((10 * ((L : ℝ) + 1)) ^ n * ε) *
              (volume (Metric.ball (0 : Fin n → ℝ) R) + 1) by
        apply le_antisymm _ zero_le
        refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
        rw [zero_add]
        have hV_ne_top : volume (Metric.ball (0 : Fin n → ℝ) R) + 1 ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨measure_ball_lt_top.ne, ENNReal.one_ne_top⟩
        set V := (volume (Metric.ball (0 : Fin n → ℝ) R) + 1).toReal
        set C := (10 * ((L : ℝ) + 1)) ^ n
        have hC_pos : 0 < C := by positivity
        have hV_pos : 0 < V := by
          have h1 : (1 : ℝ≥0∞) ≤ volume (Metric.ball (0 : Fin n → ℝ) R) + 1 := le_add_self
          have h2 : (1 : ℝ) ≤ V := by simpa using ENNReal.toReal_mono hV_ne_top h1
          linarith
        set ε := min (1 / 2) ((η : ℝ) / (2 * C * V))
        have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
        have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        calc μH[(n : ℝ)] (f '' {z : Ω | z.1 ∈ Good ∩ Metric.ball 0 R})
            ≤ ENNReal.ofReal (C * ε) * (volume (Metric.ball (0 : Fin n → ℝ) R) + 1) :=
              hle_eps ε hε_pos hε_lt1
          _ = ENNReal.ofReal (C * ε * V) := by
              rw [← ENNReal.ofReal_toReal hV_ne_top, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (η : ℝ) := by
              apply ENNReal.ofReal_le_ofReal
              have hε_le : ε ≤ (η : ℝ) / (2 * C * V) := min_le_right _ _
              have hmul : C * ε * V ≤ (η : ℝ) / 2 := by
                have h1 : C * ε * V ≤ C * ((η : ℝ) / (2 * C * V)) * V := by gcongr
                have h2 : C * ((η : ℝ) / (2 * C * V)) * V = (η : ℝ) / 2 := by
                  field_simp [hC_pos.ne', hV_pos.ne']
                linarith
              linarith [NNReal.coe_nonneg η]
          _ = (η : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      -- Prove the bound for a fixed `ε ∈ (0, 1)`!
      intro ε hε0 hε1
      -- Cover the compact unit sphere by finitely many `ε`-balls centered at `e 0, ..., e (M - 1)`
      have hcov_sph : Metric.sphere (0 : Fin n → ℝ) 1 ⊆
          ⋃ e ∈ Metric.sphere (0 : Fin n → ℝ) 1, Metric.ball e ε := fun e he =>
        mem_biUnion he (Metric.mem_ball_self hε0)
      obtain ⟨F_sph_set, hF_sub_set, hF_fin, hF_cov_set⟩ :=
        (isCompact_sphere (0 : Fin n → ℝ) 1).elim_finite_subcover_image
          (fun e _ => Metric.isOpen_ball) hcov_sph
      let F_sph : Finset (Fin n → ℝ) := hF_fin.toFinset
      have hF_sub : ∀ e ∈ F_sph, e ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun e he =>
        hF_sub_set (hF_fin.mem_toFinset.mp he)
      have hF_cov : Metric.sphere (0 : Fin n → ℝ) 1 ⊆ ⋃ e ∈ F_sph, Metric.ball e ε := by
        intro w hw
        have := hF_cov_set hw
        rw [mem_iUnion₂] at this ⊢
        obtain ⟨e, he, hwb⟩ := this
        exact ⟨e, hF_fin.mem_toFinset.mpr he, hwb⟩
      -- Enumerate `F_sph` as `e : Fin M → (Fin n → ℝ)`
      let M := F_sph.card
      have hM_pos : 0 < M := by
        rw [Finset.card_pos]
        obtain ⟨w, hw⟩ := hsphere_ne
        have := hF_cov hw
        rw [mem_iUnion₂] at this
        obtain ⟨e₀, he₀, _⟩ := this
        exact ⟨e₀, he₀⟩
      let eEquiv : Fin M ≃ F_sph := (Fintype.equivFinOfCardEq (Fintype.card_coe F_sph)).symm
      let eVec : Fin M → (Fin n → ℝ) := fun j => (eEquiv j).1
      have heVec_sph : ∀ j : Fin M, eVec j ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun j =>
        hF_sub _ (eEquiv j).2
      -- Measurable partition `B_meas : Fin M → Set (Fin n → ℝ)` of `Ω ∩ ball 0 R` covering `ER`!
      let A_meas : Fin M → Set (Fin n → ℝ) := fun j =>
        Ω ∩ Metric.ball 0 R ∩ ⋂ k : ℕ, {x | |lineDeriv ℝ (g k) x (eVec j)| ≤ (L : ℝ) * ε}
      have hA_meas : ∀ j : Fin M, MeasurableSet (A_meas j) := fun j =>
        (hΩ.measurableSet.inter Metric.isOpen_ball.measurableSet).inter
          (MeasurableSet.iInter fun k =>
            measurableSet_le (measurable_lineDeriv (hg_lip k).continuous).norm measurable_const)
      let B_meas : Fin M → Set (Fin n → ℝ) := fun j =>
        A_meas j \ ⋃ (i : Fin M) (_ : i.val < j.val), A_meas i
      have hB_meas : ∀ j : Fin M, MeasurableSet (B_meas j) := fun j =>
        (hA_meas j).diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA_meas i)
      have hB_disj : Pairwise (Function.onFun Disjoint B_meas) := by
        intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
        · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
      have hB_sub_ball : ∀ j : Fin M, B_meas j ⊆ Metric.ball 0 R := fun j x hx => hx.1.1.2
      have hER_cov : ER ⊆ ⋃ j : Fin M, B_meas j := by
        intro x ⟨⟨hxGood, hxΩ⟩, hxR⟩
        obtain ⟨v, hv0, hvk⟩ := hall x ⟨hxGood, hxΩ⟩
        set w := ‖v‖⁻¹ • v
        have hw_sph : w ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hv0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
        have hw_cov := hF_cov hw_sph
        rw [mem_iUnion₂] at hw_cov
        obtain ⟨e₀, he₀F, he₀ball⟩ := hw_cov
        let j₀ : Fin M := eEquiv.symm ⟨e₀, he₀F⟩
        have hj₀_eq : eVec j₀ = e₀ := by simp [eVec, j₀]
        have hxA : x ∈ A_meas j₀ := by
          refine ⟨⟨hxΩ, hxR⟩, mem_iInter.mpr fun k => ?_⟩
          rw [mem_ofPred_eq, (hxGood.1 k).lineDeriv_eq_fderiv]
          have hkw : fderiv ℝ (g k) x w = 0 := by
            simp [w, map_smul, hvk k]
          have hsub : fderiv ℝ (g k) x (eVec j₀) = fderiv ℝ (g k) x (eVec j₀ - w) := by
            rw [map_sub, hkw, sub_zero]
          rw [hsub]
          have hle1 : |fderiv ℝ (g k) x (eVec j₀ - w)| ≤ Nx x (eVec j₀ - w) :=
            le_ciSup (hNx_bdd x _) k
          have hle2 : Nx x (eVec j₀ - w) ≤ (L : ℝ) * ‖eVec j₀ - w‖ := hNx_le x _
          have hdist : ‖eVec j₀ - w‖ < ε := by
            rw [hj₀_eq, norm_sub_rev]
            simpa [Metric.mem_ball, dist_eq_norm] using he₀ball
          nlinarith [NNReal.coe_nonneg L]
        -- Pick minimal `j : Fin M` with `x ∈ A_meas j`
        have hex_nat : ∃ m : ℕ, ∃ hm : m < M, x ∈ A_meas ⟨m, hm⟩ := ⟨j₀.val, j₀.isLt, hxA⟩
        let m := Nat.find hex_nat
        obtain ⟨hm_lt, hm_mem⟩ := Nat.find_spec hex_nat
        refine mem_iUnion.mpr ⟨⟨m, hm_lt⟩, hm_mem, ?_⟩
        intro hprev
        rw [mem_iUnion₂] at hprev
        obtain ⟨i, hi_lt, hi_mem⟩ := hprev
        exact Nat.find_min hex_nat hi_lt ⟨i.isLt, hi_mem⟩
      -- For each `j : Fin M`, by outer regularity choose open `U_j ⊇ B_meas j` with
      -- `volume U_j ≤ volume (B_meas j) + 1 / M` (and `U_j ⊆ Ω` by intersecting with `Ω`!).
      have hex_U : ∀ j : Fin M, ∃ U : Set (Fin n → ℝ),
          B_meas j ⊆ U ∧ IsOpen U ∧ U ⊆ Ω ∧
          volume U ≤ volume (B_meas j) + (M : ℝ≥0∞)⁻¹ := by
        intro j
        have hfin : volume (B_meas j) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (hB_sub_ball j)) measure_ball_lt_top)
        have hposM : (M : ℝ≥0∞)⁻¹ ≠ 0 := by
          rw [ENNReal.inv_ne_zero]; exact ENNReal.natCast_ne_top M
        obtain ⟨U₀, hBU₀, hU₀o, hU₀vol⟩ := (B_meas j).exists_isOpen_lt_add hfin hposM
        refine ⟨U₀ ∩ Ω, subset_inter hBU₀ (fun x hx => hx.1.1.1), hU₀o.inter hΩ,
          inter_subset_right, (measure_mono inter_subset_left).trans hU₀vol.le⟩
      choose U hBU hUo hUΩ hUvol using hex_U
      -- Key Vitali bound for each single direction `j : Fin M`:
      -- `μH[n] (f '' {z : Ω | z.1 ∈ ER ∩ B_meas j}) ≤ ofReal ((10 * (L + 1)) ^ n * ε) * volume (U j)`
      have hdir_bound : ∀ j : Fin M,
          μH[(n : ℝ)] (f '' {z : Ω | z.1 ∈ ER ∩ B_meas j}) ≤
            ENNReal.ofReal ((10 * ((L : ℝ) + 1)) ^ n * ε) * volume (U j) := by
        intro j
        -- Find coordinate `i₀ : Fin n` with `|eVec j i₀| = 1`
        have hex_i0 : ∃ i₀ : Fin n, |eVec j i₀| = 1 := by
          have hnorm1 : ‖eVec j‖ = 1 := by
            have := heVec_sph j
            rwa [Metric.mem_sphere, dist_zero_right] at this
          rw [Pi.norm_def] at hnorm1
          have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne_fin (fun i => ‖eVec j i‖₊)
          refine ⟨i₀, ?_⟩
          have h1 : (Finset.univ.sup (fun i => ‖eVec j i‖₊) : ℝ≥0) = ‖eVec j i₀‖₊ := by
            rw [← Finset.sup'_eq_sup hne_fin]; exact hi₀
          rw [h1] at hnorm1
          simpa [Real.norm_eq_abs] using hnorm1
        obtain ⟨i₀, hi₀⟩ := hex_i0
        let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := boxLinearMap (eVec j) i₀ ε
        have hdetT : LinearMap.det T = eVec j i₀ * ε ^ (n - 1) := det_boxLinearMap (eVec j) i₀ ε
        have hdet_ne : LinearMap.det T ≠ 0 := by
          rw [hdetT]
          have he0 : eVec j i₀ ≠ 0 := by
            intro hz; rw [hz, abs_zero] at hi₀; norm_num at hi₀
          exact mul_ne_zero he0 (pow_ne_zero _ hε0.ne')
        have habs_det : |LinearMap.det T| = ε ^ (n - 1) := by
          rw [hdetT, abs_mul, hi₀, one_mul, abs_pow, abs_of_pos hε0]
        have hT_inj : Function.Injective T := by
          rw [injective_iff_map_eq_zero]
          intro u hu
          have hu' : ∀ i, u i₀ * eVec j i + ε * (if i = i₀ then 0 else u i) = 0 := fun i => by
            have := congrFun hu i
            simpa [T, boxLinearMap_apply] using this
          have hui0 : u i₀ = 0 := by
            have h0 := hu' i₀
            simp only [↓reduceIte, mul_zero, add_zero] at h0
            have he0 : eVec j i₀ ≠ 0 := by
              intro hz; rw [hz, abs_zero] at hi₀; norm_num at hi₀
            exact (mul_eq_zero.mp h0).resolve_right he0
          ext i
          by_cases hi : i = i₀
          · exact hi ▸ hui0
          · have h1 := hu' i
            simp only [hui0, zero_mul, hi, ↓reduceIte, zero_add] at h1
            exact (mul_eq_zero.mp h1).resolve_left hε0.ne'
        let Tequiv : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
          (LinearEquiv.ofBijective T ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩).toContinuousLinearEquiv
        have hTeq : ∀ u, Tequiv u = T u := fun _ => rfl
        have hT_norm : ∀ u : Fin n → ℝ, ‖T u‖ ≤ 2 * ‖u‖ := by
          intro u
          rw [boxLinearMap_apply]
          have h1 : ‖u i₀ • eVec j‖ ≤ ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            have he1 : ‖eVec j‖ = 1 := by
              have := heVec_sph j; rwa [Metric.mem_sphere, dist_zero_right] at this
            rw [he1, mul_one]
            exact norm_le_pi_norm u i₀
          have h2 : ‖ε • (fun i => if i = i₀ then 0 else u i)‖ ≤ ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
            have h3 : ‖(fun i => if i = i₀ then (0 : ℝ) else u i)‖ ≤ ‖u‖ := by
              rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
              intro i
              split_ifs
              · simp
              · exact norm_le_pi_norm u i
            nlinarith [norm_nonneg u]
          linarith [norm_add_le (u i₀ • eVec j) (ε • (fun i => if i = i₀ then 0 else u i))]
        -- Prove `μH[n] (f '' ...) ≤ ...` by bounding the `hausdorffMeasure_apply` for every `δ > 0`!
        rw [Measure.hausdorffMeasure_apply]
        refine iSup₂_le fun δ hδ => ?_
        -- For every `x ∈ ER ∩ B_meas j`, choose `r_x ∈ (0, 1]` such that:
        -- 1. `Tequiv '' closedBall (Tequiv.symm x) (5 * r_x) ⊆ U j`,
        -- 2. `∀ u, ‖u‖ ≤ 5 * r_x → dtilde (x + T u) x ≤ 10 * (L + 1) * ε * r_x`,
        -- 3. `ENNReal.ofReal (20 * (L + 1) * ε * r_x) ≤ δ`
        have hex_r : ∀ x ∈ ER ∩ B_meas j, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
            (Tequiv '' Metric.closedBall (Tequiv.symm x) (5 * r) ⊆ U j) ∧
            (∀ u : Fin n → ℝ, ‖u‖ ≤ 5 * r → dtilde (x + T u) x ≤ 10 * ((L : ℝ) + 1) * ε * r) ∧
            ENNReal.ofReal (20 * ((L : ℝ) + 1) * ε * r) ≤ δ := by
          intro x ⟨⟨⟨hxGood, _⟩, _⟩, hxB⟩
          have hxU : x ∈ U j := hBU j hxB
          have hpre_open : IsOpen (Tequiv ⁻¹' U j) := (hUo j).preimage Tequiv.continuous
          obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
            Metric.isOpen_iff.mp hpre_open (Tequiv.symm x) (by simp [hxU])
          obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hxGood.2 ε hε0
          -- Pick positive real `δ_real` with `ENNReal.ofReal δ_real ≤ δ`
          have hex_dr : ∃ d0 : ℝ, 0 < d0 ∧ ENNReal.ofReal d0 ≤ δ := by
            rcases eq_or_ne δ ⊤ with rfl | htop
            · exact ⟨1, zero_lt_one, le_top⟩
            · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
          obtain ⟨d0, hd0_pos, hd0_le⟩ := hex_dr
          set r := min 1 (min (r₁ / 6) (min (δ₂ / 11) (d0 / (20 * ((L : ℝ) + 1) * ε))))
          have hr_pos : 0 < r :=
            lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
          refine ⟨r, hr_pos, min_le_left _ _, ?_, ?_, ?_⟩
          · rintro y ⟨z, hz, rfl⟩
            have h1 : dist z (Tequiv.symm x) < r₁ := by
              have hle : dist z (Tequiv.symm x) ≤ 5 * r := Metric.mem_closedBall.mp hz
              have hr1 : r ≤ r₁ / 6 := (min_le_right _ _).trans (min_le_left _ _)
              linarith
            exact hr₁_sub h1
          · intro u hu
            have hTu_lt : ‖T u‖ < δ₂ := by
              have h1 : ‖T u‖ ≤ 2 * ‖u‖ := hT_norm u
              have h2 : r ≤ δ₂ / 11 :=
                (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
              linarith
            have hd1 : dtilde (x + T u) x ≤ Nx x (T u) + ε * ‖T u‖ := hδ₂_le (T u) hTu_lt
            have hNx_e : Nx x (eVec j) ≤ (L : ℝ) * ε := by
              refine ciSup_le fun k => ?_
              have hmem := mem_iInter.mp hxB.1.2 k
              rw [mem_ofPred_eq, (hxGood.1 k).lineDeriv_eq_fderiv] at hmem
              exact hmem
            have hNx_Tu : Nx x (T u) ≤ 10 * (L : ℝ) * ε * r := by
              rw [boxLinearMap_apply]
              have hadd := hNx_add x (u i₀ • eVec j) (ε • (fun i => if i = i₀ then 0 else u i))
              have hsm1 : Nx x (u i₀ • eVec j) ≤ 5 * r * ((L : ℝ) * ε) := by
                rw [hNx_smul]
                have hui : |u i₀| ≤ 5 * r := (norm_le_pi_norm u i₀).trans hu
                have hnn : 0 ≤ Nx x (eVec j) :=
                  le_trans (abs_nonneg _) (le_ciSup (hNx_bdd x _) 0)
                nlinarith
              have hsm2 : Nx x (ε • (fun i => if i = i₀ then 0 else u i)) ≤ 5 * (L : ℝ) * ε * r := by
                rw [hNx_smul, abs_of_pos hε0]
                have hw_le : ‖(fun i => if i = i₀ then (0 : ℝ) else u i)‖ ≤ 5 * r := by
                  rw [pi_norm_le_iff_of_nonneg (by positivity)]
                  intro i
                  split_ifs
                  · simp; positivity
                  · exact (norm_le_pi_norm u i).trans hu
                calc ε * Nx x (fun i => if i = i₀ then 0 else u i)
                    ≤ ε * ((L : ℝ) * ‖(fun i => if i = i₀ then (0 : ℝ) else u i)‖) := by
                      gcongr; exact hNx_le x _
                  _ ≤ ε * ((L : ℝ) * (5 * r)) := by gcongr
                  _ = 5 * (L : ℝ) * ε * r := by ring
              linarith
            have hTu_le : ‖T u‖ ≤ 10 * r := by linarith [hT_norm u]
            nlinarith
          · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hd0_le
            have hr_d0 : r ≤ d0 / (20 * ((L : ℝ) + 1) * ε) :=
              (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
            have hposC : 0 < 20 * ((L : ℝ) + 1) * ε := by positivity
            calc 20 * ((L : ℝ) + 1) * ε * r
                ≤ 20 * ((L : ℝ) + 1) * ε * (d0 / (20 * ((L : ℝ) + 1) * ε)) := by gcongr
              _ = d0 := mul_div_cancel₀ d0 hposC.ne'
        -- Apply 5r-Vitali covering theorem in `Fin n → ℝ` to `{closedBall (Tequiv.symm x) r_x}`!
        let S_j : Set (Fin n → ℝ) := ER ∩ B_meas j
        let rad : (Fin n → ℝ) → ℝ := fun x => if hx : x ∈ S_j then Classical.choose (hex_r x hx) else 0
        have hrad_spec : ∀ x (hx : x ∈ S_j),
            0 < rad x ∧ rad x ≤ 1 ∧
            (Tequiv '' Metric.closedBall (Tequiv.symm x) (5 * rad x) ⊆ U j) ∧
            (∀ u, ‖u‖ ≤ 5 * rad x → dtilde (x + T u) x ≤ 10 * ((L : ℝ) + 1) * ε * rad x) ∧
            ENNReal.ofReal (20 * ((L : ℝ) + 1) * ε * rad x) ≤ δ := by
          intro x hx
          simpa only [rad, hx, ↓reduceDIte] using Classical.choose_spec (hex_r x hx)
        obtain ⟨u_set, hu_sub, hu_disj, hu_cov⟩ :=
          Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
            S_j (fun x => Tequiv.symm x) rad 1 (fun x hx => (hrad_spec x hx).2.1) 5 (by norm_num)
        -- `u_set` is countable because pairwise disjoint balls of positive volume in `Fin n → ℝ`
        have hu_count : u_set.Countable := by
          have hopen_disj : u_set.PairwiseDisjoint (fun x => Metric.ball (Tequiv.symm x) (rad x)) :=
            fun _ ha _ hb hab => (hu_disj ha hb hab).mono
              Metric.ball_subset_closedBall Metric.ball_subset_closedBall
          have hne_ball : ∀ x ∈ u_set, (Metric.ball (Tequiv.symm x) (rad x)).Nonempty := fun x hx =>
            ⟨Tequiv.symm x, Metric.mem_ball_self (hrad_spec x (hu_sub hx)).1⟩
          exact hopen_disj.countable_of_nonempty_interior fun x hx =>
            by rw [Metric.isOpen_ball.interior_eq]; exact hne_ball x hx
        -- Bound `∑' x : u_set, ENNReal.ofReal ((2 * rad x.1) ^ n) ≤ volume (Tequiv ⁻¹' U j)`
        have hvol_sum : ∑' x : u_set, ENNReal.ofReal ((2 * rad x.1) ^ n) ≤ volume (Tequiv ⁻¹' U j) := by
          have hmeas_b : ∀ x : u_set, MeasurableSet (Metric.closedBall (Tequiv.symm x.1) (rad x.1)) :=
            fun _ => Metric.isClosed_closedBall.measurableSet
          have hdisj_sub : Pairwise (Function.onFun Disjoint fun x : u_set =>
              Metric.closedBall (Tequiv.symm x.1) (rad x.1)) :=
            fun a b hab => hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
          have : Countable u_set := hu_count.to_subtype
          have hunion_sub : (⋃ x : u_set, Metric.closedBall (Tequiv.symm x.1) (rad x.1)) ⊆
              Tequiv ⁻¹' U j := by
            refine iUnion_subset fun x z hz => ?_
            have hr_pos := (hrad_spec x.1 (hu_sub x.2)).1
            have hz5 : z ∈ Metric.closedBall (Tequiv.symm x.1) (5 * rad x.1) :=
              Metric.closedBall_subset_closedBall (by linarith) hz
            have hmem := (hrad_spec x.1 (hu_sub x.2)).2.2.1 ⟨z, hz5, rfl⟩
            simpa using hmem
          calc ∑' x : u_set, ENNReal.ofReal ((2 * rad x.1) ^ n)
              = ∑' x : u_set, volume (Metric.closedBall (Tequiv.symm x.1) (rad x.1)) := by
                congr 1; ext x
                have hr0 : 0 ≤ rad x.1 := (hrad_spec x.1 (hu_sub x.2)).1.le
                rw [MeasureTheory.volume_pi_closedBall (Tequiv.symm x.1) hr0]
                simp only [Real.volume_closedBall, Finset.prod_const, Finset.card_univ,
                  Fintype.card_fin]
                rw [ENNReal.ofReal_pow (by linarith)]
            _ = volume (⋃ x : u_set, Metric.closedBall (Tequiv.symm x.1) (rad x.1)) :=
                (measure_iUnion hdisj_sub hmeas_b).symm
            _ ≤ volume (Tequiv ⁻¹' U j) := measure_mono hunion_sub
        -- Compute `volume (Tequiv ⁻¹' U j) = ofReal (ε ^ (n - 1))⁻¹ * volume (U j)`
        have hvol_pre : volume (Tequiv ⁻¹' U j) =
            ENNReal.ofReal (ε ^ (n - 1))⁻¹ * volume (U j) := by
          have h1 := Measure.addHaar_preimage_linearMap volume hdet_ne (U j)
          rw [abs_inv, habs_det] at h1
          have hpre_eq : (Tequiv : (Fin n → ℝ) → (Fin n → ℝ)) ⁻¹' U j = (T : (Fin n → ℝ) → (Fin n → ℝ)) ⁻¹' U j := rfl
          rw [hpre_eq]
          exact h1
        -- Build the countable cover of `f '' {z : Ω | z.1 ∈ S_j}` indexed by `ℕ`
        rcases u_set.eq_empty_or_nonempty with hu_emp | hu_ne
        · have hS_emp : S_j = ∅ := by
            ext x
            simp only [mem_empty_iff_false, iff_false]
            intro hx
            obtain ⟨b, hb, _⟩ := hu_cov x hx
            rw [hu_emp] at hb
            exact hb
          have hf_emp : f '' {z : Ω | z.1 ∈ S_j} = ∅ := by simp [hS_emp]
          rw [hf_emp]
          refine iInf_le_of_le (fun _ => ∅) (iInf_le_of_le (by simp) (iInf_le_of_le (by simp) ?_))
          simp
        · obtain ⟨useq, huseq⟩ := hu_count.exists_eq_range hu_ne
          -- Deduplicate `useq` by encoding `u_set` injectively via `Encodable` or `Countable.exists_injective_nat`!
          have : Countable u_set := hu_count.to_subtype
          obtain ⟨enc, henc_inj⟩ := exists_injective_nat u_set
          -- Define cover `cov : ℕ → Set X`: if `k = enc x` then `f '' (Ω_piece x)` else `∅`
          let piece (x : u_set) : Set X :=
            f '' {z : Ω | z.1 ∈ Tequiv '' Metric.closedBall (Tequiv.symm x.1) (5 * rad x.1)}
          let cov : ℕ → Set X := fun k =>
            if h : ∃ x : u_set, enc x = k then piece (Classical.choose h) else ∅
          have hpiece_diam : ∀ x : u_set,
              Metric.ediam (piece x) ≤ ENNReal.ofReal (20 * ((L : ℝ) + 1) * ε * rad x.1) := by
            intro x
            refine Metric.ediam_le_of_forall_dist_le ?_
            rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
            rcases hz₁ with ⟨w₁, hw₁, hw₁_eq⟩
            rcases hz₂ with ⟨w₂, hw₂, hw₂_eq⟩
            have hu₁ : ‖w₁ - Tequiv.symm x.1‖ ≤ 5 * rad x.1 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hw₁
            have hu₂ : ‖w₂ - Tequiv.symm x.1‖ ≤ 5 * rad x.1 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hw₂
            have hz₁_eq : z₁.1 = x.1 + T (w₁ - Tequiv.symm x.1) := by
              rw [← hw₁_eq, ← hTeq, map_sub, Tequiv.apply_symm_apply]; abel
            have hz₂_eq : z₂.1 = x.1 + T (w₂ - Tequiv.symm x.1) := by
              rw [← hw₂_eq, ← hTeq, map_sub, Tequiv.apply_symm_apply]; abel
            have hxΩ : x.1 ∈ Ω := (hu_sub x.2).1.1.2
            have hd1 : dist (f z₁) (f ⟨x.1, hxΩ⟩) ≤ 10 * ((L : ℝ) + 1) * ε * rad x.1 := by
              rw [← hd_eq_dist z₁.1 z₁.2 x.1 hxΩ, hz₁_eq]
              exact (hrad_spec x.1 (hu_sub x.2)).2.2.2.1 _ hu₁
            have hd2 : dist (f z₂) (f ⟨x.1, hxΩ⟩) ≤ 10 * ((L : ℝ) + 1) * ε * rad x.1 := by
              rw [← hd_eq_dist z₂.1 z₂.2 x.1 hxΩ, hz₂_eq]
              exact (hrad_spec x.1 (hu_sub x.2)).2.2.2.1 _ hu₂
            have htri := dist_triangle_right (f z₁) (f z₂) (f ⟨x.1, hxΩ⟩)
            linarith
          have hcov_sub : f '' {z : Ω | z.1 ∈ S_j} ⊆ ⋃ k : ℕ, cov k := by
            rintro _ ⟨z, hzS, rfl⟩
            obtain ⟨b, hb_u, hb_cov⟩ := hu_cov z.1 hzS
            have hz_ball : Tequiv.symm z.1 ∈ Metric.closedBall (Tequiv.symm z.1) (rad z.1) :=
              Metric.mem_closedBall_self (hrad_spec z.1 hzS).1.le
            have hz_in5 : Tequiv.symm z.1 ∈ Metric.closedBall (Tequiv.symm b) (5 * rad b) :=
              hb_cov hz_ball
            have hz_img : z.1 ∈ Tequiv '' Metric.closedBall (Tequiv.symm b) (5 * rad b) :=
              ⟨Tequiv.symm z.1, hz_in5, Tequiv.apply_symm_apply z.1⟩
            refine mem_iUnion.mpr ⟨enc ⟨b, hb_u⟩, ?_⟩
            have hex : ∃ x : u_set, enc x = enc ⟨b, hb_u⟩ := ⟨⟨b, hb_u⟩, rfl⟩
            simp only [cov, hex, ↓reduceDIte]
            have hch : Classical.choose hex = ⟨b, hb_u⟩ := henc_inj (Classical.choose_spec hex)
            rw [hch]
            exact ⟨z, hz_img, rfl⟩
          have hcov_diam : ∀ k : ℕ, Metric.ediam (cov k) ≤ δ := by
            intro k
            dsimp only [cov]
            split_ifs with hex
            · exact (hpiece_diam _).trans (hrad_spec _ (hu_sub (Classical.choose hex).2)).2.2.2.2
            · simp
          refine iInf_le_of_le cov (iInf_le_of_le hcov_sub (iInf_le_of_le hcov_diam ?_))
          -- Bound the sum over `k : ℕ` by the sum over `x : u_set`!
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hsum_eq : (∑' k : ℕ, ⨆ (_ : (cov k).Nonempty), Metric.ediam (cov k) ^ (n : ℝ)) ≤
              ∑' x : u_set, ENNReal.ofReal ((20 * ((L : ℝ) + 1) * ε * rad x.1) ^ n) := by
            have h1 : (∑' k : ℕ, ⨆ (_ : (cov k).Nonempty), Metric.ediam (cov k) ^ (n : ℝ)) ≤
                ∑' k : ℕ, if h : ∃ x : u_set, enc x = k then
                  ENNReal.ofReal ((20 * ((L : ℝ) + 1) * ε * rad (Classical.choose h).1) ^ n) else 0 := by
              refine ENNReal.tsum_le_tsum fun k => ?_
              dsimp only [cov]
              split_ifs with hex
              · refine iSup_le fun _ => ?_
                calc Metric.ediam (piece (Classical.choose hex)) ^ (n : ℝ)
                    ≤ (ENNReal.ofReal (20 * ((L : ℝ) + 1) * ε * rad (Classical.choose hex).1)) ^ (n : ℝ) :=
                      ENNReal.rpow_le_rpow (hpiece_diam _) (Nat.cast_nonneg n)
                  _ = ENNReal.ofReal ((20 * ((L : ℝ) + 1) * ε * rad (Classical.choose hex).1) ^ n) := by
                      rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by
                        have := (hrad_spec _ (hu_sub (Classical.choose hex).2)).1; positivity)]
              · simp
            refine h1.trans ?_
            have htsum_eq := henc_inj.tsum_eq
              (f := fun k => if h : ∃ x : u_set, enc x = k then
                ENNReal.ofReal ((20 * ((L : ℝ) + 1) * ε * rad (Classical.choose h).1) ^ n) else 0)
              (fun k hk => by
                by_contra hnot
                have hnot' : ¬ ∃ x : u_set, enc x = k := fun ⟨x, hx⟩ => hnot ⟨x, hx⟩
                exact hk (by simp [hnot']))
            rw [← htsum_eq]
            refine le_of_eq (tsum_congr fun x => ?_)
            have hex : ∃ y : u_set, enc y = enc x := ⟨x, rfl⟩
            simp only [hex, ↓reduceDIte]
            have hch : Classical.choose hex = x := henc_inj (Classical.choose_spec hex)
            rw [hch]
          refine hsum_eq.trans ?_
          -- Factor out `(10 * (L + 1) * ε) ^ n`!
          have hfactor : ∀ x : u_set,
              ENNReal.ofReal ((20 * ((L : ℝ) + 1) * ε * rad x.1) ^ n) =
              ENNReal.ofReal ((10 * ((L : ℝ) + 1) * ε) ^ n) * ENNReal.ofReal ((2 * rad x.1) ^ n) := by
            intro x
            have hr0 : 0 ≤ rad x.1 := (hrad_spec x.1 (hu_sub x.2)).1.le
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
            congr 2; ring
          simp_rw [hfactor, ENNReal.tsum_mul_left]
          calc ENNReal.ofReal ((10 * ((L : ℝ) + 1) * ε) ^ n) *
                ∑' x : u_set, ENNReal.ofReal ((2 * rad x.1) ^ n)
              ≤ ENNReal.ofReal ((10 * ((L : ℝ) + 1) * ε) ^ n) * volume (Tequiv ⁻¹' U j) := by
                gcongr
            _ = ENNReal.ofReal ((10 * ((L : ℝ) + 1) * ε) ^ n) *
                (ENNReal.ofReal (ε ^ (n - 1))⁻¹ * volume (U j)) := by rw [hvol_pre]
            _ = (ENNReal.ofReal ((10 * ((L : ℝ) + 1) * ε) ^ n) * ENNReal.ofReal (ε ^ (n - 1))⁻¹) *
                volume (U j) := by rw [← mul_assoc]
            _ = ENNReal.ofReal ((10 * ((L : ℝ) + 1)) ^ n * ε) * volume (U j) := by
                congr 1
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [mul_pow]
                have hpow : ε ^ n * (ε ^ (n - 1))⁻¹ = ε := by
                  have hn1 : ε ^ n = ε ^ (n - 1) * ε := by
                    rw [← pow_succ, show n - 1 + 1 = n by omega]
                  rw [hn1]
                  field_simp [hε0.ne']
                rw [mul_assoc, hpow]
      -- Sum `hdir_bound j` over `j : Fin M`!
      have hsub_union : f '' {z : Ω | z.1 ∈ Good ∩ Metric.ball 0 R} ⊆
          ⋃ j : Fin M, f '' {z : Ω | z.1 ∈ ER ∩ B_meas j} := by
        rintro _ ⟨z, ⟨hzG, hzR⟩, rfl⟩
        have hzER : z.1 ∈ ER := ⟨⟨hzG, z.2⟩, hzR⟩
        obtain ⟨j, hjB⟩ := mem_iUnion.mp (hER_cov hzER)
        exact mem_iUnion.mpr ⟨j, z, ⟨hzER, hjB⟩, rfl⟩
      calc μH[(n : ℝ)] (f '' {z : Ω | z.1 ∈ Good ∩ Metric.ball 0 R})
          ≤ μH[(n : ℝ)] (⋃ j : Fin M, f '' {z : Ω | z.1 ∈ ER ∩ B_meas j}) :=
            measure_mono hsub_union
        _ ≤ ∑ j : Fin M, μH[(n : ℝ)] (f '' {z : Ω | z.1 ∈ ER ∩ B_meas j}) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ j : Fin M, ENNReal.ofReal ((10 * ((L : ℝ) + 1)) ^ n * ε) * volume (U j) :=
            Finset.sum_le_sum fun j _ => hdir_bound j
        _ = ENNReal.ofReal ((10 * ((L : ℝ) + 1)) ^ n * ε) * ∑ j : Fin M, volume (U j) := by
            rw [← Finset.mul_sum]
        _ ≤ ENNReal.ofReal ((10 * ((L : ℝ) + 1)) ^ n * ε) *
              (volume (Metric.ball (0 : Fin n → ℝ) R) + 1) := by
            gcongr
            calc ∑ j : Fin M, volume (U j)
                ≤ ∑ j : Fin M, (volume (B_meas j) + (M : ℝ≥0∞)⁻¹) :=
                  Finset.sum_le_sum fun j _ => hUvol j
              _ = (∑ j : Fin M, volume (B_meas j)) + ∑ _j : Fin M, (M : ℝ≥0∞)⁻¹ :=
                  Finset.sum_add_distrib
              _ = volume (⋃ j : Fin M, B_meas j) + 1 := by
                  congr 1
                  · rw [measure_iUnion hB_disj hB_meas, tsum_fintype]
                  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM_pos.ne')
                      (ENNReal.natCast_ne_top M)
              _ ≤ volume (Metric.ball (0 : Fin n → ℝ) R) + 1 := by
                  gcongr
                  exact iUnion_subset hB_sub_ball
    -- Combine `Ω \ Good` (measure 0) and `⋃ R : ℕ, Good ∩ ball 0 R` to get `μH[n] univ = 0`!
    have hX_cov : (Set.univ : Set X) ⊆
        f '' {z : Ω | z.1 ∈ Ω \ Good} ∪ ⋃ R : ℕ, f '' {z : Ω | z.1 ∈ Good ∩ Metric.ball 0 R} := by
      intro y _
      obtain ⟨z, rfl⟩ := hsurj y
      by_cases hzG : z.1 ∈ Good
      · right
        obtain ⟨R, hR⟩ := exists_nat_gt ‖z.1‖
        exact mem_iUnion.mpr ⟨R, z, ⟨hzG, by simpa [Metric.mem_ball, dist_zero_right] using hR⟩, rfl⟩
      · left
        exact ⟨z, ⟨z.2, hzG⟩, rfl⟩
    have hbad_zero : μH[(n : ℝ)] (f '' {z : Ω | z.1 ∈ Ω \ Good}) = 0 := by
      have h1 := hf.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
        {z : Ω | z.1 ∈ Ω \ Good}
      have h2 : μH[(n : ℝ)] ({z : Ω | z.1 ∈ Ω \ Good} : Set Ω) = 0 := by
        have hiso : Isometry (Subtype.val : Ω → Fin n → ℝ) := isometry_subtype_coe
        have h3 := hiso.lipschitz.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
          {z : Ω | z.1 ∈ Ω \ Good}
        have h4 := hiso.antilipschitz.hausdorffMeasure_preimage_le (d := (n : ℝ)) (Nat.cast_nonneg n)
          (Ω \ Good)
        have hpre : (Subtype.val : Ω → Fin n → ℝ) ⁻¹' (Ω \ Good) = {z : Ω | z.1 ∈ Ω \ Good} := rfl
        rw [hpre] at h4
        have hpi : μH[(n : ℝ)] (Ω \ Good) = 0 := by
          rw [show (n : ℝ) = (Fintype.card (Fin n) : ℝ) by simp,
            MeasureTheory.hausdorffMeasure_pi_real]
          exact hnull_bad
        rw [hpi, mul_zero, nonpos_iff_eq_zero] at h4
        exact h4
      rw [h2, mul_zero, nonpos_iff_eq_zero] at h1
      exact h1
    have hgood_zero : μH[(n : ℝ)] (⋃ R : ℕ, f '' {z : Ω | z.1 ∈ Good ∩ Metric.ball 0 R}) = 0 :=
      measure_iUnion_null hzero_ball
    have huniv_zero : μH[(n : ℝ)] (Set.univ : Set X) = 0 :=
      measure_mono_null hX_cov (measure_union_null hbad_zero hgood_zero)
    exact hpos.ne' huniv_zero
  -- Step 5: Pick `x₀ ∈ Good ∩ Ω` where `{fderiv ℝ (g k) x₀}` separates all nonzero vectors,
  -- extract `n` indices `idx : Fin n → ℕ` giving an invertible Fréchet derivative `A`!
  obtain ⟨x₀, ⟨hx₀Good, hx₀Ω⟩, hsep⟩ := hex_nondeg
  have hfr_top : Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ n := by
    simp
  obtain ⟨idx, hidx⟩ :=
    exists_fin_injective_of_pointwise_nonzero (fun k => fderiv ℝ (g k) x₀) hsep n ⊤ hfr_top
  let Alin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v i => fderiv ℝ (g (idx i)) x₀ v
      map_add' := fun u v => by ext i; exact map_add _ u v
      map_smul' := fun c u => by ext i; exact map_smul _ c u }
  have hAlin_inj : Function.Injective Alin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hidx v Submodule.mem_top fun i => congrFun hv i
  have hAlin_bij : Function.Bijective Alin :=
    ⟨hAlin_inj, LinearMap.injective_iff_surjective.mp hAlin_inj⟩
  let A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofBijective Alin hAlin_bij).toContinuousLinearEquiv
  refine ⟨x₀, hx₀Ω, fun i => yseq (idx i), fun x i => g (idx i) x, A,
    fun x hx i => hg_eq (idx i) x hx, ?_⟩
  have hAeq : A.toContinuousLinearMap = ContinuousLinearMap.pi fun i => fderiv ℝ (g (idx i)) x₀ := by
    ext v i; rfl
  rw [hAeq, hasFDerivAt_pi]
  intro i
  exact (hx₀Good.1 (idx i)).hasFDerivAt


/-! ### Part 5: Assembly of the main theorem -/

theorem main_proof :
    ∀ (n : ℕ) (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : Ω → X) (K : NNReal),
      IsOpen Ω → LipschitzWith K f → Function.Surjective f →
      (smallInductiveDimension X = (n : ℕ) ↔
        0 < MeasureTheory.Measure.hausdorffMeasure (n : ℝ) (Set.univ : Set X)) := by
  intro n X _ _ _ Ω f K hΩ hf hsurj
  constructor
  · intro hdim
    by_contra hnot
    have hzero : μH[(n : ℝ)] (Set.univ : Set X) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnot)
    have hlt : HasSmallInductiveDimensionLT X n := szpilrajn n X hzero
    have hlt' : smallInductiveDimension X < (n : ℕ) := smallInductiveDimension_lt_iff.mpr hlt
    rw [hdim] at hlt'
    exact lt_irrefl _ hlt'
  · intro hpos
    have hle : HasSmallInductiveDimensionLE X n :=
      smallInductiveDimension_le_iff.mp (smallInductiveDimension_le_of_lipschitz_surj hf hsurj)
    apply smallInductiveDimension_eq n hle
    intro hlt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hasSmallInductiveDimensionLT_zero_iff] at hlt
      have hzero : μH[(0 : ℝ)] (Set.univ : Set X) = 0 := by
        rw [Set.univ_eq_empty_iff.mpr hlt, measure_empty]
      rw [Nat.cast_zero, hzero] at hpos
      exact lt_irrefl _ hpos
    · classical
      let e := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv
      let Ω' : Set (Fin n → ℝ) := e.symm ⁻¹' Ω
      have hΩ' : IsOpen Ω' := hΩ.preimage e.symm.continuous
      let f' : Ω' → X := fun z => f ⟨e.symm z.1, z.2⟩
      have hf'_lip : LipschitzWith (K * ‖e.symm.toContinuousLinearMap‖₊) f' := by
        refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
        calc dist (f ⟨e.symm z₁.1, z₁.2⟩) (f ⟨e.symm z₂.1, z₂.2⟩)
            ≤ (K : ℝ) * dist (⟨e.symm z₁.1, z₁.2⟩ : Ω) (⟨e.symm z₂.1, z₂.2⟩ : Ω) :=
              hf.dist_le_mul _ _
          _ = (K : ℝ) * dist (e.symm z₁.1) (e.symm z₂.1) := rfl
          _ ≤ (K : ℝ) * ((‖e.symm.toContinuousLinearMap‖₊ : ℝ) * dist z₁.1 z₂.1) := by
              gcongr
              exact e.symm.lipschitz.dist_le_mul z₁.1 z₂.1
          _ = ((K * ‖e.symm.toContinuousLinearMap‖₊ : ℝ≥0) : ℝ) * dist z₁ z₂ := by
              rw [Subtype.dist_eq]; push_cast; ring
      have hf'_surj : Function.Surjective f' := by
        intro x
        obtain ⟨⟨p, hp⟩, rfl⟩ := hsurj x
        refine ⟨⟨e p, by simp [Ω', hp]⟩, ?_⟩
        simp [f']
      have hXsep : SeparableSpace X :=
        TopologicalSpace.isSeparable_univ_iff.mp
          (hf'_surj.range_eq ▸ Set.image_univ (f := f') ▸
            (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance).image hf'_lip.continuous)
      obtain ⟨x₀, hx₀, y, G, A, hG_eq, hG_deriv⟩ :=
        exists_invertible_dist_fderiv hn hΩ' hf'_lip hf'_surj hpos
      let H : (Fin n → ℝ) → (Fin n → ℝ) := fun x => A.symm (G x - G x₀)
      have hH_deriv : HasFDerivAt H (ContinuousLinearMap.id ℝ (Fin n → ℝ)) x₀ := by
        have h1 : HasFDerivAt (fun x => G x - G x₀) A.toContinuousLinearMap x₀ :=
          hG_deriv.sub_const (G x₀)
        have h2 := A.symm.hasFDerivAt.comp x₀ h1
        have hcomp : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
          ext v i; simp
        rwa [hcomp] at h2
      have ho := hH_deriv.isLittleO
      rw [Asymptotics.isLittleO_iff] at ho
      have hev := ho (show (0 : ℝ) < 1 / 4 by norm_num)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hΩ' x₀ hx₀
      set r := min (δ₁ / 2) (δ₂ / 2)
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      let Q : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) 1)
      let ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun t i => x₀ i + r * (t i - 1 / 2)
      have hψ_cont : Continuous ψ := by
        refine continuous_pi fun i => continuous_const.add (continuous_const.mul
          ((continuous_apply i).sub continuous_const))
      have hψ_dist : ∀ t ∈ Q, ‖ψ t - x₀‖ ≤ r / 2 := by
        intro t ht
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        have hti := ht i (mem_univ i)
        have habs : |t i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hti.1], by linarith [hti.2]⟩
        simp only [Pi.sub_apply, ψ, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
          abs_of_pos hr_pos]
        nlinarith
      have hψ_Ω : ∀ t ∈ Q, ψ t ∈ Ω' := by
        intro t ht
        apply hδ₂
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 := hψ_dist t ht
        have h2 : r ≤ δ₂ / 2 := min_le_right _ _
        linarith
      have hH_approx : ∀ t ∈ Q, ‖H (ψ t) - (ψ t - x₀)‖ ≤ r / 8 := by
        intro t ht
        have h1 := hψ_dist t ht
        have hlt1 : dist (ψ t) x₀ < δ₁ := by
          rw [dist_eq_norm]
          have : r ≤ δ₁ / 2 := min_le_left _ _
          linarith
        have h2 := hδ₁ hlt1
        have hH0 : H x₀ = 0 := by simp [H]
        simp only [hH0, sub_zero, ContinuousLinearMap.id_apply] at h2
        linarith
      let Aface (i : Fin n) : Set (Fin n → ℝ) := {t ∈ Q | t i = 0}
      let Bface (i : Fin n) : Set (Fin n → ℝ) := {t ∈ Q | t i = 1}
      let C (i : Fin n) : Set X := {x | ∃ (t : Fin n → ℝ) (ht : t ∈ Aface i), f' ⟨ψ t, hψ_Ω t ht.1⟩ = x}
      let D (i : Fin n) : Set X := {x | ∃ (t : Fin n → ℝ) (ht : t ∈ Bface i), f' ⟨ψ t, hψ_Ω t ht.1⟩ = x}
      have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
      have hC_closed : ∀ i, IsClosed (C i) := by
        intro i
        have hAf_comp : IsCompact (Aface i) :=
          hQ_comp.of_isClosed_subset
            (hQ_comp.isClosed.inter (isClosed_eq (continuous_apply i) continuous_const))
            (fun _ h => h.1)
        let gA : ↥(Aface i) → X := fun t => f' ⟨ψ t.1, hψ_Ω t.1 t.2.1⟩
        have hgA_cont : Continuous gA := by
          refine hf'_lip.continuous.comp ?_
          exact (hψ_cont.comp continuous_subtype_val).subtype_mk _
        have hC_eq : C i = range gA := by
          ext x; simp [C, gA]
        rw [hC_eq]
        have : CompactSpace ↥(Aface i) := isCompact_iff_compactSpace.mp hAf_comp
        exact (isCompact_range hgA_cont).isClosed
      have hD_closed : ∀ i, IsClosed (D i) := by
        intro i
        have hBf_comp : IsCompact (Bface i) :=
          hQ_comp.of_isClosed_subset
            (hQ_comp.isClosed.inter (isClosed_eq (continuous_apply i) continuous_const))
            (fun _ h => h.1)
        let gB : ↥(Bface i) → X := fun t => f' ⟨ψ t.1, hψ_Ω t.1 t.2.1⟩
        have hgB_cont : Continuous gB := by
          refine hf'_lip.continuous.comp ?_
          exact (hψ_cont.comp continuous_subtype_val).subtype_mk _
        have hD_eq : D i = range gB := by
          ext x; simp [D, gB]
        rw [hD_eq]
        have : CompactSpace ↥(Bface i) := isCompact_iff_compactSpace.mp hBf_comp
        exact (isCompact_range hgB_cont).isClosed
      have hCD_disj : ∀ i, Disjoint (C i) (D i) := by
        intro i
        rw [Set.disjoint_left]
        rintro x ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
        have hG12 : G (ψ t₁) = G (ψ t₂) := by
          ext j
          rw [hG_eq (ψ t₁) (hψ_Ω t₁ ht₁.1) j, hG_eq (ψ t₂) (hψ_Ω t₂ ht₂.1) j, hEq]
        have hH12 : H (ψ t₁) = H (ψ t₂) := by simp [H, hG12]
        have ha1 : |H (ψ t₁) i - (ψ t₁ i - x₀ i)| ≤ r / 8 := by
          simpa [Real.norm_eq_abs] using
            (norm_le_pi_norm (H (ψ t₁) - (ψ t₁ - x₀)) i).trans (hH_approx t₁ ht₁.1)
        have ha2 : |H (ψ t₂) i - (ψ t₂ i - x₀ i)| ≤ r / 8 := by
          simpa [Real.norm_eq_abs] using
            (norm_le_pi_norm (H (ψ t₂) - (ψ t₂ - x₀)) i).trans (hH_approx t₂ ht₂.1)
        have hψ1 : ψ t₁ i - x₀ i = -(r / 2) := by simp [ψ, ht₁.2]; ring
        have hψ2 : ψ t₂ i - x₀ i = r / 2 := by simp [ψ, ht₂.2]; ring
        have hH_eq_i : H (ψ t₁) i = H (ψ t₂) i := congrFun hH12 i
        have h1 := (abs_le.mp ha1).2
        have h2 := (abs_le.mp ha2).1
        linarith
      obtain ⟨U, V, hUo, hVo, hUV_disj, hCU, hDV, hInter_empty⟩ :=
        partition_theorem_of_hasSmallInductiveDimensionLT hlt C D hC_closed hD_closed hCD_disj
      let U' (i : Fin n) : Set (Fin n → ℝ) := {t | ∃ h : ψ t ∈ Ω', f' ⟨ψ t, h⟩ ∈ U i}
      let V' (i : Fin n) : Set (Fin n → ℝ) := {t | ∃ h : ψ t ∈ Ω', f' ⟨ψ t, h⟩ ∈ V i}
      have hU'_open : ∀ i, IsOpen (U' i) := by
        intro i
        let W : Set (Fin n → ℝ) := ψ ⁻¹' Ω'
        have hWo : IsOpen W := hΩ'.preimage hψ_cont
        let gW : W → X := fun t => f' ⟨ψ t.1, t.2⟩
        have hgW_cont : Continuous gW :=
          hf'_lip.continuous.comp ((hψ_cont.comp continuous_subtype_val).subtype_mk _)
        have hU'_eq : U' i = Subtype.val '' (gW ⁻¹' U i) := by
          ext t
          simp only [U', mem_ofPred_eq, mem_image, mem_preimage, Subtype.exists, gW, W]
          constructor
          · rintro ⟨h, hfU⟩; exact ⟨t, h, hfU, rfl⟩
          · rintro ⟨s, hs, hfU, rfl⟩; exact ⟨hs, hfU⟩
        rw [hU'_eq]
        exact hWo.isOpenMap_subtype_val _ ((hUo i).preimage hgW_cont)
      have hV'_open : ∀ i, IsOpen (V' i) := by
        intro i
        let W : Set (Fin n → ℝ) := ψ ⁻¹' Ω'
        have hWo : IsOpen W := hΩ'.preimage hψ_cont
        let gW : W → X := fun t => f' ⟨ψ t.1, t.2⟩
        have hgW_cont : Continuous gW :=
          hf'_lip.continuous.comp ((hψ_cont.comp continuous_subtype_val).subtype_mk _)
        have hV'_eq : V' i = Subtype.val '' (gW ⁻¹' V i) := by
          ext t
          simp only [V', mem_ofPred_eq, mem_image, mem_preimage, Subtype.exists, gW, W]
          constructor
          · rintro ⟨h, hfV⟩; exact ⟨t, h, hfV, rfl⟩
          · rintro ⟨s, hs, hfV, rfl⟩; exact ⟨hs, hfV⟩
        rw [hV'_eq]
        exact hWo.isOpenMap_subtype_val _ ((hVo i).preimage hgW_cont)
      have hUV'_disj : ∀ i, Disjoint (U' i) (V' i) := by
        intro i
        rw [Set.disjoint_left]
        rintro t ⟨h1, hfU⟩ ⟨h2, hfV⟩
        exact Disjoint.notMem_of_mem_left (hUV_disj i) hfU hfV
      have hA_sub : ∀ i, ∀ t ∈ Q, t i = 0 → t ∈ U' i := fun i t ht hti =>
        ⟨hψ_Ω t ht, hCU i ⟨t, ⟨ht, hti⟩, rfl⟩⟩
      have hB_sub : ∀ i, ∀ t ∈ Q, t i = 1 → t ∈ V' i := fun i t ht hti =>
        ⟨hψ_Ω t ht, hDV i ⟨t, ⟨ht, hti⟩, rfl⟩⟩
      obtain ⟨t, htQ, htInter⟩ :=
        cube_partition_nonempty n U' V' hU'_open hV'_open hUV'_disj hA_sub hB_sub
      have hmem : f' ⟨ψ t, hψ_Ω t htQ⟩ ∈ ⋂ i : Fin n, (U i ∪ V i)ᶜ := by
        rw [mem_iInter] at htInter ⊢
        intro i
        have hti := htInter i
        rintro (hfU | hfV)
        · exact hti (Or.inl ⟨hψ_Ω t htQ, hfU⟩)
        · exact hti (Or.inr ⟨hψ_Ω t htQ, hfV⟩)
      rw [hInter_empty] at hmem
      exact hmem

end OMA.P_mo_391839

theorem OMA.solution : type_of% @OMA.S_mo_391839.main := by
  intro n X _ _ _ Ω f K hΩ hf hsurj
  exact OMA.P_mo_391839.main_proof n X Ω f K hΩ hf hsurj
