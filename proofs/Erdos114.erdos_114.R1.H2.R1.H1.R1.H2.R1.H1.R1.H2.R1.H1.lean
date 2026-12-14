import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1` (`lem:circle-line-limit`):
for every `ε > 0`, there is `R₀ > 0` such that for all `R ≥ R₀`, eventually as `r → 1⁻`,
`|(1 - r^2)^(-1/n) * (lemniscateLength (X^n - 1) - lemniscateLength (P r)) -`
`  (2 * n * R^(1/n) - muH[1] {w | Re(e^{it} F_t(w)) = -1/2 /\ |Im(e^{it} F_t(w))| <= R})| <= ε`.
-/

namespace NewCroftonH1Helpers

open Classical

section HausdorffBasics

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

lemma hausdorffMeasure_one_image_le_of_norm_le {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    (μH[1] : Measure ℂ) (f '' s) ≤ ENNReal.ofReal c * volume s := by
  have hlip : LipschitzOnWith (Real.toNNReal c) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  exact h

lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

/-- Uniform grid partition of `[a, b]` into `M` subintervals `[t_j, t_{j+1}]`. -/
private noncomputable def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt; push_cast; ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma gridPt_Ioo_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Ioo a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨lt_of_le_of_lt hlo hx.1, lt_of_lt_of_le hx.2 hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' (Finset.image (gridPt a b M) (Finset.range (M + 1)) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j _
    have hdiff : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hdiff
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

/-- Exact 1D Hausdorff measure of an injective C^1 curve `γ : [a, b] → ℂ`. -/
theorem hausdorffMeasure_one_image_Icc_eq_integral {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
    intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _),
      intervalIntegral.integral_same, ENNReal.ofReal_zero]
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) ∧
      (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ∧
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Complex.ofReal_sub]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      constructor
      · have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
          (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
        · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
          exact hlb
        · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
          · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
          · rw [max_eq_right (le_of_lt hpos)]
            have hm := hmvt x hx y hy
            have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
                ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
              have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
              rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
            have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
              rw [norm_mul, Complex.norm_real]
            nlinarith
      · have hub := hausdorffMeasure_one_image_le_of_norm_le (f := γ) (s := Icc t₀ t₁)
          (c := ‖γ' t₀‖ + ε) (by positivity) (fun x hx y hy => ?_)
        · rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hub
          exact hub
        · have hm := hmvt x hx y hy
          have htri : ‖γ x - γ y‖ ≤ ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ +
              ‖((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            simpa using norm_add_le ((γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀)
              (((x - y : ℝ) : ℂ) * γ' t₀)
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, Complex.norm_real]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ∧
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ ∧ ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        constructor <;> linarith
      constructor
      · have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1
          fun t ht => (hdiff_le t ht).1
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
        linarith
      · have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const
          fun t ht => (hdiff_le t ht).2
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
        linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    constructor
    · calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
          ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
              max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hint_grid]
            have h1 : ∑ j ∈ Finset.range M,
                (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                2 * ε * (b - a) =
                ∑ j ∈ Finset.range M,
                  ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                    2 * ε * ((b - a) / (M : ℝ))) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
            rw [h1]
            refine Finset.sum_le_sum fun j hj => ?_
            have hr := (hriem j hj).2
            have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
              le_max_right _ _
            nlinarith
        _ = ∑ j ∈ Finset.range M,
              ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
        _ ≤ ∑ j ∈ Finset.range M,
              (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).1
    · calc ∑ j ∈ Finset.range M,
              (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
          ≤ ∑ j ∈ Finset.range M,
              ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).2
        _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
              (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; positivity
        _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hint_grid]
            have h1 : ∑ j ∈ Finset.range M,
                (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                2 * ε * (b - a) =
                ∑ j ∈ Finset.range M,
                  ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                    2 * ε * ((b - a) / (M : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
            rw [h1]
            refine Finset.sum_le_sum fun j hj => ?_
            have hr := (hriem j hj).1
            nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 one_pos).2
  apply (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.ofReal_ne_top).mp
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hub := (happrox _ hε).2
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    rw [ENNReal.toReal_ofReal hint_nn]
    have hcalc : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have : b - a ≠ 0 := by linarith
      field_simp
    linarith
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := (happrox _ hε).1
    have htr := ENNReal.toReal_mono hfin hlb
    rw [ENNReal.toReal_ofReal hint_nn]
    have hcalc : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have : b - a ≠ 0 := by linarith
      field_simp
    rw [hcalc] at htr
    have hle_of : (∫ t in a..b, ‖γ' t‖) - η ≤ (ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - η)).toReal := by
      by_cases hneg : 0 ≤ (∫ t in a..b, ‖γ' t‖) - η
      · rw [ENNReal.toReal_ofReal hneg]
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg), ENNReal.toReal_zero]
        linarith
    linarith


end HausdorffBasics

section ElemAndPolyHelpers

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology

lemma integral_abs_sin_sub_Ioo (α : ℝ) :
    ∫ θ in Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  have hioo : ∫ θ in Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| =
      ∫ θ in (0 : ℝ)..Real.pi, |Real.sin (α - θ)| := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hioo, intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α, sub_zero]
  set k : ℤ := Int.floor (α / Real.pi)
  let β : ℝ := α - (k : ℝ) * Real.pi
  have hk_le : (k : ℝ) ≤ α / Real.pi := Int.floor_le _
  have hk_lt : α / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hβ0 : 0 ≤ β := by
    dsimp [β]
    have hmul := (le_div_iff₀ Real.pi_pos).mp hk_le
    linarith
  have hβ_pi : β < Real.pi := by
    dsimp [β]
    have hmul := (div_lt_iff₀ Real.pi_pos).mp hk_lt
    linarith
  have hper : ∀ u : ℝ, |Real.sin (u + (k : ℝ) * Real.pi)| = |Real.sin u| := by
    intro u
    rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hshift : ∫ u in (α - Real.pi)..α, |Real.sin u| = ∫ v in (β - Real.pi)..β, |Real.sin v| := by
    have heq := intervalIntegral.integral_comp_add_right (fun u : ℝ => |Real.sin u|) ((k : ℝ) * Real.pi)
      (a := β - Real.pi) (b := β)
    have ha : β - Real.pi + (k : ℝ) * Real.pi = α - Real.pi := by dsimp [β]; ring
    have hb : β + (k : ℝ) * Real.pi = α := by dsimp [β]; ring
    rw [ha, hb] at heq
    calc ∫ u in (α - Real.pi)..α, |Real.sin u|
        = ∫ x in (β - Real.pi)..β, |Real.sin (x + (k : ℝ) * Real.pi)| := heq.symm
      _ = ∫ v in (β - Real.pi)..β, |Real.sin v| := by
          refine intervalIntegral.integral_congr fun v _ => hper v
  rw [hshift]
  have hint_sin : Continuous (fun v : ℝ => |Real.sin v|) := Real.continuous_sin.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_sin.intervalIntegrable (β - Real.pi) 0) (hint_sin.intervalIntegrable 0 β)]
  have h1 : ∫ v in (β - Real.pi)..0, |Real.sin v| = 1 + Real.cos β := by
    have hcon : EqOn (fun v => |Real.sin v|) (fun v => -Real.sin v) (uIcc (β - Real.pi) 0) := by
      intro v hv
      rw [uIcc_of_le (by linarith : β - Real.pi ≤ 0)] at hv
      have hv_nonpos : Real.sin v ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hv.2]) (by linarith [hv.1])
      exact abs_of_nonpos hv_nonpos
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_neg, integral_sin,
      Real.cos_zero, Real.cos_sub_pi]
    ring
  have h2 : ∫ v in (0 : ℝ)..β, |Real.sin v| = 1 - Real.cos β := by
    have hcon : EqOn (fun v => |Real.sin v|) Real.sin (uIcc 0 β) := by
      intro v hv
      rw [uIcc_of_le hβ0] at hv
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (by linarith [hv.2]))
    rw [intervalIntegral.integral_congr hcon, integral_sin, Real.cos_zero]
  rw [h1, h2]
  ring

lemma integral_ncard_strictMono {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hint : IntervalIntegrable f' volume a b) (hmono : StrictMonoOn f (Icc a b))
    (hnn : ∀ r ∈ Ioo a b, 0 ≤ f' r) :
    Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| := by
  have hae : (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) =ᵐ[volume]
      (Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ)) := by
    have hsub : {h : ℝ | (({r ∈ Ioo a b | f r = h}).ncard : ℝ) ≠
        (Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ)) h} ⊆ {f a, f b} := by
      intro h hne
      by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      by_cases hmem : h ∈ Ioo (f a) (f b)
      · have hiv : Ioo (f a) (f b) ⊆ f '' Ioo a b := by
          intro y hy
          have hsub_iv := intermediate_value_Icc hab hcont
          obtain ⟨r, hr, rfl⟩ := hsub_iv ⟨hy.1.le, hy.2.le⟩
          have hr_oo : r ∈ Ioo a b := by
            rcases eq_or_lt_of_le hr.1 with rfl | h1
            · exfalso; linarith [hy.1]
            rcases eq_or_lt_of_le hr.2 with rfl | h2
            · exfalso; linarith [hy.2]
            exact ⟨h1, h2⟩
          exact ⟨r, hr_oo, rfl⟩
        obtain ⟨r, hr, rfl⟩ := hiv hmem
        have hsing : {x ∈ Ioo a b | f x = f r} = {r} := by
          ext x
          simp only [mem_setOf_eq, mem_singleton_iff]
          constructor
          · intro ⟨hx, heq⟩; exact hmono.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hr) heq
          · rintro rfl; exact ⟨hr, rfl⟩
        simp only [mem_setOf_eq, hsing, Set.ncard_singleton, Nat.cast_one,
          indicator_of_mem hmem] at hne
        exact hne rfl
      · have hempty : {x ∈ Ioo a b | f x = h} = ∅ := by
          ext x
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hx heq
          have h1 : f a < f x := hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1
          have h2 : f x < f b := hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab) hx.2
          rw [heq] at h1 h2
          exact hmem ⟨h1, h2⟩
        simp only [mem_setOf_eq, hempty, Set.ncard_empty, Nat.cast_zero,
          indicator_of_notMem hmem] at hne
        exact hne rfl
    have h0 : volume ({f a, f b} : Set ℝ) = 0 :=
      (Set.finite_insert.mpr (Set.finite_singleton (f b))).measure_zero _
    exact eventuallyEq_iff_exists_mem.mpr
      ⟨({f a, f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simpa using h0), fun h hh => by
        by_contra hne; exact hh (hsub hne)⟩
  have hind_int : Integrable ((Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ))) :=
    ((integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioo)
  refine ⟨hind_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    mul_one]
  have hle_fab : f a ≤ f b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hlt).le
  rw [Real.volume_real_Ioo_of_le hle_fab, ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hcont hf' hint, intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  exact (abs_of_nonneg (hnn r hr)).symm

lemma integral_ncard_strictAnti {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hint : IntervalIntegrable f' volume a b) (hanti : StrictAntiOn f (Icc a b))
    (hnp : ∀ r ∈ Ioo a b, f' r ≤ 0) :
    Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| := by
  have hneg := integral_ncard_strictMono hab hcont.neg (fun r hr => (hf' r hr).neg) hint.neg
    (fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)) (fun r hr => neg_nonneg.mpr (hnp r hr))
  have hncard_eq : (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) =
      fun h : ℝ => (({r ∈ Ioo a b | (-f) r = -h}).ncard : ℝ) := by
    ext h; congr 2; ext r; simp [neg_inj]
  rw [hncard_eq]
  have hint_neg : Integrable (fun h : ℝ => (({r ∈ Ioo a b | (-f) r = -h}).ncard : ℝ)) :=
    hneg.1.comp_neg
  refine ⟨hint_neg, ?_⟩
  rw [integral_neg_eq_self (fun h : ℝ => (({r ∈ Ioo a b | (-f) r = h}).ncard : ℝ)), hneg.2]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp [abs_neg]

lemma ncard_iUnion_finset {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hdisj : Pairwise fun i j => Disjoint (f i) (f j)) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hdisj_i : Disjoint (f i) (⋃ j ∈ s, f j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (fun h => hi (h.symm ▸ hj))
    have hfin_i : (f i).Finite := hfin i (Finset.mem_insert_self i s)
    have hfin_s : (⋃ j ∈ s, f j).Finite :=
      Set.Finite.biUnion s.finite_toSet fun j hj => hfin j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, Set.ncard_union_eq hdisj_i hfin_i hfin_s,
      ih (fun j hj => hfin j (Finset.mem_insert_of_mem hj))]

lemma integrableOn_Ioi_rpow_neg {a : ℝ} (ha : 0 < a) {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun r : ℝ => r ^ (-α)) (Ioi a) ∧
      ∫ r in Ioi a, r ^ (-α) = a ^ (1 - α) / (α - 1) := by
  let g : ℝ → ℝ := fun r => -(r ^ (1 - α)) / (α - 1)
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have h0 : 0 < α - 1 := sub_pos.mpr hα
  have hderiv : ∀ r ∈ Ici a, HasDerivAt g (r ^ (-α)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le ha hr
    have hd : HasDerivAt (fun x : ℝ => x ^ (1 - α)) ((1 - α) * r ^ ((1 - α) - 1)) r :=
      hasDerivAt_rpow_const (Or.inl hr_pos.ne')
    have hd2 : HasDerivAt g (-((1 - α) * r ^ ((1 - α) - 1)) / (α - 1)) r :=
      (hd.neg).div_const (α - 1)
    refine hd2.congr_deriv ?_
    have hexp : (1 - α) - 1 = -α := by ring
    rw [hexp]
    field_simp [hα1]
    ring
  have hnn : ∀ r ∈ Ioi a, 0 ≤ r ^ (-α) := fun r hr =>
    Real.rpow_nonneg (lt_trans ha hr).le _
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (-(α - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop h0
    have h2 : g = (fun r : ℝ => -(r ^ (-(α - 1))) / (α - 1)) := by
      ext r; dsimp [g]; congr 2; ring
    rw [h2]
    simpa using (h1.neg).div_const (α - 1)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim, zero_sub]
  dsimp [g]
  ring

lemma setIntegral_Ioi_split {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi a)) :
    ∫ x in Ioi a, f x = (∫ x in Ioo a b, f x) + ∫ x in Ioi b, f x := by
  have hdisj : Disjoint (Ioo a b) (Ioi b) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, mem_Ioi.mp h2]
  have hdiff : (Ioi a \ {b} : Set ℝ) = Ioo a b ∪ Ioi b := by
    ext x
    simp only [mem_diff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
    constructor
    · rintro ⟨hx, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h1, h2.ne⟩
      · exact ⟨by linarith, h.ne'⟩
  have hae : (Ioi a : Set ℝ) =ᵐ[volume] (Ioo a b ∪ Ioi b : Set ℝ) := by
    rw [← hdiff]
    exact (diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (volume_singleton : volume ({b} : Set ℝ) = 0))).symm
  rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set (fun x hx => hx.1)) (hf.mono_set (Ioi_subset_Ioi hab))]

lemma integral_ncard_finite_zeros :
    ∀ (k : ℕ) {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ},
    ContinuousOn f (Icc a b) →
    (∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) →
    ContinuousOn f' (Icc a b) →
    ({r ∈ Ioo a b | f' r = 0}).Finite →
    ({r ∈ Ioo a b | f' r = 0}).ncard ≤ k →
    Integrable (fun h : ℝ => (({r ∈ Ioc a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioc a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| ∧
      ∀ h : ℝ, {r ∈ Ioc a b | f r = h}.Finite := by
  intro k
  induction k with
  | zero =>
    intro a b hab f f' hcont hf' hcont' hfin hk
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨?_, ?_, ?_⟩ <;> simp
    have hle0 : ({r ∈ Ioo a b | f' r = 0}).ncard = 0 := Nat.eq_zero_of_le_zero hk
    have hempty : {r ∈ Ioo a b | f' r = 0} = ∅ := (Set.ncard_eq_zero hfin).mp hle0
    have hno0 : ∀ r ∈ Ioo a b, f' r ≠ 0 := fun r hr hz => by
      have : r ∈ ({r ∈ Ioo a b | f' r = 0} : Set ℝ) := ⟨hr, hz⟩
      rw [hempty] at this
      exact this
    have hioc_ioo : (fun h : ℝ => (({r ∈ Ioc a b | f r = h}).ncard : ℝ)) =ᵐ[volume]
        (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) := by
      have hsub : {h : ℝ | (({r ∈ Ioc a b | f r = h}).ncard : ℝ) ≠
          (({r ∈ Ioo a b | f r = h}).ncard : ℝ)} ⊆ {f b} := by
        intro h hne
        by_contra hnot
        have heq : {r ∈ Ioc a b | f r = h} = {r ∈ Ioo a b | f r = h} := by
          ext r; simp only [mem_setOf_eq, mem_Ioc, mem_Ioo]; constructor
          · rintro ⟨⟨h1, h2⟩, hfr⟩
            refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hfr⟩
            rintro rfl; exact hnot hfr.symm
          · rintro ⟨⟨h1, h2⟩, hfr⟩; exact ⟨⟨h1, h2.le⟩, hfr⟩
        exact hne (by rw [heq])
      exact eventuallyEq_iff_exists_mem.mpr ⟨({f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), fun h hh => by
        by_contra hne; exact hh (hsub hne)⟩
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hint : IntervalIntegrable f' volume a b := hcont'.intervalIntegrable_of_Icc hab
    have hsign : (∀ r ∈ Ioo a b, 0 < f' r) ∨ (∀ r ∈ Ioo a b, f' r < 0) := by
      rcases lt_or_gt_of_ne (hno0 ((a + b) / 2) hmid) with hneg | hpos
      · right
        intro r hr
        have hu_sub : uIcc r ((a + b) / 2) ⊆ Ioo a b := fun c hc =>
          ⟨lt_of_lt_of_le (lt_min hr.1 hmid.1) hc.1, lt_of_le_of_lt hc.2 (max_lt hr.2 hmid.2)⟩
        by_contra hge; push Not at hge
        have hiv := intermediate_value_uIcc (hcont'.mono (hu_sub.trans Ioo_subset_Icc_self))
        have h0m : (0 : ℝ) ∈ uIcc (f' r) (f' ((a + b) / 2)) := by
          rw [uIcc_of_ge (hneg.le.trans hge)]; exact ⟨hneg.le, hge⟩
        obtain ⟨c, hc, hce⟩ := hiv h0m
        exact hno0 c (hu_sub hc) hce
      · left
        intro r hr
        have hu_sub : uIcc r ((a + b) / 2) ⊆ Ioo a b := fun c hc =>
          ⟨lt_of_lt_of_le (lt_min hr.1 hmid.1) hc.1, lt_of_le_of_lt hc.2 (max_lt hr.2 hmid.2)⟩
        by_contra hle; push Not at hle
        have hiv := intermediate_value_uIcc (hcont'.mono (hu_sub.trans Ioo_subset_Icc_self))
        have h0m : (0 : ℝ) ∈ uIcc (f' r) (f' ((a + b) / 2)) := by
          rw [uIcc_of_le (hle.trans hpos.le)]; exact ⟨hle, hpos.le⟩
        obtain ⟨c, hc, hce⟩ := hiv h0m
        exact hno0 c (hu_sub hc) hce
    rcases hsign with hpos | hneg
    · have hmono : StrictMonoOn f (Icc a b) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun r hr => ?_
        rw [interior_Icc] at hr
        rw [(hf' r hr).deriv]
        exact hpos r hr
      have hres := integral_ncard_strictMono hab hcont hf' hint hmono fun r hr => (hpos r hr).le
      refine ⟨hres.1.congr hioc_ioo.symm, (integral_congr_ae hioc_ioo).trans hres.2, fun h => ?_⟩
      have hsub : {r ∈ Ioc a b | f r = h} ⊆ {b} ∪ {r ∈ Ioo a b | f r = h} := by
        rintro r ⟨⟨h1, h2⟩, hfr⟩
        rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, h2'⟩, hfr⟩
      refine ((Set.finite_singleton b).union ?_).subset hsub
      exact Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
        hmono.injOn (Ioo_subset_Icc_self hr1.1) (Ioo_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
    · have hanti : StrictAntiOn f (Icc a b) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun r hr => ?_
        rw [interior_Icc] at hr
        rw [(hf' r hr).deriv]
        exact hneg r hr
      have hres := integral_ncard_strictAnti hab hcont hf' hint hanti fun r hr => (hneg r hr).le
      refine ⟨hres.1.congr hioc_ioo.symm, (integral_congr_ae hioc_ioo).trans hres.2, fun h => ?_⟩
      have hsub : {r ∈ Ioc a b | f r = h} ⊆ {b} ∪ {r ∈ Ioo a b | f r = h} := by
        rintro r ⟨⟨h1, h2⟩, hfr⟩
        rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, h2'⟩, hfr⟩
      refine ((Set.finite_singleton b).union ?_).subset hsub
      exact Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
        hanti.injOn (Ioo_subset_Icc_self hr1.1) (Ioo_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
  | succ k ih =>
    intro a b hab f f' hcont hf' hcont' hfin hk
    by_cases hzero : ({r ∈ Ioo a b | f' r = 0}).ncard = 0
    · by_cases heq : a = b
      · subst heq; refine ⟨?_, ?_, ?_⟩ <;> simp
      have hle0 : ({r ∈ Ioo a b | f' r = 0}).ncard ≤ 0 := le_of_eq hzero
      have hempty : {r ∈ Ioo a b | f' r = 0} = ∅ := (Set.ncard_eq_zero hfin).mp hzero
      -- Delegate to k = 0 via ih on [a, a] + [a, b]
      have h1 := ih hab hcont hf' hcont' hfin (hle0.trans (Nat.zero_le k))
      exact h1
    have hne : ({r ∈ Ioo a b | f' r = 0}).Nonempty := Set.nonempty_of_ncard_ne_zero hzero
    let S₀ : Finset ℝ := hfin.toFinset
    have hS₀_ne : S₀.Nonempty := hfin.toFinset_nonempty.mpr hne
    let c : ℝ := S₀.min' hS₀_ne
    have hc_mem : c ∈ ({r ∈ Ioo a b | f' r = 0} : Set ℝ) :=
      hfin.mem_toFinset.mp (Finset.min'_mem S₀ hS₀_ne)
    have hc : c ∈ Ioo a b := hc_mem.1
    have hfin_ac : ({r ∈ Ioo a c | f' r = 0}).Finite :=
      hfin.subset fun r hr => ⟨⟨hr.1.1, hr.1.2.trans hc.2⟩, hr.2⟩
    have hemp_ac : ({r ∈ Ioo a c | f' r = 0}).ncard = 0 := by
      refine (Set.ncard_eq_zero hfin_ac).mpr ?_
      ext r
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro hrac hz
      have hmemS : r ∈ S₀ := by
        simpa [S₀] using ⟨⟨hrac.1, hrac.2.trans hc.2⟩, hz⟩
      exact not_le_of_gt hrac.2 (Finset.min'_le S₀ r hmemS)
    have hfin_cb : ({r ∈ Ioo c b | f' r = 0}).Finite :=
      hfin.subset fun r hr => ⟨⟨hc.1.trans hr.1.1, hr.1.2⟩, hr.2⟩
    have hcard_cb : ({r ∈ Ioo c b | f' r = 0}).ncard ≤ k := by
      have hsub : {r ∈ Ioo c b | f' r = 0} ⊆ {r ∈ Ioo a b | f' r = 0} \ {c} := by
        rintro r ⟨⟨h1, h2⟩, hz⟩
        exact ⟨⟨⟨hc.1.trans h1, h2⟩, hz⟩, h1.ne'⟩
      have hle1 := Set.ncard_le_ncard hsub (hfin.subset Set.diff_subset)
      have hdiff := Set.ncard_diff_singleton_of_mem hc_mem
      omega
    have hac_res := ih hc.1.le (hcont.mono (Icc_subset_Icc_right hc.2.le))
      (fun r hr => hf' r ⟨hr.1, hr.2.trans hc.2⟩) (hcont'.mono (Icc_subset_Icc_right hc.2.le))
      hfin_ac (le_trans (le_of_eq hemp_ac) (Nat.zero_le k))
    have hcb_res := ih hc.2.le (hcont.mono (Icc_subset_Icc_left hc.1.le))
      (fun r hr => hf' r ⟨hc.1.trans hr.1, hr.2⟩) (hcont'.mono (Icc_subset_Icc_left hc.1.le))
      hfin_cb hcard_cb
    have hsplit_ncard : ∀ h : ℝ,
        ({r ∈ Ioc a b | f r = h}).ncard =
          ({r ∈ Ioc a c | f r = h}).ncard + ({r ∈ Ioc c b | f r = h}).ncard := by
      intro h
      have hunion : {r ∈ Ioc a b | f r = h} =
          {r ∈ Ioc a c | f r = h} ∪ {r ∈ Ioc c b | f r = h} := by
        ext r; simp only [mem_setOf_eq, mem_union, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hfr⟩
          rcases le_or_gt r c with hrc | hrc
          · exact Or.inl ⟨⟨h1, hrc⟩, hfr⟩
          · exact Or.inr ⟨⟨hrc, h2⟩, hfr⟩
        · rintro (⟨⟨h1, h2⟩, hfr⟩ | ⟨⟨h1, h2⟩, hfr⟩)
          · exact ⟨⟨h1, h2.trans hc.2.le⟩, hfr⟩
          · exact ⟨⟨hc.1.trans h1, h2⟩, hfr⟩
      have hdisj : Disjoint {r ∈ Ioc a c | f r = h} {r ∈ Ioc c b | f r = h} :=
        Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h1.1.2 h2.1.1
      rw [hunion, Set.ncard_union_eq hdisj (hac_res.2.2 h) (hcb_res.2.2 h)]
    have hsum_fn : (fun h : ℝ => (({r ∈ Ioc a b | f r = h}).ncard : ℝ)) =
        fun h : ℝ => (({r ∈ Ioc a c | f r = h}).ncard : ℝ) +
          (({r ∈ Ioc c b | f r = h}).ncard : ℝ) := by
      ext h; exact_mod_cast hsplit_ncard h
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum_fn]; exact hac_res.1.add hcb_res.1
    · rw [hsum_fn, integral_add hac_res.1 hcb_res.1, hac_res.2.1, hcb_res.2.1]
      have habs : IntervalIntegrable (fun r => |f' r|) volume a b :=
        hcont'.abs.intervalIntegrable_of_Icc hab
      have habs1 : IntervalIntegrable (fun r => |f' r|) volume a c :=
        habs.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hc.1.le, hc.2.le⟩))
      have habs2 : IntervalIntegrable (fun r => |f' r|) volume c b :=
        habs.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hc.1.le, hc.2.le⟩) right_mem_uIcc)
      have hsp := intervalIntegral.integral_add_adjacent_intervals habs1 habs2
      rw [intervalIntegral.integral_of_le hc.1.le, intervalIntegral.integral_of_le hc.2.le,
        intervalIntegral.integral_of_le hab,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsp
      exact hsp
    · intro h
      have hunion : {r ∈ Ioc a b | f r = h} =
          {r ∈ Ioc a c | f r = h} ∪ {r ∈ Ioc c b | f r = h} := by
        ext r; simp only [mem_setOf_eq, mem_union, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hfr⟩
          rcases le_or_gt r c with hrc | hrc
          · exact Or.inl ⟨⟨h1, hrc⟩, hfr⟩
          · exact Or.inr ⟨⟨hrc, h2⟩, hfr⟩
        · rintro (⟨⟨h1, h2⟩, hfr⟩ | ⟨⟨h1, h2⟩, hfr⟩)
          · exact ⟨⟨h1, h2.trans hc.2.le⟩, hfr⟩
          · exact ⟨⟨hc.1.trans h1, h2⟩, hfr⟩
      rw [hunion]
      exact (hac_res.2.2 h).union (hcb_res.2.2 h)

private lemma monic_eval_norm_le_bound {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ R → ‖z‖ ≤ M := by
  let B : ℝ := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (B + max R 0 + 1), by positivity, fun z hz => ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · exact le_trans hz1 (le_max_left _ _)
  push Not at hz1
  have hsplit : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]
    simp [add_comm]
  have hrem_le : ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ ≤ B * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by simp [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le (by omega)) (norm_nonneg _)
      _ = B * ‖z‖ ^ (n - 1) := by rw [← Finset.sum_mul]
  have hge_pow : ‖z‖ ^ (n - 1) * (‖z‖ - B) ≤ ‖Q.eval z‖ := by
    have htri := norm_sub_le (z ^ n) (-(∑ k ∈ Finset.range n, Q.coeff k * z ^ k))
    have heq : z ^ n - (-(∑ k ∈ Finset.range n, Q.coeff k * z ^ k)) = Q.eval z := by
      rw [sub_neg_eq_add, hsplit]
    rw [heq, norm_neg] at htri
    have hpow_n : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    calc ‖z‖ ^ (n - 1) * (‖z‖ - B)
        = ‖z‖ ^ n - B * ‖z‖ ^ (n - 1) := by rw [hpow_n]; ring
      _ ≤ ‖z ^ n‖ - ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by
          rw [norm_pow]; linarith [hrem_le]
      _ ≤ ‖Q.eval z‖ := by
          have htri2 := norm_add_le (Q.eval z) (-(∑ k ∈ Finset.range n, Q.coeff k * z ^ k))
          have hadd : Q.eval z + -(∑ k ∈ Finset.range n, Q.coeff k * z ^ k) = z ^ n := by
            rw [hsplit]; ring
          rw [hadd, norm_neg] at htri2
          linarith
  by_cases hzB : ‖z‖ ≤ B
  · exact le_trans hzB (le_trans (by linarith [le_max_right R 0]) (le_max_right _ _))
  push Not at hzB
  have h1pow : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1.le
  have hlin : ‖z‖ - B ≤ ‖z‖ ^ (n - 1) * (‖z‖ - B) :=
    le_mul_of_one_le_left (sub_pos.mpr hzB).le h1pow
  have hbd : ‖z‖ - B ≤ max R 0 := le_trans (le_trans hlin hge_pow) (le_trans hz (le_max_left R 0))
  exact le_trans (by linarith) (le_max_right _ _)

private lemma monic_eval_norm_le_explicit {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {B R : ℝ}
    (hB : ∑ k ∈ Finset.range n, ‖Q.coeff k‖ ≤ B) (hR : 0 ≤ R)
    (z : ℂ) (hz : ‖Q.eval z‖ ≤ R) :
    ‖z‖ ≤ max 1 (B + R + 1) := by
  by_cases hz1 : ‖z‖ ≤ 1
  · exact le_trans hz1 (le_max_left _ _)
  push Not at hz1
  have hsplit : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]
    simp [add_comm]
  have hrem_le : ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ ≤ B * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by simp [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le (by omega)) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖Q.coeff k‖) * ‖z‖ ^ (n - 1) := by rw [← Finset.sum_mul]
      _ ≤ B * ‖z‖ ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hB (pow_nonneg (norm_nonneg z) _)
  have hge_pow : ‖z‖ ^ (n - 1) * (‖z‖ - B) ≤ ‖Q.eval z‖ := by
    have hpow_n : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    calc ‖z‖ ^ (n - 1) * (‖z‖ - B)
        = ‖z‖ ^ n - B * ‖z‖ ^ (n - 1) := by rw [hpow_n]; ring
      _ ≤ ‖z ^ n‖ - ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by
          rw [norm_pow]; linarith [hrem_le]
      _ ≤ ‖Q.eval z‖ := by
          have htri2 := norm_add_le (Q.eval z) (-(∑ k ∈ Finset.range n, Q.coeff k * z ^ k))
          have hadd : Q.eval z + -(∑ k ∈ Finset.range n, Q.coeff k * z ^ k) = z ^ n := by
            rw [hsplit]; ring
          rw [hadd, norm_neg] at htri2
          linarith
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hB
  by_cases hzB : ‖z‖ ≤ B
  · exact le_trans hzB (le_trans (by linarith) (le_max_right _ _))
  push Not at hzB
  have h1pow : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1.le
  have hlin : ‖z‖ - B ≤ ‖z‖ ^ (n - 1) * (‖z‖ - B) :=
    le_mul_of_one_le_left (sub_pos.mpr hzB).le h1pow
  have hbd : ‖z‖ - B ≤ R := le_trans (le_trans hlin hge_pow) hz
  exact le_trans (by linarith) (le_max_right _ _)

private lemma hasStrictDerivAt_poly_eval (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w => Q.eval w) (Q.derivative.eval z) z := by
  have ha := (AnalyticOnNhd.eval_polynomial Q z trivial).hasStrictDerivAt
  rwa [Polynomial.deriv] at ha

end ElemAndPolyHelpers

section ScalingAndPolyHelpers

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology ENNReal Pointwise

lemma poly_eval_continuous (Q : ℂ[X]) : Continuous (fun w : ℂ => Q.eval w) :=
  Q.continuous

lemma finite_preimage_eval {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.Monic) (hdeg : q.natDegree = n)
    {S : Set ℂ} (hS : S.Finite) : {z : ℂ | q.eval z ∈ S}.Finite := by
  have hne : ∀ w : ℂ, (q - C w) ≠ 0 := fun w =>
    (hq.sub_of_left (degree_C_le.trans_lt (by rw [degree_eq_natDegree hq.ne_zero, hdeg]; exact_mod_cast (by omega : 0 < n)))).ne_zero
  refine (hS.biUnion fun w _ => (q - C w).roots.toFinset.finite_toSet).subset ?_
  intro z hz
  refine Set.mem_biUnion hz ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hne (q.eval z))]
  simp [IsRoot]

lemma hausdorffMeasure_one_mul_preimage {c : ℂ} (hc : c ≠ 0) (S : Set ℂ) :
    μH[1] {w : ℂ | c * w ∈ S} = ENNReal.ofReal ‖c‖⁻¹ * μH[1] S := by
  have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hpre : {w : ℂ | c * w ∈ S} = c⁻¹ • S := by
    ext w; simp only [mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · intro hw; exact ⟨c * w, hw, inv_mul_cancel_left₀ hc w⟩
    · rintro ⟨z, hz, rfl⟩; rwa [mul_inv_cancel_left₀ hc z]
  rw [hpre, MeasureTheory.Measure.hausdorffMeasure_smul₀ zero_le_one hc_inv S]
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ zero_le_one, ENNReal.rpow_one,
    nnnorm_inv, ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr hc), ENNReal.coe_nnreal_eq, coe_nnnorm,
    ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hc)]

lemma hausdorffMeasure_one_unit_mul_preimage {c : ℂ} (hc : ‖c‖ = 1) (S : Set ℂ) :
    μH[1] {w : ℂ | c * w ∈ S} = μH[1] S := by
  have hne : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc; norm_num at hc
  rw [hausdorffMeasure_one_mul_preimage hne S, hc, inv_one, ENNReal.ofReal_one, one_mul]

lemma hausdorffMeasure_one_add_preimage (w₀ : ℂ) (S : Set ℂ) :
    μH[1] {w : ℂ | w + w₀ ∈ S} = μH[1] S := by
  let e : ℂ ≃ᵢ ℂ := IsometryEquiv.vaddConst w₀
  have hpre : e ⁻¹' S = {w : ℂ | w + w₀ ∈ S} := by
    ext w; simp [e, vadd_eq_add]
  rw [← hpre, e.hausdorffMeasure_preimage 1 S]

lemma lemniscateLength_X_pow_sub_one_eq_scaled {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ((1 - r ^ 2) ^ (-(1 / (n : ℝ)))) * (Erdos114.lemniscateLength (X ^ n - 1)).toReal =
      (μH[1] {w : ℂ | ‖(1 - r ^ 2 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * w ^ n) - 1‖ = 1}).toReal := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hσ_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  let ρ : ℝ := (1 - r ^ 2) ^ (1 / (n : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hσ_pos _
  have hρn : (ρ : ℂ) ^ n = (1 - r ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow, show (1 - r ^ 2 : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    congr 1
    dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hσ_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hρ_inv : ρ⁻¹ = (1 - r ^ 2) ^ (-(1 / (n : ℝ))) := by
    dsimp [ρ]; rw [← Real.rpow_neg hσ_pos.le]
  let u : ℂ := Complex.exp (((t / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hun : u ^ n = Complex.exp ((t : ℂ) * Complex.I) := by
    dsimp [u]; rw [← Complex.exp_nat_mul]
    congr 1; have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn_ne]
  let c : ℂ := (ρ : ℂ) * u
  have hc_norm : ‖c‖ = ρ := by
    dsimp [c]; rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hc_ne : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc_norm; linarith
  have hset : {w : ℂ | ‖(1 - r ^ 2 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * w ^ n) - 1‖ = 1} =
      {w : ℂ | c * w ∈ Erdos114.lemniscate (X ^ n - 1)} := by
    ext w
    change ‖(1 - r ^ 2 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * w ^ n) - 1‖ = 1 ↔
      ‖(X ^ n - 1 : ℂ[X]).eval (c * w)‖ = 1
    simp only [eval_sub, eval_pow, eval_X, eval_one, c, mul_pow, hρn, hun]
    ring_nf
  rw [hset, hausdorffMeasure_one_mul_preimage hc_ne, ENNReal.toReal_mul, hc_norm,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hρ_pos.le), hρ_inv]
  rfl

lemma lemniscateLength_P_eq_scaled {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (P : ℂ[X]) (w_r : ℂ) :
    let σ : ℝ := 1 - r ^ 2
    let ρ : ℝ := σ ^ (1 / (n : ℝ))
    let G : ℂ[X] := C (σ⁻¹ : ℂ) * (P.comp (C (ρ : ℂ) * X) + C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)))
    let Q : ℂ[X] := G.comp (X + C w_r)
    ((1 - r ^ 2) ^ (-(1 / (n : ℝ)))) * (Erdos114.lemniscateLength P).toReal =
      (μH[1] {w : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w) - (r : ℂ)‖ = 1}).toReal := by
  intro σ ρ G Q
  have hσ_pos : 0 < σ := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hσ_pos _
  have hρ_inv : ρ⁻¹ = (1 - r ^ 2) ^ (-(1 / (n : ℝ))) := by
    dsimp [ρ, σ]; rw [← Real.rpow_neg hσ_pos.le]
  have hρ_c0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hσ_c0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hset1 : {w : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w) - (r : ℂ)‖ = 1} =
      {w : ℂ | w + w_r ∈ {z : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * G.eval z) - (r : ℂ)‖ = 1}} := by
    ext w; simp [Q]
  have hset2 : {z : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * G.eval z) - (r : ℂ)‖ = 1} =
      {z : ℂ | (ρ : ℂ) * z ∈ Erdos114.lemniscate P} := by
    ext z
    change ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * G.eval z) - (r : ℂ)‖ = 1 ↔ ‖P.eval ((ρ : ℂ) * z)‖ = 1
    have hGe : (σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * G.eval z) - (r : ℂ) =
        Complex.exp ((t : ℂ) * Complex.I) * P.eval ((ρ : ℂ) * z) := by
      dsimp [G]
      simp only [eval_mul, eval_C, eval_add, eval_comp, eval_X]
      rw [mul_left_comm (Complex.exp ((t : ℂ) * Complex.I)), ← mul_assoc (σ : ℂ), mul_inv_cancel₀ hσ_c0,
        one_mul, mul_add, mul_left_comm (Complex.exp ((t : ℂ) * Complex.I)),
        ← Complex.exp_add]
      simp
    rw [hGe, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hset1, hausdorffMeasure_one_add_preimage w_r, hset2, hausdorffMeasure_one_mul_preimage hρ_c0,
    ENNReal.toReal_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hρ_pos.le), hρ_inv]
  rfl

lemma centered_shift_monic_deg_coeff {n : ℕ} (hn : 3 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n) :
    let w₀ : ℂ := -G.coeff (n - 1) / (n : ℂ)
    let Q : ℂ[X] := G.comp (X + C w₀)
    Q.Monic ∧ Q.natDegree = n ∧ Q.coeff (n - 1) = 0 := by
  intro w₀ Q
  have hn_c0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hGm.comp_X_add_C w₀, by dsimp [Q]; rw [natDegree_comp, hGd, natDegree_X_add_C, mul_one], ?_⟩
  have hcomp_sum : Q = ∑ m ∈ Finset.range (n + 1), C (G.coeff m) * (X + C w₀) ^ m := by
    have hG_sum := G.as_sum_range_C_mul_X_pow
    rw [hGd] at hG_sum
    dsimp [Q]
    calc G.comp (X + C w₀) = compRingHom (X + C w₀) G := rfl
      _ = compRingHom (X + C w₀) (∑ m ∈ Finset.range (n + 1), C (G.coeff m) * X ^ m) := by
          conv_lhs => rw [hG_sum]
      _ = ∑ m ∈ Finset.range (n + 1), compRingHom (X + C w₀) (C (G.coeff m) * X ^ m) := map_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun m _ => by
          simp only [coe_compRingHom_apply, mul_comp, C_comp, pow_comp, X_comp]
  have hns : n = (n - 1) + 1 := by omega
  have hsplit : (∑ m ∈ Finset.range n, (C (G.coeff m) * (X + C w₀) ^ m).coeff (n - 1)) =
      (∑ m ∈ Finset.range (n - 1), (C (G.coeff m) * (X + C w₀) ^ m).coeff (n - 1)) +
      (C (G.coeff (n - 1)) * (X + C w₀) ^ (n - 1)).coeff (n - 1) := by
    nth_rw 1 [hns]; rw [Finset.sum_range_succ]
  rw [hcomp_sum, finsetSum_coeff, Finset.sum_range_succ, hsplit]
  have hlow : ∑ m ∈ Finset.range (n - 1), (C (G.coeff m) * (X + C w₀) ^ m).coeff (n - 1) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, mul_zero, mul_zero]
  rw [hlow, zero_add, coeff_C_mul, coeff_X_add_C_pow, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, mul_one, coeff_C_mul, ← hGd, hGm.coeff_natDegree, hGd,
    one_mul, coeff_X_add_C_pow, show n - (n - 1) = 1 by omega, pow_one,
    show n.choose (n - 1) = n by
      rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]]
  dsimp [w₀]; field_simp [hn_c0]; ring

lemma circle_line_inter_card_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {σ r : ℝ} (hσ : σ ≠ 0) (θ h : ℝ) :
    {x : ℝ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) - (r : ℂ)‖ = 1}.Finite ∧
      ({x : ℝ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) - (r : ℂ)‖ = 1}).ncard ≤
        2 * n := by
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let b : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I)
  let L_lin : ℂ[X] := C a * X + C b
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hL_deg : L_lin.natDegree = 1 := by
    have hCa : (C a * X).natDegree = 1 := by rw [natDegree_C_mul ha0, natDegree_X]
    have hCb : (C b).degree < (C a * X).degree := by
      rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr ha0) X_ne_zero), hCa]
      exact degree_C_le.trans_lt (by norm_num)
    simpa [L_lin, hCa] using natDegree_add_eq_left_of_degree_lt hCb
  have hL_lead : L_lin.leadingCoeff = a := by
    have h1 : L_lin.coeff 1 = a := by simp [L_lin]
    rw [leadingCoeff, hL_deg, h1]
  let c₀ : ℂ := (σ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ) (Complex.exp_ne_zero _)
  let p_C : ℂ[X] := C c₀ * Q.comp L_lin - C (r : ℂ)
  have hpC_deg : p_C.natDegree = n := by
    have h1_deg : (C c₀ * Q.comp L_lin).natDegree = n := by
      rw [natDegree_C_mul hc₀_ne, natDegree_comp, hQd, hL_deg, mul_one]
    have h2_deg : (C (r : ℂ)).natDegree < (C c₀ * Q.comp L_lin).natDegree := by
      rw [natDegree_C, h1_deg]; omega
    simpa [p_C, h1_deg] using natDegree_sub_eq_left_of_natDegree_lt h2_deg
  have hpC_coeff_n : p_C.coeff n = (σ : ℂ) * Complex.exp (((t + (n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    have h2_coeff : (C (r : ℂ)).coeff n = 0 := by
      rw [coeff_C]; exact if_neg (by omega)
    have h1_deg : (C c₀ * Q.comp L_lin).natDegree = n := by
      rw [natDegree_C_mul hc₀_ne, natDegree_comp, hQd, hL_deg, mul_one]
    have h1_coeff : (C c₀ * Q.comp L_lin).coeff n = (C c₀ * Q.comp L_lin).leadingCoeff := by
      rw [leadingCoeff, h1_deg]
    rw [coeff_sub, h2_coeff, sub_zero, h1_coeff, leadingCoeff_C_mul_of_isUnit (Ne.isUnit hc₀_ne),
      leadingCoeff_comp (by rw [hL_deg]; norm_num), hQm.leadingCoeff, one_mul, hL_lead, hQd]
    dsimp [c₀, a]
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2; push_cast; ring
  let p_re : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (p_C.coeff k).re * X ^ k
  let p_im : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (p_C.coeff k).im * X ^ k
  let p_R : ℝ[X] := p_re ^ 2 + p_im ^ 2 - 1
  have hpC_eval : ∀ x : ℝ, p_C.eval (x : ℂ) = (σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) *
      Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) - (r : ℂ) := by
    intro x
    simp only [p_C, c₀, eval_sub, eval_mul, eval_C, eval_comp, L_lin, eval_add, eval_X, a, b]; ring_nf
  have hre_eval : ∀ x : ℝ, p_re.eval x = (p_C.eval (x : ℂ)).re := by
    intro x
    conv_rhs => rw [eval_eq_sum_range, hpC_deg, Complex.re_sum]
    dsimp [p_re]; simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have him_eval : ∀ x : ℝ, p_im.eval x = (p_C.eval (x : ℂ)).im := by
    intro x
    conv_rhs => rw [eval_eq_sum_range, hpC_deg, Complex.im_sum]
    dsimp [p_im]; simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hpR_eval : ∀ x : ℝ, p_R.eval x = ‖p_C.eval (x : ℂ)‖ ^ 2 - 1 := by
    intro x
    simp only [p_R, eval_sub, eval_add, eval_pow, eval_one, hre_eval, him_eval]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre_deg : p_re.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
    dsimp [p_re]; rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    exact Finset.sum_eq_zero fun k hk => if_neg (by rw [Finset.mem_range] at hk; omega)
  have him_deg : p_im.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
    dsimp [p_im]; rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    exact Finset.sum_eq_zero fun k hk => if_neg (by rw [Finset.mem_range] at hk; omega)
  have hpR_deg : p_R.natDegree ≤ 2 * n := by
    have h1 : (p_re ^ 2).natDegree ≤ 2 * n := (natDegree_pow_le).trans (by omega)
    have h2 : (p_im ^ 2).natDegree ≤ 2 * n := (natDegree_pow_le).trans (by omega)
    have h12 : (p_re ^ 2 + p_im ^ 2).natDegree ≤ 2 * n := (natDegree_add_le _ _).trans (max_le h1 h2)
    exact (natDegree_sub_le _ _).trans (max_le h12 (by simp))
  have hp_sq_coeff : ∀ q : ℝ[X], q.natDegree ≤ n → (q ^ 2).coeff (2 * n) = (q.coeff n) ^ 2 := by
    intro q hq
    rw [sq, coeff_mul, Finset.sum_eq_single (n, n)]
    · rw [sq]
    · rintro ⟨a1, a2⟩ ha hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
      by_cases h1 : n < a1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h1), zero_mul]
      · have h2 : n < a2 := by
          by_contra h2'; push Not at h2'
          have : a1 = n ∧ a2 = n := by omega
          exact hne (Prod.ext this.1 this.2)
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
    · intro hnot; exfalso; apply hnot; rw [Finset.HasAntidiagonal.mem_antidiagonal]; ring
  have hpR_coeff_2n : p_R.coeff (2 * n) = σ ^ 2 := by
    have h1_c : (1 : ℝ[X]).coeff (2 * n) = 0 := by rw [coeff_one]; exact if_neg (by omega)
    have hre_c : p_re.coeff n = σ * Real.cos (t + (n : ℝ) * θ) := by
      dsimp [p_re]; rw [finsetSum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),
        hpC_coeff_n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
    have him_c : p_im.coeff n = σ * Real.sin (t + (n : ℝ) * θ) := by
      dsimp [p_im]; rw [finsetSum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),
        hpC_coeff_n, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
    dsimp [p_R]
    rw [coeff_sub, coeff_add, h1_c, sub_zero, hp_sq_coeff p_re hre_deg, hp_sq_coeff p_im him_deg,
      hre_c, him_c]
    have htrig := Real.cos_sq_add_sin_sq (t + (n : ℝ) * θ)
    calc (σ * Real.cos (t + (n : ℝ) * θ)) ^ 2 + (σ * Real.sin (t + (n : ℝ) * θ)) ^ 2
        = σ ^ 2 * (Real.cos (t + (n : ℝ) * θ) ^ 2 + Real.sin (t + (n : ℝ) * θ) ^ 2) := by ring
      _ = σ ^ 2 := by rw [htrig, mul_one]
  have hpR_ne : p_R ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hpR_coeff_2n; exact (pow_ne_zero 2 hσ) hpR_coeff_2n.symm
  have hsub : {x : ℝ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) - (r : ℂ)‖ = 1} ⊆
      (p_R.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [mem_setOf_eq] at hx
    rw [← hpC_eval x] at hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hpR_ne, IsRoot, hpR_eval x, hx, one_pow, sub_self]
  refine ⟨(p_R.roots.toFinset.finite_toSet).subset hsub, ?_⟩
  have hle := Set.ncard_le_ncard hsub p_R.roots.toFinset.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans ((Multiset.toFinset_card_le p_R.roots).trans ((Polynomial.card_roots' p_R).trans hpR_deg))

lemma line_inter_card_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {Q : ℂ[X]} (hQm : Q.Monic)
    (hQd : Q.natDegree = n) {θ : ℝ} (hcos : Real.cos (t + (n : ℝ) * θ) ≠ 0) (h : ℝ) :
    {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}.Finite ∧
      ({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard ≤ n := by
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let b : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I)
  let L_lin : ℂ[X] := C a * X + C b
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hL_deg : L_lin.natDegree = 1 := by
    have hCa : (C a * X).natDegree = 1 := by rw [natDegree_C_mul ha0, natDegree_X]
    have hCb : (C b).degree < (C a * X).degree := by
      rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr ha0) X_ne_zero), hCa]
      exact degree_C_le.trans_lt (by norm_num)
    simpa [L_lin, hCa] using natDegree_add_eq_left_of_degree_lt hCb
  have hL_lead : L_lin.leadingCoeff = a := by
    have h1 : L_lin.coeff 1 = a := by simp [L_lin]
    rw [leadingCoeff, hL_deg, h1]
  let p_C : ℂ[X] := C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin + C (1 / 2 : ℂ)
  have hp_deg : p_C.natDegree = n := by
    have hexp0 : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h1_deg : (C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin).natDegree = n := by
      rw [natDegree_C_mul hexp0, natDegree_comp, hQd, hL_deg, mul_one]
    have h2_deg : (C (1 / 2 : ℂ)).degree < (C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin).degree := by
      have hne1 : C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin ≠ 0 := by
        intro h0; have := congrArg natDegree h0; rw [h1_deg, natDegree_zero] at this; omega
      calc (C (1 / 2 : ℂ)).degree ≤ 0 := degree_C_le
        _ < (n : WithBot ℕ) := by exact_mod_cast hn
        _ = (C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin).degree := by rw [degree_eq_natDegree hne1, h1_deg]
    simpa [p_C, h1_deg] using natDegree_add_eq_left_of_degree_lt h2_deg
  have hp_coeff_n : p_C.coeff n = Complex.exp (((t + (n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    have hexp0 : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h1 : p_C.coeff n = p_C.leadingCoeff := by rw [leadingCoeff, hp_deg]
    have h2_coeff : (C (1 / 2 : ℂ)).coeff n = 0 := by rw [coeff_C]; exact if_neg (by omega)
    have h1_deg : (C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin).natDegree = n := by
      rw [natDegree_C_mul hexp0, natDegree_comp, hQd, hL_deg, mul_one]
    have h1_lead : (C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin).coeff n =
        (C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin).leadingCoeff := by
      rw [leadingCoeff, h1_deg]
    dsimp [p_C]
    rw [coeff_add, h2_coeff, add_zero, h1_lead, leadingCoeff_C_mul_of_isUnit (Ne.isUnit hexp0),
      leadingCoeff_comp (by rw [hL_deg]; norm_num), hQm.leadingCoeff, one_mul, hL_lead, hQd]
    dsimp [a]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  let p_R : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (p_C.coeff k).re * X ^ k
  have hpR_eval : ∀ x : ℝ, p_R.eval x = (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re + 1 / 2 := by
    intro x
    have hev : p_C.eval (x : ℂ) = Complex.exp ((t : ℂ) * Complex.I) * Q.eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) + 1 / 2 := by
      simp only [p_C, eval_add, eval_mul, eval_C, eval_comp, L_lin, eval_X, a, b]; ring_nf
    have hre_pC : (p_C.eval (x : ℂ)).re = (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re + 1 / 2 := by
      rw [hev]; simp
    rw [← hre_pC]
    conv_rhs => rw [eval_eq_sum_range, hp_deg, Complex.re_sum]
    dsimp [p_R]; simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hpR_coeff_n : p_R.coeff n = Real.cos (t + (n : ℝ) * θ) := by
    dsimp [p_R]; rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),
      hp_coeff_n, Complex.exp_ofReal_mul_I_re]
  have hpR_ne : p_R ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hpR_coeff_n; exact hcos hpR_coeff_n.symm
  have hpR_deg : p_R.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
    dsimp [p_R]; rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    exact Finset.sum_eq_zero fun k hk => if_neg (by rw [Finset.mem_range] at hk; omega)
  have hsub : {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2} ⊆
      (p_R.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hpR_ne, IsRoot, hpR_eval x, hx]; ring
  refine ⟨(p_R.roots.toFinset.finite_toSet).subset hsub, ?_⟩
  have hle := Set.ncard_le_ncard hsub p_R.roots.toFinset.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans ((Multiset.toFinset_card_le p_R.roots).trans ((Polynomial.card_roots' p_R).trans hpR_deg))

lemma monic_coeff_bound_critVals {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {B : ℝ} (hB : ∑ m ∈ Finset.range n, ‖Q.coeff m‖ ≤ B) :
    ∀ x : ℂ, Q.derivative.IsRoot x →
      ‖x‖ ≤ B + 1 ∧ ‖Q.eval x‖ ≤ (B + 1) ^ n + B * (B + 1) ^ (n - 1) := by
  intro x hx
  have hB_nn : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB
  have hQ_sum : Q = ∑ m ∈ Finset.range (n + 1), C (Q.coeff m) * X ^ m := by
    have h := Q.as_sum_range_C_mul_X_pow; rwa [hQd] at h
  have hder_sum : Q.derivative = ∑ m ∈ Finset.range n,
      C ((m + 1 : ℕ) : ℂ) * C (Q.coeff (m + 1)) * X ^ m := by
    conv_lhs => rw [hQ_sum, derivative_sum]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, derivative_C, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [derivative_C_mul_X_pow]; simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one, Nat.add_sub_cancel]; ring
  have hder_eval : Q.derivative.eval x = (n : ℂ) * x ^ (n - 1) +
      ∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * x ^ m := by
    rw [hder_sum, eval_finsetSum]
    have hns : n = (n - 1) + 1 := by omega
    nth_rw 1 [hns]; rw [Finset.sum_range_succ]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have hlast : (((n - 1 + 1 : ℕ) : ℂ) * Q.coeff (n - 1 + 1) * x ^ (n - 1)) = (n : ℂ) * x ^ (n - 1) := by
      have h1 : n - 1 + 1 = n := by omega
      rw [h1, ← hQd, hQm.coeff_natDegree, mul_one]
    rw [hlast, add_comm]
  have hx_bd : ‖x‖ ≤ B + 1 := by
    by_contra hgt; push Not at hgt
    have hx1 : 1 < ‖x‖ := by linarith
    have hx_pos : 0 < ‖x‖ := by positivity
    have h0 : (n : ℂ) * x ^ (n - 1) =
        -(∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * x ^ m) := by
      have hrt : Q.derivative.eval x = 0 := hx
      linear_combination hrt - hder_eval
    have hnorm_lhs : ‖(n : ℂ) * x ^ (n - 1)‖ = (n : ℝ) * ‖x‖ ^ (n - 1) := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hnorm_rhs : ‖-(∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * x ^ m)‖ ≤
        (n : ℝ) * B * ‖x‖ ^ (n - 2) := by
      rw [norm_neg]
      calc ‖∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * x ^ m‖
          ≤ ∑ m ∈ Finset.range (n - 1), ‖((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * x ^ m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℝ) * ‖Q.coeff (m + 1)‖ * ‖x‖ ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ ∑ m ∈ Finset.range (n - 1), (n : ℝ) * ‖Q.coeff (m + 1)‖ * ‖x‖ ^ (n - 2) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.mem_range] at hm
            have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
            have hp_le : ‖x‖ ^ m ≤ ‖x‖ ^ (n - 2) := pow_le_pow_right₀ hx1.le (by omega)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)) hp_le
              (pow_nonneg hx_pos.le _) (by positivity)
        _ = (n : ℝ) * (∑ m ∈ Finset.range (n - 1), ‖Q.coeff (m + 1)‖) * ‖x‖ ^ (n - 2) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (n : ℝ) * B * ‖x‖ ^ (n - 2) := by
            have hsub : ∑ m ∈ Finset.range (n - 1), ‖Q.coeff (m + 1)‖ ≤ B := by
              calc ∑ m ∈ Finset.range (n - 1), ‖Q.coeff (m + 1)‖
                  ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ := by
                    conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
                    linarith [norm_nonneg (Q.coeff 0)]
                _ ≤ B := hB
            gcongr
    have heq_norm : (n : ℝ) * ‖x‖ ^ (n - 1) ≤ (n : ℝ) * B * ‖x‖ ^ (n - 2) := by
      rw [← hnorm_lhs, h0]; exact hnorm_rhs
    have hpow_eq : ‖x‖ ^ (n - 1) = ‖x‖ ^ (n - 2) * ‖x‖ := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    rw [hpow_eq] at heq_norm
    have hpos_p : 0 < (n : ℝ) * ‖x‖ ^ (n - 2) := by positivity
    have hmul_le : (n : ℝ) * ‖x‖ ^ (n - 2) * ‖x‖ ≤ (n : ℝ) * ‖x‖ ^ (n - 2) * B := by linarith
    have hx_le_B : ‖x‖ ≤ B := le_of_mul_le_mul_left hmul_le hpos_p
    linarith
  refine ⟨hx_bd, ?_⟩
  rw [hQ_sum, eval_finsetSum, Finset.sum_range_succ]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hlead : Q.coeff n * x ^ n = x ^ n := by rw [← hQd, hQm.coeff_natDegree, one_mul]
  rw [hlead]
  calc ‖(∑ m ∈ Finset.range n, Q.coeff m * x ^ m) + x ^ n‖
      ≤ ‖x ^ n‖ + ‖∑ m ∈ Finset.range n, Q.coeff m * x ^ m‖ := by
          rw [add_comm]; exact norm_add_le _ _
    _ ≤ (B + 1) ^ n + ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖x‖ ^ m := by
        refine add_le_add ?_ ?_
        · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx_bd n
        · calc ‖∑ m ∈ Finset.range n, Q.coeff m * x ^ m‖
              ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m * x ^ m‖ := norm_sum_le _ _
            _ = ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖x‖ ^ m := by
                refine Finset.sum_congr rfl fun m _ => ?_; rw [norm_mul, norm_pow]
    _ ≤ (B + 1) ^ n + ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * (B + 1) ^ (n - 1) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun m hm => ?_)
        rw [Finset.mem_range] at hm
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) hx_bd m).trans (pow_le_pow_right₀ (by linarith) (by omega)))
          (norm_nonneg _)
    _ = (B + 1) ^ n + (∑ m ∈ Finset.range n, ‖Q.coeff m‖) * (B + 1) ^ (n - 1) := by
        rw [Finset.sum_mul]
    _ ≤ (B + 1) ^ n + B * (B + 1) ^ (n - 1) := by gcongr

end ScalingAndPolyHelpers

section GeneralCurveCrofton

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology ENNReal

noncomputable def N_set (S : Set ℂ) (θ h : ℝ) : ℝ :=
  (({x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S}).ncard : ℝ)

lemma partition_Ioo_diff_finset :
    ∀ (k : ℕ) (α β : ℝ) (B : Finset ℝ), B.card = k → α < β → (∀ x ∈ B, x ∈ Ioo α β) →
      ∃ (m : ℕ) (c : ℕ → ℝ), 1 ≤ m ∧ c 0 = α ∧ c m = β ∧
        (∀ s < m, c s < c (s + 1)) ∧
        (∀ s < m, Disjoint (Ioo (c s) (c (s + 1))) (B : Set ℝ)) ∧
        Ioo α β \ (B : Set ℝ) = ⋃ s ∈ Finset.range m, Ioo (c s) (c (s + 1)) := by
  intro k
  induction k with
  | zero =>
    intro α β B hcard hαβ _
    have hB : B = ∅ := Finset.card_eq_zero.mp hcard
    subst hB
    refine ⟨1, fun s => if s = 0 then α else β, le_rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro s hs; have : s = 0 := by omega
      subst this; simpa using hαβ
    · intro s _; simp
    · ext x; simp [Finset.range_one]
  | succ k ih =>
    intro α β B hcard hαβ hBsub
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    let xmax := B.max' hne
    have hxmax_mem : xmax ∈ B := Finset.max'_mem B hne
    have hxmax_Ioo : xmax ∈ Ioo α β := hBsub xmax hxmax_mem
    let B' := B.erase xmax
    have hB'_card : B'.card = k := by
      rw [Finset.card_erase_of_mem hxmax_mem, hcard]; omega
    have hB'_sub : ∀ x ∈ B', x ∈ Ioo α xmax := by
      intro x hx
      have hxB : x ∈ B := Finset.mem_of_mem_erase hx
      have hxne : x ≠ xmax := Finset.ne_of_mem_erase hx
      have hxle : x ≤ xmax := Finset.le_max' B x hxB
      exact ⟨(hBsub x hxB).1, lt_of_le_of_ne hxle hxne⟩
    obtain ⟨m, c, hm, hc0, hcm, hinc, hdisj, hunion⟩ := ih α xmax B' hB'_card hxmax_Ioo.1 hB'_sub
    let c' : ℕ → ℝ := fun s => if s ≤ m then c s else β
    refine ⟨m + 1, c', by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [c', hc0]
    · simp [c']
    · intro s hs
      by_cases hsm : s < m
      · simp only [c', if_pos (le_of_lt hsm), if_pos (show s + 1 ≤ m by omega)]
        exact hinc s hsm
      · have hs_eq : s = m := by omega
        subst s
        simp only [c', le_refl, if_true, if_neg (show ¬ m + 1 ≤ m by omega), hcm]
        exact hxmax_Ioo.2
    · intro s hs
      by_cases hsm : s < m
      · simp only [c', if_pos (le_of_lt hsm), if_pos (show s + 1 ≤ m by omega)]
        rw [Set.disjoint_left]
        intro x hx hxB
        by_cases hxeq : x = xmax
        · subst hxeq
          have hle : c (s + 1) ≤ c m := by
            have hmono : ∀ a b, a ≤ b → b ≤ m → c a ≤ c b := by
              intro a b hab hbm
              induction hab with
              | refl => exact le_rfl
              | @step b' hab' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc b' (by omega)))
            exact hmono (s + 1) m (by omega) le_rfl
          linarith [hx.2, hcm]
        · exact Set.disjoint_left.mp (hdisj s hsm) hx (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxeq, hxB⟩))
      · have hs_eq : s = m := by omega
        subst s
        simp only [c', le_refl, if_true, if_neg (show ¬ m + 1 ≤ m by omega), hcm]
        rw [Set.disjoint_left]
        intro x hx hxB
        have := Finset.le_max' B x hxB
        linarith [hx.1]
    · ext x
      simp only [Set.mem_sdiff, mem_Ioo, mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨hαx, hxβ⟩, hxnotB⟩
        have hne_max : x ≠ xmax := fun h => hxnotB (h ▸ hxmax_mem)
        rcases lt_or_gt_of_ne hne_max with hlt | hgt
        · have hxmem : x ∈ Ioo α xmax \ (B' : Set ℝ) :=
            ⟨⟨hαx, hlt⟩, fun h => hxnotB (Finset.mem_of_mem_erase h)⟩
          rw [hunion] at hxmem
          simp only [mem_iUnion, Finset.mem_range, mem_Ioo] at hxmem
          rcases hxmem with ⟨s, hsm, hs1, hs2⟩
          refine ⟨s, by omega, ?_, ?_⟩ <;> simp [c', le_of_lt hsm, show s + 1 ≤ m by omega, hs1, hs2]
        · refine ⟨m, by omega, ?_, ?_⟩
          · simp [c', hcm, hgt]
          · simp [c', hxβ]
      · rintro ⟨s, hs, hs1, hs2⟩
        by_cases hsm : s < m
        · simp only [c', if_pos (le_of_lt hsm), if_pos (show s + 1 ≤ m by omega)] at hs1 hs2
          have hxmem : x ∈ ⋃ s ∈ Finset.range m, Ioo (c s) (c (s + 1)) :=
            mem_iUnion₂.mpr ⟨s, Finset.mem_range.mpr hsm, ⟨hs1, hs2⟩⟩
          rw [← hunion] at hxmem
          refine ⟨⟨hxmem.1.1, hxmem.1.2.trans hxmax_Ioo.2⟩, fun hxB => ?_⟩
          by_cases hxeq : x = xmax
          · linarith [hxmem.1.2]
          · exact hxmem.2 (Finset.mem_erase.mpr ⟨hxeq, hxB⟩)
        · have hs_eq : s = m := by omega
          subst s
          simp only [c', le_refl, if_true, if_neg (show ¬ m + 1 ≤ m by omega), hcm] at hs1 hs2
          refine ⟨⟨hxmax_Ioo.1.trans hs1, hs2⟩, fun hxB => ?_⟩
          linarith [Finset.le_max' B x hxB]

lemma gridPt_sum_intervalIntegral {u v : ℝ} {Ms : ℕ} (hMs : 0 < Ms)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume u v) (huv : u ≤ v) :
    (∑ j₀ : Fin Ms, ∫ s in (gridPt u v Ms j₀.1)..(gridPt u v Ms (j₀.1 + 1)), f s) =
      ∫ s in u..v, f s := by
  have hsub : ∀ k : ℕ, k ≤ Ms →
      (∑ j₀ ∈ Finset.range k, ∫ s in (gridPt u v Ms j₀)..(gridPt u v Ms (j₀ + 1)), f s) =
        ∫ s in u..(gridPt u v Ms k), f s := by
    intro k hk
    induction k with
    | zero => simp [gridPt_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h0_k : u ≤ gridPt u v Ms k :=
        (gridPt_zero u v Ms).symm.trans_le (gridPt_mono huv Ms (Nat.zero_le k))
      have hk_v : gridPt u v Ms k ≤ v :=
        (gridPt_mono huv Ms (by omega)).trans_eq (gridPt_end u v hMs)
      have h0_k1 : u ≤ gridPt u v Ms (k + 1) :=
        (gridPt_zero u v Ms).symm.trans_le (gridPt_mono huv Ms (Nat.zero_le _))
      have hk1_v : gridPt u v Ms (k + 1) ≤ v :=
        (gridPt_mono huv Ms hk).trans_eq (gridPt_end u v hMs)
      have hk_k1 : gridPt u v Ms k ≤ gridPt u v Ms (k + 1) := gridPt_mono huv Ms (Nat.le_succ k)
      have hi1 : IntervalIntegrable f volume u (gridPt u v Ms k) :=
        hf.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (uIcc_of_le huv ▸ ⟨h0_k, hk_v⟩))
      have hi2 : IntervalIntegrable f volume (gridPt u v Ms k) (gridPt u v Ms (k + 1)) :=
        hf.mono_set (uIcc_subset_uIcc (uIcc_of_le huv ▸ ⟨h0_k, hk_v⟩) (uIcc_of_le huv ▸ ⟨h0_k1, hk1_v⟩))
      exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hfin : ∑ j₀ : Fin Ms, ∫ s in (gridPt u v Ms j₀.1)..(gridPt u v Ms (j₀.1 + 1)), f s =
      ∑ j₀ ∈ Finset.range Ms, ∫ s in (gridPt u v Ms j₀)..(gridPt u v Ms (j₀ + 1)), f s := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j₀ hj => ?_
    rw [Finset.mem_range] at hj; simp [hj]
  rw [hfin, hsub Ms le_rfl, gridPt_end u v hMs]

set_option maxHeartbeats 800000 in
lemma curve_Icc_grid_branches {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (t₀ : ℝ)
    {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ_an : AnalyticOnNhd ℝ γ (Ioo a b)) (hγ'_an : AnalyticOnNhd ℝ γ' (Ioo a b))
    (hγ_der : ∀ s ∈ Ioo a b, HasDerivAt γ (γ' s) s)
    {u v : ℝ} (huv : u ≤ v) (huv_sub : Icc u v ⊆ Ioo a b)
    (hreg : ∀ s ∈ Icc u v, ∀ x : ℂ, Q.derivative.IsRoot x →
      Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval x ≠ γ s) :
    ∃ (Ms : ℕ) (γs : Fin Ms → Fin n → ℝ → ℂ) (γs' : Fin Ms → Fin n → ℝ → ℂ) (lo' hi' : Fin Ms → ℝ),
      0 < Ms ∧
      (∀ j₀ : Fin Ms, lo' j₀ < gridPt u v Ms j₀.1 ∧ gridPt u v Ms (j₀.1 + 1) < hi' j₀ ∧
        Ioo (lo' j₀) (hi' j₀) ⊆ Ioo a b) ∧
      (∀ j₀ : Fin Ms, ∀ r : Fin n,
        AnalyticOnNhd ℝ (γs j₀ r) (Ioo (lo' j₀) (hi' j₀)) ∧
        AnalyticOnNhd ℝ (γs' j₀ r) (Ioo (lo' j₀) (hi' j₀)) ∧
        (∀ s ∈ Ioo (lo' j₀) (hi' j₀), HasDerivAt (γs j₀ r) (γs' j₀ r s) s) ∧
        (∀ s ∈ Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)),
          Q.derivative.eval (γs j₀ r s) ≠ 0 ∧
          Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval (γs j₀ r s) = γ s ∧
          γs' j₀ r s = Complex.exp (-(t₀ : ℂ) * Complex.I) * γ' s /
            Q.derivative.eval (γs j₀ r s))) ∧
      (∀ j₀ : Fin Ms, ∀ s ∈ Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)),
        Function.Injective (fun r : Fin n => γs j₀ r s)) ∧
      (∀ j₀ : Fin Ms, ∀ s ∈ Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)),
        ∀ w : ℂ, Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w = γ s ↔
          ∃ r : Fin n, w = γs j₀ r s) := by
  have hlocal : ∀ s₀ : Icc u v, ∃ (δ : ℝ) (γ_l γ'_l : Fin n → ℝ → ℂ),
      0 < δ ∧ Metric.ball s₀.1 δ ⊆ Ioo a b ∧
      (∀ r : Fin n,
        AnalyticOnNhd ℝ (γ_l r) (Metric.ball s₀.1 δ) ∧
        AnalyticOnNhd ℝ (γ'_l r) (Metric.ball s₀.1 δ) ∧
        (∀ s ∈ Metric.ball s₀.1 δ,
          HasDerivAt (γ_l r) (γ'_l r s) s ∧
          Q.derivative.eval (γ_l r s) ≠ 0 ∧
          Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval (γ_l r s) = γ s ∧
          γ'_l r s = Complex.exp (-(t₀ : ℂ) * Complex.I) * γ' s /
            Q.derivative.eval (γ_l r s))) ∧
      (∀ s ∈ Metric.ball s₀.1 δ, Function.Injective (fun r : Fin n => γ_l r s)) ∧
      (∀ s ∈ Metric.ball s₀.1 δ, ∀ w : ℂ,
        Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w = γ s ↔ ∃ r : Fin n, w = γ_l r s) := by
    rintro ⟨s₀, hs₀⟩
    have hs₀_ab : s₀ ∈ Ioo a b := huv_sub hs₀
    let p₀ : ℂ[X] := Q - C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s₀)
    have hp₀_mon : p₀.Monic := hQm.sub_of_left (degree_C_le.trans_lt (by rw [degree_eq_natDegree hQm.ne_zero, hQd]; exact_mod_cast (by omega : 0 < n)))
    have hp₀_deg : p₀.natDegree = n := by
      have hc : (C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s₀)).natDegree < Q.natDegree := by
        rw [natDegree_C, hQd]; omega
      simpa [p₀, hQd] using natDegree_sub_eq_left_of_natDegree_lt hc
    have hp₀_nodup : p₀.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]; intro z; by_contra hgt; push Not at hgt
      have h2 : 2 ≤ p₀.rootMultiplicity z := by rwa [← Polynomial.count_roots]
      obtain ⟨q, hq⟩ := (pow_dvd_pow (X - C z) h2).trans (pow_rootMultiplicity_dvd p₀ z)
      have hder0 : p₀.derivative.eval z = 0 := by rw [hq, derivative_mul, derivative_pow]; simp
      have hroot : p₀.IsRoot z := by rw [hq]; simp
      have hev : Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval z = γ s₀ := by
        have h1 : p₀.eval z = 0 := hroot
        simp only [p₀, eval_sub, eval_C, sub_eq_zero] at h1
        rw [h1, ← mul_assoc, ← Complex.exp_add]; simp
      have hderQ : Q.derivative.IsRoot z := by simpa [p₀, IsRoot] using hder0
      exact hreg s₀ hs₀ z hderQ hev
    have hp₀_card : p₀.roots.card = n := by
      rw [← hp₀_deg]; exact (IsAlgClosed.splits p₀).natDegree_eq_card_roots.symm
    let L : List ℂ := p₀.roots.toList
    have hlen : L.length = n := by rw [Multiset.length_toList, hp₀_card]
    let z₀ : Fin n → ℂ := fun r => L[r.cast hlen.symm]
    have hz₀_mem : ∀ r : Fin n, z₀ r ∈ p₀.roots := fun r => by
      have hm : L[r.cast hlen.symm] ∈ L := List.getElem_mem _; rwa [← Multiset.mem_toList]
    have hz₀_eval : ∀ r : Fin n, Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval (z₀ r) = γ s₀ := fun r => by
      have hr := (mem_roots hp₀_mon.ne_zero).mp (hz₀_mem r)
      simp only [IsRoot, p₀, eval_sub, eval_C, sub_eq_zero] at hr
      rw [hr, ← mul_assoc, ← Complex.exp_add]; simp
    have hz₀_der : ∀ r : Fin n, Q.derivative.eval (z₀ r) ≠ 0 := fun r h0 =>
      hreg s₀ hs₀ (z₀ r) h0 (hz₀_eval r)
    have hz₀_inj : Function.Injective z₀ := by
      intro r₁ r₂ hij
      have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by simpa [L, Multiset.coe_toList] using hp₀_nodup)
      exact Fin.ext ((hL_nodup.getElem_inj_iff).mp hij)
    let εsep : ℝ := if h2 : 2 ≤ n then
        (Finset.univ.offDiag.image (fun p : Fin n × Fin n => ‖z₀ p.1 - z₀ p.2‖)).inf'
          (by
            have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            have hoff : (Finset.univ : Finset (Fin n)).offDiag.Nonempty := by
              refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
              simp [Fin.ext_iff]
            exact hoff.image _)
          (fun x => x) / 3
      else 1
    have hεsep_pos : 0 < εsep := by
      dsimp [εsep]; split_ifs with h2
      · refine div_pos ((Finset.lt_inf'_iff _).mpr ?_) (by norm_num)
        intro x hx; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨⟨r₁, r₂⟩, hne, rfl⟩
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (hz₀_inj h)))
      · norm_num
    have hloc_r : ∀ r : Fin n, ∃ (δr : ℝ) (γr γ'r : ℝ → ℂ), 0 < δr ∧ Metric.ball s₀ δr ⊆ Ioo a b ∧
        (∀ s ∈ Metric.ball s₀ δr, γr s ∈ Metric.ball (z₀ r) εsep ∧
          HasDerivAt γr (γ'r s) s ∧
          AnalyticAt ℝ γr s ∧ AnalyticAt ℝ γ'r s ∧
          Q.derivative.eval (γr s) ≠ 0 ∧
          Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval (γr s) = γ s ∧
          γ'r s = Complex.exp (-(t₀ : ℂ) * Complex.I) * γ' s / Q.derivative.eval (γr s)) := by
      intro r
      have ha_poly : AnalyticAt ℂ (fun w : ℂ => Q.eval w) (z₀ r) :=
        AnalyticOnNhd.eval_polynomial Q (z₀ r) trivial
      have hder_ne : deriv (fun w : ℂ => Q.eval w) (z₀ r) ≠ 0 := by
        rw [Polynomial.deriv]; exact hz₀_der r
      let g := ha_poly.hasStrictDerivAt.localInverse (fun w : ℂ => Q.eval w)
        (deriv (fun w : ℂ => Q.eval w) (z₀ r)) (z₀ r) hder_ne
      have hg_right := ha_poly.hasStrictDerivAt.eventually_right_inverse hder_ne
      have hg_an : AnalyticAt ℝ g (Q.eval (z₀ r)) := (ha_poly.analyticAt_localInverse hder_ne).restrictScalars (𝕜 := ℝ)
      let ψ : ℝ → ℂ := fun s => Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s
      have hψ_at : ψ s₀ = Q.eval (z₀ r) := by
        dsimp [ψ]; rw [← hz₀_eval r, ← mul_assoc, ← Complex.exp_add]; simp
      have hψ_an : AnalyticAt ℝ ψ s₀ := analyticAt_const.mul (hγ_an s₀ hs₀_ab)
      have hψ_cont : ContinuousAt ψ s₀ := hψ_an.continuousAt
      let γr : ℝ → ℂ := fun s => g (ψ s)
      let γ'r : ℝ → ℂ := fun s => Complex.exp (-(t₀ : ℂ) * Complex.I) * γ' s / Q.derivative.eval (γr s)
      have hγr_s₀ : γr s₀ = z₀ r := by
        dsimp [γr]; rw [hψ_at]
        exact (ha_poly.hasStrictDerivAt.hasStrictFDerivAt_equiv hder_ne).localInverse_apply_image
      have hg_an' : AnalyticAt ℝ g (ψ s₀) := by rwa [hψ_at]
      have hcomp_an : AnalyticAt ℝ γr s₀ := hg_an'.comp hψ_an
      have hev_ball : ∀ᶠ s in 𝓝 s₀, γr s ∈ Metric.ball (z₀ r) εsep :=
        hcomp_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds
          (by rw [hγr_s₀]; exact Metric.mem_ball_self hεsep_pos))
      have hev_inv : ∀ᶠ s in 𝓝 s₀, Q.eval (γr s) = ψ s := by
        have hg' : ∀ᶠ x in 𝓝 (ψ s₀), Q.eval (g x) = x := by rwa [hψ_at]
        exact hψ_cont.eventually hg'
      have hev_der0 : ∀ᶠ s in 𝓝 s₀, Q.derivative.eval (γr s) ≠ 0 := by
        have hopen : IsOpen {z : ℂ | Q.derivative.eval z ≠ 0} :=
          isOpen_ne.preimage (poly_eval_continuous Q.derivative)
        exact hcomp_an.continuousAt.eventually (hopen.mem_nhds (by rw [hγr_s₀]; exact hz₀_der r))
      have hev_an : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℝ γr s := hcomp_an.eventually_analyticAt
      have hev_ab : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo a b := isOpen_Ioo.mem_nhds hs₀_ab
      have hev_all := hev_ball.and (hev_inv.and (hev_der0.and (hev_an.and hev_ab)))
      obtain ⟨δr, hδr_pos, hδr⟩ := Metric.eventually_nhds_iff.mp hev_all
      refine ⟨δr, γr, γ'r, hδr_pos, fun s hs => (hδr hs).2.2.2.2, fun s hs => ?_⟩
      obtain ⟨hball, hinv, hne0, han, hs_ab⟩ := hδr hs
      have hcomp_ab := hγ'_an s hs_ab
      have ha_Qd : AnalyticAt ℝ (fun w => Q.derivative.eval w) (γr s) :=
        (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (γr s) trivial).restrictScalars (𝕜 := ℝ)
      have hinv_an : AnalyticAt ℝ (fun u => (Q.derivative.eval (γr u))⁻¹) s := (ha_Qd.comp han).inv hne0
      have han' : AnalyticAt ℝ γ'r s := by
        have heq : γ'r = fun u => (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ' u) * (Q.derivative.eval (γr u))⁻¹ := by
          ext u; dsimp [γ'r]; rw [div_eq_mul_inv]
        rw [heq]; exact (analyticAt_const.mul hcomp_ab).mul hinv_an
      have hderiv_γr : HasDerivAt γr (γ'r s) s := by
        have hder_γ := han.differentiableAt.hasDerivAt
        have hder_Q : HasDerivAt (fun w => Q.eval w) (Q.derivative.eval (γr s)) (γr s) :=
          (hasStrictDerivAt_poly_eval Q (γr s)).hasDerivAt
        have hcomp : HasDerivAt (fun u => Q.eval (γr u)) (Q.derivative.eval (γr s) * deriv γr s) s :=
          (hder_Q.scomp s hder_γ).congr_deriv (by rw [smul_eq_mul, mul_comm])
        have heq_nhds : (fun u => Q.eval (γr u)) =ᶠ[𝓝 s] ψ :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) fun u hu => (hδr hu).2.1
        have hψ_der : HasDerivAt ψ (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ' s) s :=
          (hγ_der s hs_ab).const_mul _
        have hder_eq : Q.derivative.eval (γr s) * deriv γr s = Complex.exp (-(t₀ : ℂ) * Complex.I) * γ' s :=
          (hcomp.congr_of_eventuallyEq heq_nhds.symm).unique hψ_der
        have hderiv_eq : deriv γr s = γ'r s := by
          dsimp [γ'r]; rw [eq_div_iff hne0, mul_comm]; exact hder_eq
        exact hderiv_eq ▸ hder_γ
      have hev_eq : Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval (γr s) = γ s := by
        rw [hinv]; dsimp [ψ]; rw [← mul_assoc, ← Complex.exp_add]; simp
      exact ⟨hball, hderiv_γr, han, han', hne0, hev_eq, rfl⟩
    let δ : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun r => (hloc_r r).choose
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun r _ =>
      (hloc_r r).choose_spec.choose_spec.choose_spec.1
    let γ_l : Fin n → ℝ → ℂ := fun r => (hloc_r r).choose_spec.choose
    let γ'_l : Fin n → ℝ → ℂ := fun r => (hloc_r r).choose_spec.choose_spec.choose
    have hγ_sub : ∀ r : Fin n, ∀ s ∈ Metric.ball s₀ δ, s ∈ Metric.ball s₀ (hloc_r r).choose :=
      fun r s hs => Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ r)) hs
    have hball_ab : Metric.ball s₀ δ ⊆ Ioo a b := fun s hs =>
      (hloc_r ⟨0, by omega⟩).choose_spec.choose_spec.choose_spec.2.1 (hγ_sub ⟨0, by omega⟩ s hs)
    have hγ_inj : ∀ s ∈ Metric.ball s₀ δ, Function.Injective (fun r : Fin n => γ_l r s) := by
      intro s hs r₁ r₂ heq
      by_contra hne
      have hp1 := (hloc_r r₁).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r₁ s hs)
      have hp2 := (hloc_r r₂).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r₂ s hs)
      have hb1 := hp1.1; have hb2 := hp2.1
      rw [Metric.mem_ball, dist_eq_norm] at hb1 hb2
      dsimp only at heq
      have htri : ‖z₀ r₁ - z₀ r₂‖ ≤ ‖γ_l r₁ s - z₀ r₁‖ + ‖γ_l r₂ s - z₀ r₂‖ := by
        calc ‖z₀ r₁ - z₀ r₂‖ = ‖(γ_l r₂ s - z₀ r₂) - (γ_l r₁ s - z₀ r₁)‖ := by rw [heq]; ring_nf
          _ ≤ ‖γ_l r₂ s - z₀ r₂‖ + ‖γ_l r₁ s - z₀ r₁‖ := norm_sub_le _ _
          _ = ‖γ_l r₁ s - z₀ r₁‖ + ‖γ_l r₂ s - z₀ r₂‖ := add_comm _ _
      have hsep : 3 * εsep ≤ ‖z₀ r₁ - z₀ r₂‖ := by
        have h2 : 2 ≤ n := by
          by_contra hlt
          have : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
          exact hne (Subsingleton.elim _ _)
        dsimp [εsep]; rw [dif_pos h2]
        have hmem_off : (r₁, r₂) ∈ (Finset.univ : Finset (Fin n)).offDiag := by simp [hne]
        have hmem_img : ‖z₀ r₁ - z₀ r₂‖ ∈
            (Finset.univ.offDiag.image (fun p : Fin n × Fin n => ‖z₀ p.1 - z₀ p.2‖)) :=
          Finset.mem_image.mpr ⟨(r₁, r₂), hmem_off, rfl⟩
        have hle := Finset.inf'_le (fun x : ℝ => x) hmem_img
        linarith
      linarith
    refine ⟨δ, γ_l, γ'_l, hδ, hball_ab, fun r => ⟨fun s hs =>
        ((hloc_r r).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)).2.2.1,
        fun s hs => ((hloc_r r).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)).2.2.2.1,
        fun s hs =>
          ⟨((hloc_r r).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)).2.1,
           ((hloc_r r).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)).2.2.2.2.1,
           ((hloc_r r).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)).2.2.2.2.2.1,
           ((hloc_r r).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)).2.2.2.2.2.2⟩⟩, hγ_inj, fun s hs w => ?_⟩
    let p : ℂ[X] := Q - C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s)
    have hp_mon : p.Monic := hQm.sub_of_left (degree_C_le.trans_lt (by rw [degree_eq_natDegree hQm.ne_zero, hQd]; exact_mod_cast (by omega : 0 < n)))
    have hp_deg : p.natDegree = n := by
      have hc : (C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s)).natDegree < Q.natDegree := by
        rw [natDegree_C, hQd]; omega
      simpa [p, hQd] using natDegree_sub_eq_left_of_natDegree_lt hc
    have hp_card : p.roots.card = n := by
      rw [← hp_deg]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    let S : Finset ℂ := Finset.univ.image (fun r : Fin n => γ_l r s)
    have hS_card : S.card = n := by
      dsimp [S]; rw [Finset.card_image_of_injective _ (hγ_inj s hs), Finset.card_fin]
    have hS_sub : S.val ≤ p.roots := by
      rw [Multiset.le_iff_count]; intro z
      by_cases hz : z ∈ S
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hz; obtain ⟨r, rfl⟩ := hz
        have hp_r := (hloc_r r).choose_spec.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)
        have hroot : p.IsRoot (γ_l r s) := by
          simp only [IsRoot, p, eval_sub, eval_C, sub_eq_zero]
          dsimp only [γ_l]
          rw [← hp_r.2.2.2.2.2.1, ← mul_assoc, ← Complex.exp_add]; simp
        have hmem : γ_l r s ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hroot
        have hcnt1 : S.val.count (γ_l r s) = 1 := Multiset.count_eq_one_of_mem S.nodup (by simp [S])
        have hcnt2 : 1 ≤ p.roots.count (γ_l r s) := Multiset.count_pos.mpr hmem
        omega
      · have hcnt0 : S.val.count z = 0 := Multiset.count_eq_zero.mpr hz; omega
    have hroots_eq : p.roots = S.val := by
      symm; exact Multiset.eq_of_le_of_card_le hS_sub (by simp [hp_card, hS_card])
    have hr_mem : Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w = γ s ↔ w ∈ p.roots := by
      rw [mem_roots hp_mon.ne_zero]; simp only [IsRoot, p, eval_sub, eval_C, sub_eq_zero]; constructor
      · intro h; rw [← h, ← mul_assoc, ← Complex.exp_add]; simp
      · intro h; rw [h, ← mul_assoc, ← Complex.exp_add]; simp
    rw [hr_mem, hroots_eq]; simp only [S, Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun _ => eq_comm
  have hcov : Icc u v ⊆ ⋃ s₀ : Icc u v, Metric.ball s₀.1 ((hlocal s₀).choose / 2) := fun s hs =>
    mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hlocal ⟨s, hs⟩).choose_spec.choose_spec.choose_spec.1)⟩
  obtain ⟨fin, hfin_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun s₀ : Icc u v => Metric.ball s₀.1 ((hlocal s₀).choose / 2)) (fun _ => Metric.isOpen_ball) hcov
  have hfin_ne : fin.Nonempty := by
    have hmem := hfin_cov (left_mem_Icc.mpr huv)
    simp only [mem_iUnion] at hmem; obtain ⟨s₀, hs₀, _⟩ := hmem; exact ⟨s₀, hs₀⟩
  let δmin : ℝ := fin.inf' hfin_ne fun s₀ => (hlocal s₀).choose / 2
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hfin_ne).mpr fun s₀ _ =>
    half_pos (hlocal s₀).choose_spec.choose_spec.choose_spec.1
  obtain ⟨Ms, hMs_gt⟩ := exists_nat_gt ((v - u) / δmin + 1)
  have hMs_pos : 0 < Ms := by
    have : (0 : ℝ) < (v - u) / δmin + 1 := by
      have := div_nonneg (sub_nonneg.mpr huv) hδmin_pos.le; linarith
    exact Nat.cast_pos.mp (this.trans hMs_gt)
  have hstep_lt : (v - u) / (Ms : ℝ) < δmin := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMs_pos)]
    have h1 : (v - u) / δmin < (Ms : ℝ) := by linarith
    have := (div_lt_iff₀ hδmin_pos).mp h1; linarith
  have hcell_pick : ∀ j₀ : Fin Ms, ∃ s₀ ∈ fin,
      gridPt u v Ms j₀.1 ∈ Metric.ball s₀.1 ((hlocal s₀).choose / 2) := by
    intro j₀
    have hle : gridPt u v Ms j₀.1 ≤ gridPt u v Ms (j₀.1 + 1) := gridPt_mono huv Ms (Nat.le_succ _)
    have hmem := hfin_cov (gridPt_Icc_subset huv hMs_pos j₀.isLt (left_mem_Icc.mpr hle))
    simp only [mem_iUnion, exists_prop] at hmem; exact hmem
  let s₀_of : Fin Ms → Icc u v := fun j₀ => (hcell_pick j₀).choose
  let lo' : Fin Ms → ℝ := fun j₀ => (s₀_of j₀).1 - (hlocal (s₀_of j₀)).choose
  let hi' : Fin Ms → ℝ := fun j₀ => (s₀_of j₀).1 + (hlocal (s₀_of j₀)).choose
  have hsub_ball : ∀ j₀ : Fin Ms, Ioo (lo' j₀) (hi' j₀) =
      Metric.ball (s₀_of j₀).1 (hlocal (s₀_of j₀)).choose := by
    intro j₀; ext s; dsimp [lo', hi']; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hcell_in : ∀ j₀ : Fin Ms,
      Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)) ⊆ Ioo (lo' j₀) (hi' j₀) := by
    intro j₀ s hs
    rw [hsub_ball j₀, Metric.mem_ball]
    have hs₀_mem : s₀_of j₀ ∈ fin := (hcell_pick j₀).choose_spec.1
    have hpt_ball := (hcell_pick j₀).choose_spec.2
    have hds : dist s (gridPt u v Ms j₀.1) < δmin := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hlen := gridPt_sub_succ u v Ms j₀.1
      linarith [hs.2, hstep_lt]
    have hdmin_le : δmin ≤ (hlocal (s₀_of j₀)).choose / 2 := Finset.inf'_le _ hs₀_mem
    have htri := dist_triangle s (gridPt u v Ms j₀.1) (s₀_of j₀).1
    rw [Metric.mem_ball] at hpt_ball
    linarith
  let γs : Fin Ms → Fin n → ℝ → ℂ := fun j₀ => (hlocal (s₀_of j₀)).choose_spec.choose
  let γs' : Fin Ms → Fin n → ℝ → ℂ := fun j₀ => (hlocal (s₀_of j₀)).choose_spec.choose_spec.choose
  refine ⟨Ms, γs, γs', lo', hi', hMs_pos, ?_, ?_, ?_, ?_⟩
  · intro j₀
    have hle : gridPt u v Ms j₀.1 ≤ gridPt u v Ms (j₀.1 + 1) := gridPt_mono huv Ms (Nat.le_succ _)
    refine ⟨(hcell_in j₀ (left_mem_Icc.mpr hle)).1, (hcell_in j₀ (right_mem_Icc.mpr hle)).2, ?_⟩
    rw [hsub_ball]; exact (hlocal (s₀_of j₀)).choose_spec.choose_spec.choose_spec.2.1
  · intro j₀ r
    have hsp := (hlocal (s₀_of j₀)).choose_spec.choose_spec.choose_spec.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs; rw [hsub_ball] at hs; exact (hsp.1 r).1 s hs
    · intro s hs; rw [hsub_ball] at hs; exact (hsp.1 r).2.1 s hs
    · intro s hs; rw [hsub_ball] at hs; exact ((hsp.1 r).2.2 s hs).1
    · intro s hs; have hs' := hcell_in j₀ hs; rw [hsub_ball] at hs'
      exact ((hsp.1 r).2.2 s hs').2
  · intro j₀ s hs; have hs' := hcell_in j₀ hs; rw [hsub_ball] at hs'
    exact (hlocal (s₀_of j₀)).choose_spec.choose_spec.choose_spec.2.2.2.1 s hs'
  · intro j₀ s hs w; have hs' := hcell_in j₀ hs; rw [hsub_ball] at hs'
    exact (hlocal (s₀_of j₀)).choose_spec.choose_spec.choose_spec.2.2.2.2 s hs' w

lemma curve_regular_Icc_measure_eq_integral {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (t₀ : ℝ)
    {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ_an : AnalyticOnNhd ℝ γ (Ioo a b)) (hγ'_an : AnalyticOnNhd ℝ γ' (Ioo a b))
    (hγ_der : ∀ s ∈ Ioo a b, HasDerivAt γ (γ' s) s) (hγ_inj : InjOn γ (Ioo a b))
    {u v : ℝ} (huv : u ≤ v) (huv_sub : Icc u v ⊆ Ioo a b)
    (hreg : ∀ s ∈ Icc u v, ∀ x : ℂ, Q.derivative.IsRoot x →
      Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval x ≠ γ s) :
    let S : Set ℂ := {w : ℂ | Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w ∈ γ '' Icc u v}
    μH[1] S ≠ ⊤ ∧
    IntervalIntegrable (fun s => ((Q - C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s)).roots.map
      (fun w : ℂ => ‖γ' s‖ / ‖Q.derivative.eval w‖)).sum) volume u v ∧
    (μH[1] S).toReal = ∫ s in u..v,
      ((Q - C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s)).roots.map
        (fun w : ℂ => ‖γ' s‖ / ‖Q.derivative.eval w‖)).sum := by
  intro S
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · have hfin : S.Finite := by
      have himg : γ '' Icc u u = {γ u} := by simp
      dsimp [S]; rw [himg]
      have heq : {w : ℂ | Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w ∈ ({γ u} : Set ℂ)} =
          {w : ℂ | Q.eval w ∈ ({Complex.exp (-(t₀ : ℂ) * Complex.I) * γ u} : Set ℂ)} := by
        ext w; simp only [mem_setOf_eq, mem_singleton_iff]; constructor
        · intro h; rw [← h, ← mul_assoc, ← Complex.exp_add]; simp
        · intro h; rw [h, ← mul_assoc, ← Complex.exp_add]; simp
      rw [heq]; exact finite_preimage_eval hn hQm hQd (Set.finite_singleton _)
    rw [hausdorffMeasure_one_finite_eq_zero hfin]
    simp
  · obtain ⟨Ms, γs, γs', lo', hi', hMs_pos, hcell_sub, hbr, hbr_inj, hbr_iff⟩ :=
      curve_Icc_grid_branches hn hQm hQd t₀ hγ_an hγ'_an hγ_der huv huv_sub hreg
    let ι := (j₀ : Fin Ms) × Fin n
    let lo : ι → ℝ := fun idx => gridPt u v Ms idx.1.1
    let hi : ι → ℝ := fun idx => gridPt u v Ms (idx.1.1 + 1)
    have hlo_lt_hi : ∀ idx : ι, lo idx < hi idx := fun idx => by
      have hstep : 0 < (v - u) / (Ms : ℝ) := div_pos (sub_pos.mpr huv_lt) (Nat.cast_pos.mpr hMs_pos)
      dsimp [lo, hi]; rw [← sub_pos, gridPt_sub_succ]; exact hstep
    let E_end : Set ℂ := ⋃ idx : ι, {γs idx.1 idx.2 (lo idx), γs idx.1 idx.2 (hi idx)}
    have hE_fin : E_end.Finite := Set.finite_iUnion fun _ => (Set.finite_singleton _).insert _
    have hS_sub : (⋃ idx : ι, γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) ⊆ S ∧
        S ⊆ (⋃ idx : ι, γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) ∪ E_end := by
      constructor
      · rintro w ⟨_, ⟨idx, rfl⟩, s, hs, rfl⟩
        have hs_icc := gridPt_Icc_subset huv hMs_pos idx.1.isLt (Ioo_subset_Icc_self hs)
        exact ⟨s, hs_icc, ((hbr idx.1 idx.2).2.2.2 s (Ioo_subset_Icc_self hs)).2.1.symm⟩
      · rintro w ⟨s, hs, hq⟩
        rw [Icc_eq_biUnion_grid huv hMs_pos] at hs
        rcases mem_iUnion₂.mp hs with ⟨j₀_nat, hj₀_lt, hs_cell⟩
        rw [Finset.mem_range] at hj₀_lt
        let j₀ : Fin Ms := ⟨j₀_nat, hj₀_lt⟩
        obtain ⟨r, hr⟩ := (hbr_iff j₀ s hs_cell w).mp hq.symm
        let idx : ι := ⟨j₀, r⟩
        rcases eq_or_lt_of_le hs_cell.1 with h1 | h1
        · exact Or.inr (mem_iUnion.mpr ⟨idx, Or.inl (by rw [hr, ← h1])⟩)
        · rcases eq_or_lt_of_le hs_cell.2 with h2 | h2
          · exact Or.inr (mem_iUnion.mpr ⟨idx, Or.inr (by rw [hr, h2]; rfl)⟩)
          · exact Or.inl (mem_iUnion.mpr ⟨idx, s, ⟨h1, h2⟩, hr.symm⟩)
    have hdisj : Pairwise fun idx₁ idx₂ : ι =>
        Disjoint (γs idx₁.1 idx₁.2 '' Ioo (lo idx₁) (hi idx₁))
          (γs idx₂.1 idx₂.2 '' Ioo (lo idx₂) (hi idx₂)) := by
      intro idx₁ idx₂ hne; rw [Set.disjoint_left]
      rintro w ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, h2⟩
      have hev1 := ((hbr idx₁.1 idx₁.2).2.2.2 s₁ (Ioo_subset_Icc_self hs₁)).2.1
      have hev2 := ((hbr idx₂.1 idx₂.2).2.2.2 s₂ (Ioo_subset_Icc_self hs₂)).2.1
      rw [h2] at hev2
      have hs₁_ab : s₁ ∈ Ioo a b := huv_sub (gridPt_Icc_subset huv hMs_pos idx₁.1.isLt (Ioo_subset_Icc_self hs₁))
      have hs₂_ab : s₂ ∈ Ioo a b := huv_sub (gridPt_Icc_subset huv hMs_pos idx₂.1.isLt (Ioo_subset_Icc_self hs₂))
      have hs_eq : s₁ = s₂ := hγ_inj hs₁_ab hs₂_ab (hev1.symm.trans hev2)
      subst hs_eq
      have hj_eq : idx₁.1 = idx₂.1 := by
        by_contra hj_ne
        have hne_val : idx₁.1.1 ≠ idx₂.1.1 := fun h => hj_ne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have := gridPt_mono huv Ms (show idx₁.1.1 + 1 ≤ idx₂.1.1 by omega)
          dsimp [lo, hi] at hs₁ hs₂; linarith [hs₁.2, hs₂.1]
        · have := gridPt_mono huv Ms (show idx₂.1.1 + 1 ≤ idx₁.1.1 by omega)
          dsimp [lo, hi] at hs₁ hs₂; linarith [hs₂.2, hs₁.1]
      cases idx₁ with | mk j₁ r₁ =>
      cases idx₂ with | mk j₂ r₂ =>
      dsimp at hj_eq; subst hj_eq
      have hr_eq := hbr_inj j₁ s₁ (Ioo_subset_Icc_self hs₁) h2.symm
      subst hr_eq; exact hne rfl
    have hinj_cell : ∀ idx : ι, InjOn (γs idx.1 idx.2) (Icc (lo idx) (hi idx)) := by
      intro idx s₁ hs₁ s₂ hs₂ heq
      have hev1 := ((hbr idx.1 idx.2).2.2.2 s₁ hs₁).2.1
      have hev2 := ((hbr idx.1 idx.2).2.2.2 s₂ hs₂).2.1
      rw [heq] at hev1
      exact hγ_inj (huv_sub (gridPt_Icc_subset huv hMs_pos idx.1.isLt hs₁))
        (huv_sub (gridPt_Icc_subset huv hMs_pos idx.1.isLt hs₂)) (hev1.symm.trans hev2)
    have hmeas_open : ∀ idx : ι, MeasurableSet (γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) := by
      intro idx
      have hkc : IsCompact (γs idx.1 idx.2 '' Icc (lo idx) (hi idx)) :=
        isCompact_Icc.image_of_continuousOn fun s hs =>
          (((hbr idx.1 idx.2).1 s ⟨lt_of_lt_of_le (hcell_sub idx.1).1 hs.1,
            lt_of_le_of_lt hs.2 (hcell_sub idx.1).2.1⟩).continuousAt).continuousWithinAt
      have hset : γs idx.1 idx.2 '' Ioo (lo idx) (hi idx) =
          (γs idx.1 idx.2 '' Icc (lo idx) (hi idx)) \ {γs idx.1 idx.2 (lo idx), γs idx.1 idx.2 (hi idx)} := by
        ext z; constructor
        · rintro ⟨s, hs, rfl⟩; refine ⟨⟨s, Ioo_subset_Icc_self hs, rfl⟩, ?_⟩
          rintro (h1 | h2)
          · have := hinj_cell idx (Ioo_subset_Icc_self hs) (left_mem_Icc.mpr (hlo_lt_hi idx).le) h1; linarith [hs.1]
          · have := hinj_cell idx (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr (hlo_lt_hi idx).le) h2; linarith [hs.2]
        · rintro ⟨⟨s, hs, rfl⟩, hne⟩; refine ⟨s, ⟨?_, ?_⟩, rfl⟩
          · exact lt_of_le_of_ne hs.1 fun h => hne (Or.inl (by rw [h]))
          · exact lt_of_le_of_ne hs.2 fun h => hne (Or.inr (by rw [h]; rfl))
      rw [hset]; exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
    have hS_meas_eq : μH[1] S =
        ∑ idx : ι, ENNReal.ofReal (∫ s in (lo idx)..(hi idx), ‖γs' idx.1 idx.2 s‖) := by
      have hE0 : μH[1] E_end = 0 := hausdorffMeasure_one_finite_eq_zero hE_fin
      have hU_eq : μH[1] S = μH[1] (⋃ idx : ι, γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) := by
        refine le_antisymm ?_ (measure_mono hS_sub.1)
        calc μH[1] S ≤ μH[1] ((⋃ idx : ι, γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) ∪ E_end) :=
              measure_mono hS_sub.2
          _ ≤ μH[1] (⋃ idx : ι, γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) + μH[1] E_end := measure_union_le _ _
          _ = _ := by rw [hE0, add_zero]
      have hbi := measure_biUnion_finset (μ := (μH[1] : Measure ℂ)) (s := (Finset.univ : Finset ι))
        (fun idx₁ _ idx₂ _ hne => hdisj hne) (fun idx _ => hmeas_open idx)
      rw [show (⋃ idx ∈ (Finset.univ : Finset ι), γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) =
          ⋃ idx : ι, γs idx.1 idx.2 '' Ioo (lo idx) (hi idx) by simp] at hbi
      rw [hU_eq, hbi]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hpair0 : μH[1] {γs idx.1 idx.2 (lo idx), γs idx.1 idx.2 (hi idx)} = 0 :=
        hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
      have hdiff : γs idx.1 idx.2 '' Icc (lo idx) (hi idx) ⊆
          γs idx.1 idx.2 '' Ioo (lo idx) (hi idx) ∪ {γs idx.1 idx.2 (lo idx), γs idx.1 idx.2 (hi idx)} := by
        rintro _ ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.1 with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le hs.2 with rfl | h2
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨s, ⟨h1, h2⟩, rfl⟩
      have hIoo_Icc : μH[1] (γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) =
          μH[1] (γs idx.1 idx.2 '' Icc (lo idx) (hi idx)) := by
        refine le_antisymm (measure_mono (image_mono Ioo_subset_Icc_self)) ?_
        calc μH[1] (γs idx.1 idx.2 '' Icc (lo idx) (hi idx))
            ≤ μH[1] (γs idx.1 idx.2 '' Ioo (lo idx) (hi idx) ∪ {γs idx.1 idx.2 (lo idx), γs idx.1 idx.2 (hi idx)}) :=
              measure_mono hdiff
          _ ≤ μH[1] (γs idx.1 idx.2 '' Ioo (lo idx) (hi idx)) +
              μH[1] {γs idx.1 idx.2 (lo idx), γs idx.1 idx.2 (hi idx)} := measure_union_le _ _
          _ = _ := by rw [hpair0, add_zero]
      rw [hIoo_Icc]
      refine hausdorffMeasure_one_image_Icc_eq_integral (hlo_lt_hi idx).le (hinj_cell idx) ?_ ?_
      · intro s hs; exact (hbr idx.1 idx.2).2.2.1 s ⟨lt_of_lt_of_le (hcell_sub idx.1).1 hs.1, lt_of_le_of_lt hs.2 (hcell_sub idx.1).2.1⟩
      · intro s hs; exact (((hbr idx.1 idx.2).2.1 s ⟨lt_of_lt_of_le (hcell_sub idx.1).1 hs.1,
          lt_of_le_of_lt hs.2 (hcell_sub idx.1).2.1⟩).continuousAt).continuousWithinAt
    have hS_fin : μH[1] S ≠ ⊤ := by
      rw [hS_meas_eq]; exact ne_top_of_lt (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top)
    let f_tot : ℝ → ℝ := fun s =>
      ((Q - C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s)).roots.map
        (fun w : ℂ => ‖γ' s‖ / ‖Q.derivative.eval w‖)).sum
    have hf_tot_cell : ∀ j₀ : Fin Ms, ∀ s ∈ Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)),
        f_tot s = ∑ r : Fin n, ‖γs' j₀ r s‖ := by
      intro j₀ s hs
      let p : ℂ[X] := Q - C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s)
      have hp_mon : p.Monic := hQm.sub_of_left (degree_C_le.trans_lt (by rw [degree_eq_natDegree hQm.ne_zero, hQd]; exact_mod_cast (by omega : 0 < n)))
      have hp_deg : p.natDegree = n := by
        have hc : (C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ s)).natDegree < Q.natDegree := by
          rw [natDegree_C, hQd]; omega
        simpa [p, hQd] using natDegree_sub_eq_left_of_natDegree_lt hc
      have hp_card : p.roots.card = n := by
        rw [← hp_deg]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
      let S_rt : Finset ℂ := Finset.univ.image (fun r : Fin n => γs j₀ r s)
      have hS_card : S_rt.card = n := by
        dsimp [S_rt]; rw [Finset.card_image_of_injective _ (hbr_inj j₀ s hs), Finset.card_fin]
      have hS_sub : S_rt.val ≤ p.roots := by
        rw [Multiset.le_iff_count]; intro z
        by_cases hz : z ∈ S_rt
        · simp only [S_rt, Finset.mem_image, Finset.mem_univ, true_and] at hz; obtain ⟨r, rfl⟩ := hz
          have hroot : p.IsRoot (γs j₀ r s) := by
            simp only [IsRoot, p, eval_sub, eval_C, sub_eq_zero]
            rw [← ((hbr j₀ r).2.2.2 s hs).2.1, ← mul_assoc, ← Complex.exp_add]; simp
          have hmem : γs j₀ r s ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hroot
          have hcnt1 : S_rt.val.count (γs j₀ r s) = 1 := Multiset.count_eq_one_of_mem S_rt.nodup (by simp [S_rt])
          have hcnt2 : 1 ≤ p.roots.count (γs j₀ r s) := Multiset.count_pos.mpr hmem
          omega
        · have hcnt0 : S_rt.val.count z = 0 := Multiset.count_eq_zero.mpr hz; omega
      have hroots_eq : p.roots = S_rt.val := by
        symm; exact Multiset.eq_of_le_of_card_le hS_sub (by simp [hp_card, hS_card])
      dsimp [f_tot]
      change (p.roots.map (fun w : ℂ => ‖γ' s‖ / ‖Q.derivative.eval w‖)).sum = _
      rw [hroots_eq]
      change ∑ w ∈ S_rt, (‖γ' s‖ / ‖Q.derivative.eval w‖) = _
      dsimp [S_rt]
      rw [Finset.sum_image (fun r₁ _ r₂ _ h => hbr_inj j₀ s hs h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [((hbr j₀ r).2.2.2 s hs).2.2, norm_div, norm_mul,
        show -(t₀ : ℂ) * Complex.I = ((-t₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hf_tot_int : IntervalIntegrable f_tot volume u v := by
      have hcell_int : ∀ j₀ : Fin Ms, IntervalIntegrable f_tot volume
          (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)) := by
        intro j₀
        have hle : gridPt u v Ms j₀.1 ≤ gridPt u v Ms (j₀.1 + 1) := gridPt_mono huv Ms (Nat.le_succ _)
        have hcont : ContinuousOn (fun s => ∑ r : Fin n, ‖γs' j₀ r s‖)
            (Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1))) :=
          continuousOn_finsetSum _ fun r _ s hs =>
            ((((hbr j₀ r).2.1 s ⟨lt_of_lt_of_le (hcell_sub j₀).1 hs.1,
              lt_of_le_of_lt hs.2 (hcell_sub j₀).2.1⟩).continuousAt).norm).continuousWithinAt
        exact (hcont.congr fun s hs => hf_tot_cell j₀ s hs).intervalIntegrable_of_Icc hle
      have hsum_int : ∀ k : ℕ, k ≤ Ms → IntervalIntegrable f_tot volume u (gridPt u v Ms k) := by
        intro k hk
        induction k with
        | zero => simp [gridPt_zero]
        | succ k ih =>
          have hi1 := ih (by omega)
          have hi2 := hcell_int ⟨k, by omega⟩
          exact hi1.trans hi2
      simpa [gridPt_end u v hMs_pos] using hsum_int Ms le_rfl
    refine ⟨hS_fin, hf_tot_int, ?_⟩
    rw [hS_meas_eq, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    have htoReal : ∑ idx : ι, (ENNReal.ofReal (∫ s in (lo idx)..(hi idx), ‖γs' idx.1 idx.2 s‖)).toReal =
        ∑ idx : ι, ∫ s in (lo idx)..(hi idx), ‖γs' idx.1 idx.2 s‖ :=
      Finset.sum_congr rfl fun idx _ =>
        ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (hlo_lt_hi idx).le fun _ _ => norm_nonneg _)
    rw [htoReal]
    have hsplit_sum : (∑ idx : ι, ∫ s in (lo idx)..(hi idx), ‖γs' idx.1 idx.2 s‖) =
        ∑ j₀ : Fin Ms, ∫ s in (gridPt u v Ms j₀.1)..(gridPt u v Ms (j₀.1 + 1)),
          ∑ r : Fin n, ‖γs' j₀ r s‖ := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      dsimp only [lo, hi]
      rw [← intervalIntegral.integral_finsetSum]
      intro r _
      have hle : gridPt u v Ms j₀.1 ≤ gridPt u v Ms (j₀.1 + 1) := gridPt_mono huv Ms (Nat.le_succ _)
      have hcont : ContinuousOn (fun s => ‖γs' j₀ r s‖)
          (Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1))) := fun s hs =>
        ((((hbr j₀ r).2.1 s ⟨lt_of_lt_of_le (hcell_sub j₀).1 hs.1,
          lt_of_le_of_lt hs.2 (hcell_sub j₀).2.1⟩).continuousAt).norm).continuousWithinAt
      exact hcont.intervalIntegrable_of_Icc hle
    have hcongr_cells : (∑ j₀ : Fin Ms, ∫ s in (gridPt u v Ms j₀.1)..(gridPt u v Ms (j₀.1 + 1)),
          ∑ r : Fin n, ‖γs' j₀ r s‖) =
        ∑ j₀ : Fin Ms, ∫ s in (gridPt u v Ms j₀.1)..(gridPt u v Ms (j₀.1 + 1)), f_tot s := by
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hle : gridPt u v Ms j₀.1 ≤ gridPt u v Ms (j₀.1 + 1) := gridPt_mono huv Ms (Nat.le_succ _)
      rw [uIcc_of_le hle] at hs
      exact (hf_tot_cell j₀ s hs).symm
    rw [hsplit_sum, hcongr_cells]
    exact gridPt_sum_intervalIntegral hMs_pos hf_tot_int huv_lt.le

private lemma one_arc_crofton_eval_int {a b a' b' : ℝ} (hab : a < b) (haa' : a' < a) (hbb' : b < b')
    {γ γ' : ℝ → ℂ} (hγ_an : AnalyticOnNhd ℝ γ (Ioo a' b')) (hγ'_an : AnalyticOnNhd ℝ γ' (Ioo a' b'))
    (hγ_der : ∀ s ∈ Ioo a' b', HasDerivAt γ (γ' s) s)
    {θ : ℝ} (hθ_ne : (γ' ((a + b) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im ≠ 0) :
    let f : ℝ → ℝ := fun s => (γ s * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let f' : ℝ → ℝ := fun s => (γ' s * Complex.exp (-(θ : ℂ) * Complex.I)).im
    (∀ h : ℝ, {s ∈ Ioo a b | f s = h}.Finite) ∧
      Integrable (fun h : ℝ => (({s ∈ Ioo a b | f s = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({s ∈ Ioo a b | f s = h}).ncard : ℝ) = ∫ s in Ioo a b, |f' s| := by
  intro f f'
  have hsub : Icc a b ⊆ Ioo a' b' := fun s hs => ⟨lt_of_lt_of_le haa' hs.1, lt_of_le_of_lt hs.2 hbb'⟩
  have hf_cont : ContinuousOn f (Icc a b) := fun s hs =>
    (Complex.continuous_im.continuousAt.comp
      (((hγ_an s (hsub hs)).continuousAt).mul continuousAt_const)).continuousWithinAt
  have hf'_an : AnalyticOnNhd ℝ f' (Ioo a' b') := fun s hs =>
    (Complex.imCLM.analyticAt _).comp ((hγ'_an s hs).mul analyticAt_const)
  have hf'_cont : ContinuousOn f' (Icc a b) := fun s hs =>
    (hf'_an s (hsub hs)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s := fun s hs =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ((hγ_der s (hsub (Ioo_subset_Icc_self hs))).mul_const _)
  have hfin_zeros : {s ∈ Ioo a b | f' s = 0}.Finite := by
    by_contra hinf
    have hinf' : Set.Infinite {s ∈ Ioo a b | f' s = 0} := hinf
    have hsubK : {s ∈ Ioo a b | f' s = 0} ⊆ Icc a b := fun _ hs => Ioo_subset_Icc_self hs.1
    obtain ⟨s₀, hs₀_icc, hs₀_acc⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc hsubK
    rw [accPt_iff_frequently_nhdsNE] at hs₀_acc
    have hfreq : ∃ᶠ s in 𝓝[≠] s₀, f' s = 0 := hs₀_acc.mono fun _ hs => hs.2
    have hpre : IsPreconnected (Ioo a' b') := isPreconnected_Ioo
    have heq0 := hf'_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre (hsub hs₀_icc) hfreq
    exact hθ_ne (heq0 (hsub ⟨by linarith, by linarith⟩))
  have hres := integral_ncard_finite_zeros _ hab.le hf_cont hf_deriv hf'_cont hfin_zeros le_rfl
  have hioc_ioo : (fun h : ℝ => (({s ∈ Ioo a b | f s = h}).ncard : ℝ)) =ᵐ[volume]
      (fun h : ℝ => (({s ∈ Ioc a b | f s = h}).ncard : ℝ)) := by
    have hsub1 : {h : ℝ | (({s ∈ Ioo a b | f s = h}).ncard : ℝ) ≠
        (({s ∈ Ioc a b | f s = h}).ncard : ℝ)} ⊆ {f b} := by
      intro h hne; by_contra hnot
      have heq : {s ∈ Ioo a b | f s = h} = {s ∈ Ioc a b | f s = h} := by
        ext s; simp only [mem_setOf_eq, mem_Ioo, mem_Ioc]; constructor
        · rintro ⟨⟨h1, h2⟩, hfs⟩; exact ⟨⟨h1, h2.le⟩, hfs⟩
        · rintro ⟨⟨h1, h2⟩, hfs⟩; refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hfs⟩; rintro rfl; exact hnot hfs.symm
      exact hne (by rw [heq])
    exact eventuallyEq_iff_exists_mem.mpr ⟨({f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp),
      fun h hh => by by_contra hne; exact hh (hsub1 hne)⟩
  refine ⟨fun h => (hres.2.2 h).subset fun s hs => ⟨⟨hs.1.1, hs.1.2.le⟩, hs.2⟩,
    hres.1.congr hioc_ioo.symm, (integral_congr_ae hioc_ioo).trans hres.2.1⟩

set_option maxHeartbeats 800000 in
lemma curve_crofton_formula {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (t₀ : ℝ)
    {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ_an : AnalyticOnNhd ℝ γ (Ioo a b)) (hγ'_an : AnalyticOnNhd ℝ γ' (Ioo a b))
    (hγ_der : ∀ s ∈ Ioo a b, HasDerivAt γ (γ' s) s) (hγ_inj : InjOn γ (Ioo a b))
    (hγ'_ne0 : ∀ s ∈ Ioo a b, γ' s ≠ 0)
    {c₀ d₀ : ℝ} (hcd_sub : Ioo c₀ d₀ ⊆ Ioo a b)
    {M_in : ℝ} (hM_in : 0 < M_in)
    (hS_bd : {w : ℂ | Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w ∈ γ '' Ioo c₀ d₀} ⊆
      Metric.closedBall 0 M_in)
    {badθ : Set ℝ} (hbadθ : badθ.Finite) {M_line : ℕ}
    (hline : ∀ θ ∈ Ioo (0 : ℝ) Real.pi \ badθ, ∀ h : ℝ,
      {x : ℝ | Complex.exp ((t₀ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀}.Finite ∧
      ({x : ℝ | Complex.exp ((t₀ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀}).ncard ≤ M_line) :
    let S : Set ℂ := {w : ℂ | Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w ∈ γ '' Ioo c₀ d₀}
    μH[1] S ≠ ⊤ ∧
    (∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), Integrable (fun h : ℝ => N_set S θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N_set S θ h) (Ioo (0 : ℝ) Real.pi) ∧
    (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set S θ h = (μH[1] S).toReal := by
  intro S
  rcases le_or_gt d₀ c₀ with hle | hcd_lt
  · have hemp : Ioo c₀ d₀ = ∅ := Ioo_eq_empty_of_le hle
    have hS_emp : S = ∅ := by dsimp [S]; rw [hemp]; simp
    rw [hS_emp]
    refine ⟨by simp, Eventually.of_forall fun _ => by simp [N_set],
      by simp [N_set], by simp [N_set]⟩
  · have hd_ne : Q.derivative ≠ 0 := by
      intro h0
      have hc : Q.derivative.coeff (n - 1) = (n : ℂ) := by
        have h1 : n - 1 + 1 = n := by omega
        rw [Polynomial.coeff_derivative, h1, show Q.coeff n = 1 from hQd ▸ hQm.coeff_natDegree, one_mul]
        norm_cast
      rw [h0, Polynomial.coeff_zero] at hc; exact Nat.cast_ne_zero.mpr (by omega) hc.symm
    let critV : Set ℂ := (fun x : ℂ => Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval x) ''
      (Q.derivative.roots.toFinset : Set ℂ)
    have hcritV_fin : critV.Finite := (Q.derivative.roots.toFinset.finite_toSet).image _
    let Bset : Set ℝ := {s ∈ Ioo c₀ d₀ | γ s ∈ critV}
    have hB_fin : Bset.Finite :=
      Set.Finite.of_finite_image (hcritV_fin.subset (by rintro w ⟨s, ⟨_, hs⟩, rfl⟩; exact hs))
        (hγ_inj.mono fun s hs => hcd_sub hs.1)
    let B : Finset ℝ := hB_fin.toFinset
    have hB_sub : ∀ x ∈ B, x ∈ Ioo c₀ d₀ := fun x hx => (hB_fin.mem_toFinset.mp hx).1
    obtain ⟨m, c, hm, hc0, hcm, hinc, hdisjB, hunion⟩ :=
      partition_Ioo_diff_finset B.card c₀ d₀ B rfl hcd_lt hB_sub
    have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
      intro i j hij hjm; induction hij with
      | refl => exact le_rfl
      | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
    have hIoo_sub : ∀ s : Fin m, Ioo (c s.1) (c (s.1 + 1)) ⊆ Ioo c₀ d₀ := fun s θ hθ =>
      ⟨lt_of_le_of_lt (hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)) hθ.1,
       lt_of_lt_of_le hθ.2 (hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl)⟩
    have hreg_s : ∀ s : Fin m, ∀ u ∈ Ioo (c s.1) (c (s.1 + 1)),
        ∀ x : ℂ, Q.derivative.IsRoot x → Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval x ≠ γ u := by
      intro s u hu x hx hq
      have hmem_crit : γ u ∈ critV :=
        ⟨x, by rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hd_ne]; exact hx, hq⟩
      have hmemB : u ∈ B := hB_fin.mem_toFinset.mpr ⟨hIoo_sub s hu, hmem_crit⟩
      exact Set.disjoint_left.mp (hdisjB s.1 s.isLt) hu (Finset.mem_coe.mpr hmemB)
    let uk : ℕ → Fin m → ℝ := fun k s => c s.1 + (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3)
    let vk : ℕ → Fin m → ℝ := fun k s => c (s.1 + 1) - (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3)
    have huk_lt : ∀ k s, uk k s < vk k s := by
      intro k s; have hcd := hinc s.1 s.isLt
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep := div_le_div_of_nonneg_left (sub_nonneg.mpr hcd.le) (by norm_num) hk3
      dsimp only [uk, vk]; linarith
    have hJ_sub : ∀ k s, Icc (uk k s) (vk k s) ⊆ Ioo (c s.1) (c (s.1 + 1)) := by
      intro k s θ hθ; have hstep : 0 < (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) :=
        div_pos (sub_pos.mpr (hinc s.1 s.isLt)) (by positivity)
      exact ⟨lt_of_lt_of_le (by dsimp only [uk]; linarith) hθ.1,
        lt_of_le_of_lt hθ.2 (by dsimp only [vk]; linarith)⟩
    have hJ_mono : ∀ s {i j : ℕ}, i ≤ j → Icc (uk i s) (vk i s) ⊆ Icc (uk j s) (vk j s) := by
      intro s i j hij θ hθ
      have hle : (c (s.1 + 1) - c s.1) / ((j : ℝ) + 3) ≤ (c (s.1 + 1) - c s.1) / ((i : ℝ) + 3) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (hinc s.1 s.isLt).le) (by positivity) (by gcongr)
      exact ⟨(show uk j s ≤ uk i s by dsimp only [uk]; linarith).trans hθ.1,
        hθ.2.trans (show vk i s ≤ vk j s by dsimp only [vk]; linarith)⟩
    have hJ_union : ∀ s, (⋃ k : ℕ, Icc (uk k s) (vk k s)) = Ioo (c s.1) (c (s.1 + 1)) := by
      intro s; ext θ; simp only [mem_iUnion, mem_Icc, mem_Ioo]; constructor
      · rintro ⟨k, hk⟩; exact hJ_sub k s hk
      · rintro ⟨h1, h2⟩
        let δ := min (θ - c s.1) (c (s.1 + 1) - θ)
        have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
        obtain ⟨k, hk⟩ := exists_nat_gt ((c (s.1 + 1) - c s.1) / δ)
        have hstep : (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hδ).mp hk; nlinarith
        exact ⟨k, by dsimp only [uk]; linarith [min_le_left (θ - c s.1) (c (s.1 + 1) - θ)],
          by dsimp only [vk]; linarith [min_le_right (θ - c s.1) (c (s.1 + 1) - θ)]⟩
    let hbr_cell := fun (k : ℕ) (s : Fin m) =>
      curve_Icc_grid_branches hn hQm hQd t₀ hγ_an hγ'_an hγ_der (huk_lt k s).le
        ((hJ_sub k s).trans ((hIoo_sub s).trans hcd_sub)) (fun u hu => hreg_s s u (hJ_sub k s hu))
    let Ms : ℕ → Fin m → ℕ := fun k s => (hbr_cell k s).choose
    let γs : ∀ k s, Fin (Ms k s) → Fin n → ℝ → ℂ := fun k s => (hbr_cell k s).choose_spec.choose
    let γs' : ∀ k s, Fin (Ms k s) → Fin n → ℝ → ℂ := fun k s => (hbr_cell k s).choose_spec.choose_spec.choose
    let lo_c : ∀ k s, Fin (Ms k s) → ℝ := fun k s => (hbr_cell k s).choose_spec.choose_spec.choose_spec.choose
    let hi_c : ∀ k s, Fin (Ms k s) → ℝ := fun k s =>
      (hbr_cell k s).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hbr_spec := fun k s => (hbr_cell k s).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    let ι : ℕ → Type := fun k => (s : Fin m) × (j₀ : Fin (Ms k s)) × Fin n
    let lo : ∀ k, ι k → ℝ := fun k idx => gridPt (uk k idx.1) (vk k idx.1) (Ms k idx.1) idx.2.1.1
    let hi : ∀ k, ι k → ℝ := fun k idx => gridPt (uk k idx.1) (vk k idx.1) (Ms k idx.1) (idx.2.1.1 + 1)
    let lo' : ∀ k, ι k → ℝ := fun k idx => lo_c k idx.1 idx.2.1
    let hi' : ∀ k, ι k → ℝ := fun k idx => hi_c k idx.1 idx.2.1
    let Γ : ∀ k, ι k → ℝ → ℂ := fun k idx => γs k idx.1 idx.2.1 idx.2.2
    let Γ' : ∀ k, ι k → ℝ → ℂ := fun k idx => γs' k idx.1 idx.2.1 idx.2.2
    have hlo_lt_hi : ∀ k idx, lo k idx < hi k idx := fun k idx => by
      have hMs_pos := (hbr_spec k idx.1).1
      have hstep : 0 < (vk k idx.1 - uk k idx.1) / ((Ms k idx.1 : ℝ)) :=
        div_pos (sub_pos.mpr (huk_lt k idx.1)) (Nat.cast_pos.mpr hMs_pos)
      dsimp only [lo, hi]; rw [← sub_pos, gridPt_sub_succ]; exact hstep
    have hlo_hi_ext : ∀ k idx, lo' k idx < lo k idx ∧ hi k idx < hi' k idx :=
      fun k idx => ⟨((hbr_spec k idx.1).2.1 idx.2.1).1, ((hbr_spec k idx.1).2.1 idx.2.1).2.1⟩
    have hΓ_an : ∀ k idx, AnalyticOnNhd ℝ (Γ k idx) (Ioo (lo' k idx) (hi' k idx)) :=
      fun k idx => ((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).1
    have hΓ'_an : ∀ k idx, AnalyticOnNhd ℝ (Γ' k idx) (Ioo (lo' k idx) (hi' k idx)) :=
      fun k idx => ((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).2.1
    have hΓ_der : ∀ k idx, ∀ u ∈ Ioo (lo' k idx) (hi' k idx), HasDerivAt (Γ k idx) (Γ' k idx u) u :=
      fun k idx => ((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).2.2.1
    have hΓ_eval : ∀ k idx, ∀ u ∈ Icc (lo k idx) (hi k idx),
        Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval (Γ k idx u) = γ u :=
      fun k idx u hu => (((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).2.2.2 u hu).2.1
    have hΓ_injOn : ∀ k idx, InjOn (Γ k idx) (Icc (lo k idx) (hi k idx)) := fun k idx u₁ hu₁ u₂ hu₂ heq => by
      have h1 := hΓ_eval k idx u₁ hu₁
      have h2 := hΓ_eval k idx u₂ hu₂
      rw [heq] at h1
      have hu₁_ab := hcd_sub (hIoo_sub idx.1 (hJ_sub k idx.1
        (gridPt_Icc_subset (huk_lt k idx.1).le (hbr_spec k idx.1).1 idx.2.1.isLt hu₁)))
      have hu₂_ab := hcd_sub (hIoo_sub idx.1 (hJ_sub k idx.1
        (gridPt_Icc_subset (huk_lt k idx.1).le (hbr_spec k idx.1).1 idx.2.1.isLt hu₂)))
      exact hγ_inj hu₁_ab hu₂_ab (h1.symm.trans h2)
    let S_k : ℕ → Set ℂ := fun k => {w : ℂ | ∃ s : Fin m, ∃ u ∈ Icc (uk k s) (vk k s),
      Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w = γ u}
    have hSk_sub_S : ∀ k, S_k k ⊆ S := fun k w ⟨s, u, hu, hq⟩ =>
      ⟨u, hIoo_sub s (hJ_sub k s hu), hq.symm⟩
    have hSk_mono : Monotone S_k := fun i j hij w ⟨s, u, hu, hq⟩ => ⟨s, u, hJ_mono s hij hu, hq⟩
    let E_in : Set ℂ := {w : ℂ | Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w ∈ γ '' (B : Set ℝ)}
    have hEin_fin : E_in.Finite := by
      have heq : E_in = {w : ℂ | Q.eval w ∈ (fun z => Complex.exp (-(t₀ : ℂ) * Complex.I) * z) ''
          (γ '' (B : Set ℝ))} := by
        ext w; simp only [E_in, mem_setOf_eq]; constructor
        · intro hw; refine ⟨Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w, hw, ?_⟩
          dsimp only
          rw [← mul_assoc, ← Complex.exp_add]; simp
        · rintro ⟨z, hz, hq⟩
          have hev : Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w = z := by
            dsimp only at hq
            rw [← hq, ← mul_assoc, ← Complex.exp_add]; simp
          rwa [hev]
      rw [heq]; exact finite_preimage_eval hn hQm hQd ((B.finite_toSet.image _).image _)
    have hSk_union : S \ E_in ⊆ ⋃ k : ℕ, S_k k := by
      rintro w ⟨hwS, hwE⟩
      obtain ⟨u, hu_ioo, hq⟩ := hwS
      have hu_notB : u ∉ (B : Set ℝ) := fun h => hwE ⟨u, h, hq⟩
      have hu_diff : u ∈ Ioo c₀ d₀ \ (B : Set ℝ) := ⟨hu_ioo, hu_notB⟩
      rw [hunion] at hu_diff
      rcases mem_iUnion₂.mp hu_diff with ⟨s_nat, hs_lt, hu_s⟩
      rw [Finset.mem_range] at hs_lt
      let s : Fin m := ⟨s_nat, hs_lt⟩
      rw [← hJ_union s] at hu_s
      rcases mem_iUnion.mp hu_s with ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨k, s, u, hk, hq.symm⟩
    have hSk_disj : ∀ k, Pairwise fun idx₁ idx₂ : ι k =>
        Disjoint (Γ k idx₁ '' Ioo (lo k idx₁) (hi k idx₁)) (Γ k idx₂ '' Ioo (lo k idx₂) (hi k idx₂)) := by
      intro k idx₁ idx₂ hne; rw [Set.disjoint_left]
      rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, h2⟩
      have hev1 := hΓ_eval k idx₁ u₁ (Ioo_subset_Icc_self hu₁)
      have hev2 := hΓ_eval k idx₂ u₂ (Ioo_subset_Icc_self hu₂)
      rw [h2] at hev2
      have hu1_ioo := hIoo_sub idx₁.1 (hJ_sub k idx₁.1 (gridPt_Icc_subset (huk_lt k idx₁.1).le
        (hbr_spec k idx₁.1).1 idx₁.2.1.isLt (Ioo_subset_Icc_self hu₁)))
      have hu2_ioo := hIoo_sub idx₂.1 (hJ_sub k idx₂.1 (gridPt_Icc_subset (huk_lt k idx₂.1).le
        (hbr_spec k idx₂.1).1 idx₂.2.1.isLt (Ioo_subset_Icc_self hu₂)))
      have hu_eq : u₁ = u₂ := hγ_inj (hcd_sub hu1_ioo) (hcd_sub hu2_ioo) (hev1.symm.trans hev2)
      subst hu_eq
      have hs_eq : idx₁.1 = idx₂.1 := by
        by_contra hs_ne
        have hu1_s := hJ_sub k idx₁.1 (gridPt_Icc_subset (huk_lt k idx₁.1).le
          (hbr_spec k idx₁.1).1 idx₁.2.1.isLt (Ioo_subset_Icc_self hu₁))
        have hu2_s := hJ_sub k idx₂.1 (gridPt_Icc_subset (huk_lt k idx₂.1).le
          (hbr_spec k idx₂.1).1 idx₂.2.1.isLt (Ioo_subset_Icc_self hu₂))
        have hne_val : idx₁.1.1 ≠ idx₂.1.1 := fun h => hs_ne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have := hmono_c (idx₁.1.1 + 1) idx₂.1.1 (by omega) (by omega); linarith [hu1_s.2, hu2_s.1]
        · have := hmono_c (idx₂.1.1 + 1) idx₁.1.1 (by omega) (by omega); linarith [hu2_s.2, hu1_s.1]
      cases idx₁ with | mk s₁ p₁ =>
      cases idx₂ with | mk s₂ p₂ =>
      dsimp at hs_eq; subst hs_eq
      have hj_eq : p₁.1 = p₂.1 := by
        by_contra hj_ne
        have hne_val : p₁.1.1 ≠ p₂.1.1 := fun h => hj_ne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have := gridPt_mono (huk_lt k s₁).le (Ms k s₁) (show p₁.1.1 + 1 ≤ p₂.1.1 by omega)
          dsimp [lo, hi] at hu₁ hu₂; linarith [hu₁.2, hu₂.1]
        · have := gridPt_mono (huk_lt k s₁).le (Ms k s₁) (show p₂.1.1 + 1 ≤ p₁.1.1 by omega)
          dsimp [lo, hi] at hu₁ hu₂; linarith [hu₂.2, hu₁.1]
      cases p₁ with | mk j₁ r₁ =>
      cases p₂ with | mk j₂ r₂ =>
      dsimp at hj_eq; subst hj_eq
      have hr_eq := (hbr_spec k s₁).2.2.2.1 j₁ u₁ (Ioo_subset_Icc_self hu₁) h2.symm
      subst hr_eq; exact hne rfl
    let E_end : ℕ → Set ℂ := fun k => ⋃ idx : ι k, {Γ k idx (lo k idx), Γ k idx (hi k idx)}
    have hEend_fin : ∀ k, (E_end k).Finite := fun k =>
      Set.finite_iUnion fun idx => (Set.finite_singleton _).insert _
    have hSk_eq_arcs : ∀ k, (⋃ idx : ι k, Γ k idx '' Ioo (lo k idx) (hi k idx)) ⊆ S_k k ∧
        S_k k ⊆ (⋃ idx : ι k, Γ k idx '' Ioo (lo k idx) (hi k idx)) ∪ E_end k := by
      intro k; constructor
      · rintro w ⟨_, ⟨idx, rfl⟩, u, hu, rfl⟩
        exact ⟨idx.1, u, gridPt_Icc_subset (huk_lt k idx.1).le (hbr_spec k idx.1).1
          idx.2.1.isLt (Ioo_subset_Icc_self hu), hΓ_eval k idx u (Ioo_subset_Icc_self hu)⟩
      · rintro w ⟨s, u, hu, hq⟩
        rw [Icc_eq_biUnion_grid (huk_lt k s).le (hbr_spec k s).1] at hu
        rcases mem_iUnion₂.mp hu with ⟨j₀_nat, hj₀_lt, hu_cell⟩
        rw [Finset.mem_range] at hj₀_lt
        let j₀ : Fin (Ms k s) := ⟨j₀_nat, hj₀_lt⟩
        obtain ⟨r, hr⟩ := ((hbr_spec k s).2.2.2.2 j₀ u hu_cell w).mp hq
        let idx : ι k := ⟨s, j₀, r⟩
        have hu_icc : u ∈ Icc (lo k idx) (hi k idx) := hu_cell
        rcases eq_or_lt_of_le hu_icc.1 with h1 | h1
        · exact Or.inr (mem_iUnion.mpr ⟨idx, Or.inl (by rw [hr, h1])⟩)
        · rcases eq_or_lt_of_le hu_icc.2 with h2 | h2
          · exact Or.inr (mem_iUnion.mpr ⟨idx, Or.inr (by rw [hr, h2]; rfl)⟩)
          · exact Or.inl (mem_iUnion.mpr ⟨idx, u, ⟨h1, h2⟩, hr.symm⟩)
    have hmeas_open : ∀ k (idx : ι k), MeasurableSet (Γ k idx '' Ioo (lo k idx) (hi k idx)) := by
      intro k idx
      have hkc : IsCompact (Γ k idx '' Icc (lo k idx) (hi k idx)) :=
        isCompact_Icc.image_of_continuousOn fun u hu =>
          ((hΓ_an k idx u ⟨(hlo_hi_ext k idx).1.trans_le hu.1,
            hu.2.trans_lt (hlo_hi_ext k idx).2⟩).continuousAt).continuousWithinAt
      have hset : Γ k idx '' Ioo (lo k idx) (hi k idx) =
          (Γ k idx '' Icc (lo k idx) (hi k idx)) \ {Γ k idx (lo k idx), Γ k idx (hi k idx)} := by
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩; refine ⟨⟨u, Ioo_subset_Icc_self hu, rfl⟩, ?_⟩
          rintro (h1 | h2)
          · have := hΓ_injOn k idx (Ioo_subset_Icc_self hu) (left_mem_Icc.mpr (hlo_lt_hi k idx).le) h1
            linarith [hu.1]
          · have := hΓ_injOn k idx (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr (hlo_lt_hi k idx).le) h2
            linarith [hu.2]
        · rintro ⟨⟨u, hu, rfl⟩, hne⟩; refine ⟨u, ⟨?_, ?_⟩, rfl⟩
          · exact lt_of_le_of_ne hu.1 fun h => hne (Or.inl (by rw [h]))
          · exact lt_of_le_of_ne hu.2 fun h => hne (Or.inr (by rw [h]; rfl))
      rw [hset]; exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
    have hSk_meas_eq : ∀ k, μH[1] (S_k k) =
        ∑ idx : ι k, ENNReal.ofReal (∫ u in (lo k idx)..(hi k idx), ‖Γ' k idx u‖) := by
      intro k
      have hE0 : μH[1] (E_end k) = 0 := hausdorffMeasure_one_finite_eq_zero (hEend_fin k)
      have hU_eq : μH[1] (S_k k) = μH[1] (⋃ idx : ι k, Γ k idx '' Ioo (lo k idx) (hi k idx)) := by
        refine le_antisymm ?_ (measure_mono (hSk_eq_arcs k).1)
        calc μH[1] (S_k k)
            ≤ μH[1] ((⋃ idx : ι k, Γ k idx '' Ioo (lo k idx) (hi k idx)) ∪ E_end k) :=
              measure_mono (hSk_eq_arcs k).2
          _ ≤ μH[1] (⋃ idx : ι k, Γ k idx '' Ioo (lo k idx) (hi k idx)) + μH[1] (E_end k) :=
              measure_union_le _ _
          _ = _ := by rw [hE0, add_zero]
      have hbi := measure_biUnion_finset (μ := (μH[1] : Measure ℂ)) (s := (Finset.univ : Finset (ι k)))
        (fun idx₁ _ idx₂ _ hne => hSk_disj k hne) (fun idx _ => hmeas_open k idx)
      rw [show (⋃ idx ∈ (Finset.univ : Finset (ι k)), Γ k idx '' Ioo (lo k idx) (hi k idx)) =
          ⋃ idx : ι k, Γ k idx '' Ioo (lo k idx) (hi k idx) by simp] at hbi
      rw [hU_eq, hbi]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hpair0 : μH[1] {Γ k idx (lo k idx), Γ k idx (hi k idx)} = 0 :=
        hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
      have hdiff : Γ k idx '' Icc (lo k idx) (hi k idx) ⊆
          Γ k idx '' Ioo (lo k idx) (hi k idx) ∪ {Γ k idx (lo k idx), Γ k idx (hi k idx)} := by
        rintro _ ⟨u, hu, rfl⟩
        rcases eq_or_lt_of_le hu.1 with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le hu.2 with rfl | h2
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨u, ⟨h1, h2⟩, rfl⟩
      have hIoo_Icc : μH[1] (Γ k idx '' Ioo (lo k idx) (hi k idx)) =
          μH[1] (Γ k idx '' Icc (lo k idx) (hi k idx)) := by
        refine le_antisymm (measure_mono (image_mono Ioo_subset_Icc_self)) ?_
        calc μH[1] (Γ k idx '' Icc (lo k idx) (hi k idx))
            ≤ μH[1] (Γ k idx '' Ioo (lo k idx) (hi k idx) ∪ {Γ k idx (lo k idx), Γ k idx (hi k idx)}) :=
              measure_mono hdiff
          _ ≤ μH[1] (Γ k idx '' Ioo (lo k idx) (hi k idx)) + μH[1] {Γ k idx (lo k idx), Γ k idx (hi k idx)} :=
              measure_union_le _ _
          _ = _ := by rw [hpair0, add_zero]
      rw [hIoo_Icc]
      refine hausdorffMeasure_one_image_Icc_eq_integral (hlo_lt_hi k idx).le (hΓ_injOn k idx) ?_ ?_
      · intro u hu; exact hΓ_der k idx u ⟨lt_of_lt_of_le (hlo_hi_ext k idx).1 hu.1, lt_of_le_of_lt hu.2 (hlo_hi_ext k idx).2⟩
      · intro u hu; exact ((hΓ'_an k idx u ⟨lt_of_lt_of_le (hlo_hi_ext k idx).1 hu.1,
          lt_of_le_of_lt hu.2 (hlo_hi_ext k idx).2⟩).continuousAt).continuousWithinAt
    have hSk_fin : ∀ k, μH[1] (S_k k) ≠ ⊤ := fun k => by
      rw [hSk_meas_eq k]; exact ne_top_of_lt (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top)
    have hSk_toReal : ∀ k, (μH[1] (S_k k)).toReal =
        ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx), ‖Γ' k idx u‖ := fun k => by
      rw [hSk_meas_eq k, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (hlo_lt_hi k idx).le fun _ _ => norm_nonneg _),
        intervalIntegral.integral_of_le (hlo_lt_hi k idx).le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    let badθ_k : ℕ → Set ℝ := fun k => (badθ ∩ Ioo (0 : ℝ) Real.pi) ∪ {θ ∈ Ioo (0 : ℝ) Real.pi |
      ∃ idx : ι k, (Γ' k idx ((lo k idx + hi k idx) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0}
    have hbadθ_k_fin : ∀ k, (badθ_k k).Finite := by
      intro k
      have him_fin : ∀ idx : ι k, {θ ∈ Ioo (0 : ℝ) Real.pi |
          (Γ' k idx ((lo k idx + hi k idx) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0}.Finite := by
        intro idx
        let w := Γ' k idx ((lo k idx + hi k idx) / 2)
        have hw_ne : w ≠ 0 := by
          have hmid_icc : (lo k idx + hi k idx) / 2 ∈ Icc (lo k idx) (hi k idx) :=
            ⟨by linarith [hlo_lt_hi k idx], by linarith [hlo_lt_hi k idx]⟩
          have hmid_ab : (lo k idx + hi k idx) / 2 ∈ Ioo a b :=
            hcd_sub (hIoo_sub idx.1 (hJ_sub k idx.1
              (gridPt_Icc_subset (huk_lt k idx.1).le (hbr_spec k idx.1).1 idx.2.1.isLt hmid_icc)))
          have hsp := ((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).2.2.2 ((lo k idx + hi k idx) / 2) hmid_icc
          dsimp [w, Γ', γs']; rw [hsp.2.2]
          exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hγ'_ne0 _ hmid_ab)) hsp.1
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let lo_z : ℤ := Int.floor (Complex.arg w / Real.pi - 1)
        let hi_z : ℤ := Int.ceil (Complex.arg w / Real.pi)
        refine (Finset.finite_toSet ((Finset.Icc lo_z hi_z).image
          fun m : ℤ => Complex.arg w - (m : ℝ) * Real.pi)).subset ?_
        rintro θ ⟨hθ, him⟩
        have him' : ‖w‖ * Real.sin (Complex.arg w - θ) = 0 := by
          have h0 : (w * Complex.exp (-(θ : ℂ) * Complex.I)).im = ‖w‖ * Real.sin (Complex.arg w - θ) := by
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
            rw [mul_assoc, ← Complex.exp_add, show (Complex.arg w : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
              ((Complex.arg w - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
          rwa [h0] at him
        have hsin := (mul_eq_zero.mp him').resolve_left hw_pos.ne'
        rw [Real.sin_eq_zero_iff] at hsin; obtain ⟨m, hm⟩ := hsin
        have hθ_eq : θ = Complex.arg w - (m : ℝ) * Real.pi := by linarith
        have hm_lo : lo_z ≤ m := Int.le_of_lt_add_one (by
          have hfl : Complex.arg w / Real.pi - 1 < (lo_z : ℝ) + 1 := Int.lt_floor_add_one _
          have hlt : (lo_z : ℝ) - 1 < Complex.arg w / Real.pi - 1 := by
            linarith [Int.floor_le (Complex.arg w / Real.pi - 1)]
          have hm_gt : Complex.arg w / Real.pi - 1 < (m : ℝ) := by rw [sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; linarith [hθ.2]
          exact_mod_cast (by linarith : (lo_z : ℝ) < (m : ℝ) + 1))
        have hm_hi : m ≤ hi_z := Int.le_ceil_iff.mpr (by
          have hm_lt : (m : ℝ) < Complex.arg w / Real.pi := by
            rw [lt_div_iff₀ Real.pi_pos]; linarith [hθ.1]
          linarith)
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
        exact ⟨m, ⟨hm_lo, hm_hi⟩, hθ_eq.symm⟩
      have hsub : badθ_k k ⊆ badθ ∪ ⋃ idx : ι k, {θ ∈ Ioo (0 : ℝ) Real.pi |
          (Γ' k idx ((lo k idx + hi k idx) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0} := by
        rintro θ (⟨hb, _⟩ | ⟨hθ, idx, h2⟩)
        · exact Or.inl hb
        · exact Or.inr (Set.mem_iUnion.mpr ⟨idx, hθ, h2⟩)
      exact (hbadθ.union (Set.finite_iUnion him_fin)).subset hsub
    have hSk_eval : ∀ k θ, θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k →
        Integrable (fun h : ℝ => N_set (S_k k) θ h) ∧
        (∀ h : ℝ, N_set (S_k k) θ h ≤ (M_line : ℝ) ∧ (M_in < |h| → N_set (S_k k) θ h = 0)) ∧
        (∫ h : ℝ, N_set (S_k k) θ h) =
          ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
      intro k θ hθ
      have hθ_nbad : θ ∈ Ioo (0 : ℝ) Real.pi \ badθ :=
        ⟨hθ.1, fun hb => hθ.2 (Or.inl ⟨hb, hθ.1⟩)⟩
      have hθ_ne : ∀ idx : ι k,
          (Γ' k idx ((lo k idx + hi k idx) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im ≠ 0 :=
        fun idx h => hθ.2 (Or.inr ⟨hθ.1, idx, h⟩)
      have harc := fun idx : ι k =>
        one_arc_crofton_eval_int (hlo_lt_hi k idx) (hlo_hi_ext k idx).1 (hlo_hi_ext k idx).2
          (hΓ_an k idx) (hΓ'_an k idx) (hΓ_der k idx) (hθ_ne idx)
      let bad_h_k : Set ℝ := (fun w : ℂ => (w * Complex.exp (-(θ : ℂ) * Complex.I)).im) '' E_end k
      have hbad_h_fin : bad_h_k.Finite := (hEend_fin k).image _
      have hN_ae : (fun h : ℝ => N_set (S_k k) θ h) =ᵐ[volume] fun h : ℝ =>
          ∑ idx : ι k, (({u ∈ Ioo (lo k idx) (hi k idx) |
            (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
        refine eventuallyEq_iff_exists_mem.mpr ⟨bad_h_kᶜ,
          mem_ae_iff.mpr (by simpa using hbad_h_fin.measure_zero volume), fun h hh => ?_⟩
        let ax : ι k → Set ℝ := fun idx =>
          (fun u => (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
            {u ∈ Ioo (lo k idx) (hi k idx) | (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
        have hdisj : Pairwise fun idx₁ idx₂ => Disjoint (ax idx₁) (ax idx₂) := by
          intro idx₁ idx₂ hne; rw [Set.disjoint_left]
          rintro x ⟨u₁, ⟨hu₁, him₁⟩, hre₁⟩ ⟨u₂, ⟨hu₂, him₂⟩, hre₂⟩
          have hz_eq : Γ k idx₁ u₁ = Γ k idx₂ u₂ := mul_right_cancel₀ (Complex.exp_ne_zero _)
            (Complex.ext (hre₁.trans hre₂.symm) (him₁.trans him₂.symm))
          exact Set.disjoint_left.mp (hSk_disj k hne) ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hz_eq.symm⟩
        have hcard_arm : ∀ idx : ι k, (ax idx).ncard =
            ({u ∈ Ioo (lo k idx) (hi k idx) | (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard := by
          intro idx; refine Set.ncard_image_of_injOn ?_
          rintro u₁ ⟨hu₁, him₁⟩ u₂ ⟨hu₂, him₂⟩ hre
          have hz_eq : Γ k idx u₁ = Γ k idx u₂ := mul_right_cancel₀ (Complex.exp_ne_zero _)
            (Complex.ext hre (him₁.trans him₂.symm))
          exact hΓ_injOn k idx (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self hu₂) hz_eq
        have hE_emp : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ E_end k} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
          intro hx; apply hh
          refine ⟨Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I), hx, ?_⟩
          dsimp only
          rw [mul_assoc, mul_left_comm (Complex.exp ((θ : ℂ) * Complex.I)), ← Complex.exp_add]
          simp
        have hS_eq : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} =
            ⋃ idx : ι k, ax idx := by
          refine subset_antisymm ?_ ?_
          · intro x hx
            rcases (hSk_eq_arcs k).2 hx with hU | hE
            · rcases mem_iUnion.mp hU with ⟨idx, u, hu, hzu⟩
              have hrot : Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
                rw [hzu, mul_assoc, mul_left_comm (Complex.exp ((θ : ℂ) * Complex.I)), ← Complex.exp_add]; simp
              exact mem_iUnion.mpr ⟨idx, by
                dsimp only [ax]
                exact ⟨u, ⟨hu, by rw [hrot]; simp⟩, by dsimp only; rw [hrot]; simp⟩⟩
            · exfalso; have : x ∈ (∅ : Set ℝ) := hE_emp ▸ hE; exact this
          · intro x hx
            dsimp only [ax] at hx
            rcases mem_iUnion.mp hx with ⟨idx, u, ⟨hu, him⟩, hre⟩
            have hrot : Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
              apply Complex.ext
              · rw [show ((x : ℂ) + (h : ℂ) * Complex.I).re = x by simp]
                dsimp only at hre; exact hre
              · rw [show ((x : ℂ) + (h : ℂ) * Complex.I).im = h by simp]
                exact him
            have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = Γ k idx u := by
              calc Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
                  = Complex.exp ((θ : ℂ) * Complex.I) * (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)) := by rw [hrot]
                _ = Γ k idx u * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
                _ = Γ k idx u := by rw [← Complex.exp_add]; simp
            change Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k
            rw [hz_eq]; exact (hSk_eq_arcs k).1 (mem_iUnion.mpr ⟨idx, u, hu, rfl⟩)
        have hfin_arm : ∀ idx : ι k, (ax idx).Finite := fun idx => ((harc idx).1 h).image _
        dsimp [N_set]
        rw [hS_eq, Set.ncard_iUnion_of_finite hfin_arm hdisj, finsum_eq_sum_of_fintype]
        push_cast
        exact Finset.sum_congr rfl fun idx _ => by rw [hcard_arm idx]
      have hN_int : Integrable (fun h : ℝ => N_set (S_k k) θ h) :=
        (MeasureTheory.integrable_finsetSum _ fun idx _ => (harc idx).2.1).congr hN_ae.symm
      have hN_le : ∀ h : ℝ, N_set (S_k k) θ h ≤ (M_line : ℝ) ∧ (M_in < |h| → N_set (S_k k) θ h = 0) := by
        intro h
        obtain ⟨hfin_line, hcard_line⟩ := hline θ hθ_nbad h
        constructor
        · have hsubL : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} ⊆
              {x : ℝ | Complex.exp ((t₀ : ℂ) * Complex.I) *
                Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀} :=
            fun x hx => hSk_sub_S k hx
          dsimp [N_set]
          have hnc := Set.ncard_le_ncard hsubL hfin_line
          exact_mod_cast hnc.trans hcard_line
        · intro hgt
          have hemp : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} = ∅ := by
            ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
            intro hx
            have hball : ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ M_in := by
              have hmem := hS_bd (hSk_sub_S k hx)
              simpa [mem_closedBall_zero_iff] using hmem
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at hball
            have him_le : |h| ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
              have him : ((x : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
              simpa [him] using Complex.abs_im_le_norm ((x : ℂ) + (h : ℂ) * Complex.I)
            linarith
          dsimp [N_set]; rw [hemp, Set.ncard_empty, Nat.cast_zero]
      have hN_eval : ∫ h : ℝ, N_set (S_k k) θ h =
          ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
        rw [integral_congr_ae hN_ae, integral_finsetSum _ fun idx _ => (harc idx).2.1]
        exact Finset.sum_congr rfl fun idx _ => (harc idx).2.2
      exact ⟨hN_int, hN_le, hN_eval⟩
    let bound_h : ℝ → ℝ := (Icc (-M_in) M_in).indicator (fun _ => (M_line : ℝ))
    have hbound_h_int : Integrable bound_h :=
      (MeasureTheory.integrableOn_const (C := (M_line : ℝ)) (s := Icc (-M_in) M_in)
        (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hbound_h_eval : ∫ h : ℝ, bound_h h = 2 * (M_line : ℝ) * M_in := by
      dsimp [bound_h]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith : -M_in ≤ M_in)]
      ring
    have hN_bound_int : ∀ k θ, θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k →
        (∀ h : ℝ, ‖N_set (S_k k) θ h‖ ≤ bound_h h) ∧
        ∫ h : ℝ, N_set (S_k k) θ h ≤ 2 * (M_line : ℝ) * M_in := by
      intro k θ hθ
      obtain ⟨hN_int, hN_le, _⟩ := hSk_eval k θ hθ
      have hpt : ∀ h : ℝ, ‖N_set (S_k k) θ h‖ ≤ bound_h h := by
        intro h
        dsimp [N_set]
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        by_cases hh : h ∈ Icc (-M_in) M_in
        · dsimp [bound_h]; rw [indicator_of_mem hh]; exact (hN_le h).1
        · have hgt : M_in < |h| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hh
            rcases hh with hlt | hlt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact hlt
          have h0 : N_set (S_k k) θ h = 0 := (hN_le h).2 hgt
          dsimp [bound_h, N_set] at h0 ⊢; rw [indicator_of_notMem hh, h0]
      refine ⟨hpt, ?_⟩
      rw [← hbound_h_eval]
      refine integral_mono hN_int hbound_h_int fun h => ?_
      calc N_set (S_k k) θ h ≤ ‖N_set (S_k k) θ h‖ := le_abs_self _
        _ ≤ bound_h h := hpt h
    have hSk_bd : ∀ k : ℕ, (μH[1] (S_k k)).toReal ≤ 4 * (M_line : ℝ) * M_in := by
      intro k
      let bad_pair : Set ℝ := badθ_k k ∪ (fun θ : ℝ => θ + Real.pi / 2) ⁻¹' (badθ_k k)
      have hbad_pair_fin : bad_pair.Finite :=
        (hbadθ_k_fin k).union ((hbadθ_k_fin k).preimage ((add_left_injective (Real.pi / 2)).injOn))
      let seq : ℕ → ℝ := fun m => Real.pi / (2 * ((m : ℝ) + 2))
      have hseq_inj : Function.Injective seq := by
        intro a b hab
        have ha : 0 < 2 * ((a : ℝ) + 2) := by positivity
        have hb : 0 < 2 * ((b : ℝ) + 2) := by positivity
        have heq := (div_eq_div_iff ha.ne' hb.ne').mp hab
        have : (a : ℝ) = (b : ℝ) := by nlinarith [Real.pi_pos]
        exact Nat.cast_injective this
      have hseq_sub : Set.range seq ⊆ Ioo (0 : ℝ) (Real.pi / 2) := by
        rintro _ ⟨m, rfl⟩
        refine ⟨div_pos Real.pi_pos (by positivity), ?_⟩
        dsimp [seq]
        have hgt1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        rw [div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [Real.pi_pos]
      obtain ⟨θ₁, hθ₁_rng, hθ₁_nbad⟩ :=
        ((Set.infinite_range_of_injective hseq_inj).diff hbad_pair_fin).nonempty
      have hθ₁_half : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2) := hseq_sub hθ₁_rng
      let θ₂ : ℝ := θ₁ + Real.pi / 2
      have hθ₁_good : θ₁ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k :=
        ⟨⟨hθ₁_half.1, by linarith [hθ₁_half.2, Real.pi_pos]⟩, fun h => hθ₁_nbad (Or.inl h)⟩
      have hθ₂_good : θ₂ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k :=
        ⟨⟨by dsimp [θ₂]; linarith [hθ₁_half.1, Real.pi_pos], by dsimp [θ₂]; linarith [hθ₁_half.2]⟩, fun h => hθ₁_nbad (Or.inr h)⟩
      have hexp_rot : Complex.exp (-(θ₂ : ℂ) * Complex.I) = Complex.exp (-(θ₁ : ℂ) * Complex.I) * (-Complex.I) := by
        dsimp [θ₂]
        rw [show -((θ₁ + Real.pi / 2 : ℝ) : ℂ) * Complex.I =
          -(θ₁ : ℂ) * Complex.I + -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_add]
        congr 1
        rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have hpt_norm : ∀ idx : ι k, ∀ u : ℝ, ‖Γ' k idx u‖ ≤
          |(Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)).im| +
          |(Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im| := by
        intro idx u
        let z : ℂ := Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)
        have hz_norm : ‖Γ' k idx u‖ = ‖z‖ := by
          dsimp [z]; rw [norm_mul, show -(θ₁ : ℂ) * Complex.I = ((-θ₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hz_re : (Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im = -z.re := by
          rw [hexp_rot, ← mul_assoc]; simp [z]
        rw [hz_norm, hz_re, abs_neg, add_comm]
        calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |z.re| + |z.im| := by simp
      have hint_idx : ∀ idx : ι k,
          ∫ u in Ioo (lo k idx) (hi k idx), ‖Γ' k idx u‖ ≤
          (∫ u in Ioo (lo k idx) (hi k idx), |(Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)).im|) +
          (∫ u in Ioo (lo k idx) (hi k idx), |(Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im|) := by
        intro idx
        have hcont_n : ContinuousOn (fun u => ‖Γ' k idx u‖) (Icc (lo k idx) (hi k idx)) :=
          fun u hu => (((hΓ'_an k idx u ⟨(hlo_hi_ext k idx).1.trans_le hu.1,
            hu.2.trans_lt (hlo_hi_ext k idx).2⟩).continuousAt).norm).continuousWithinAt
        have hcont_1 : ContinuousOn (fun u => |(Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)).im|)
            (Icc (lo k idx) (hi k idx)) :=
          fun u hu => (Complex.continuous_im.continuousAt.comp
            (((hΓ'_an k idx u ⟨(hlo_hi_ext k idx).1.trans_le hu.1,
              hu.2.trans_lt (hlo_hi_ext k idx).2⟩).continuousAt).mul continuousAt_const)).abs.continuousWithinAt
        have hcont_2 : ContinuousOn (fun u => |(Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im|)
            (Icc (lo k idx) (hi k idx)) :=
          fun u hu => (Complex.continuous_im.continuousAt.comp
            (((hΓ'_an k idx u ⟨(hlo_hi_ext k idx).1.trans_le hu.1,
              hu.2.trans_lt (hlo_hi_ext k idx).2⟩).continuousAt).mul continuousAt_const)).abs.continuousWithinAt
        have hi1_c : IntegrableOn (fun u => |(Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)).im|)
            (Icc (lo k idx) (hi k idx)) volume := hcont_1.integrableOn_Icc
        have hi2_c : IntegrableOn (fun u => |(Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im|)
            (Icc (lo k idx) (hi k idx)) volume := hcont_2.integrableOn_Icc
        have hin_c : IntegrableOn (fun u => ‖Γ' k idx u‖)
            (Icc (lo k idx) (hi k idx)) volume := hcont_n.integrableOn_Icc
        have hi1 := hi1_c.mono_set Ioo_subset_Icc_self
        have hi2 := hi2_c.mono_set Ioo_subset_Icc_self
        have hin := hin_c.mono_set Ioo_subset_Icc_self
        rw [← integral_add hi1 hi2]
        exact integral_mono hin (hi1.add hi2) (fun u => hpt_norm idx u)
      rw [hSk_toReal k]
      calc ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx), ‖Γ' k idx u‖
          ≤ ∑ idx : ι k, ((∫ u in Ioo (lo k idx) (hi k idx),
              |(Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)).im|) +
              (∫ u in Ioo (lo k idx) (hi k idx),
              |(Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im|)) :=
            Finset.sum_le_sum fun idx _ => hint_idx idx
        _ = (∫ h : ℝ, N_set (S_k k) θ₁ h) + (∫ h : ℝ, N_set (S_k k) θ₂ h) := by
            rw [Finset.sum_add_distrib, (hSk_eval k θ₁ hθ₁_good).2.2, (hSk_eval k θ₂ hθ₂_good).2.2]
        _ ≤ 2 * (M_line : ℝ) * M_in + 2 * (M_line : ℝ) * M_in :=
            add_le_add (hN_bound_int k θ₁ hθ₁_good).2 (hN_bound_int k θ₂ hθ₂_good).2
        _ = 4 * (M_line : ℝ) * M_in := by ring
    have hSk_enn_bd : ∀ k : ℕ, μH[1] (S_k k) ≤ ENNReal.ofReal (4 * (M_line : ℝ) * M_in) := fun k =>
      calc μH[1] (S_k k) = ENNReal.ofReal (μH[1] (S_k k)).toReal := (ENNReal.ofReal_toReal (hSk_fin k)).symm
        _ ≤ ENNReal.ofReal (4 * (M_line : ℝ) * M_in) := ENNReal.ofReal_le_ofReal (hSk_bd k)
    have hL_eq_union : μH[1] S = μH[1] (⋃ k : ℕ, S_k k) := by
      have hE0 : μH[1] E_in = 0 := hausdorffMeasure_one_finite_eq_zero hEin_fin
      refine le_antisymm ?_ (measure_mono (iUnion_subset fun k => hSk_sub_S k))
      have hsub : S ⊆ (⋃ k : ℕ, S_k k) ∪ E_in := fun w hw => by
        by_cases hwE : w ∈ E_in
        · exact Or.inr hwE
        · exact Or.inl (hSk_union ⟨hw, hwE⟩)
      calc μH[1] S ≤ μH[1] ((⋃ k : ℕ, S_k k) ∪ E_in) := measure_mono hsub
        _ ≤ μH[1] (⋃ k : ℕ, S_k k) + μH[1] E_in := measure_union_le _ _
        _ = μH[1] (⋃ k : ℕ, S_k k) := by rw [hE0, add_zero]
    have hSk_tendsto_enn : Tendsto (fun k : ℕ => μH[1] (S_k k)) atTop (𝓝 (μH[1] S)) := by
      rw [hL_eq_union]; exact tendsto_measure_iUnion_atTop hSk_mono
    have hS_le : μH[1] S ≤ ENNReal.ofReal (4 * (M_line : ℝ) * M_in) :=
      le_of_tendsto hSk_tendsto_enn (Eventually.of_forall hSk_enn_bd)
    have hS_fin : μH[1] S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS_le
    have hSk_tendsto_real : Tendsto (fun k : ℕ => (μH[1] (S_k k)).toReal) atTop (𝓝 (μH[1] S).toReal) :=
      (ENNReal.tendsto_toReal hS_fin).comp hSk_tendsto_enn
    have hSk_outer_eval : ∀ k : ℕ,
        IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N_set (S_k k) θ h) (Ioo (0 : ℝ) Real.pi) ∧
        (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (S_k k) θ h =
          (μH[1] (S_k k)).toReal := by
      intro k
      let μθ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) Real.pi)
      haveI : IsFiniteMeasure μθ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
      let F_idx : ι k → ℝ × ℝ → ℝ := fun idx p =>
        |(Γ' k idx p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).im|
      have hF_int : ∀ idx : ι k, Integrable (F_idx idx)
          (μθ.prod (volume.restrict (Ioo (lo k idx) (hi k idx)))) := by
        intro idx
        let μu : Measure ℝ := volume.restrict (Ioo (lo k idx) (hi k idx))
        haveI : IsFiniteMeasure μu := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        have hcont_g : ContinuousOn (fun u => ‖Γ' k idx u‖) (Icc (lo k idx) (hi k idx)) :=
          fun u hu => (((hΓ'_an k idx u ⟨(hlo_hi_ext k idx).1.trans_le hu.1,
            hu.2.trans_lt (hlo_hi_ext k idx).2⟩).continuousAt).norm).continuousWithinAt
        obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont_g
        have hF_meas : AEStronglyMeasurable (F_idx idx) (μθ.prod μu) := by
          dsimp [μθ, μu]; rw [Measure.prod_restrict]
          refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
          intro p hp
          have hu_cont : ContinuousAt (Γ' k idx) p.2 :=
            (hΓ'_an k idx p.2 ⟨(hlo_hi_ext k idx).1.trans hp.2.1,
              hp.2.2.trans (hlo_hi_ext k idx).2⟩).continuousAt
          have hcomp : ContinuousAt (fun q : ℝ × ℝ =>
              |(Γ' k idx q.2 * Complex.exp (-(q.1 : ℂ) * Complex.I)).im|) p :=
            ContinuousAt.abs (Complex.continuous_im.continuousAt.comp ((hu_cont.comp continuousAt_snd).mul
              (Complex.continuous_exp.continuousAt.comp
                ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).neg.mul continuousAt_const))))
          exact hcomp.continuousWithinAt
        have hbd_ae : ∀ᵐ p ∂(μθ.prod μu), ‖F_idx idx p‖ ≤ C := by
          have hmem_prod : ∀ᵐ p ∂(μθ.prod μu), p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (lo k idx) (hi k idx) := by
            dsimp [μθ, μu]; rw [Measure.prod_restrict]
            exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
          refine hmem_prod.mono fun p hp => ?_
          simp only [F_idx, Real.norm_eq_abs, abs_abs]
          calc |(Γ' k idx p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).im|
              ≤ ‖Γ' k idx p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
            _ = ‖Γ' k idx p.2‖ := by
                rw [norm_mul, show -(p.1 : ℂ) * Complex.I = ((-p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
            _ ≤ C := hC ⟨p.2, Ioo_subset_Icc_self hp.2, rfl⟩
        exact (integrable_const C).mono' hF_meas hbd_ae
      have hsum_int : Integrable (fun θ : ℝ => ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx),
          |(Γ' k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im|) μθ :=
        MeasureTheory.integrable_finsetSum _ fun idx _ => (hF_int idx).integral_prod_left
      have hae_θ : (fun θ : ℝ => ∫ h : ℝ, N_set (S_k k) θ h) =ᵐ[μθ]
          fun θ : ℝ => ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
        have hbad0 : μθ (badθ_k k) = 0 :=
          le_antisymm ((Measure.restrict_le_self (badθ_k k)).trans_eq ((hbadθ_k_fin k).measure_zero volume)) zero_le
        have hmem_ioo : ∀ᵐ θ ∂μθ, θ ∈ Ioo (0 : ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
        have hnot_bad : ∀ᵐ θ ∂μθ, θ ∉ badθ_k k := by
          rw [ae_iff, show {θ : ℝ | ¬θ ∉ badθ_k k} = badθ_k k by ext; simp]; exact hbad0
        exact (hmem_ioo.and hnot_bad).mono fun θ ⟨h1, h2⟩ => (hSk_eval k θ ⟨h1, h2⟩).2.2
      refine ⟨hsum_int.congr hae_θ.symm, ?_⟩
      rw [integral_congr_ae hae_θ, integral_finsetSum _ fun idx _ => (hF_int idx).integral_prod_left]
      have hidx_eval : ∀ idx : ι k,
          ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ u in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im| =
          2 * ∫ u in Ioo (lo k idx) (hi k idx), ‖Γ' k idx u‖ := by
        intro idx
        rw [MeasureTheory.integral_integral_swap (hF_int idx), ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
        let w := Γ' k idx u
        by_cases hw0 : w = 0
        · dsimp [w] at hw0; simp [hw0]
        · have hpt : ∀ θ : ℝ, |(w * Complex.exp (-(θ : ℂ) * Complex.I)).im| =
              ‖w‖ * |Real.sin (Complex.arg w - θ)| := by
            intro θ
            have him : (w * Complex.exp (-(θ : ℂ) * Complex.I)).im = ‖w‖ * Real.sin (Complex.arg w - θ) := by
              conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
              rw [mul_assoc, ← Complex.exp_add, show (Complex.arg w : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
                ((Complex.arg w - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
            rw [him, abs_mul, abs_of_nonneg (norm_nonneg _)]
          simp_rw [show ∀ θ : ℝ, |(Γ' k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im| = ‖w‖ * |Real.sin (Complex.arg w - θ)| from hpt]
          rw [MeasureTheory.integral_const_mul, integral_abs_sin_sub_Ioo (Complex.arg w), mul_comm]
      rw [Finset.sum_congr rfl fun idx _ => hidx_eval idx, ← Finset.mul_sum, hSk_toReal k]
      ring
    let badθ_all : Set ℝ := ⋃ k : ℕ, badθ_k k
    have hbadθ_all_null : volume badθ_all = 0 :=
      (Set.countable_iUnion fun k => (hbadθ_k_fin k).countable).measure_zero volume
    have hinner_conv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_all,
        Integrable (fun h : ℝ => N_set S θ h) ∧
        Tendsto (fun k : ℕ => ∫ h : ℝ, N_set (S_k k) θ h) atTop (𝓝 (∫ h : ℝ, N_set S θ h)) := by
      intro θ hθ
      have hθ_good : ∀ k : ℕ, θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k := fun k =>
        ⟨hθ.1, fun hk => hθ.2 (mem_iUnion.mpr ⟨k, hk⟩)⟩
      have hθ_nbad : θ ∈ Ioo (0 : ℝ) Real.pi \ badθ :=
        ⟨hθ.1, fun hb => hθ.2 (mem_iUnion.mpr ⟨0, Or.inl ⟨hb, hθ.1⟩⟩)⟩
      let bad_h_in : Set ℝ := (fun w : ℂ => (w * Complex.exp (-(θ : ℂ) * Complex.I)).im) '' E_in
      have hbad_h_in_fin : bad_h_in.Finite := hEin_fin.image _
      have hnot_bad_h : ∀ᵐ h ∂volume, h ∉ bad_h_in := by
        rw [ae_iff, show {x : ℝ | ¬x ∉ bad_h_in} = bad_h_in by ext; simp]
        exact hbad_h_in_fin.measure_zero volume
      have hlim_h : ∀ᵐ h ∂volume, Tendsto (fun k : ℕ => N_set (S_k k) θ h)
          atTop (𝓝 (N_set S θ h)) := by
        refine hnot_bad_h.mono fun h hh => ?_
        let S_L : Set ℝ := {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S}
        have hS_L_fin : S_L.Finite := (hline θ hθ_nbad h).1
        have hex_k : ∀ x ∈ S_L, ∃ k : ℕ,
            Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k := by
          intro x hx
          have hnotE : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∉ E_in := by
            intro hxE; apply hh
            refine ⟨Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I), hxE, ?_⟩
            dsimp only
            rw [mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]
            simp [add_comm]
          exact mem_iUnion.mp (hSk_union ⟨hx, hnotE⟩)
        let K : ℕ := hS_L_fin.toFinset.sup fun x =>
          if hx : x ∈ S_L then (hex_k x hx).choose else 0
        have hconst : ∀ k ≥ K, N_set (S_k k) θ h = N_set S θ h := by
          intro k hk
          have hset_eq : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} = S_L := by
            refine subset_antisymm (fun x hx => hSk_sub_S k hx) fun x hx => ?_
            have hx_fin : x ∈ hS_L_fin.toFinset := hS_L_fin.mem_toFinset.mpr hx
            have hkx_le : (hex_k x hx).choose ≤ K := by
              have hle := Finset.le_sup (f := fun x => if hx : x ∈ S_L then (hex_k x hx).choose else 0) hx_fin
              simpa [hx] using hle
            exact hSk_mono (hkx_le.trans hk) (hex_k x hx).choose_spec
          dsimp [N_set]; rw [hset_eq]
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk => (hconst k hk).symm⟩)
      have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (fun h : ℝ => N_set (S_k k) θ h) volume :=
        fun k => (hSk_eval k θ (hθ_good k)).1.aestronglyMeasurable
      have hF_bd : ∀ k : ℕ, ∀ᵐ h ∂volume, ‖N_set (S_k k) θ h‖ ≤ bound_h h :=
        fun k => Eventually.of_forall (hN_bound_int k θ (hθ_good k)).1
      have hL_meas : AEStronglyMeasurable (fun h : ℝ => N_set S θ h) volume :=
        aestronglyMeasurable_of_tendsto_ae atTop hF_meas hlim_h
      have hL_bd : ∀ᵐ h ∂volume, ‖N_set S θ h‖ ≤ bound_h h := by
        filter_upwards [hlim_h] with h hh
        exact le_of_tendsto hh.norm (Eventually.of_forall fun k => (hN_bound_int k θ (hθ_good k)).1 h)
      refine ⟨hbound_h_int.mono' hL_meas hL_bd, ?_⟩
      exact tendsto_integral_of_dominated_convergence bound_h hF_meas hbound_h_int hF_bd hlim_h
    let μθ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) Real.pi)
    haveI : IsFiniteMeasure μθ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have houter_meas : ∀ k : ℕ, AEStronglyMeasurable (fun θ : ℝ => ∫ h : ℝ, N_set (S_k k) θ h) μθ :=
      fun k => (hSk_outer_eval k).1.aestronglyMeasurable
    have hae_good_θ : ∀ᵐ θ ∂μθ, θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_all := by
      have h1 : ∀ᵐ θ ∂μθ, θ ∈ Ioo (0 : ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
      have h2 : ∀ᵐ θ ∂μθ, θ ∉ badθ_all := by
        rw [ae_iff, show {θ : ℝ | ¬θ ∉ badθ_all} = badθ_all by ext; simp]
        exact le_antisymm ((Measure.restrict_le_self _).trans_eq hbadθ_all_null) zero_le
      exact h1.and h2
    have houter_bd : ∀ k : ℕ, ∀ᵐ θ ∂μθ, ‖∫ h : ℝ, N_set (S_k k) θ h‖ ≤ 2 * (M_line : ℝ) * M_in := by
      intro k
      refine hae_good_θ.mono fun θ hθ => ?_
      have hθ_good : θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k :=
        ⟨hθ.1, fun hk => hθ.2 (mem_iUnion.mpr ⟨k, hk⟩)⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun h => by dsimp [N_set]; positivity)]
      exact (hN_bound_int k θ hθ_good).2
    have houter_lim : ∀ᵐ θ ∂μθ, Tendsto (fun k : ℕ => ∫ h : ℝ, N_set (S_k k) θ h)
        atTop (𝓝 (∫ h : ℝ, N_set S θ h)) :=
      hae_good_θ.mono fun θ hθ => (hinner_conv θ hθ).2
    have houter_L_meas : AEStronglyMeasurable (fun θ : ℝ => ∫ h : ℝ, N_set S θ h) μθ :=
      aestronglyMeasurable_of_tendsto_ae atTop houter_meas houter_lim
    have houter_L_bd : ∀ᵐ θ ∂μθ, ‖∫ h : ℝ, N_set S θ h‖ ≤ 2 * (M_line : ℝ) * M_in := by
      filter_upwards [houter_lim, hae_good_θ] with θ hlim hθ
      exact le_of_tendsto hlim.norm (Eventually.of_forall fun k => by
        have hθ_good : θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k :=
          ⟨hθ.1, fun hk => hθ.2 (mem_iUnion.mpr ⟨k, hk⟩)⟩
        rw [Real.norm_of_nonneg (integral_nonneg fun h => by dsimp [N_set]; positivity)]
        exact (hN_bound_int k θ hθ_good).2)
    have houter_L_int : Integrable (fun θ : ℝ => ∫ h : ℝ, N_set S θ h) μθ :=
      (integrable_const (2 * (M_line : ℝ) * M_in)).mono' houter_L_meas houter_L_bd
    have houter_tendsto : Tendsto
        (fun k : ℕ => ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (S_k k) θ h)
        atTop (𝓝 (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set S θ h)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 2 * (M_line : ℝ) * M_in)
        houter_meas (integrable_const _) houter_bd houter_lim
    have hhalf_tendsto : Tendsto
        (fun k : ℕ => (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (S_k k) θ h)
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set S θ h)) :=
      tendsto_const_nhds.mul houter_tendsto
    have hhalf_eq : (fun k : ℕ => (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (S_k k) θ h) =
        fun k : ℕ => (μH[1] (S_k k)).toReal := funext fun k => (hSk_outer_eval k).2
    rw [hhalf_eq] at hhalf_tendsto
    refine ⟨hS_fin, hae_good_θ.mono fun θ hθ => (hinner_conv θ hθ).1, houter_L_int,
      tendsto_nhds_unique hhalf_tendsto hSk_tendsto_real⟩

lemma curve_ball_cover_le {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (t₀ : ℝ)
    {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ_an : AnalyticOnNhd ℝ γ (Ioo a b)) (hγ'_an : AnalyticOnNhd ℝ γ' (Ioo a b))
    (hγ_der : ∀ s ∈ Ioo a b, HasDerivAt γ (γ' s) s) (hγ_inj : InjOn γ (Ioo a b))
    (hγ'_ne0 : ∀ s ∈ Ioo a b, γ' s ≠ 0)
    {c₀ d₀ : ℝ} (hcd_sub : Ioo c₀ d₀ ⊆ Ioo a b)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcov_γ : ∀ s ∈ Ioo c₀ d₀, ‖γ s - γ ((c₀ + d₀) / 2)‖ ≤ δ)
    {M_in : ℝ} (hM_in : 0 < M_in)
    (hS_bd : {w : ℂ | Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w ∈ γ '' Ioo c₀ d₀} ⊆
      Metric.closedBall 0 M_in)
    {badθ : Set ℝ} (hbadθ : badθ.Finite) {M_line : ℕ}
    (hline : ∀ θ ∈ Ioo (0 : ℝ) Real.pi \ badθ, ∀ h : ℝ,
      {x : ℝ | Complex.exp ((t₀ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀}.Finite ∧
      ({x : ℝ | Complex.exp ((t₀ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀}).ncard ≤ M_line) :
    let S : Set ℂ := {w : ℂ | Complex.exp ((t₀ : ℂ) * Complex.I) * Q.eval w ∈ γ '' Ioo c₀ d₀}
    μH[1] S ≠ ⊤ ∧ (μH[1] S).toReal ≤ Real.pi * (M_line : ℝ) * (n : ℝ) * δ ^ (1 / (n : ℝ)) := by
  intro S
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hS_fin, hS_inner_int, hS_outer_int, hS_crofton⟩ :=
    curve_crofton_formula hn hQm hQd t₀ hγ_an hγ'_an hγ_der hγ_inj hγ'_ne0 hcd_sub hM_in hS_bd hbadθ hline
  refine ⟨hS_fin, ?_⟩
  let r_ball : ℝ := δ ^ (1 / (n : ℝ))
  have hr_nn : 0 ≤ r_ball := Real.rpow_nonneg hδ _
  let p₀ : ℂ[X] := Q - C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ ((c₀ + d₀) / 2))
  have hp₀_mon : p₀.Monic := hQm.sub_of_left (degree_C_le.trans_lt (by rw [degree_eq_natDegree hQm.ne_zero, hQd]; exact_mod_cast (by omega : 0 < n)))
  have hp₀_deg : p₀.natDegree = n := by
    have hc : (C (Complex.exp (-(t₀ : ℂ) * Complex.I) * γ ((c₀ + d₀) / 2))).natDegree < Q.natDegree := by
      rw [natDegree_C, hQd]; omega
    simpa [p₀, hQd] using natDegree_sub_eq_left_of_natDegree_lt hc
  have hp₀_card : p₀.roots.card = n := by
    rw [← hp₀_deg]; exact (IsAlgClosed.splits p₀).natDegree_eq_card_roots.symm
  have hS_balls : ∀ w ∈ S, ∃ z ∈ p₀.roots.toFinset, ‖w - z‖ ≤ r_ball := by
    intro w ⟨s, hs, hq⟩
    have hprod_le : (p₀.roots.map fun z => ‖w - z‖).prod ≤ δ := by
      have hfac := (IsAlgClosed.splits p₀).eq_prod_roots_of_monic hp₀_mon
      have hev : p₀.eval w = Complex.exp (-(t₀ : ℂ) * Complex.I) * (γ s - γ ((c₀ + d₀) / 2)) := by
        simp only [p₀, eval_sub, eval_C]
        rw [hq, mul_sub, ← mul_assoc (Complex.exp (-(t₀ : ℂ) * Complex.I)), ← Complex.exp_add]
        simp
      have hpe : (p₀.roots.map fun z => ‖w - z‖).prod = ‖p₀.eval w‖ := by
        conv_rhs => rw [hfac]
        rw [Polynomial.eval_multiset_prod, Multiset.map_map]
        clear hfac hev
        induction p₀.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih, norm_mul]
      rw [hpe, hev, norm_mul, show -(t₀ : ℂ) * Complex.I = ((-t₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hcov_γ s hs
    by_contra hnone; push Not at hnone
    have hlt_prod : δ < (p₀.roots.map fun z => ‖w - z‖).prod := by
      have hlt_all : ∀ z ∈ p₀.roots, r_ball < ‖w - z‖ := fun z hz => hnone z (Multiset.mem_toFinset.mpr hz)
      rcases eq_or_lt_of_le hδ with rfl | hδ_pos
      · exact Multiset.prod_pos fun x hx => by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          have hr0 : r_ball = 0 := by dsimp [r_ball]; rw [Real.zero_rpow (by positivity)]
          linarith [hlt_all z hz]
      · have hlt_pow : r_ball ^ p₀.roots.card < (p₀.roots.map fun z => ‖w - z‖).prod := by
          have hne0 : p₀.roots ≠ 0 := by
            intro h0; rw [h0, Multiset.card_zero] at hp₀_card; omega
          have hp_le : (p₀.roots.map fun _ => r_ball).prod < (p₀.roots.map fun z => ‖w - z‖).prod :=
            Multiset.prod_map_lt_prod_map hne0 (fun _ => r_ball) (fun z => ‖w - z‖)
              (fun _ _ => Real.rpow_pos_of_pos hδ_pos _) hlt_all
          simpa only [Multiset.map_const', Multiset.prod_replicate] using hp_le
        have hpow_eq : r_ball ^ p₀.roots.card = δ := by
          rw [hp₀_card]
          dsimp [r_ball]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
        rwa [hpow_eq] at hlt_pow
    linarith
  have hθ_bd : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      ∫ h : ℝ, N_set S θ h ≤ 2 * (M_line : ℝ) * (n : ℝ) * r_ball := by
    let μθ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) Real.pi)
    have hbad0 : μθ badθ = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (hbadθ.measure_zero volume)) zero_le
    have h1 : ∀ᵐ θ ∂μθ, θ ∈ Ioo (0 : ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
    have h2 : ∀ᵐ θ ∂μθ, θ ∉ badθ := by
      rw [ae_iff, show {θ : ℝ | ¬θ ∉ badθ} = badθ by ext; simp]; exact hbad0
    filter_upwards [hS_inner_int, h1, h2] with θ hN_int hθ_ioo hθ_nbad
    let g_dom : ℝ → ℝ := fun h => ∑ z ∈ p₀.roots.toFinset,
      (Icc ((z * Complex.exp (-(θ : ℂ) * Complex.I)).im - r_ball)
        ((z * Complex.exp (-(θ : ℂ) * Complex.I)).im + r_ball)).indicator (fun _ => (M_line : ℝ)) h
    have hg_int : Integrable g_dom :=
      MeasureTheory.integrable_finsetSum _ fun z _ =>
        (MeasureTheory.integrableOn_const (C := (M_line : ℝ))
          (s := Icc ((z * Complex.exp (-(θ : ℂ) * Complex.I)).im - r_ball)
            ((z * Complex.exp (-(θ : ℂ) * Complex.I)).im + r_ball))
          (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hg_le : ∀ h : ℝ, N_set S θ h ≤ g_dom h := by
      intro h
      by_cases hmem : ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S
      · obtain ⟨x, hx⟩ := hmem
        obtain ⟨z, hz_mem, hz_bd⟩ := hS_balls _ hx
        let hz_im : ℝ := (z * Complex.exp (-(θ : ℂ) * Complex.I)).im
        have hh_icc : h ∈ Icc (hz_im - r_ball) (hz_im + r_ball) := by
          have him_diff : |h - hz_im| ≤ r_ball := by
            have hdiff_eq : (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) - z) *
                Complex.exp (-(θ : ℂ) * Complex.I) =
                ((x : ℂ) + (h : ℂ) * Complex.I) - z * Complex.exp (-(θ : ℂ) * Complex.I) := by
              rw [sub_mul, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]
              simp
            have him1 : ((Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) - z) *
                Complex.exp (-(θ : ℂ) * Complex.I)).im = h - hz_im := by
              rw [hdiff_eq]; simp [hz_im]
            calc |h - hz_im| = |((Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) - z) *
                    Complex.exp (-(θ : ℂ) * Complex.I)).im| := by rw [him1]
              _ ≤ ‖(Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) - z) *
                    Complex.exp (-(θ : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
              _ = ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) - z‖ := by
                  rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                    Complex.norm_exp_ofReal_mul_I, mul_one]
              _ ≤ r_ball := hz_bd
          exact ⟨by linarith [abs_le.mp him_diff], by linarith [abs_le.mp him_diff]⟩
        have hN_le : N_set S θ h ≤ (M_line : ℝ) := by
          dsimp [N_set]; exact_mod_cast (hline θ ⟨hθ_ioo, hθ_nbad⟩ h).2
        have hg_ge : (M_line : ℝ) ≤ g_dom h := by
          dsimp [g_dom]
          refine Finset.single_le_sum (fun z' _ => indicator_nonneg (fun _ _ => by positivity) _) hz_mem |>.trans' ?_
          rw [indicator_of_mem hh_icc]
        exact hN_le.trans hg_ge
      · push Not at hmem
        have hemp : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; exact hmem x
        dsimp [N_set]; rw [hemp, Set.ncard_empty, Nat.cast_zero]
        exact Finset.sum_nonneg fun z' _ => indicator_nonneg (fun _ _ => by positivity) _
    calc ∫ h : ℝ, N_set S θ h
        ≤ ∫ h : ℝ, g_dom h := integral_mono hN_int hg_int hg_le
      _ = ∑ z ∈ p₀.roots.toFinset, (M_line : ℝ) * (2 * r_ball) := by
          dsimp [g_dom]
          rw [integral_finsetSum _ fun z _ =>
            (MeasureTheory.integrableOn_const (C := (M_line : ℝ))
              (s := Icc ((z * Complex.exp (-(θ : ℂ) * Complex.I)).im - r_ball)
                ((z * Complex.exp (-(θ : ℂ) * Complex.I)).im + r_ball))
              (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith [hr_nn] :
              (z * Complex.exp (-(θ : ℂ) * Complex.I)).im - r_ball ≤
                (z * Complex.exp (-(θ : ℂ) * Complex.I)).im + r_ball)]
          ring
      _ = (p₀.roots.toFinset.card : ℝ) * ((M_line : ℝ) * (2 * r_ball)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((M_line : ℝ) * (2 * r_ball)) := by
          have hcard : p₀.roots.toFinset.card ≤ n := (Multiset.toFinset_card_le p₀.roots).trans hp₀_card.le
          gcongr
      _ = 2 * (M_line : ℝ) * (n : ℝ) * r_ball := by ring
  have hc_int : IntegrableOn (fun _ : ℝ => 2 * (M_line : ℝ) * (n : ℝ) * r_ball) (Ioo (0 : ℝ) Real.pi) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have houter_le := integral_mono_ae hS_outer_int hc_int hθ_bd
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le Real.pi_pos.le] at houter_le
  rw [← hS_crofton]
  linarith

end GeneralCurveCrofton

section ExteriorTailBound

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology ENNReal

noncomputable def circleZ1 (σ ψ : ℝ) : ℂ :=
  (1 - Complex.exp ((ψ : ℂ) * Complex.I)) / (σ : ℂ)

noncomputable def circleZ2 (r σ ψ : ℝ) : ℂ :=
  ((r : ℂ) - Complex.exp ((ψ : ℂ) * Complex.I)) / (σ : ℂ)

noncomputable def circleZDeriv (σ ψ : ℝ) : ℂ :=
  -Complex.I * Complex.exp ((ψ : ℂ) * Complex.I) / (σ : ℂ)

lemma circleZ1_analyticOnNhd (σ : ℝ) : AnalyticOnNhd ℝ (circleZ1 σ) univ := fun ψ _ =>
  (((analyticAt_const (v := (1 : ℂ))).sub ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.analyticAt ψ).mul (analyticAt_const (v := Complex.I))))).mul
    (analyticAt_const (v := (σ : ℂ)⁻¹))).congr
    (Eventually.of_forall fun u => by simp [circleZ1, div_eq_mul_inv])

lemma circleZ2_analyticOnNhd (r σ : ℝ) : AnalyticOnNhd ℝ (circleZ2 r σ) univ := fun ψ _ =>
  (((analyticAt_const (v := (r : ℂ))).sub ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.analyticAt ψ).mul (analyticAt_const (v := Complex.I))))).mul
    (analyticAt_const (v := (σ : ℂ)⁻¹))).congr
    (Eventually.of_forall fun u => by simp [circleZ2, div_eq_mul_inv])

lemma circleZDeriv_analyticOnNhd (σ : ℝ) : AnalyticOnNhd ℝ (circleZDeriv σ) univ := fun ψ _ =>
  (((analyticAt_const (v := -Complex.I)).mul ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.analyticAt ψ).mul (analyticAt_const (v := Complex.I))))).mul
    (analyticAt_const (v := (σ : ℂ)⁻¹))).congr
    (Eventually.of_forall fun u => by simp [circleZDeriv, div_eq_mul_inv])

lemma exp_ofReal_mul_I_hasDerivAt (ψ : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
      (Complex.exp ((ψ : ℂ) * Complex.I) * Complex.I) ψ := by
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I ψ := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := ψ)).mul_const Complex.I
  exact ((Complex.hasDerivAt_exp ((ψ : ℂ) * Complex.I)).scomp ψ h1).congr_deriv
    (by rw [smul_eq_mul]; ring)

lemma circleZ1_hasDerivAt (σ ψ : ℝ) : HasDerivAt (circleZ1 σ) (circleZDeriv σ ψ) ψ := by
  have hd := ((hasDerivAt_const ψ (1 : ℂ)).sub (exp_ofReal_mul_I_hasDerivAt ψ)).mul_const (σ : ℂ)⁻¹
  have heq : circleZ1 σ = fun u : ℝ => ((1 : ℂ) - Complex.exp ((u : ℂ) * Complex.I)) * (σ : ℂ)⁻¹ := by
    ext u; simp [circleZ1, div_eq_mul_inv]
  rw [heq]
  exact hd.congr_deriv (by dsimp [circleZDeriv]; rw [div_eq_mul_inv]; ring)

lemma circleZ2_hasDerivAt (r σ ψ : ℝ) : HasDerivAt (circleZ2 r σ) (circleZDeriv σ ψ) ψ := by
  have hd := ((hasDerivAt_const ψ (r : ℂ)).sub (exp_ofReal_mul_I_hasDerivAt ψ)).mul_const (σ : ℂ)⁻¹
  have heq : circleZ2 r σ = fun u : ℝ => ((r : ℂ) - Complex.exp ((u : ℂ) * Complex.I)) * (σ : ℂ)⁻¹ := by
    ext u; simp [circleZ2, div_eq_mul_inv]
  rw [heq]
  exact hd.congr_deriv (by dsimp [circleZDeriv]; rw [div_eq_mul_inv]; ring)

lemma norm_circleZDeriv {σ : ℝ} (hσ : 0 < σ) (ψ : ℝ) : ‖circleZDeriv σ ψ‖ = σ⁻¹ := by
  dsimp [circleZDeriv]
  rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, one_div]

lemma norm_circleZ1 {σ : ℝ} (hσ : 0 < σ) (ψ : ℝ) :
    ‖circleZ1 σ ψ‖ = 2 * |Real.sin (ψ / 2)| / σ := by
  dsimp [circleZ1]
  have hid : 1 - Complex.exp ((ψ : ℂ) * Complex.I) =
      -Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) * (2 * (Real.sin (ψ / 2) : ℂ) * Complex.I) := by
    have h2 : ((ψ / 2 : ℝ) : ℂ) * Complex.I + ((ψ / 2 : ℝ) : ℂ) * Complex.I = (ψ : ℂ) * Complex.I := by
      push_cast; ring
    have h0 : ((ψ / 2 : ℝ) : ℂ) * Complex.I + -(((ψ / 2 : ℝ) : ℂ) * Complex.I) = 0 := by ring
    have hsub : Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) =
        2 * (Real.sin (ψ / 2) : ℂ) * Complex.I := by
      rw [Complex.exp_ofReal_mul_I, show -(((ψ / 2 : ℝ) : ℂ) * Complex.I) =
        ((-(ψ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [← hsub, neg_mul, mul_sub, ← Complex.exp_add, ← Complex.exp_add, h2, h0, Complex.exp_zero]
    ring
  rw [norm_div, hid, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hσ.le]

lemma norm_circleZ2_sub_circleZ1 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ψ : ℝ) :
    ‖circleZ2 r (1 - r ^ 2) ψ - circleZ1 (1 - r ^ 2) ψ‖ = (1 + r)⁻¹ ∧
    ‖circleZ2 r (1 - r ^ 2) ψ - circleZ1 (1 - r ^ 2) ψ‖ ≤ 1 := by
  have hdiff : circleZ2 r (1 - r ^ 2) ψ - circleZ1 (1 - r ^ 2) ψ = -((1 + r : ℝ)⁻¹ : ℂ) := by
    dsimp [circleZ2, circleZ1]
    have h1 : ((1 - r ^ 2 : ℝ) : ℂ) = ((1 - (r : ℂ)) * (1 + (r : ℂ))) := by push_cast; ring
    have hr1 : (1 - (r : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.2.ne')
    have hr2 : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast (by linarith [hr.1] : 1 + r ≠ 0)
    rw [← sub_div]
    have hnum : ((r : ℂ) - Complex.exp ((ψ : ℂ) * Complex.I)) - (1 - Complex.exp ((ψ : ℂ) * Complex.I)) = -(1 - (r : ℂ)) := by ring
    rw [hnum, h1]
    field_simp [hr1, hr2]; push_cast; ring
  rw [hdiff, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
  refine ⟨rfl, inv_le_one_of_one_le₀ (by linarith [hr.1])⟩

lemma exp_ofReal_mul_I_injOn_Ioo {c : ℝ} :
    InjOn (fun ψ : ℝ => Complex.exp ((ψ : ℂ) * Complex.I)) (Ioo c (c + 2 * Real.pi)) := by
  intro ψ₁ h₁ ψ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have h1 : ψ₁ - ψ₂ = (k : ℝ) * (2 * Real.pi) := by
    let rhs : ℝ := (k : ℝ) * (2 * Real.pi)
    have hI : ((ψ₁ - ψ₂ : ℝ) : ℂ) * Complex.I = (rhs : ℂ) * Complex.I := by
      dsimp [rhs]; push_cast; linear_combination hk
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hI)
  have hlt : |ψ₁ - ψ₂| < 2 * Real.pi := by
    rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [h1, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have hk_bd : |(k : ℝ)| < 1 := by
    rw [← lt_div_iff₀ Real.two_pi_pos, div_self Real.two_pi_pos.ne'] at hlt; exact hlt
  have hk0 : k = 0 := by
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast (abs_lt.mp hk_bd).1
    have hk2 : k < 1 := by exact_mod_cast (abs_lt.mp hk_bd).2
    omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at h1
  exact h1

lemma circleZ1_injOn_Ioo {σ : ℝ} (hσ : 0 < σ) {c : ℝ} :
    InjOn (circleZ1 σ) (Ioo c (c + 2 * Real.pi)) := by
  intro ψ₁ h₁ ψ₂ h₂ heq
  dsimp [circleZ1] at heq
  have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  simp only [div_eq_mul_inv] at heq
  have h2 := mul_right_cancel₀ (inv_ne_zero hσ_c) heq
  have hexp : Complex.exp ((ψ₁ : ℂ) * Complex.I) = Complex.exp ((ψ₂ : ℂ) * Complex.I) := by
    linear_combination -h2
  exact exp_ofReal_mul_I_injOn_Ioo h₁ h₂ hexp

lemma circleZ2_injOn_Ioo {r σ : ℝ} (hσ : 0 < σ) {c : ℝ} :
    InjOn (circleZ2 r σ) (Ioo c (c + 2 * Real.pi)) := by
  intro ψ₁ h₁ ψ₂ h₂ heq
  dsimp [circleZ2] at heq
  have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  simp only [div_eq_mul_inv] at heq
  have h2 := mul_right_cancel₀ (inv_ne_zero hσ_c) heq
  have hexp : Complex.exp ((ψ₁ : ℂ) * Complex.I) = Complex.exp ((ψ₂ : ℂ) * Complex.I) := by
    linear_combination -h2
  exact exp_ofReal_mul_I_injOn_Ioo h₁ h₂ hexp

noncomputable def extCircleRMin (n : ℕ) (B : ℝ) : ℝ :=
  max 4 ((4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4) ^ n)

noncomputable def extCircleConst (n : ℕ) (B : ℝ) : ℝ :=
  (4 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * 2 ^ (1 + 1 / (n : ℝ)) +
    (4 : ℝ) * (2 : ℝ) ^ (2 - 1 / (n : ℝ))

set_option maxHeartbeats 800000 in
lemma ext_circle_root_deriv_diff_le {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∑ m ∈ Finset.range n, ‖Q.coeff m‖ ≤ B)
    {z₁ z₂ w : ℂ} (hs₁ : extCircleRMin n B ≤ ‖z₁‖) (hdiff : ‖z₂ - z₁‖ ≤ 1)
    (hw : Q.eval w = z₂) :
    |1 / ‖Q.derivative.eval w‖ - (1 / (n : ℝ)) * ‖z₁‖ ^ (1 / (n : ℝ) - 1)| ≤
      extCircleConst n B * ‖z₁‖ ^ (-1 - 1 / (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let s₁ : ℝ := ‖z₁‖
  let s₂ : ℝ := ‖z₂‖
  have hs₁_ge4 : 4 ≤ s₁ := le_trans (le_max_left _ _) hs₁
  have hs₁_pos : 0 < s₁ := by linarith
  have hs₂_lo : s₁ / 2 ≤ s₂ := by
    have htri := norm_sub_norm_le z₁ z₂
    rw [norm_sub_rev] at htri
    linarith [hdiff]
  have hs₂_hi : s₂ ≤ 2 * s₁ := by
    have htri : s₂ ≤ s₁ + ‖z₂ - z₁‖ := by
      calc s₂ = ‖z₂‖ := rfl
        _ = ‖z₁ + (z₂ - z₁)‖ := by ring_nf
        _ ≤ s₁ + ‖z₂ - z₁‖ := norm_add_le _ _
    linarith [hdiff]
  have hs₂_ge2 : 2 ≤ s₂ := by linarith
  have hs₂_pos : 0 < s₂ := by linarith
  let K : ℝ := 4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4
  have hK_ge4 : 4 ≤ K := by dsimp [K]; linarith [show 0 ≤ 4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B by positivity]
  have hs₂_ge_pow : (K / 2) ^ n ≤ s₂ := by
    have h1 : K ^ n ≤ s₁ := le_trans (le_max_right _ _) hs₁
    have h2 : (K / 2) ^ n = K ^ n / 2 ^ n := div_pow K 2 n
    have h2n : (2 : ℝ) ≤ 2 ^ n := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    calc (K / 2) ^ n = K ^ n / 2 ^ n := h2
      _ ≤ K ^ n / 2 := div_le_div_of_nonneg_left (pow_nonneg (by linarith) n) (by norm_num) h2n
      _ ≤ s₁ / 2 := by gcongr
      _ ≤ s₂ := hs₂_lo
  let r₂ : ℝ := s₂ ^ (1 / (n : ℝ))
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos hs₂_pos _
  have hr₂_ge : K / 2 ≤ r₂ := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (by linarith) n) hs₂_ge_pow (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
  have hr₂_ge2B : 2 * B + 2 ≤ r₂ := by
    have hK_B : 2 * B + 2 ≤ K / 2 := by
      have h2_ge1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      dsimp [K]
      nlinarith [show 0 ≤ 4 * (n : ℝ) * 4 ^ n * B by positivity]
    exact hK_B.trans hr₂_ge
  have hr₂_pow : r₂ ^ n = s₂ := by
    dsimp [r₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs₂_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hQ_sum : Q = ∑ m ∈ Finset.range (n + 1), C (Q.coeff m) * X ^ m := by
    have h := Q.as_sum_range_C_mul_X_pow; rwa [hQd] at h
  have hw_upper : ‖w‖ ≤ 2 * r₂ := by
    by_contra hgt; push Not at hgt
    have hw_ge1 : 1 ≤ ‖w‖ := by linarith
    have hw_ge2B : 2 * B ≤ ‖w‖ := by linarith
    have hrem : ‖∑ m ∈ Finset.range n, Q.coeff m * w ^ m‖ ≤ B * ‖w‖ ^ (n - 1) := by
      calc ‖∑ m ∈ Finset.range n, Q.coeff m * w ^ m‖
          ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖w‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖w‖ ^ (n - 1) :=
            Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hw_ge1 (by rw [Finset.mem_range] at hm; omega)) (norm_nonneg _)
        _ ≤ B * ‖w‖ ^ (n - 1) := by rw [← Finset.sum_mul]; gcongr
    have hsplit : Q.eval w = w ^ n + ∑ m ∈ Finset.range n, Q.coeff m * w ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]; simp [add_comm]
    have hBhalf : B * ‖w‖ ^ (n - 1) ≤ (1 / 2 : ℝ) * ‖w‖ ^ n := by
      have hpn : ‖w‖ ^ n = ‖w‖ ^ (n - 1) * ‖w‖ := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hpn]; nlinarith [pow_nonneg (norm_nonneg w) (n - 1)]
    have hlow : (1 / 2 : ℝ) * ‖w‖ ^ n ≤ s₂ := by
      have heq : w ^ n - (-(∑ m ∈ Finset.range n, Q.coeff m * w ^ m)) = Q.eval w := by
        rw [sub_neg_eq_add, hsplit]
      have hsub := norm_sub_norm_le (w ^ n) (-(∑ m ∈ Finset.range n, Q.coeff m * w ^ m))
      rw [heq, hw, norm_neg, norm_pow] at hsub
      change _ ≤ s₂ at hsub
      linarith
    have hpow_gt : 2 ^ n * s₂ < ‖w‖ ^ n := by
      calc 2 ^ n * s₂ = (2 * r₂) ^ n := by rw [mul_pow, hr₂_pow]
        _ < ‖w‖ ^ n := pow_lt_pow_left₀ hgt (by positivity) (by omega)
    have h2n_ge : (2 : ℝ) ≤ 2 ^ n := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    nlinarith
  have hw_lower : (1 / 2 : ℝ) * r₂ ≤ ‖w‖ := by
    by_contra hlt; push Not at hlt
    have hr₂_half_ge1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * r₂ := by linarith
    have hM_le : max 1 ‖w‖ ≤ (1 / 2 : ℝ) * r₂ := max_le hr₂_half_ge1 hlt.le
    have hsplit : Q.eval w = w ^ n + ∑ m ∈ Finset.range n, Q.coeff m * w ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]; simp [add_comm]
    have hup : s₂ ≤ (max 1 ‖w‖) ^ n + B * (max 1 ‖w‖) ^ (n - 1) := by
      change ‖z₂‖ ≤ (max 1 ‖w‖) ^ n + B * (max 1 ‖w‖) ^ (n - 1)
      rw [← hw, hsplit]
      calc ‖w ^ n + ∑ m ∈ Finset.range n, Q.coeff m * w ^ m‖
          ≤ ‖w‖ ^ n + ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖w‖ ^ m := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_pow]; refine add_le_add le_rfl ?_
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ (max 1 ‖w‖) ^ n + ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * (max 1 ‖w‖) ^ (n - 1) := by
            refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
              (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
                ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) m).trans
                  (pow_le_pow_right₀ (le_max_left _ _) (by rw [Finset.mem_range] at hm; omega)))
                (norm_nonneg _))
        _ ≤ (max 1 ‖w‖) ^ n + B * (max 1 ‖w‖) ^ (n - 1) := by rw [← Finset.sum_mul]; gcongr
    have h1 : (max 1 ‖w‖) ^ n ≤ ((1 / 2 : ℝ) * r₂) ^ n :=
      pow_le_pow_left₀ (by positivity) hM_le n
    have h2 : B * (max 1 ‖w‖) ^ (n - 1) ≤ B * ((1 / 2 : ℝ) * r₂) ^ (n - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM_le (n - 1)) hB_nn
    have hcalc : ((1 / 2 : ℝ) * r₂) ^ n + B * ((1 / 2 : ℝ) * r₂) ^ (n - 1) =
        ((1 / 2 : ℝ) ^ (n - 1)) * r₂ ^ (n - 1) * ((1 / 2 : ℝ) * r₂ + B) := by
      rw [mul_pow, mul_pow]
      have h12n : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hrn : r₂ ^ n = r₂ ^ (n - 1) * r₂ := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [h12n, hrn]; ring
    have hB_le : (1 / 2 : ℝ) * r₂ + B ≤ r₂ := by linarith
    have h2n1 : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ 2 := by
      have := pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 2 ≤ n - 1)
      exact this
    have hprod_lt : ((1 / 2 : ℝ) ^ (n - 1)) * r₂ ^ (n - 1) * ((1 / 2 : ℝ) * r₂ + B) < r₂ ^ n := by
      have hstep1 : ((1 / 2 : ℝ) ^ (n - 1)) * r₂ ^ (n - 1) * ((1 / 2 : ℝ) * r₂ + B) ≤
          (1 / 4 : ℝ) * r₂ ^ (n - 1) * r₂ := by
        calc ((1 / 2 : ℝ) ^ (n - 1)) * r₂ ^ (n - 1) * ((1 / 2 : ℝ) * r₂ + B)
            ≤ (1 / 2 : ℝ) ^ 2 * r₂ ^ (n - 1) * r₂ := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right h2n1 (pow_nonneg hr₂_pos.le _)) hB_le (by positivity) (by positivity)
          _ = (1 / 4 : ℝ) * r₂ ^ (n - 1) * r₂ := by norm_num
      have hrn : r₂ ^ (n - 1) * r₂ = r₂ ^ n := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [show (1 / 4 : ℝ) * r₂ ^ (n - 1) * r₂ = (1 / 4 : ℝ) * r₂ ^ n by rw [mul_assoc, hrn]] at hstep1
      linarith [pow_pos hr₂_pos n]
    rw [hr₂_pow] at hprod_lt
    linarith
  have hw_ge1 : 1 ≤ ‖w‖ := by linarith
  have hdiff_wn : |‖w‖ ^ n - s₂| ≤ B * 2 ^ (n - 2) * r₂ ^ (n - 2) := by
    have hsplit : Q.eval w = w ^ n + ∑ m ∈ Finset.range (n - 1), Q.coeff m * w ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd,
        show n = (n - 1) + 1 by omega, Finset.sum_range_succ, hQc, zero_mul, add_zero, add_comm]
      simp [show n - 1 + 1 = n by omega]
    have hrem : ‖∑ m ∈ Finset.range (n - 1), Q.coeff m * w ^ m‖ ≤ B * (2 * r₂) ^ (n - 2) := by
      calc ‖∑ m ∈ Finset.range (n - 1), Q.coeff m * w ^ m‖
          ≤ ∑ m ∈ Finset.range (n - 1), ‖Q.coeff m‖ * ‖w‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ ∑ m ∈ Finset.range (n - 1), ‖Q.coeff m‖ * (2 * r₂) ^ (n - 2) :=
            Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (norm_nonneg _) hw_upper m).trans
                (pow_le_pow_right₀ (by linarith) (by rw [Finset.mem_range] at hm; omega)))
              (norm_nonneg _)
        _ ≤ B * (2 * r₂) ^ (n - 2) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) fun _ _ _ => norm_nonneg _) hB) (by positivity)
    have h1 : |‖w‖ ^ n - s₂| ≤ ‖w ^ n - Q.eval w‖ := by
      dsimp [s₂]
      rw [← hw, ← norm_pow w n]
      exact abs_norm_sub_norm_le _ _
    have h2 : w ^ n - Q.eval w = -(∑ m ∈ Finset.range (n - 1), Q.coeff m * w ^ m) := by
      linear_combination -hsplit
    rw [h2, norm_neg] at h1
    rw [mul_pow] at hrem
    linarith [h1.trans hrem]
  have hdiff_r : |‖w‖ - r₂| ≤ B * 2 ^ (n - 2) * r₂ ^ (-1 : ℤ) := by
    have htel : ‖w‖ ^ n - r₂ ^ n = (‖w‖ - r₂) * ∑ j ∈ Finset.range n, ‖w‖ ^ j * r₂ ^ (n - 1 - j) := by
      rw [← geom_sum₂_mul ‖w‖ r₂ n, mul_comm]
    have hsum_ge : r₂ ^ (n - 1) ≤ ∑ j ∈ Finset.range n, ‖w‖ ^ j * r₂ ^ (n - 1 - j) := by
      have hmem0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hterm0 := Finset.single_le_sum (f := fun j => ‖w‖ ^ j * r₂ ^ (n - 1 - j))
        (fun _ _ => by positivity) hmem0
      simpa using hterm0
    rw [← hr₂_pow, htel, abs_mul, abs_of_pos (lt_of_lt_of_le (pow_pos hr₂_pos _) hsum_ge)] at hdiff_wn
    have hprod_le : |‖w‖ - r₂| * r₂ ^ (n - 1) ≤ B * 2 ^ (n - 2) * r₂ ^ (n - 2) :=
      (mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)).trans hdiff_wn
    have hpow_eq : r₂ ^ (n - 1) = r₂ ^ (n - 2) * r₂ := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    rw [hpow_eq] at hprod_le
    have hp_pos : 0 < r₂ ^ (n - 2) := pow_pos hr₂_pos _
    have hdiv : |‖w‖ - r₂| * r₂ ≤ B * 2 ^ (n - 2) := by
      nlinarith
    rw [zpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ hr₂_pos).mpr hdiv
  have hder_sum : Q.derivative.eval w = (n : ℂ) * w ^ (n - 1) +
      ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
    have hder : Q.derivative = ∑ m ∈ Finset.range n,
        C ((m + 1 : ℕ) : ℂ) * C (Q.coeff (m + 1)) * X ^ m := by
      conv_lhs => rw [hQ_sum, derivative_sum]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, derivative_C, add_zero]
      exact Finset.sum_congr rfl fun m _ => by
        rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, map_mul]
        ring
    rw [hder, eval_finsetSum]
    have hns : n = (n - 1) + 1 := by omega
    have hns2 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [hns, Finset.sum_range_succ, hns2, Finset.sum_range_succ]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have hpen : (((n - 2 + 1 : ℕ) : ℂ) * Q.coeff (n - 2 + 1) * w ^ (n - 2)) = 0 := by
      have h1 : n - 2 + 1 = n - 1 := by omega
      rw [h1, hQc, mul_zero, zero_mul]
    have hlast : (((n - 2 + 1 + 1 : ℕ) : ℂ) * Q.coeff (n - 2 + 1 + 1) * w ^ (n - 2 + 1)) = (n : ℂ) * w ^ (n - 1) := by
      have hc : Q.coeff n = 1 := by rw [← hQd]; exact hQm.coeff_natDegree
      rw [show n - 2 + 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega, hc, mul_one]
    rw [hpen, add_zero, hlast, add_comm]
  have hder_diff1 : |‖Q.derivative.eval w‖ - (n : ℝ) * ‖w‖ ^ (n - 1)| ≤
      (n : ℝ) * B * 2 ^ (n - 3) * r₂ ^ (n - 3) := by
    have h1 : |‖Q.derivative.eval w‖ - (n : ℝ) * ‖w‖ ^ (n - 1)| ≤
        ‖Q.derivative.eval w - (n : ℂ) * w ^ (n - 1)‖ := by
      have heq : ‖(n : ℂ) * w ^ (n - 1)‖ = (n : ℝ) * ‖w‖ ^ (n - 1) := by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
      rw [← heq]; exact abs_norm_sub_norm_le _ _
    have h2 : Q.derivative.eval w - (n : ℂ) * w ^ (n - 1) =
        ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
      linear_combination hder_sum
    rw [h2] at h1
    refine h1.trans ?_
    calc ‖∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m‖
        ≤ ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℝ) * ‖Q.coeff (m + 1)‖ * ‖w‖ ^ m := by
          refine (norm_sum_le _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun m _ => by rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ ∑ m ∈ Finset.range (n - 2), (n : ℝ) * ‖Q.coeff (m + 1)‖ * (2 * r₂) ^ (n - 3) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_range] at hm
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m + 1 ≤ n)) (norm_nonneg _))
            ((pow_le_pow_left₀ (norm_nonneg _) hw_upper m).trans
              (pow_le_pow_right₀ (by linarith) (by omega)))
            (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (n : ℝ) * (∑ m ∈ Finset.range (n - 2), ‖Q.coeff (m + 1)‖) * (2 * r₂) ^ (n - 3) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (n : ℝ) * B * (2 * r₂) ^ (n - 3) := by
          have hsub : ∑ m ∈ Finset.range (n - 2), ‖Q.coeff (m + 1)‖ ≤ B := by
            calc ∑ m ∈ Finset.range (n - 2), ‖Q.coeff (m + 1)‖
                ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ := by
                  have hlt : n - 2 ≤ n - 1 := by omega
                  calc ∑ m ∈ Finset.range (n - 2), ‖Q.coeff (m + 1)‖
                      ≤ ∑ m ∈ Finset.range (n - 1), ‖Q.coeff (m + 1)‖ :=
                        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) fun _ _ _ => norm_nonneg _
                    _ ≤ (∑ m ∈ Finset.range (n - 1), ‖Q.coeff (m + 1)‖) + ‖Q.coeff 0‖ :=
                        le_add_of_nonneg_right (norm_nonneg _)
                    _ = ∑ k ∈ Finset.range n, ‖Q.coeff k‖ := by
                        conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
              _ ≤ B := hB
          gcongr
      _ = (n : ℝ) * B * 2 ^ (n - 3) * r₂ ^ (n - 3) := by rw [mul_pow]; ring
  have hder_diff2 : |(n : ℝ) * ‖w‖ ^ (n - 1) - (n : ℝ) * r₂ ^ (n - 1)| ≤
      (n : ℝ) * (n : ℝ) * 4 ^ (n - 2) * B * r₂ ^ (n - 3) := by
    have hpow_sub : |‖w‖ ^ (n - 1) - r₂ ^ (n - 1)| ≤ (n : ℝ) * (2 * r₂) ^ (n - 2) * |‖w‖ - r₂| := by
      have htel : ‖w‖ ^ (n - 1) - r₂ ^ (n - 1) =
          (‖w‖ - r₂) * ∑ j ∈ Finset.range (n - 1), ‖w‖ ^ j * r₂ ^ (n - 2 - j) := by
        have h := geom_sum₂_mul ‖w‖ r₂ (n - 1)
        rw [mul_comm] at h; rw [← h]; congr 1
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n - 1), ‖w‖ ^ j * r₂ ^ (n - 2 - j) := Finset.sum_nonneg fun _ _ => by positivity
      rw [htel, abs_mul, abs_of_nonneg hsum_nn]
      have hsum_le : ∑ j ∈ Finset.range (n - 1), ‖w‖ ^ j * r₂ ^ (n - 2 - j) ≤ (n : ℝ) * (2 * r₂) ^ (n - 2) := by
        calc ∑ j ∈ Finset.range (n - 1), ‖w‖ ^ j * r₂ ^ (n - 2 - j)
            ≤ ∑ j ∈ Finset.range (n - 1), (2 * r₂) ^ j * (2 * r₂) ^ (n - 2 - j) :=
              Finset.sum_le_sum fun j _ => mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw_upper _)
                (pow_le_pow_left₀ hr₂_pos.le (by linarith) _) (pow_nonneg hr₂_pos.le _) (by positivity)
          _ = ∑ _ ∈ Finset.range (n - 1), (2 * r₂) ^ (n - 2) :=
              Finset.sum_congr rfl fun j hj => by
                rw [Finset.mem_range] at hj; rw [← pow_add, show j + (n - 2 - j) = n - 2 by omega]
          _ = ((n - 1 : ℕ) : ℝ) * (2 * r₂) ^ (n - 2) := by simp
          _ ≤ (n : ℝ) * (2 * r₂) ^ (n - 2) := by
              have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
              gcongr
      calc |‖w‖ - r₂| * ∑ j ∈ Finset.range (n - 1), ‖w‖ ^ j * r₂ ^ (n - 2 - j)
          ≤ |‖w‖ - r₂| * ((n : ℝ) * (2 * r₂) ^ (n - 2)) := by gcongr
        _ = (n : ℝ) * (2 * r₂) ^ (n - 2) * |‖w‖ - r₂| := by ring
    have hpow_prod : (2 * r₂) ^ (n - 2) * (B * 2 ^ (n - 2) * r₂ ^ (-1 : ℤ)) =
        4 ^ (n - 2) * B * r₂ ^ (n - 3) := by
      rw [mul_pow, zpow_neg_one]
      have h4 : (2 : ℝ) ^ (n - 2) * 2 ^ (n - 2) = 4 ^ (n - 2) := by
        rw [← mul_pow]; norm_num
      have hpow_r : r₂ ^ (n - 2) * r₂⁻¹ = r₂ ^ (n - 3) := by
        conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hr₂_pos.ne', mul_one]
      calc (2 ^ (n - 2) * r₂ ^ (n - 2)) * (B * 2 ^ (n - 2) * r₂⁻¹)
          = (2 ^ (n - 2) * 2 ^ (n - 2)) * B * (r₂ ^ (n - 2) * r₂⁻¹) := by ring
        _ = 4 ^ (n - 2) * B * r₂ ^ (n - 3) := by rw [h4, hpow_r]
    calc |(n : ℝ) * ‖w‖ ^ (n - 1) - (n : ℝ) * r₂ ^ (n - 1)|
        = (n : ℝ) * |‖w‖ ^ (n - 1) - r₂ ^ (n - 1)| := by rw [← mul_sub, abs_mul, abs_of_pos hn_pos]
      _ ≤ (n : ℝ) * ((n : ℝ) * (2 * r₂) ^ (n - 2) * |‖w‖ - r₂|) := by gcongr
      _ ≤ (n : ℝ) * ((n : ℝ) * (2 * r₂) ^ (n - 2) * (B * 2 ^ (n - 2) * r₂ ^ (-1 : ℤ))) := by gcongr
      _ = (n : ℝ) * (n : ℝ) * 4 ^ (n - 2) * B * r₂ ^ (n - 3) := by
          calc (n : ℝ) * ((n : ℝ) * (2 * r₂) ^ (n - 2) * (B * 2 ^ (n - 2) * r₂ ^ (-1 : ℤ)))
              = (n : ℝ) * (n : ℝ) * ((2 * r₂) ^ (n - 2) * (B * 2 ^ (n - 2) * r₂ ^ (-1 : ℤ))) := by ring
            _ = (n : ℝ) * (n : ℝ) * (4 ^ (n - 2) * B * r₂ ^ (n - 3)) := by rw [hpow_prod]
            _ = _ := by ring
  have hder_tot : |‖Q.derivative.eval w‖ - (n : ℝ) * r₂ ^ (n - 1)| ≤
      (n : ℝ) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * r₂ ^ (n - 3) := by
    have htri := abs_sub_le ‖Q.derivative.eval w‖ ((n : ℝ) * ‖w‖ ^ (n - 1)) ((n : ℝ) * r₂ ^ (n - 1))
    linarith [hder_diff1, hder_diff2]
  have hder_lower : (n : ℝ) / 2 * r₂ ^ (n - 1) ≤ ‖Q.derivative.eval w‖ := by
    have hpow2 : r₂ ^ (n - 1) = r₂ ^ (n - 3) * r₂ ^ 2 := by
      conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    have hr₂_sq : 2 * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) ≤ r₂ ^ 2 := by
      have h1 : 2 * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) ≤ K / 2 := by
        have h2le : (2 : ℝ) ^ (n - 3) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4le : (4 : ℝ) ^ (n - 2) ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        calc 2 * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B)
            ≤ 2 * (B * 2 ^ n + (n : ℝ) * 4 ^ n * B) := by gcongr
          _ ≤ K / 2 := by dsimp [K]; linarith
      have hr₂_ge2 : 2 ≤ r₂ := by linarith
      have h2 : r₂ ≤ r₂ ^ 2 := by nlinarith
      linarith
    have hbd_half : (n : ℝ) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * r₂ ^ (n - 3) ≤
        (n : ℝ) / 2 * r₂ ^ (n - 1) := by
      rw [hpow2]
      have hle_c : (n : ℝ) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) ≤ (n : ℝ) / 2 * r₂ ^ 2 := by
        calc (n : ℝ) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B)
            = (n : ℝ) / 2 * (2 * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B)) := by ring
          _ ≤ (n : ℝ) / 2 * r₂ ^ 2 := by gcongr
      exact (mul_le_mul_of_nonneg_right hle_c (pow_nonneg hr₂_pos.le (n - 3))).trans_eq (by ring)
    have hle_abs := (abs_le.mp hder_tot).1
    linarith
  have hinv_s₂ : |1 / ‖Q.derivative.eval w‖ - (1 / (n : ℝ)) * s₂ ^ (1 / (n : ℝ) - 1)| ≤
      (2 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * s₂ ^ (-1 - 1 / (n : ℝ)) := by
    have hrpow_eq : r₂ ^ (n - 1) = s₂ ^ (1 - 1 / (n : ℝ)) := by
      dsimp [r₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs₂_pos.le]
      congr 1; rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_pos.ne']
    have hrpow_neg : s₂ ^ (1 / (n : ℝ) - 1) = (s₂ ^ (1 - 1 / (n : ℝ)))⁻¹ := by
      rw [← Real.rpow_neg hs₂_pos.le, neg_sub]
    have hpow3 : r₂ ^ (n - 3) = s₂ ^ (1 - 3 / (n : ℝ)) := by
      dsimp [r₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs₂_pos.le]
      congr 1; rw [Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; field_simp [hn_pos.ne']
    have hQ_pos : 0 < ‖Q.derivative.eval w‖ := lt_of_lt_of_le (by positivity) hder_lower
    have hr2n_pos : 0 < (n : ℝ) * r₂ ^ (n - 1) := by positivity
    have hfrac : |1 / ‖Q.derivative.eval w‖ - (1 / (n : ℝ)) * s₂ ^ (1 / (n : ℝ) - 1)| =
        |‖Q.derivative.eval w‖ - (n : ℝ) * r₂ ^ (n - 1)| / (‖Q.derivative.eval w‖ * ((n : ℝ) * r₂ ^ (n - 1))) := by
      rw [hrpow_neg, ← hrpow_eq]
      have h1 : 1 / ‖Q.derivative.eval w‖ - 1 / (n : ℝ) * (r₂ ^ (n - 1))⁻¹ =
          ((n : ℝ) * r₂ ^ (n - 1) - ‖Q.derivative.eval w‖) / (‖Q.derivative.eval w‖ * ((n : ℝ) * r₂ ^ (n - 1))) := by
        field_simp [hQ_pos.ne', hn_pos.ne', (pow_pos hr₂_pos (n - 1)).ne']
      rw [h1, abs_div, abs_of_pos (mul_pos hQ_pos hr2n_pos), abs_sub_comm]
    rw [hfrac]
    have hden : ((n : ℝ) ^ 2 / 2) * (s₂ ^ (1 - 1 / (n : ℝ))) ^ 2 ≤
        ‖Q.derivative.eval w‖ * ((n : ℝ) * r₂ ^ (n - 1)) := by
      rw [← hrpow_eq]
      calc ((n : ℝ) ^ 2 / 2) * (r₂ ^ (n - 1)) ^ 2
          = ((n : ℝ) / 2 * r₂ ^ (n - 1)) * ((n : ℝ) * r₂ ^ (n - 1)) := by ring
        _ ≤ ‖Q.derivative.eval w‖ * ((n : ℝ) * r₂ ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right hder_lower (by positivity)
    have hden_pos : 0 < ((n : ℝ) ^ 2 / 2) * (s₂ ^ (1 - 1 / (n : ℝ))) ^ 2 := by positivity
    calc |‖Q.derivative.eval w‖ - (n : ℝ) * r₂ ^ (n - 1)| / (‖Q.derivative.eval w‖ * ((n : ℝ) * r₂ ^ (n - 1)))
        ≤ ((n : ℝ) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * r₂ ^ (n - 3)) /
            (((n : ℝ) ^ 2 / 2) * (s₂ ^ (1 - 1 / (n : ℝ))) ^ 2) :=
          div_le_div₀ (by positivity) hder_tot hden_pos hden
      _ = (2 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * s₂ ^ (-1 - 1 / (n : ℝ)) := by
          rw [hpow3]
          have hsq : (s₂ ^ (1 - 1 / (n : ℝ))) ^ 2 = s₂ ^ (2 - 2 / (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs₂_pos.le]; congr 1; ring
          have hdiv_rpow : s₂ ^ (1 - 3 / (n : ℝ)) / s₂ ^ (2 - 2 / (n : ℝ)) = s₂ ^ (-1 - 1 / (n : ℝ)) := by
            rw [← Real.rpow_sub hs₂_pos]; congr 1; ring
          rw [hsq, show ((n : ℝ) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * s₂ ^ (1 - 3 / (n : ℝ))) /
              (((n : ℝ) ^ 2 / 2) * s₂ ^ (2 - 2 / (n : ℝ))) =
              (2 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) *
                (s₂ ^ (1 - 3 / (n : ℝ)) / s₂ ^ (2 - 2 / (n : ℝ))) by
            field_simp [hn_pos.ne']]
          rw [hdiv_rpow]
  have hs₂_inv_bd : s₂ ^ (-1 - 1 / (n : ℝ)) ≤ 2 ^ (1 + 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ)) := by
    have h1 : s₂ ^ (-1 - 1 / (n : ℝ)) ≤ (s₁ / 2) ^ (-1 - 1 / (n : ℝ)) := by
      rw [show (-1 - 1 / (n : ℝ)) = -(1 + 1 / (n : ℝ)) by ring, Real.rpow_neg hs₂_pos.le,
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hs₂_lo (by positivity))
    have h2 : (s₁ / 2) ^ (-1 - 1 / (n : ℝ)) = 2 ^ (1 + 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hs₁_pos.le (by positivity),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(-1 - 1 / (n : ℝ)) = 1 + 1 / (n : ℝ) by ring]
      ring
    exact h1.trans_eq h2
  have hmvt_s : |(1 / (n : ℝ)) * s₂ ^ (1 / (n : ℝ) - 1) - (1 / (n : ℝ)) * s₁ ^ (1 / (n : ℝ) - 1)| ≤
      (4 : ℝ) * (2 : ℝ) ^ (2 - 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ)) := by
    let a := min s₁ s₂
    let b := max s₁ s₂
    have ha_lo : s₁ / 2 ≤ a := le_min (by linarith [hs₁_ge4]) hs₂_lo
    have ha_pos : 0 < a := by linarith
    have hab : a ≤ b := min_le_max
    have hf_der : ∀ x ∈ Icc a b, HasDerivAt (fun t : ℝ => t ^ (1 / (n : ℝ) - 1))
        ((1 / (n : ℝ) - 1) * x ^ (1 / (n : ℝ) - 2)) x := by
      intro x hx
      have hd := Real.hasDerivAt_rpow_const (p := 1 / (n : ℝ) - 1) (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')
      exact hd.congr_deriv (by congr 2; ring)
    have hf_bd : ∀ x ∈ Ico a b, ‖(1 / (n : ℝ) - 1) * x ^ (1 / (n : ℝ) - 2)‖ ≤
        (s₁ / 2) ^ (1 / (n : ℝ) - 2) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      have hcoef : |1 / (n : ℝ) - 1| ≤ 1 := by
        rw [abs_of_neg (by
          have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
          linarith)]
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith
      have hpow_le : x ^ (1 / (n : ℝ) - 2) ≤ (s₁ / 2) ^ (1 / (n : ℝ) - 2) := by
        rw [show 1 / (n : ℝ) - 2 = -(2 - 1 / (n : ℝ)) by ring, Real.rpow_neg hx_pos.le,
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) (ha_lo.trans hx.1) (by
            have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn1) (by positivity)
            linarith))
      calc |1 / (n : ℝ) - 1| * x ^ (1 / (n : ℝ) - 2) ≤ 1 * x ^ (1 / (n : ℝ) - 2) :=
            mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ (1 / (n : ℝ) - 2) := one_mul _
        _ ≤ _ := hpow_le
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hf_der x hx).hasDerivWithinAt) hf_bd b ⟨hab, le_rfl⟩
    have hdiff_ab : b - a ≤ 1 := by
      dsimp [a, b]
      rcases le_total s₁ s₂ with h | h
      · rw [min_eq_left h, max_eq_right h]; linarith [norm_sub_norm_le z₂ z₁, hdiff]
      · rw [min_eq_right h, max_eq_left h]; linarith [norm_sub_norm_le z₁ z₂, norm_sub_rev z₁ z₂, hdiff]
    have hsub_eq : |s₂ ^ (1 / (n : ℝ) - 1) - s₁ ^ (1 / (n : ℝ) - 1)| = ‖b ^ (1 / (n : ℝ) - 1) - a ^ (1 / (n : ℝ) - 1)‖ := by
      dsimp [a, b]; try rw [Real.norm_eq_abs]
      rcases le_total s₁ s₂ with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, abs_sub_comm]
    have hpow_2 : (s₁ / 2) ^ (1 / (n : ℝ) - 2) ≤ 2 ^ (2 - 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hs₁_pos.le (by positivity),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(1 / (n : ℝ) - 2) = 2 - 1 / (n : ℝ) by ring]
      have hle_exp : s₁ ^ (1 / (n : ℝ) - 2) ≤ s₁ ^ (-1 - 1 / (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          have h2n : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr this
          have h2eq : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
          linarith)
      calc s₁ ^ (1 / (n : ℝ) - 2) * 2 ^ (2 - 1 / (n : ℝ))
          ≤ s₁ ^ (-1 - 1 / (n : ℝ)) * 2 ^ (2 - 1 / (n : ℝ)) := by gcongr
        _ = 2 ^ (2 - 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ)) := mul_comm _ _
    have hfin : |s₂ ^ (1 / (n : ℝ) - 1) - s₁ ^ (1 / (n : ℝ) - 1)| ≤ 2 ^ (2 - 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ)) := by
      calc |s₂ ^ (1 / (n : ℝ) - 1) - s₁ ^ (1 / (n : ℝ) - 1)|
          = ‖b ^ (1 / (n : ℝ) - 1) - a ^ (1 / (n : ℝ) - 1)‖ := hsub_eq
        _ ≤ (s₁ / 2) ^ (1 / (n : ℝ) - 2) * (b - a) := hmvt
        _ ≤ (s₁ / 2) ^ (1 / (n : ℝ) - 2) * 1 := mul_le_mul_of_nonneg_left hdiff_ab (Real.rpow_nonneg (by positivity) _)
        _ = (s₁ / 2) ^ (1 / (n : ℝ) - 2) := mul_one _
        _ ≤ _ := hpow_2
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
    have h1n : 1 / (n : ℝ) ≤ 4 := by
      have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn1) (by positivity)
      linarith
    calc (1 / (n : ℝ)) * |s₂ ^ (1 / (n : ℝ) - 1) - s₁ ^ (1 / (n : ℝ) - 1)|
        ≤ 4 * (2 ^ (2 - 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ))) := by gcongr
      _ = 4 * 2 ^ (2 - 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ)) := by ring
  have htri := abs_sub_le (1 / ‖Q.derivative.eval w‖) ((1 / (n : ℝ)) * s₂ ^ (1 / (n : ℝ) - 1))
    ((1 / (n : ℝ)) * s₁ ^ (1 / (n : ℝ) - 1))
  have hc_comb : (2 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * s₂ ^ (-1 - 1 / (n : ℝ)) ≤
      (4 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * 2 ^ (1 + 1 / (n : ℝ)) *
        s₁ ^ (-1 - 1 / (n : ℝ)) := by
    have h1 : (2 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) ≤
        (4 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) := by
      have : 0 ≤ B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B := by positivity
      have : 2 / (n : ℝ) ≤ 4 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      gcongr
    calc (2 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) * s₂ ^ (-1 - 1 / (n : ℝ))
        ≤ (4 / (n : ℝ)) * (B * 2 ^ (n - 3) + (n : ℝ) * 4 ^ (n - 2) * B) *
            (2 ^ (1 + 1 / (n : ℝ)) * s₁ ^ (-1 - 1 / (n : ℝ))) :=
          mul_le_mul h1 hs₂_inv_bd (Real.rpow_nonneg hs₂_pos.le _) (by positivity)
      _ = _ := by ring
  dsimp [extCircleConst]
  linarith [htri, hinv_s₂, hc_comb, hmvt_s]

lemma exterior_tail_bound {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∑ m ∈ Finset.range n, ‖Q.coeff m‖ ≤ B)
    {r R : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hR_min : extCircleRMin n B ≤ R)
    (hσR : (1 - r ^ 2) * R ≤ 1) :
    let σ : ℝ := 1 - r ^ 2
    let ψ₀ : ℝ := 2 * Real.arcsin (σ * R / 2)
    let L_X_ext : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * w ^ n ∈
      circleZ1 σ '' Icc ψ₀ (2 * Real.pi - ψ₀)}
    let L_P_ext : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈
      circleZ2 r σ '' Icc ψ₀ (2 * Real.pi - ψ₀)}
    μH[1] L_X_ext ≠ ⊤ ∧ μH[1] L_P_ext ≠ ⊤ ∧
    |(μH[1] L_X_ext).toReal - (μH[1] L_P_ext).toReal| ≤
      2 * (n : ℝ) ^ 2 * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) * R ^ (-1 / (n : ℝ)) := by
  intro σ ψ₀ L_X_ext L_P_ext
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hσ_pos : 0 < σ := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  have hR_ge4 : 4 ≤ R := le_trans (le_max_left _ _) hR_min
  have hR_pos : 0 < R := by linarith
  have harg_mem : σ * R / 2 ∈ Ioc (0 : ℝ) (1 / 2 : ℝ) := ⟨by positivity, by dsimp [σ]; linarith [hσR]⟩
  have hψ₀_pos : 0 < ψ₀ := by
    dsimp [ψ₀]; rw [mul_pos_iff]; left; refine ⟨by norm_num, ?_⟩
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) harg_mem.1 (by linarith [harg_mem.2])
  have hψ₀_le_pi3 : ψ₀ ≤ Real.pi / 3 := by
    have h12 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := Real.arcsin_eq_of_sin_eq
      (by simp [Real.sin_pi_div_six]) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hle : Real.arcsin (σ * R / 2) ≤ Real.arcsin (1 / 2 : ℝ) := Real.arcsin_le_arcsin harg_mem.2
    dsimp [ψ₀]; linarith
  have hψ₀_lt_pi : ψ₀ < Real.pi := by linarith [Real.pi_pos]
  have hIcc_le : ψ₀ ≤ 2 * Real.pi - ψ₀ := by linarith
  have hIcc_sub : Icc ψ₀ (2 * Real.pi - ψ₀) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := fun ψ hψ =>
    ⟨lt_of_lt_of_le hψ₀_pos hψ.1, lt_of_le_of_lt hψ.2 (by linarith)⟩
  have hsin_ge : ∀ ψ ∈ Icc ψ₀ (2 * Real.pi - ψ₀), R ≤ ‖circleZ1 σ ψ‖ := by
    intro ψ hψ
    rw [norm_circleZ1 hσ_pos ψ]
    have hhalf_mem : ψ / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hψ.1, hψ₀_pos], by linarith [hψ.2, hψ₀_pos]⟩
    have hsin_pos : 0 ≤ Real.sin (ψ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hhalf_mem.1.le hhalf_mem.2.le
    rw [abs_of_nonneg hsin_pos]
    have hsin_ψ₀ : Real.sin (ψ₀ / 2) = σ * R / 2 := by
      dsimp [ψ₀]; rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact Real.sin_arcsin (by linarith [harg_mem.1]) (by linarith [harg_mem.2])
    have hsin_cmp : Real.sin (ψ₀ / 2) ≤ Real.sin (ψ / 2) := by
      rcases le_or_gt (ψ / 2) (Real.pi / 2) with hle | hgt
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith [hψ.1])
      · have hsym : Real.sin (ψ / 2) = Real.sin (Real.pi - ψ / 2) := (Real.sin_pi_sub (ψ / 2)).symm
        rw [hsym]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hψ.2])
    rw [hsin_ψ₀] at hsin_cmp
    have : σ * R ≤ 2 * Real.sin (ψ / 2) := by linarith
    exact (le_div_iff₀ hσ_pos).mpr (by linarith)
  have hZ1_an : AnalyticOnNhd ℝ (circleZ1 σ) (Ioo 0 (2 * Real.pi)) :=
    (circleZ1_analyticOnNhd σ).mono (Set.subset_univ _)
  have hZ2_an : AnalyticOnNhd ℝ (circleZ2 r σ) (Ioo 0 (2 * Real.pi)) :=
    (circleZ2_analyticOnNhd r σ).mono (Set.subset_univ _)
  have hZD_an : AnalyticOnNhd ℝ (circleZDeriv σ) (Ioo 0 (2 * Real.pi)) :=
    (circleZDeriv_analyticOnNhd σ).mono (Set.subset_univ _)
  have hreg_X : ∀ ψ ∈ Icc ψ₀ (2 * Real.pi - ψ₀), ∀ x : ℂ, (X ^ n : ℂ[X]).derivative.IsRoot x →
      Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval x ≠ circleZ1 σ ψ := by
    intro ψ hψ x hx hq
    have hx0 : x = 0 := by
      rw [IsRoot, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero] at hx
      rcases hx with hn0 | hp0
      · exact False.elim (Nat.cast_ne_zero.mpr (by omega) hn0)
      · exact (pow_eq_zero_iff (by omega)).mp hp0
    subst hx0; simp only [eval_pow, eval_X, zero_pow (by omega : n ≠ 0), mul_zero] at hq
    have := hsin_ge ψ hψ; rw [← hq, norm_zero] at this; linarith
  have hreg_Q : ∀ ψ ∈ Icc ψ₀ (2 * Real.pi - ψ₀), ∀ x : ℂ, Q.derivative.IsRoot x →
      Complex.exp ((t : ℂ) * Complex.I) * Q.eval x ≠ circleZ2 r σ ψ := by
    intro ψ hψ x hx hq
    have hbd_crit := (monic_coeff_bound_critVals (by omega) hQm hQd hB x hx).2
    have hnorm_Z2 : ‖circleZ2 r σ ψ‖ ≤ (B + 1) ^ n + B * (B + 1) ^ (n - 1) := by
      rw [← hq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hbd_crit
    have hZ2_ge : R - 1 ≤ ‖circleZ2 r σ ψ‖ := by
      have htr := norm_sub_norm_le (circleZ1 σ ψ) (circleZ2 r σ ψ)
      rw [norm_sub_rev] at htr
      linarith [(norm_circleZ2_sub_circleZ1 hr ψ).2, hsin_ge ψ hψ]
    have hK_bd : (B + 1) ^ n + B * (B + 1) ^ (n - 1) < extCircleRMin n B - 1 := by
      have hB1 : B + 1 ≤ (4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4) / 2 := by
        have h21 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        nlinarith [show 0 ≤ 4 * (n : ℝ) * 4 ^ n * B by positivity]
      have hpow_le : (B + 1) ^ n + B * (B + 1) ^ (n - 1) ≤ 2 * (B + 1) ^ n := by
        have h1 : B * (B + 1) ^ (n - 1) ≤ (B + 1) * (B + 1) ^ (n - 1) := by gcongr; linarith
        have h2 : (B + 1) * (B + 1) ^ (n - 1) = (B + 1) ^ n := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        linarith
      have hpow_K : 2 * (B + 1) ^ n ≤ (4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4) ^ n / 4 := by
        have h2n_ge8 : (8 : ℝ) ≤ 2 ^ n := by
          have : (2 : ℝ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
          norm_num at this; exact this
        calc 2 * (B + 1) ^ n
            ≤ 2 * ((4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4) / 2) ^ n := by
              gcongr
          _ = (2 / 2 ^ n) * (4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4) ^ n := by
              rw [div_pow]; ring
          _ ≤ (1 / 4 : ℝ) * (4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4) ^ n := by
              have : 2 / (2 : ℝ) ^ n ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
              gcongr
          _ = _ := by ring
      have hK_ge4' : 4 ≤ (4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4) ^ n := by
        have : (4 : ℝ) ≤ 4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4 := by
          nlinarith [show (0 : ℝ) ≤ B * 2 ^ n by positivity, show (0 : ℝ) ≤ (n : ℝ) * 4 ^ n * B by positivity]
        exact le_trans this (le_self_pow₀ (by linarith) (by omega))
      have : (4 * B * 2 ^ n + 4 * (n : ℝ) * 4 ^ n * B + 4 * B + 4) ^ n ≤ extCircleRMin n B := le_max_right _ _
      linarith
    linarith
  obtain ⟨hLX_fin, hfX_int, hLX_eq⟩ := curve_regular_Icc_measure_eq_integral hn1 (monic_X_pow n) (natDegree_X_pow n) t
    hZ1_an hZD_an (fun ψ _ => circleZ1_hasDerivAt σ ψ) (by simpa using circleZ1_injOn_Ioo (c := 0) hσ_pos) hIcc_le hIcc_sub hreg_X
  obtain ⟨hLP_fin, hfP_int, hLP_eq⟩ := curve_regular_Icc_measure_eq_integral hn1 hQm hQd t
    hZ2_an hZD_an (fun ψ _ => circleZ2_hasDerivAt r σ ψ) (by simpa using circleZ2_injOn_Ioo (c := 0) hσ_pos) hIcc_le hIcc_sub hreg_Q
  refine ⟨by simpa only [L_X_ext, Polynomial.eval_pow, Polynomial.eval_X] using hLX_fin,
    by simpa only [L_P_ext] using hLP_fin, ?_⟩
  let fX : ℝ → ℝ := fun ψ => (((X ^ n : ℂ[X]) - C (Complex.exp (-(t : ℂ) * Complex.I) * circleZ1 σ ψ)).roots.map
    (fun w : ℂ => ‖circleZDeriv σ ψ‖ / ‖(X ^ n : ℂ[X]).derivative.eval w‖)).sum
  let fP : ℝ → ℝ := fun ψ => ((Q - C (Complex.exp (-(t : ℂ) * Complex.I) * circleZ2 r σ ψ)).roots.map
    (fun w : ℂ => ‖circleZDeriv σ ψ‖ / ‖Q.derivative.eval w‖)).sum
  have hfX_eval : ∀ ψ ∈ Icc ψ₀ (2 * Real.pi - ψ₀), fX ψ = σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ) - 1) := by
    intro ψ hψ
    let p : ℂ[X] := (X ^ n : ℂ[X]) - C (Complex.exp (-(t : ℂ) * Complex.I) * circleZ1 σ ψ)
    have hp_mon : p.Monic := monic_X_pow_sub_C _ (by omega)
    have hp_deg : p.natDegree = n := natDegree_X_pow_sub_C
    have hp_card : p.roots.card = n := by
      rw [← hp_deg]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    have hZ1_pos : 0 < ‖circleZ1 σ ψ‖ := lt_of_lt_of_le hR_pos (hsin_ge ψ hψ)
    have hterm : ∀ w ∈ p.roots, ‖circleZDeriv σ ψ‖ / ‖(X ^ n : ℂ[X]).derivative.eval w‖ =
        σ⁻¹ * ((1 / (n : ℝ)) * ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ) - 1)) := by
      intro w hw
      have hrt : w ^ n = Complex.exp (-(t : ℂ) * Complex.I) * circleZ1 σ ψ := by
        have hr := (mem_roots hp_mon.ne_zero).mp hw
        simpa [IsRoot, p, sub_eq_zero] using hr
      have hw_norm : ‖w‖ = ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ)) := by
        have hwn : ‖w‖ ^ n = ‖circleZ1 σ ψ‖ := by
          rw [← norm_pow, hrt, norm_mul,
            show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [← hwn, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w),
          mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      have hder_norm : ‖(X ^ n : ℂ[X]).derivative.eval w‖ = (n : ℝ) * ‖circleZ1 σ ψ‖ ^ (1 - 1 / (n : ℝ)) := by
        rw [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_natCast,
          hw_norm, ← Real.rpow_natCast, ← Real.rpow_mul hZ1_pos.le]
        congr 2; rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_pos.ne']
      rw [norm_circleZDeriv hσ_pos ψ, hder_norm,
        show (1 / (n : ℝ) - 1) = -(1 - 1 / (n : ℝ)) by ring, Real.rpow_neg hZ1_pos.le]
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hZ1_pos _).ne']
    dsimp [fX]
    change (p.roots.map fun w => ‖circleZDeriv σ ψ‖ / ‖(X ^ n : ℂ[X]).derivative.eval w‖).sum = _
    have hmap : p.roots.map (fun w => ‖circleZDeriv σ ψ‖ / ‖(X ^ n : ℂ[X]).derivative.eval w‖) =
        Multiset.replicate p.roots.card (σ⁻¹ * ((1 / (n : ℝ)) * ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ) - 1))) := by
      rw [Multiset.map_congr rfl (fun w hw => hterm w hw), Multiset.map_const']
    rw [hmap, Multiset.sum_replicate, nsmul_eq_mul, hp_card]
    field_simp [hn_pos.ne']
  have hdiff_pt : ∀ ψ ∈ Icc ψ₀ (2 * Real.pi - ψ₀), |fX ψ - fP ψ| ≤
      (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) := by
    intro ψ hψ
    let p : ℂ[X] := Q - C (Complex.exp (-(t : ℂ) * Complex.I) * circleZ2 r σ ψ)
    have hp_mon : p.Monic := hQm.sub_of_left (degree_C_le.trans_lt (by rw [degree_eq_natDegree hQm.ne_zero, hQd]; exact_mod_cast (by omega : 0 < n)))
    have hp_deg : p.natDegree = n := by
      have hc : (C (Complex.exp (-(t : ℂ) * Complex.I) * circleZ2 r σ ψ)).natDegree < Q.natDegree := by
        rw [natDegree_C, hQd]; omega
      simpa [p, hQd] using natDegree_sub_eq_left_of_natDegree_lt hc
    have hp_card : p.roots.card = n := by
      rw [← hp_deg]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    have hZ1_ge : extCircleRMin n B ≤ ‖Complex.exp (-(t : ℂ) * Complex.I) * circleZ1 σ ψ‖ := by
      rw [norm_mul, show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hR_min.trans (hsin_ge ψ hψ)
    have hZ_diff : ‖Complex.exp (-(t : ℂ) * Complex.I) * circleZ2 r σ ψ -
        Complex.exp (-(t : ℂ) * Complex.I) * circleZ1 σ ψ‖ ≤ 1 := by
      rw [← mul_sub, norm_mul, show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (norm_circleZ2_sub_circleZ1 hr ψ).2
    have hZ1_norm : ‖Complex.exp (-(t : ℂ) * Complex.I) * circleZ1 σ ψ‖ = ‖circleZ1 σ ψ‖ := by
      rw [norm_mul, show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hterm_diff : ∀ w ∈ p.roots, |σ⁻¹ / ‖Q.derivative.eval w‖ -
        σ⁻¹ * ((1 / (n : ℝ)) * ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ) - 1))| ≤
        extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) := by
      intro w hw
      have hqw : Q.eval w = Complex.exp (-(t : ℂ) * Complex.I) * circleZ2 r σ ψ := by
        have hr := (mem_roots hp_mon.ne_zero).mp hw
        simpa [IsRoot, p, sub_eq_zero] using hr
      have hbd := ext_circle_root_deriv_diff_le hn hQm hQd hQc hB_nn hB hZ1_ge hZ_diff hqw
      rw [hZ1_norm] at hbd
      rw [div_eq_mul_inv, show σ⁻¹ * ‖Q.derivative.eval w‖⁻¹ = σ⁻¹ * (1 / ‖Q.derivative.eval w‖) by simp [div_eq_mul_inv],
        ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
      calc σ⁻¹ * |1 / ‖Q.derivative.eval w‖ - 1 / (n : ℝ) * ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ) - 1)|
          ≤ σ⁻¹ * (extCircleConst n B * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hσ_pos).le
        _ = _ := by ring
    have hp_nodup : p.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]; intro z; by_contra hgt; push Not at hgt
      have h2 : 2 ≤ p.rootMultiplicity z := by rwa [← Polynomial.count_roots]
      obtain ⟨q, hq⟩ := (pow_dvd_pow (X - C z) h2).trans (pow_rootMultiplicity_dvd p z)
      have hder0 : p.derivative.eval z = 0 := by rw [hq, derivative_mul, derivative_pow]; simp
      have hroot : p.IsRoot z := by rw [hq]; simp
      have hev : Complex.exp ((t : ℂ) * Complex.I) * Q.eval z = circleZ2 r σ ψ := by
        have h1 : p.eval z = 0 := hroot
        simp only [p, eval_sub, eval_C, sub_eq_zero] at h1
        rw [h1, ← mul_assoc, ← Complex.exp_add]; simp
      exact hreg_Q ψ hψ z (by simpa [p, IsRoot] using hder0) hev
    have hfX_rep : fX ψ = ∑ _w ∈ p.roots.toFinset,
        (σ⁻¹ * ((1 / (n : ℝ)) * ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ) - 1))) := by
      rw [hfX_eval ψ hψ, Finset.sum_const, nsmul_eq_mul,
        show p.roots.toFinset.card = n from by rw [Multiset.toFinset_card_of_nodup hp_nodup, hp_card]]
      field_simp [hn_pos.ne']
    have hfP_eq : fP ψ = ∑ w ∈ p.roots.toFinset, (σ⁻¹ / ‖Q.derivative.eval w‖) := by
      dsimp [fP]
      have hmap_sum : (p.roots.map fun w => ‖circleZDeriv σ ψ‖ / ‖Q.derivative.eval w‖).sum =
          (p.roots.toFinset.val.map fun w => σ⁻¹ / ‖Q.derivative.eval w‖).sum := by
        rw [Multiset.toFinset_val, hp_nodup.dedup]
        refine congr_arg Multiset.sum (Multiset.map_congr rfl fun w _ => ?_)
        rw [norm_circleZDeriv hσ_pos ψ]
      exact hmap_sum
    rw [hfX_rep, hfP_eq, ← Finset.sum_sub_distrib]
    calc |∑ w ∈ p.roots.toFinset, (σ⁻¹ * ((1 / (n : ℝ)) * ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ) - 1)) -
            σ⁻¹ / ‖Q.derivative.eval w‖)|
        ≤ ∑ w ∈ p.roots.toFinset, |σ⁻¹ * ((1 / (n : ℝ)) * ‖circleZ1 σ ψ‖ ^ (1 / (n : ℝ) - 1)) -
            σ⁻¹ / ‖Q.derivative.eval w‖| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ p.roots.toFinset, (extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [abs_sub_comm]
          exact hterm_diff w (Multiset.mem_toFinset.mp hw)
      _ = (p.roots.toFinset.card : ℝ) * (extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) := by
          rw [Multiset.toFinset_card_of_nodup hp_nodup, hp_card]; ring
  have hmaj_cont : ContinuousOn (fun ψ : ℝ =>
      (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)))
      (Icc ψ₀ (2 * Real.pi - ψ₀)) := by
    intro ψ hψ
    have hZ1_cont : ContinuousAt (circleZ1 σ) ψ := (hZ1_an ψ (hIcc_sub hψ)).continuousAt
    have hZ1_ne0 : ‖circleZ1 σ ψ‖ ≠ 0 := (lt_of_lt_of_le hR_pos (hsin_ge ψ hψ)).ne'
    exact (continuousAt_const.mul ((hZ1_cont.norm).rpow continuousAt_const (Or.inl hZ1_ne0))).continuousWithinAt
  have hmaj_int : IntervalIntegrable (fun ψ : ℝ =>
      (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)))
      volume ψ₀ (2 * Real.pi - ψ₀) :=
    hmaj_cont.intervalIntegrable_of_Icc hIcc_le
  have hdiff_abs_le : |(μH[1] L_X_ext).toReal - (μH[1] L_P_ext).toReal| ≤
      ∫ ψ in ψ₀..(2 * Real.pi - ψ₀),
        (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) := by
    dsimp only [L_X_ext, L_P_ext]
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hLX_eq
    rw [hLX_eq, hLP_eq, ← intervalIntegral.integral_sub hfX_int hfP_int, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hIcc_le).trans ?_
    refine intervalIntegral.integral_mono_on hIcc_le ?_ hmaj_int fun ψ hψ => ?_
    · exact ((hfX_int.sub hfP_int).norm)
    · rw [Real.norm_eq_abs]; exact hdiff_pt ψ hψ
  have hsymm_Z1 : ∀ ψ : ℝ, ‖circleZ1 σ (2 * Real.pi - ψ)‖ = ‖circleZ1 σ ψ‖ := by
    intro ψ
    rw [norm_circleZ1 hσ_pos, norm_circleZ1 hσ_pos]
    congr 2
    rw [show (2 * Real.pi - ψ) / 2 = Real.pi - ψ / 2 by ring, Real.sin_pi_sub]
  have hsplit_maj : ∫ ψ in ψ₀..(2 * Real.pi - ψ₀),
        (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) =
      2 * ∫ ψ in ψ₀..Real.pi,
        (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) := by
    have h1 : IntervalIntegrable (fun ψ : ℝ =>
        (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)))
        volume ψ₀ Real.pi :=
      hmaj_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hIcc_le ▸ ⟨hψ₀_lt_pi.le, by linarith⟩))
    have h2 : IntervalIntegrable (fun ψ : ℝ =>
        (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)))
        volume Real.pi (2 * Real.pi - ψ₀) :=
      hmaj_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hIcc_le ▸ ⟨hψ₀_lt_pi.le, by linarith⟩) right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hcomp : ∫ ψ in Real.pi..(2 * Real.pi - ψ₀),
        (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) =
        ∫ ψ in ψ₀..Real.pi,
        (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun ψ : ℝ => (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)))
        (2 * Real.pi) (a := Real.pi) (b := 2 * Real.pi - ψ₀)
      rw [show 2 * Real.pi - (2 * Real.pi - ψ₀) = ψ₀ by ring,
        show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun ψ _ => ?_
      rw [hsymm_Z1 ψ]
    rw [hcomp]; ring
  have hjordan : ∀ ψ ∈ Icc ψ₀ Real.pi,
      (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) ≤
      (n : ℝ) * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) * σ ^ (1 / (n : ℝ)) *
        ψ ^ (-1 - 1 / (n : ℝ)) := by
    intro ψ hψ
    have hψ_pos : 0 < ψ := lt_of_lt_of_le hψ₀_pos hψ.1
    have hsin_mul : (2 / Real.pi) * (ψ / 2) ≤ Real.sin (ψ / 2) :=
      Real.mul_le_sin (by linarith) (by linarith [hψ.2])
    have hZ1_lo : (2 / Real.pi) * ψ / σ ≤ ‖circleZ1 σ ψ‖ := by
      rw [norm_circleZ1 hσ_pos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hψ.2]))]
      have h1 : (2 / Real.pi) * ψ ≤ 2 * Real.sin (ψ / 2) := by linarith
      exact div_le_div_of_nonneg_right h1 hσ_pos.le
    have hpow_le : ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) ≤
        ((2 / Real.pi) * ψ / σ) ^ (-1 - 1 / (n : ℝ)) := by
      rw [show (-1 - 1 / (n : ℝ)) = -(1 + 1 / (n : ℝ)) by ring,
        Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hZ1_lo (by positivity))
    have hpow_eq : ((2 / Real.pi) * ψ / σ) ^ (-1 - 1 / (n : ℝ)) =
        (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) * σ ^ (1 + 1 / (n : ℝ)) * ψ ^ (-1 - 1 / (n : ℝ)) := by
      have hr1 : (2 / Real.pi : ℝ) ^ (-1 - 1 / (n : ℝ)) = (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) := by
        rw [show (-1 - 1 / (n : ℝ)) = -(1 + 1 / (n : ℝ)) by ring, Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity), inv_div]
      have hr2 : σ⁻¹ ^ (-1 - 1 / (n : ℝ)) = σ ^ (1 + 1 / (n : ℝ)) := by
        rw [Real.inv_rpow hσ_pos.le, ← Real.rpow_neg hσ_pos.le]
        congr 2; ring
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hψ_pos.le, hr1, hr2]
      ring
    have hσ_comb : σ⁻¹ * σ ^ (1 + 1 / (n : ℝ)) = σ ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_neg_one σ, ← Real.rpow_add hσ_pos]; congr 1; ring
    have hC_nn : 0 ≤ (n : ℝ) * extCircleConst n B := by
      have : 0 ≤ extCircleConst n B := by dsimp [extCircleConst]; positivity
      positivity
    calc (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ))
        ≤ (n : ℝ) * extCircleConst n B * σ⁻¹ *
            ((Real.pi / 2) ^ (1 + 1 / (n : ℝ)) * σ ^ (1 + 1 / (n : ℝ)) * ψ ^ (-1 - 1 / (n : ℝ))) := by
          gcongr; exact hpow_le.trans_eq hpow_eq
      _ = (n : ℝ) * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) *
            (σ⁻¹ * σ ^ (1 + 1 / (n : ℝ))) * ψ ^ (-1 - 1 / (n : ℝ)) := by ring
      _ = _ := by rw [hσ_comb]
  have hrpow_int_hi : ∫ ψ in ψ₀..Real.pi, ψ ^ (-1 - 1 / (n : ℝ)) ≤ (n : ℝ) * ψ₀ ^ (-1 / (n : ℝ)) := by
    have h0_not : (0 : ℝ) ∉ uIcc ψ₀ Real.pi := by
      rw [uIcc_of_le hψ₀_lt_pi.le]; intro h0; linarith [h0.1, hψ₀_pos]
    have hne_neg1 : (-1 - 1 / (n : ℝ)) ≠ -1 := by
      intro h0; have : 1 / (n : ℝ) = 0 := by linarith
      exact (div_ne_zero one_ne_zero hn_pos.ne') this
    rw [integral_rpow (Or.inr ⟨hne_neg1, h0_not⟩), show (-1 - 1 / (n : ℝ) + 1) = -1 / (n : ℝ) by ring]
    have hpi_nn : 0 ≤ Real.pi ^ (-1 / (n : ℝ)) := Real.rpow_nonneg Real.pi_pos.le _
    have hmul_eq : (Real.pi ^ (-1 / (n : ℝ)) - ψ₀ ^ (-1 / (n : ℝ))) / (-1 / (n : ℝ)) =
        (n : ℝ) * (ψ₀ ^ (-1 / (n : ℝ)) - Real.pi ^ (-1 / (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    rw [hmul_eq]
    nlinarith
  have hψ₀_ge : σ * R ≤ ψ₀ := by
    have hsin_eq : Real.sin (ψ₀ / 2) = σ * R / 2 := by
      dsimp [ψ₀]; rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact Real.sin_arcsin (by have := mul_pos hσ_pos hR_pos; linarith) (by linarith [show σ * R ≤ 1 from hσR])
    have hle := Real.sin_le (by linarith [hψ₀_pos] : 0 ≤ ψ₀ / 2)
    linarith
  have hψ₀_rpow : σ ^ (1 / (n : ℝ)) * ψ₀ ^ (-1 / (n : ℝ)) ≤ R ^ (-1 / (n : ℝ)) := by
    have h1 : ψ₀ ^ (-1 / (n : ℝ)) ≤ (σ * R) ^ (-1 / (n : ℝ)) := by
      rw [show (-1 / (n : ℝ)) = -(1 / (n : ℝ)) by ring, Real.rpow_neg hψ₀_pos.le,
        Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hψ₀_ge (by positivity))
    have h2 : (σ * R) ^ (-1 / (n : ℝ)) = σ ^ (-1 / (n : ℝ)) * R ^ (-1 / (n : ℝ)) :=
      Real.mul_rpow hσ_pos.le hR_pos.le
    have hσ_cancel : σ ^ (1 / (n : ℝ)) * σ ^ (-1 / (n : ℝ)) = 1 := by
      rw [← Real.rpow_add hσ_pos, show (1 / (n : ℝ) + -1 / (n : ℝ)) = 0 by ring, Real.rpow_zero]
    calc σ ^ (1 / (n : ℝ)) * ψ₀ ^ (-1 / (n : ℝ))
        ≤ σ ^ (1 / (n : ℝ)) * (σ ^ (-1 / (n : ℝ)) * R ^ (-1 / (n : ℝ))) := by gcongr; exact h1.trans_eq h2
      _ = (σ ^ (1 / (n : ℝ)) * σ ^ (-1 / (n : ℝ))) * R ^ (-1 / (n : ℝ)) := by ring
      _ = R ^ (-1 / (n : ℝ)) := by rw [hσ_cancel, one_mul]
  have hmaj_lhs : IntervalIntegrable (fun ψ : ℝ =>
      (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ))) volume ψ₀ Real.pi :=
    hmaj_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hIcc_le ▸ ⟨hψ₀_lt_pi.le, by linarith⟩))
  have hmaj_rhs : IntervalIntegrable (fun ψ : ℝ =>
      (n : ℝ) * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) * σ ^ (1 / (n : ℝ)) *
        ψ ^ (-1 - 1 / (n : ℝ))) volume ψ₀ Real.pi := by
    have hc : ContinuousOn (fun ψ : ℝ => ψ ^ (-1 - 1 / (n : ℝ))) (Icc ψ₀ Real.pi) := fun ψ hψ =>
      (continuousAt_id.rpow continuousAt_const (Or.inl (lt_of_lt_of_le hψ₀_pos hψ.1).ne')).continuousWithinAt
    exact (hc.const_mul _).intervalIntegrable_of_Icc hψ₀_lt_pi.le
  have hint_mono := intervalIntegral.integral_mono_on hψ₀_lt_pi.le hmaj_lhs hmaj_rhs hjordan
  conv_rhs at hint_mono => rw [intervalIntegral.integral_const_mul]
  have hC_nn : 0 ≤ (n : ℝ) * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) * σ ^ (1 / (n : ℝ)) := by
    have : 0 ≤ extCircleConst n B := by dsimp [extCircleConst]; positivity
    positivity
  have hC_nn' : 0 ≤ (n : ℝ) * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) := by
    have : 0 ≤ extCircleConst n B := by dsimp [extCircleConst]; positivity
    positivity
  calc |(μH[1] L_X_ext).toReal - (μH[1] L_P_ext).toReal|
      ≤ 2 * ∫ ψ in ψ₀..Real.pi,
          (n : ℝ) * extCircleConst n B * σ⁻¹ * ‖circleZ1 σ ψ‖ ^ (-1 - 1 / (n : ℝ)) := by
          rw [← hsplit_maj]; exact hdiff_abs_le
    _ ≤ 2 * ((n : ℝ) * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) * σ ^ (1 / (n : ℝ)) *
          ((n : ℝ) * ψ₀ ^ (-1 / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hint_mono.trans (mul_le_mul_of_nonneg_left hrpow_int_hi hC_nn)) zero_le_two
    _ = 2 * (n : ℝ) ^ 2 * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) *
          (σ ^ (1 / (n : ℝ)) * ψ₀ ^ (-1 / (n : ℝ))) := by ring
    _ ≤ 2 * (n : ℝ) ^ 2 * extCircleConst n B * (Real.pi / 2) ^ (1 + 1 / (n : ℝ)) * R ^ (-1 / (n : ℝ)) := by
          have hEC : 0 ≤ extCircleConst n B := by dsimp [extCircleConst]; positivity
          exact mul_le_mul_of_nonneg_left hψ₀_rpow (by positivity)

end ExteriorTailBound

section InteriorConvergence

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology ENNReal

lemma measurableSet_curve_preimage_Icc {Q : ℂ[X]} (t : ℝ) {γ : ℝ → ℂ} {u v : ℝ}
    (hγ : ContinuousOn γ (Icc u v)) :
    MeasurableSet {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' Icc u v} := by
  have hc_img : IsCompact (γ '' Icc u v) := isCompact_Icc.image_of_continuousOn hγ
  have hc_map : Continuous fun w : ℂ => Complex.exp ((t : ℂ) * Complex.I) * Q.eval w :=
    continuous_const.mul (poly_eval_continuous Q)
  exact hc_img.measurableSet.preimage hc_map.measurable

lemma measurableSet_curve_preimage_Ioo {Q : ℂ[X]} (t : ℝ) {γ : ℝ → ℂ} {u v : ℝ}
    (hγ : ContinuousOn γ (Ioo u v)) :
    MeasurableSet {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' Ioo u v} := by
  rcases le_or_gt v u with hle | huv
  · have hemp : Ioo u v = ∅ := Ioo_eq_empty_of_le hle
    rw [hemp]; simp [MeasurableSet.empty]
  · let uk : ℕ → ℝ := fun k => u + (v - u) / ((k : ℝ) + 3)
    let vk : ℕ → ℝ := fun k => v - (v - u) / ((k : ℝ) + 3)
    have hsub : ∀ k : ℕ, Icc (uk k) (vk k) ⊆ Ioo u v := fun k s hs => by
      have hstep : 0 < (v - u) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr huv) (by positivity)
      exact ⟨by dsimp [uk] at hs; linarith [hs.1], by dsimp [vk] at hs; linarith [hs.2]⟩
    have hunion : (⋃ k : ℕ, Icc (uk k) (vk k)) = Ioo u v := by
      ext s; simp only [mem_iUnion, mem_Icc, mem_Ioo]; constructor
      · rintro ⟨k, hk⟩; exact hsub k hk
      · rintro ⟨h1, h2⟩
        let δ := min (s - u) (v - s)
        have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
        obtain ⟨k, hk⟩ := exists_nat_gt ((v - u) / δ)
        have hstep : (v - u) / ((k : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hδ).mp hk; nlinarith
        exact ⟨k, by dsimp [uk]; linarith [min_le_left (s - u) (v - s)],
          by dsimp [vk]; linarith [min_le_right (s - u) (v - s)]⟩
    have himg : γ '' Ioo u v = ⋃ k : ℕ, γ '' Icc (uk k) (vk k) := by rw [← hunion, image_iUnion]
    have hm_img : MeasurableSet (γ '' Ioo u v) := by
      rw [himg]
      exact MeasurableSet.iUnion fun k => (isCompact_Icc.image_of_continuousOn (hγ.mono (hsub k))).measurableSet
    have hc_map : Continuous fun w : ℂ => Complex.exp ((t : ℂ) * Complex.I) * Q.eval w :=
      continuous_const.mul (poly_eval_continuous Q)
    exact hm_img.preimage hc_map.measurable

lemma circle_preimage_split {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {a r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {R : ℝ} (hR : 0 < R) (hσR : (1 - r ^ 2) * R ≤ 1)
    {γ : ℝ → ℂ} (hγ_eq : ∀ ψ : ℝ, γ ψ = ((a : ℂ) - Complex.exp ((ψ : ℂ) * Complex.I)) / ((1 - r ^ 2 : ℝ) : ℂ))
    (hγ_cont : Continuous γ) (hγ_inj : ∀ c : ℝ, InjOn γ (Ioo c (c + 2 * Real.pi))) :
    let σ : ℝ := 1 - r ^ 2
    let ψ₀ : ℝ := 2 * Real.arcsin (σ * R / 2)
    let L : Set ℂ := {w : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w) - (a : ℂ)‖ = 1}
    let L_int : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' Ioo (-ψ₀) ψ₀}
    let L_ext : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' Icc ψ₀ (2 * Real.pi - ψ₀)}
    μH[1] L_int ≠ ⊤ → μH[1] L_ext ≠ ⊤ →
    μH[1] L ≠ ⊤ ∧ (μH[1] L).toReal = (μH[1] L_int).toReal + (μH[1] L_ext).toReal := by
  intro σ ψ₀ L L_int L_ext hfin1 hfin2
  have hσ_pos : 0 < σ := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  have hσ_c0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hσ_le : σ * R ≤ 1 := hσR
  have harg_mem : σ * R / 2 ∈ Ioc (0 : ℝ) (1 / 2 : ℝ) := ⟨by positivity, by linarith [hσ_le]⟩
  have hψ₀_pos : 0 < ψ₀ := by
    dsimp [ψ₀]; rw [mul_pos_iff]; left; refine ⟨by norm_num, ?_⟩
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) harg_mem.1 (by linarith [harg_mem.2])
  have hψ₀_le_pi3 : ψ₀ ≤ Real.pi / 3 := by
    have h12 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := Real.arcsin_eq_of_sin_eq
      (by simp [Real.sin_pi_div_six]) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hle : Real.arcsin (σ * R / 2) ≤ Real.arcsin (1 / 2 : ℝ) := Real.arcsin_le_arcsin harg_mem.2
    dsimp [ψ₀]; linarith
  have hγ_per : ∀ ψ : ℝ, γ (ψ + 2 * Real.pi) = γ ψ := fun ψ => by
    rw [hγ_eq, hγ_eq, Complex.ofReal_add, add_mul, Complex.exp_add, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]
  let E_cut : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ ({γ (-ψ₀), γ ψ₀} : Set ℂ)}
  have hE_fin : E_cut.Finite := by
    have heq : E_cut = {w : ℂ | Q.eval w ∈ (fun z => Complex.exp (-(t : ℂ) * Complex.I) * z) ''
        ({γ (-ψ₀), γ ψ₀} : Set ℂ)} := by
      ext w; simp only [E_cut, mem_setOf_eq, mem_image, mem_insert_iff, mem_singleton_iff]; constructor
      · rintro (h | h)
        · exact ⟨γ (-ψ₀), Or.inl rfl, by rw [← h, ← mul_assoc, ← Complex.exp_add]; simp⟩
        · exact ⟨γ ψ₀, Or.inr rfl, by rw [← h, ← mul_assoc, ← Complex.exp_add]; simp⟩
      · rintro ⟨z, hz, hq⟩; refine (hz.elim (fun h1 => ?_) (fun h2 => ?_))
        · left; rw [← h1, ← hq, ← mul_assoc, ← Complex.exp_add]; simp
        · right; rw [← h2, ← hq, ← mul_assoc, ← Complex.exp_add]; simp
    rw [heq]; exact finite_preimage_eval hn hQm hQd (((Set.finite_singleton _).insert _).image _)
  have hL_sub1 : L_int ⊆ L := by
    rintro w ⟨ψ, _, hq⟩
    dsimp [L]; rw [← hq, hγ_eq ψ, mul_div_cancel₀ _ hσ_c0]
    rw [show (a : ℂ) - Complex.exp ((ψ : ℂ) * Complex.I) - (a : ℂ) =
      -Complex.exp ((ψ : ℂ) * Complex.I) by ring, norm_neg, Complex.norm_exp_ofReal_mul_I]
  have hL_sub2 : L_ext ⊆ L := by
    rintro w ⟨ψ, _, hq⟩
    dsimp [L]; rw [← hq, hγ_eq ψ, mul_div_cancel₀ _ hσ_c0]
    rw [show (a : ℂ) - Complex.exp ((ψ : ℂ) * Complex.I) - (a : ℂ) =
      -Complex.exp ((ψ : ℂ) * Complex.I) by ring, norm_neg, Complex.norm_exp_ofReal_mul_I]
  have hL_cov : L ⊆ L_int ∪ L_ext ∪ E_cut := by
    intro w hw
    let z := Complex.exp ((t : ℂ) * Complex.I) * Q.eval w
    let ζ : ℂ := (a : ℂ) - (σ : ℂ) * z
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp [ζ, z]
      rw [show (a : ℂ) - (σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w) =
        -((σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w) - (a : ℂ)) by ring, norm_neg]
      exact hw
    have hζ_exp : Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) = ζ := by
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rwa [hζ_norm, Complex.ofReal_one, one_mul] at h
    let k : ℤ := Int.floor ((Complex.arg ζ + ψ₀) / (2 * Real.pi))
    let ψ : ℝ := Complex.arg ζ - (k : ℝ) * (2 * Real.pi)
    have hψ_mem : ψ ∈ Ico (-ψ₀) (2 * Real.pi - ψ₀) := by
      have h1 : (k : ℝ) ≤ (Complex.arg ζ + ψ₀) / (2 * Real.pi) := Int.floor_le _
      have h2 : (Complex.arg ζ + ψ₀) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := (le_div_iff₀ Real.two_pi_pos).mp h1
      have hm2 := (div_lt_iff₀ Real.two_pi_pos).mp h2
      exact ⟨by dsimp [ψ]; linarith, by dsimp [ψ]; linarith⟩
    have hz_eq : z = γ ψ := by
      rw [hγ_eq ψ]
      have hexp : Complex.exp ((ψ : ℂ) * Complex.I) = ζ := by
        dsimp [ψ]
        rw [show ((Complex.arg ζ - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
            (Complex.arg ζ : ℂ) * Complex.I + (-k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hζ_exp]
      rw [hexp]; dsimp [ζ]; rw [show (a : ℂ) - ((a : ℂ) - (σ : ℂ) * z) = (σ : ℂ) * z by ring,
        mul_div_cancel_left₀ _ hσ_c0]
    rcases eq_or_lt_of_le hψ_mem.1 with hneg | hgt1
    · exact Or.inr (Or.inl (by rw [hneg]; exact hz_eq))
    · rcases lt_trichotomy ψ ψ₀ with hlt | heq | hgt2
      · exact Or.inl (Or.inl ⟨ψ, ⟨hgt1, hlt⟩, hz_eq.symm⟩)
      · exact Or.inr (Or.inr (by rw [← heq]; exact hz_eq))
      · exact Or.inl (Or.inr ⟨ψ, ⟨hgt2.le, hψ_mem.2.le⟩, hz_eq.symm⟩)
  have hdisj : Disjoint L_int L_ext := by
    rw [Set.disjoint_left]; intro w hw1 hw2
    rcases hw1 with ⟨ψ₁, hψ₁, hq1⟩
    rcases hw2 with ⟨ψ₂, hψ₂, hq2⟩
    have hγ_eq12 : γ ψ₁ = γ ψ₂ := hq1.trans hq2.symm
    rcases lt_or_eq_of_le hψ₂.2 with hlt_top | rfl
    · have h1_sub : ψ₁ ∈ Ioo (-ψ₀) (-ψ₀ + 2 * Real.pi) := ⟨hψ₁.1, by linarith [hψ₁.2, Real.pi_pos]⟩
      have h2_sub : ψ₂ ∈ Ioo (-ψ₀) (-ψ₀ + 2 * Real.pi) := ⟨by linarith [hψ₂.1, hψ₀_pos], by linarith⟩
      have heq_sub : ψ₁ = ψ₂ := hγ_inj (-ψ₀) h1_sub h2_sub hγ_eq12
      linarith [hψ₁.2, hψ₂.1]
    · have hper' : γ (2 * Real.pi - ψ₀) = γ (-ψ₀) := by
        rw [show 2 * Real.pi - ψ₀ = -ψ₀ + 2 * Real.pi by ring, hγ_per]
      rw [hper'] at hγ_eq12
      have h1_sub : ψ₁ ∈ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨by linarith [hψ₁.1, Real.pi_pos], by linarith [hψ₁.2, Real.pi_pos]⟩
      have h2_sub : -ψ₀ ∈ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [hψ₀_pos, Real.pi_pos]⟩
      have heq_sub : ψ₁ = -ψ₀ := hγ_inj (-Real.pi) h1_sub h2_sub hγ_eq12
      linarith [hψ₁.1]
  have hmeas1 : MeasurableSet L_int :=
    measurableSet_curve_preimage_Ioo t (hγ_cont.continuousOn)
  have hmeas2 : MeasurableSet L_ext :=
    measurableSet_curve_preimage_Icc t (hγ_cont.continuousOn)
  have hE0 : μH[1] E_cut = 0 := hausdorffMeasure_one_finite_eq_zero hE_fin
  have hL_eq_union : μH[1] L = μH[1] (L_int ∪ L_ext) := by
    refine le_antisymm ?_ (measure_mono (Set.union_subset hL_sub1 hL_sub2))
    calc μH[1] L ≤ μH[1] (L_int ∪ L_ext ∪ E_cut) := measure_mono hL_cov
      _ ≤ μH[1] (L_int ∪ L_ext) + μH[1] E_cut := measure_union_le _ _
      _ = μH[1] (L_int ∪ L_ext) := by rw [hE0, add_zero]
  rw [hL_eq_union, measure_union hdisj hmeas2]
  exact ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, ENNReal.toReal_add hfin1 hfin2⟩

set_option maxHeartbeats 800000 in
lemma L_X_int_bound {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {r R : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hR : 1 ≤ R) (hσR : (1 - r ^ 2) * R ≤ 1) :
    let σ : ℝ := 1 - r ^ 2
    let ψ₀ : ℝ := 2 * Real.arcsin (σ * R / 2)
    let L_X_int : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * w ^ n ∈
      circleZ1 σ '' Ioo (-ψ₀) ψ₀}
    μH[1] L_X_int ≠ ⊤ ∧
    |(μH[1] L_X_int).toReal - 2 * (n : ℝ) * R ^ (1 / (n : ℝ))| ≤
      (n : ℝ) * R ^ (1 / (n : ℝ)) * (σ * R) ^ 2 := by
  intro σ ψ₀ L_X_int
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_c0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσ_pos : 0 < σ := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  have hR_pos : 0 < R := by linarith
  let L : ℝ := R ^ (1 / (n : ℝ))
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hR_pos _
  have hLn : L ^ n = R := by
    dsimp [L]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  let α : ℝ → ℝ := fun x => Real.arcsin (σ * x ^ n / 2)
  let φ : Bool → Fin n → ℝ → ℝ := fun b k x =>
    (-t + (if b then Real.pi / 2 - α x else -(Real.pi / 2) + α x) + 2 * (k : ℝ) * Real.pi) / (n : ℝ)
  let γ : Bool × Fin n → ℝ → ℂ := fun p x =>
    (x : ℂ) * Complex.exp ((φ p.1 p.2 x : ℂ) * Complex.I)
  let γ' : Bool × Fin n → ℝ → ℂ := fun p x =>
    Complex.exp ((φ p.1 p.2 x : ℂ) * Complex.I) *
      (1 + (((if p.1 then -(σ * x ^ n / 2) else σ * x ^ n / 2) /
        Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) : ℝ) : ℂ) * Complex.I)
  have harg_bd : ∀ x ∈ Icc 0 L, σ * x ^ n / 2 ∈ Icc (0 : ℝ) (1 / 2 : ℝ) := by
    rintro x ⟨hx0, hxL⟩
    have hxn : x ^ n ≤ R := by rw [← hLn]; exact pow_le_pow_left₀ hx0 hxL n
    exact ⟨by positivity, by nlinarith [hσR]⟩
  have hγ_der : ∀ p : Bool × Fin n, ∀ x ∈ Icc 0 L, HasDerivAt (γ p) (γ' p x) x := by
    intro p x hx
    have hxm := harg_bd x hx
    have hne1 : σ * x ^ n / 2 ≠ -1 := by linarith [hxm.1]
    have hne2 : σ * x ^ n / 2 ≠ 1 := by linarith [hxm.2]
    have hpow_d : HasDerivAt (fun u : ℝ => σ * u ^ n / 2) (σ * ((n : ℝ) * x ^ (n - 1)) / 2) x := by
      have hp := (hasDerivAt_pow n x).const_mul σ
      simpa [mul_div_assoc] using hp.div_const 2
    have hα_d : HasDerivAt α ((σ * ((n : ℝ) * x ^ (n - 1)) / 2) /
        Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) x := by
      have ha := (Real.hasDerivAt_arcsin hne1 hne2).comp x hpow_d
      exact ha.congr_deriv (by ring)
    let sgn : ℝ := if p.1 then -1 else 1
    have hφ_d : HasDerivAt (φ p.1 p.2)
        ((sgn * (σ * ((n : ℝ) * x ^ (n - 1)) / 2) / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) / (n : ℝ)) x := by
      have heq : φ p.1 p.2 = fun u => (-t + (if p.1 then Real.pi / 2 else -(Real.pi / 2)) +
          sgn * α u + 2 * (p.2 : ℝ) * Real.pi) / (n : ℝ) := by
        ext u; cases hb : p.1 <;> simp [φ, sgn, hb] <;> ring
      rw [heq]
      have hd := (((hasDerivAt_const x (-t + (if p.1 then Real.pi / 2 else -(Real.pi / 2)))).add
          (hα_d.const_mul sgn)).add
          (hasDerivAt_const x (2 * (p.2 : ℝ) * Real.pi))).div_const (n : ℝ)
      exact hd.congr_deriv (by ring)
    have hexp_d : HasDerivAt (fun u : ℝ => Complex.exp ((φ p.1 p.2 u : ℂ) * Complex.I))
        (Complex.exp ((φ p.1 p.2 x : ℂ) * Complex.I) *
          ((((sgn * (σ * ((n : ℝ) * x ^ (n - 1)) / 2) /
            Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) / (n : ℝ) : ℝ) : ℂ) * Complex.I)) x :=
      ((exp_ofReal_mul_I_hasDerivAt (φ p.1 p.2 x)).scomp x hφ_d).congr_deriv
        (by rw [Complex.real_smul]; push_cast; ring)
    have hprod := (Complex.ofRealCLM.hasDerivAt (x := x)).mul hexp_d
    refine hprod.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
    have hxn_eq : x * x ^ (n - 1) = x ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hsgn_eq : (if p.1 then -(σ * x ^ n / 2) else σ * x ^ n / 2) = sgn * (σ * x ^ n / 2) := by
      cases hb : p.1 <;> simp [sgn, hb]
    have hreal_eq : x * (sgn * (σ * ((n : ℝ) * x ^ (n - 1)) / 2) /
        Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) / (n : ℝ)) =
        sgn * (σ * x ^ n / 2) / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) := by
      calc x * (sgn * (σ * ((n : ℝ) * x ^ (n - 1)) / 2) /
            Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) / (n : ℝ))
          = sgn * (σ * (x * x ^ (n - 1)) / 2) /
              Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) * ((n : ℝ) / (n : ℝ)) := by ring
        _ = sgn * (σ * x ^ n / 2) / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) := by
            rw [hxn_eq, div_self hn_pos.ne', mul_one]
    dsimp only [γ']
    rw [hsgn_eq, ← hreal_eq]
    push_cast
    ring
  have hγ'_norm : ∀ p : Bool × Fin n, ∀ x ∈ Icc 0 L,
      ‖γ' p x‖ = 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) := by
    intro p x hx
    have hxm := harg_bd x hx
    have hden_pos : 0 < 1 - (σ * x ^ n / 2) ^ 2 := by nlinarith [hxm.1, hxm.2]
    have hsq_pos : 0 < Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) := Real.sqrt_pos.mpr hden_pos
    let y : ℝ := (if p.1 then -(σ * x ^ n / 2) else σ * x ^ n / 2) / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)
    have hy_sq : 1 + y ^ 2 = (1 - (σ * x ^ n / 2) ^ 2)⁻¹ := by
      dsimp [y]
      have hif_sq : (if p.1 then -(σ * x ^ n / 2) else σ * x ^ n / 2) ^ 2 = (σ * x ^ n / 2) ^ 2 := by
        cases hb : p.1 <;> simp [hb, neg_sq]
      rw [div_pow, hif_sq, Real.sq_sqrt hden_pos.le]
      nth_rw 1 [← div_self hden_pos.ne']
      rw [← add_div, sub_add_cancel, ← inv_eq_one_div]
    have hn1_norm : ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ = 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 : ℂ) + (y : ℂ) * Complex.I).re = 1 := by simp
      have him : ((1 : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [hre, him, mul_one, ← sq, hy_sq, Real.sqrt_inv, one_div]
    dsimp [γ']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hn1_norm
  have hγ'_cont : ∀ p : Bool × Fin n, ContinuousOn (γ' p) (Icc 0 L) := by
    intro p x hx
    have hxm := harg_bd x hx
    have hden_pos : 0 < 1 - (σ * x ^ n / 2) ^ 2 := by nlinarith [hxm.1, hxm.2]
    have hpow_d : ContinuousAt (fun u : ℝ => σ * u ^ n / 2) x :=
      ((continuousAt_const.mul (continuousAt_id.pow n)).div_const 2)
    have hα_c : ContinuousAt α x := Real.continuous_arcsin.continuousAt.comp hpow_d
    have hφ_c : ContinuousAt (φ p.1 p.2) x := by
      have : φ p.1 p.2 = fun u => (-t + (if p.1 then Real.pi / 2 - α u else -(Real.pi / 2) + α u) +
          2 * (p.2 : ℝ) * Real.pi) / (n : ℝ) := rfl
      rw [this]
      refine ((continuousAt_const.add ?_).add continuousAt_const).div_const (n : ℝ)
      cases hb : p.1 <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true]
      · exact continuousAt_const.add hα_c
      · exact continuousAt_const.sub hα_c
    have hexp_c : ContinuousAt (fun u : ℝ => Complex.exp ((φ p.1 p.2 u : ℂ) * Complex.I)) x :=
      Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp hφ_c).mul continuousAt_const)
    have hsq_c : ContinuousAt (fun u : ℝ => Real.sqrt (1 - (σ * u ^ n / 2) ^ 2)) x :=
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hpow_d.pow 2)))
    have hnum_c : ContinuousAt (fun u : ℝ => if p.1 then -(σ * u ^ n / 2) else σ * u ^ n / 2) x := by
      cases hb : p.1 <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true]
      · exact hpow_d
      · exact hpow_d.neg
    have hdiv_c : ContinuousAt (fun u : ℝ =>
        (if p.1 then -(σ * u ^ n / 2) else σ * u ^ n / 2) / Real.sqrt (1 - (σ * u ^ n / 2) ^ 2)) x :=
      hnum_c.div hsq_c (Real.sqrt_pos.mpr hden_pos).ne'
    exact (hexp_c.mul (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp hdiv_c).mul continuousAt_const))).continuousWithinAt
  have hγ_eval : ∀ p : Bool × Fin n, ∀ x ∈ Icc 0 L,
      Complex.exp ((t : ℂ) * Complex.I) * (γ p x) ^ n =
        circleZ1 σ (if p.1 then -(2 * α x) else 2 * α x) := by
    intro p x hx
    have hxm := harg_bd x hx
    dsimp [γ, φ]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have harg_eq : (t : ℂ) * Complex.I + (n : ℂ) *
        (((((-t + (if p.1 then Real.pi / 2 - α x else -(Real.pi / 2) + α x) +
          2 * (p.2 : ℝ) * Real.pi) / (n : ℝ) : ℝ) : ℂ)) * Complex.I) =
        (((if p.1 then Real.pi / 2 - α x else -(Real.pi / 2) + α x : ℝ) : ℂ) * Complex.I) +
          (p.2 : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hn_c0]; ring
    rw [mul_left_comm (Complex.exp ((t : ℂ) * Complex.I)), ← Complex.exp_add, harg_eq,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hsin_α : Real.sin (α x) = σ * x ^ n / 2 :=
      Real.sin_arcsin (by linarith [hxm.1]) (by linarith [hxm.2])
    have hZ_id : ∀ θ : ℝ, circleZ1 σ (2 * θ) =
        (-Complex.exp ((θ : ℂ) * Complex.I) * (2 * (Real.sin θ : ℂ) * Complex.I)) / (σ : ℂ) := by
      intro θ
      dsimp [circleZ1]
      have h2 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h0 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      have hsub : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
          2 * (Real.sin θ : ℂ) * Complex.I := by
        rw [Complex.exp_ofReal_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [← hsub, neg_mul, mul_sub, ← Complex.exp_add, ← Complex.exp_add, h2, h0, Complex.exp_zero]
      ring
    have hσ_c0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    cases hb : p.1 <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true]
    · rw [hZ_id (α x), hsin_α]
      rw [show ((-(Real.pi / 2) + α x : ℝ) : ℂ) * Complex.I =
          (α x : ℂ) * Complex.I + -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, neg_mul, Complex.exp_neg, hpi2, Complex.inv_I, Complex.exp_ofReal_mul_I]
      push_cast; field_simp [hσ_c0]; try ring
    · rw [show -(2 * α x) = 2 * (-α x) by ring, hZ_id (-α x), Real.sin_neg, hsin_α]
      rw [show ((Real.pi / 2 - α x : ℝ) : ℂ) * Complex.I =
          ((-α x : ℝ) : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, hpi2, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; field_simp [hσ_c0]; try ring
  have hnorm_γ : ∀ p : Bool × Fin n, ∀ x : ℝ, 0 ≤ x → ‖γ p x‖ = x := fun p x hx => by
    dsimp [γ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hx]
  have hγ_injOn : ∀ p : Bool × Fin n, InjOn (γ p) (Icc 0 L) := fun p x₁ hx₁ x₂ hx₂ heq => by
    have := congr_arg norm heq
    rwa [hnorm_γ p x₁ hx₁.1, hnorm_γ p x₂ hx₂.1] at this
  have hdisj : Pairwise fun p₁ p₂ : Bool × Fin n =>
      Disjoint (γ p₁ '' Ioo 0 L) (γ p₂ '' Ioo 0 L) := by
    intro p₁ p₂ hne; rw [Set.disjoint_left]
    rintro w ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, h2⟩
    have hx_eq : x₁ = x₂ := Eq.symm (by
      simpa [hnorm_γ p₁ x₁ hx₁.1.le, hnorm_γ p₂ x₂ hx₂.1.le] using congr_arg norm h2)
    subst hx_eq
    have hα_pos : 0 < α x₁ := by
      have hx1_pos : 0 < x₁ := hx₁.1
      dsimp [α]; rw [← Real.arcsin_zero]
      exact Real.arcsin_lt_arcsin (by norm_num) (by positivity) (by linarith [(harg_bd x₁ (Ioo_subset_Icc_self hx₁)).2])
    have hα_le : α x₁ ≤ Real.pi / 6 := by
      have h12 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := Real.arcsin_eq_of_sin_eq
        (by simp [Real.sin_pi_div_six]) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hle : Real.arcsin (σ * x₁ ^ n / 2) ≤ Real.arcsin (1 / 2 : ℝ) :=
        Real.arcsin_le_arcsin (harg_bd x₁ (Ioo_subset_Icc_self hx₁)).2
      exact hle.trans_eq h12
    have hev1 := hγ_eval p₁ x₁ (Ioo_subset_Icc_self hx₁)
    have hev2 := hγ_eval p₂ x₁ (Ioo_subset_Icc_self hx₁)
    rw [h2] at hev2
    have hψ_mem : ∀ b : Bool, (if b then -(2 * α x₁) else 2 * α x₁) ∈ Ioo (-Real.pi) Real.pi := by
      intro b; cases b <;> simp <;> constructor <;> linarith [Real.pi_pos]
    have hψ_eq : (if p₁.1 then -(2 * α x₁) else 2 * α x₁) = (if p₂.1 then -(2 * α x₁) else 2 * α x₁) :=
      circleZ1_injOn_Ioo (c := -Real.pi) hσ_pos
        ⟨(hψ_mem p₁.1).1, by linarith [(hψ_mem p₁.1).2]⟩
        ⟨(hψ_mem p₂.1).1, by linarith [(hψ_mem p₂.1).2]⟩
        (hev1.symm.trans hev2)
    have hb_eq : p₁.1 = p₂.1 := by
      cases h1 : p₁.1 <;> cases h2b : p₂.1 <;> simp [h1, h2b] at hψ_eq ⊢ <;> linarith
    cases p₁ with | mk b₁ k₁ =>
    cases p₂ with | mk b₂ k₂ =>
    dsimp at hb_eq; subst hb_eq
    have hx_c0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₁.1.ne'
    have hexp_eq : Complex.exp ((φ b₁ k₁ x₁ : ℂ) * Complex.I) =
        Complex.exp ((φ b₁ k₂ x₁ : ℂ) * Complex.I) := mul_left_cancel₀ hx_c0 h2.symm
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨m, hm⟩ := hexp_eq
    have hdiff : φ b₁ k₁ x₁ - φ b₁ k₂ x₁ = (m : ℝ) * (2 * Real.pi) := by
      let rhs : ℝ := (m : ℝ) * (2 * Real.pi)
      have hI : ((φ b₁ k₁ x₁ - φ b₁ k₂ x₁ : ℝ) : ℂ) * Complex.I = (rhs : ℂ) * Complex.I := by
        dsimp [rhs]; push_cast; linear_combination hm
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hI)
    have hk_eq : ((k₁ : ℝ) - (k₂ : ℝ)) = (m : ℝ) * (n : ℝ) := by
      dsimp [φ] at hdiff
      have h1 : 2 * ((k₁ : ℝ) - (k₂ : ℝ)) * Real.pi / (n : ℝ) = (m : ℝ) * (2 * Real.pi) := by
        rw [← hdiff]; ring
      field_simp [hn_pos.ne', Real.pi_ne_zero] at h1 ⊢
      linarith
    have hm_bd : |(m : ℝ)| < 1 := by
      have hdiff_k : |(k₁ : ℝ) - (k₂ : ℝ)| < (n : ℝ) := by
        rw [abs_lt]; constructor <;>
          linarith [show (0 : ℝ) ≤ k₁ by positivity, show (0 : ℝ) ≤ k₂ by positivity,
            show (k₁ : ℝ) < n from by exact_mod_cast k₁.isLt,
            show (k₂ : ℝ) < n from by exact_mod_cast k₂.isLt]
      rw [hk_eq, abs_mul, abs_of_pos hn_pos] at hdiff_k
      exact lt_of_mul_lt_mul_right (by linarith : |(m : ℝ)| * (n : ℝ) < 1 * (n : ℝ)) hn_pos.le
    have hm0 : m = 0 := by
      have h1 : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp hm_bd).1
      have h2 : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hm_bd).2
      omega
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hk_eq
    have : k₁ = k₂ := Fin.ext (Nat.cast_injective hk_eq)
    subst this; exact hne rfl
  have hsub1 : (⋃ p : Bool × Fin n, γ p '' Ioo 0 L) ⊆ L_X_int := by
    rintro w ⟨_, ⟨p, rfl⟩, x, hx, rfl⟩
    refine ⟨if p.1 then -(2 * α x) else 2 * α x, ?_, (hγ_eval p x (Ioo_subset_Icc_self hx)).symm⟩
    have hα_pos : 0 < α x := by
      have hx_pos : 0 < x := hx.1
      dsimp [α]; rw [← Real.arcsin_zero]
      exact Real.arcsin_lt_arcsin (by norm_num) (by positivity) (by linarith [(harg_bd x (Ioo_subset_Icc_self hx)).2])
    have hα_lt : 2 * α x < ψ₀ := by
      have hx_pos : 0 < x := hx.1
      dsimp [α, ψ₀]; rw [mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
      exact Real.arcsin_lt_arcsin (by linarith [show 0 ≤ σ * x ^ n / 2 by positivity])
        (by have := pow_lt_pow_left₀ hx.2 hx.1.le (by omega : n ≠ 0); rw [hLn] at this; gcongr)
        (by linarith [hσR])
    cases p.1 <;> simp <;> constructor <;> linarith
  have hfac_one : (X ^ n - 1 : ℂ[X]) =
      ∏ k : Fin n, (X - C (Complex.exp (((2 * (k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I))) := by
    let p₁ : ℂ[X] := X ^ n - 1
    have hp₁_mon : p₁.Monic := monic_X_pow_sub_C 1 (by omega)
    have hp₁_deg : p₁.natDegree = n := natDegree_X_pow_sub_C
    have hp₁_sp : p₁.Splits := IsAlgClosed.splits p₁
    have hp₁_card : p₁.roots.card = n := by rw [← hp₁_deg]; exact hp₁_sp.natDegree_eq_card_roots.symm
    let ω : Fin n → ℂ := fun k => Complex.exp (((2 * (k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)
    have hω_inj : Function.Injective ω := by
      intro k₁ k₂ heq
      have harg : ∀ k : Fin n, 2 * (k : ℝ) * Real.pi / (n : ℝ) ∈
          Ioo (-Real.pi / (n : ℝ)) (-Real.pi / (n : ℝ) + 2 * Real.pi) := fun k => by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hkn : (k : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (Nat.le_sub_one_of_lt k.isLt)
        constructor
        · have : -Real.pi / (n : ℝ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hn_pos
          have : 0 ≤ 2 * (k : ℝ) * Real.pi / (n : ℝ) := by positivity
          linarith
        · have h1 : 2 * (k : ℝ) * Real.pi / (n : ℝ) ≤ (2 * ((n : ℝ) - 1) * Real.pi) / (n : ℝ) := by gcongr
          have h2 : (2 * ((n : ℝ) - 1) * Real.pi) / (n : ℝ) < -Real.pi / (n : ℝ) + 2 * Real.pi := by
            field_simp [hn_pos.ne']; linarith [Real.pi_pos]
          linarith
      have heq_a := exp_ofReal_mul_I_injOn_Ioo (harg k₁) (harg k₂) heq
      have heq_k : (k₁ : ℝ) = (k₂ : ℝ) := by
        field_simp [hn_pos.ne', Real.pi_ne_zero] at heq_a; linarith
      exact Fin.ext (Nat.cast_injective heq_k)
    have hω_pow : ∀ k : Fin n, ω k ^ n = 1 := fun k => by
      dsimp [ω]; rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (((2 * (k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hn_c0]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    let S_rt : Finset ℂ := Finset.univ.map ⟨ω, hω_inj⟩
    have hS_card : S_rt.card = n := by simp [S_rt]
    have hS_sub : S_rt.val ≤ p₁.roots := by
      rw [Multiset.le_iff_count]; intro z
      by_cases hz : z ∈ S_rt
      · simp only [S_rt, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hz
        obtain ⟨k, rfl⟩ := hz
        have hmem : ω k ∈ p₁.roots := (mem_roots hp₁_mon.ne_zero).mpr (by simp [p₁, hω_pow k])
        have hcnt1 : S_rt.val.count (ω k) = 1 := Multiset.count_eq_one_of_mem S_rt.nodup (by simp [S_rt])
        have hcnt2 : 1 ≤ p₁.roots.count (ω k) := Multiset.count_pos.mpr hmem
        omega
      · have hcnt0 : S_rt.val.count z = 0 := Multiset.count_eq_zero.mpr hz; omega
    have hroots_eq : p₁.roots = S_rt.val := by
      symm; exact Multiset.eq_of_le_of_card_le hS_sub (by simp [hp₁_card, hS_card])
    change p₁ = _
    rw [hp₁_sp.eq_prod_roots_of_monic hp₁_mon, hroots_eq]
    simp only [S_rt, Finset.map_val, Multiset.map_map, Function.comp_def]
    rfl
  have hsub2 : L_X_int ⊆ {0} ∪ ⋃ p : Bool × Fin n, γ p '' Ioo 0 L := by
    intro w ⟨ψ, hψ, hq⟩
    have hsolve_nz : ∀ b : Bool, ∀ s_pos ∈ Ioo (0 : ℝ) (ψ₀ / 2),
        (if b then -(2 * s_pos) else 2 * s_pos) = ψ →
        w ∈ ⋃ p : Bool × Fin n, γ p '' Ioo 0 L := by
      intro b s_pos hs_pos hψ_eq
      let x : ℝ := (2 * Real.sin s_pos / σ) ^ (1 / (n : ℝ))
      have hs2 : s_pos < Real.arcsin (σ * R / 2) := by
        have := hs_pos.2; dsimp [ψ₀] at this; linarith
      have hsin_pos : 0 < Real.sin s_pos := Real.sin_pos_of_pos_of_lt_pi hs_pos.1 (by
        have : Real.arcsin (σ * R / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
        linarith [Real.pi_pos, hs2])
      have hsin_lt : Real.sin s_pos < σ * R / 2 := by
        have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, hs_pos.1])
          (Real.arcsin_le_pi_div_two _) hs2
        have hσ_le : σ * R ≤ 1 := hσR
        rwa [Real.sin_arcsin (by linarith [show 0 ≤ σ * R / 2 by positivity]) (by linarith [hσ_le])] at hlt
      have hx_mem : x ∈ Ioo 0 L := ⟨Real.rpow_pos_of_pos (by positivity) _,
        Real.rpow_lt_rpow (by positivity) (by rw [div_lt_iff₀ hσ_pos]; linarith) (by positivity)⟩
      have hxn : x ^ n = 2 * Real.sin s_pos / σ := by
        dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      have hα_x : α x = s_pos := by
        dsimp [α]; rw [hxn]
        have : σ * (2 * Real.sin s_pos / σ) / 2 = Real.sin s_pos := by field_simp [hσ_pos.ne']
        rw [this]
        have hs_le : s_pos ≤ Real.pi / 2 := by
          dsimp [ψ₀] at hs_pos; exact hs_pos.2.le.trans (by linarith [Real.arcsin_le_pi_div_two (σ * R / 2)])
        exact Real.arcsin_sin (by linarith [Real.pi_pos, hs_pos.1]) hs_le
      let g0 := γ (b, ⟨0, by omega⟩) x
      have hg0_ne : g0 ≠ 0 := fun h0 => by
        have := hnorm_γ (b, ⟨0, by omega⟩) x hx_mem.1.le
        change ‖g0‖ = x at this; rw [h0, norm_zero] at this; linarith [hx_mem.1]
      have hev0 := hγ_eval (b, ⟨0, by omega⟩) x (Ioo_subset_Icc_self hx_mem)
      rw [hα_x, hψ_eq] at hev0
      have hratio_pow : (w / g0) ^ n = 1 := by
        have heq_pow : g0 ^ n = w ^ n := by
          apply mul_left_cancel₀ (Complex.exp_ne_zero ((t : ℂ) * Complex.I))
          exact hev0.trans hq
        rw [div_pow, ← heq_pow, div_self (pow_ne_zero n hg0_ne)]
      have heval0 : (X ^ n - 1 : ℂ[X]).eval (w / g0) = 0 := by simp [hratio_pow]
      rw [hfac_one, eval_prod, Finset.prod_eq_zero_iff] at heval0
      obtain ⟨k, _, hk⟩ := heval0
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
      have hw_eq : w = γ (b, k) x := by
        have hratio : w = g0 * Complex.exp (((2 * (k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          rw [← hk, mul_div_cancel₀ _ hg0_ne]
        rw [hratio]; dsimp [g0, γ, φ]; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      exact mem_iUnion.mpr ⟨(b, k), x, hx_mem, hw_eq.symm⟩
    rcases lt_trichotomy ψ 0 with hneg | rfl | hpos
    · exact Or.inr (hsolve_nz true (-ψ / 2) ⟨by linarith, by linarith [hψ.1]⟩ (by simp; ring))
    · left
      have h0 : circleZ1 σ 0 = 0 := by simp [circleZ1]
      rw [h0, eq_comm, mul_eq_zero] at hq
      rcases hq with he0 | hw0
      · exact False.elim (Complex.exp_ne_zero _ he0)
      · exact (pow_eq_zero_iff (by omega)).mp hw0
    · exact Or.inr (hsolve_nz false (ψ / 2) ⟨by linarith, by linarith [hψ.2]⟩ (by simp; ring))
  have hmeas_arm : ∀ p : Bool × Fin n, MeasurableSet (γ p '' Ioo 0 L) := by
    intro p
    have hcont : ContinuousOn (γ p) (Icc 0 L) := fun x _ =>
      ((Complex.continuous_ofReal.continuousAt).mul
        (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
          (by
            have hpow : ContinuousAt (fun u : ℝ => σ * u ^ n / 2) x :=
              (continuousAt_const.mul (continuousAt_id.pow n)).div_const 2
            have hα : ContinuousAt α x := Real.continuous_arcsin.continuousAt.comp hpow
            have hφ : ContinuousAt (φ p.1 p.2) x := by
              change ContinuousAt (fun u => (-t + (if p.1 then Real.pi / 2 - α u else -(Real.pi / 2) + α u) +
                2 * (p.2 : ℝ) * Real.pi) / (n : ℝ)) x
              refine ((continuousAt_const.add ?_).add continuousAt_const).div_const (n : ℝ)
              cases hb : p.1 <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true]
              · exact continuousAt_const.add hα
              · exact continuousAt_const.sub hα
            exact hφ)).mul continuousAt_const))).continuousWithinAt
    have hkc : IsCompact (γ p '' Icc 0 L) := isCompact_Icc.image_of_continuousOn hcont
    have hset : γ p '' Ioo 0 L = (γ p '' Icc 0 L) \ {γ p 0, γ p L} := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hγ_injOn p (Ioo_subset_Icc_self hx) (left_mem_Icc.mpr hL_pos.le) h1; linarith [hx.1]
        · have := hγ_injOn p (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hL_pos.le) h2; linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩; refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]; exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have harm_meas : ∀ p : Bool × Fin n,
      μH[1] (γ p '' Ioo 0 L) = ENNReal.ofReal (∫ x in 0..L, 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) := by
    intro p
    have hdiff : γ p '' Icc 0 L ⊆ γ p '' Ioo 0 L ∪ {γ p 0, γ p L} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hIoo_Icc : μH[1] (γ p '' Ioo 0 L) = μH[1] (γ p '' Icc 0 L) := by
      refine le_antisymm (measure_mono (image_mono Ioo_subset_Icc_self)) ?_
      calc μH[1] (γ p '' Icc 0 L) ≤ μH[1] (γ p '' Ioo 0 L ∪ {γ p 0, γ p L}) := measure_mono hdiff
        _ ≤ μH[1] (γ p '' Ioo 0 L) + μH[1] {γ p 0, γ p L} := measure_union_le _ _
        _ = μH[1] (γ p '' Ioo 0 L) := by
            rw [hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _), add_zero]
    rw [hIoo_Icc]
    have hlen := hausdorffMeasure_one_image_Icc_eq_integral hL_pos.le (hγ_injOn p) (hγ_der p) (hγ'_cont p)
    rw [hlen]; congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hL_pos.le] at hx
    exact hγ'_norm p x hx
  have hmeas_eq : μH[1] L_X_int = μH[1] (⋃ p : Bool × Fin n, γ p '' Ioo 0 L) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    calc μH[1] L_X_int ≤ μH[1] ({0} ∪ ⋃ p : Bool × Fin n, γ p '' Ioo 0 L) := measure_mono hsub2
      _ ≤ μH[1] {0} + μH[1] (⋃ p : Bool × Fin n, γ p '' Ioo 0 L) := measure_union_le _ _
      _ = _ := by rw [hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton 0), zero_add]
  have hbi := measure_biUnion_finset (μ := (μH[1] : Measure ℂ)) (s := (Finset.univ : Finset (Bool × Fin n)))
    (fun p₁ _ p₂ _ hne => hdisj hne) (fun p _ => hmeas_arm p)
  rw [show (⋃ p ∈ (Finset.univ : Finset (Bool × Fin n)), γ p '' Ioo 0 L) =
      ⋃ p : Bool × Fin n, γ p '' Ioo 0 L by simp] at hbi
  rw [hmeas_eq, hbi]
  simp_rw [harm_meas, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  have hint_nn : 0 ≤ ∫ x in 0..L, 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) :=
    intervalIntegral.integral_nonneg hL_pos.le fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
  refine ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hint_nn, Nat.cast_mul, Nat.cast_ofNat]
  have hcont_inv : ContinuousOn (fun x : ℝ => 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) (Icc 0 L) := by
    intro x hx
    have hxm := harg_bd x hx
    have hden_pos : 0 < 1 - (σ * x ^ n / 2) ^ 2 := by nlinarith [hxm.1, hxm.2]
    have hp : ContinuousAt (fun u : ℝ => σ * u ^ n / 2) x :=
      (continuousAt_const.mul (continuousAt_id.pow n)).div_const 2
    have hs : ContinuousAt (fun u : ℝ => Real.sqrt (1 - (σ * u ^ n / 2) ^ 2)) x :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hp.pow 2))
    exact ((continuousAt_const).div hs (Real.sqrt_pos.mpr hden_pos).ne').continuousWithinAt
  have hint_i1 : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) volume 0 L :=
    hcont_inv.intervalIntegrable_of_Icc hL_pos.le
  have hint_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 L := intervalIntegrable_const
  have hpt_bd : ∀ x ∈ Icc 0 L, |1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) - 1| ≤ (σ * R) ^ 2 / 2 := by
    intro x hx
    have hxm := harg_bd x hx
    have hxn : x ^ n ≤ R := by rw [← hLn]; exact pow_le_pow_left₀ hx.1 hx.2 n
    have hσR1 : σ * R ≤ 1 := hσR
    have hu_le : σ * x ^ n / 2 ≤ σ * R / 2 := by nlinarith [hσ_pos]
    have hu_sq : (σ * x ^ n / 2) ^ 2 ≤ (σ * R / 2) ^ 2 :=
      pow_le_pow_left₀ hxm.1 hu_le 2
    have hden_lo : 1 - (σ * R / 2) ^ 2 ≤ 1 - (σ * x ^ n / 2) ^ 2 := by linarith
    have hden_pos1 : 0 < 1 - (σ * R / 2) ^ 2 := by nlinarith [hσR1, mul_nonneg hσ_pos.le hR_pos.le]
    have hden_le1 : 1 - (σ * x ^ n / 2) ^ 2 ≤ 1 := by nlinarith [hxm.1]
    have hsq_le1 : Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hden_le1
    have hsq_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) := by
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ 1 - (σ * x ^ n / 2) ^ 2 := by nlinarith [hxm.1, hxm.2]
      exact (Real.le_sqrt_of_sq_le h1)
    have hinv_ge1 : 1 ≤ 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) :=
      (one_le_div (lt_of_lt_of_le (by norm_num) hsq_ge_half)).mpr hsq_le1
    rw [abs_of_nonneg (sub_nonneg.mpr hinv_ge1)]
    have hsqrt_ge_rad : 1 - (σ * R / 2) ^ 2 ≤ Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) := by
      have h1 : (1 - (σ * R / 2) ^ 2) ^ 2 ≤ 1 - (σ * R / 2) ^ 2 := by nlinarith [hden_pos1, hσR1, mul_nonneg hσ_pos.le hR_pos.le]
      exact Real.le_sqrt_of_sq_le (h1.trans hden_lo)
    have hdiff_frac : 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) - 1 =
        (1 - Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) :=
      div_sub_one (lt_of_lt_of_le (by norm_num) hsq_ge_half).ne'
    rw [hdiff_frac]
    calc (1 - Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)
        ≤ (σ * R / 2) ^ 2 / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith [hsqrt_ge_rad]) (by norm_num) hsq_ge_half
      _ = (σ * R) ^ 2 / 2 := by ring
  have hI_diff : |(∫ x in 0..L, 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) - L| ≤
      L * ((σ * R) ^ 2 / 2) := by
    have hL_eq : L = ∫ _x in 0..L, (1 : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [show (∫ x in 0..L, 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) - L =
      ∫ x in 0..L, (1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) - 1) by
        rw [intervalIntegral.integral_sub hint_i1 hint_const, ← hL_eq]]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2) - 1)
      (C := (σ * R) ^ 2 / 2) (a := 0) (b := L) fun x hx => by
        rw [uIoc_of_le hL_pos.le] at hx
        simpa [Real.norm_eq_abs] using hpt_bd x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL_pos] at hbd
    linarith [hbd]
  change |(2 * (n : ℝ) * ∫ x in 0..L, 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) - 2 * (n : ℝ) * L| ≤ _
  calc |(2 * (n : ℝ) * ∫ x in 0..L, 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) - 2 * (n : ℝ) * L|
      = (2 * (n : ℝ)) * |(∫ x in 0..L, 1 / Real.sqrt (1 - (σ * x ^ n / 2) ^ 2)) - L| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    _ ≤ (2 * (n : ℝ)) * (L * ((σ * R) ^ 2 / 2)) := by gcongr
    _ = (n : ℝ) * R ^ (1 / (n : ℝ)) * (σ * R) ^ 2 := by dsimp [L]; ring

lemma one_sub_cos_le_sq (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 := by
  have hsym : ∀ y : ℝ, 0 ≤ y → |1 - Real.cos y| ≤ y ^ 2 := by
    intro y hy
    have hf_der : ∀ u ∈ Icc 0 y, HasDerivAt (fun v : ℝ => 1 - Real.cos v) (Real.sin u) u := fun u _ => by
      have h := (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)
      exact h.congr_deriv (by ring)
    have hf_bd : ∀ u ∈ Ico 0 y, ‖Real.sin u‖ ≤ y := fun u hu => by
      rw [Real.norm_eq_abs]; exact (Real.abs_sin_le_abs).trans (by rw [abs_of_nonneg hu.1]; exact hu.2.le)
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hf_der u hu).hasDerivWithinAt) hf_bd y ⟨hy, le_rfl⟩
    simpa [Real.norm_eq_abs, sq] using hmvt
  rcases le_or_gt 0 x with hx | hx
  · exact hsym x hx
  · have h := hsym (-x) (by linarith)
    rwa [Real.cos_neg, neg_sq] at h

lemma abs_sub_sin_le_cube (x : ℝ) : |x - Real.sin x| ≤ |x| ^ 3 := by
  have hsym : ∀ y : ℝ, 0 ≤ y → |y - Real.sin y| ≤ y ^ 3 := by
    intro y hy
    have hf_der : ∀ u ∈ Icc 0 y, HasDerivAt (fun v : ℝ => v - Real.sin v) (1 - Real.cos u) u := fun u _ =>
      (hasDerivAt_id u).sub (Real.hasDerivAt_sin u)
    have hf_bd : ∀ u ∈ Ico 0 y, ‖1 - Real.cos u‖ ≤ y ^ 2 := fun u hu => by
      rw [Real.norm_eq_abs]
      exact (one_sub_cos_le_sq u).trans (pow_le_pow_left₀ hu.1 hu.2.le 2)
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hf_der u hu).hasDerivWithinAt) hf_bd y ⟨hy, le_rfl⟩
    simpa [Real.norm_eq_abs, pow_succ] using hmvt
  rcases le_or_gt 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using hsym x hx
  · have h := hsym (-x) (by linarith)
    rw [Real.sin_neg, show -x - -Real.sin x = -(x - Real.sin x) by ring, abs_neg,
      ← abs_of_neg hx] at h
    exact h

lemma norm_cexp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hre : (Complex.exp ((x : ℂ) * Complex.I) - 1).re = Real.cos x - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((x : ℂ) * Complex.I) - 1).im = Real.sin x := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hsym : ∀ y : ℝ, 0 ≤ y → ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ ≤ y := by
    intro y hy
    have hf_der : ∀ u ∈ Icc 0 y, HasDerivAt (fun v : ℝ => Complex.exp ((v : ℂ) * Complex.I))
        (Complex.exp ((u : ℂ) * Complex.I) * Complex.I) u := fun u _ => exp_ofReal_mul_I_hasDerivAt u
    have hf_bd : ∀ u ∈ Ico 0 y, ‖Complex.exp ((u : ℂ) * Complex.I) * Complex.I‖ ≤ 1 := fun u _ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hf_der u hu).hasDerivWithinAt) hf_bd y ⟨hy, le_rfl⟩
    simpa [Complex.exp_zero, sub_zero, one_mul] using hmvt
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hsym x hx
  · have h := hsym (-x) (by linarith)
    have hconj : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = ‖Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - 1‖ := by
      have : starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I) - 1) =
          Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - 1 := by
        rw [map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      rw [← this, Complex.norm_conj]
    rwa [hconj, abs_of_neg hx]

lemma circle_u_bounds {r R : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) (hσR : (1 - r ^ 2) * R ≤ 1) :
    let σ : ℝ := 1 - r ^ 2
    let u₀ : ℝ := 2 * Real.arcsin (σ * R / 2) / σ
    R ≤ u₀ ∧ u₀ ≤ 2 * R ∧ u₀ - R ≤ 2 * σ ^ 2 * R ^ 3 ∧
    (∀ u ∈ Icc (-2 * R - 1) (2 * R + 1),
      ‖circleZ2 r σ (σ * u) - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ ≤
        (1 - r) / 2 + σ * (2 * R + 1) ^ 2 + σ ^ 2 * (2 * R + 1) ^ 3 ∧
      ‖circleZDeriv σ (σ * u) * (σ : ℂ) - (-Complex.I)‖ ≤ σ * (2 * R + 1)) := by
  intro σ u₀
  have hσ_pos : 0 < σ := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  have hσ_c0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hσ_le : σ * R ≤ 1 := hσR
  have harg_mem : σ * R / 2 ∈ Ioc (0 : ℝ) (1 / 2 : ℝ) := ⟨by positivity, by linarith [hσ_le]⟩
  have hα_pos : 0 < Real.arcsin (σ * R / 2) := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) harg_mem.1 (by linarith [harg_mem.2])
  have hα_le : Real.arcsin (σ * R / 2) ≤ Real.pi / 6 := by
    have h12 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := Real.arcsin_eq_of_sin_eq
      (by simp [Real.sin_pi_div_six]) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact (Real.arcsin_le_arcsin harg_mem.2).trans_eq h12
  have hu_eq : σ * u₀ / 2 = Real.arcsin (σ * R / 2) := by
    dsimp [u₀]; field_simp [hσ_pos.ne']
  have hsin_eq : Real.sin (σ * u₀ / 2) = σ * R / 2 := by
    rw [hu_eq]; exact Real.sin_arcsin (by linarith [harg_mem.1]) (by linarith [harg_mem.2])
  have hR_le : R ≤ u₀ := by
    have hle := Real.sin_le (x := σ * u₀ / 2) (by rw [hu_eq]; exact hα_pos.le)
    rw [hsin_eq] at hle
    have h1 : σ * R ≤ σ * u₀ := by linarith
    exact le_of_mul_le_mul_left h1 hσ_pos
  have hu_le : u₀ ≤ 2 * R := by
    have hj := Real.mul_le_sin (show 0 ≤ Real.arcsin (σ * R / 2) by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_arcsin (by linarith [harg_mem.1]) (by linarith [harg_mem.2])] at hj
    have hα_bd : Real.arcsin (σ * R / 2) ≤ (Real.pi / 2) * (σ * R / 2) := by
      calc Real.arcsin (σ * R / 2) = (Real.pi / 2) * ((2 / Real.pi) * Real.arcsin (σ * R / 2)) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ (Real.pi / 2) * (σ * R / 2) := mul_le_mul_of_nonneg_left hj (by positivity)
    have hpi_le : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have hα_bd2 : Real.arcsin (σ * R / 2) ≤ 2 * (σ * R / 2) :=
      hα_bd.trans (mul_le_mul_of_nonneg_right hpi_le (by positivity))
    dsimp [u₀]; rw [div_le_iff₀ hσ_pos]; linarith
  have hu_diff : u₀ - R ≤ 2 * σ ^ 2 * R ^ 3 := by
    have hsin_sub := abs_sub_sin_le_cube (σ * u₀ / 2)
    rw [hsin_eq] at hsin_sub
    have h1 : σ * u₀ / 2 - σ * R / 2 ≤ |σ * u₀ / 2| ^ 3 := (abs_le.mp hsin_sub).2
    have h2 : |σ * u₀ / 2| ^ 3 ≤ σ ^ 3 * R ^ 3 := by
      rw [abs_of_nonneg (by linarith)]
      have : σ * u₀ / 2 ≤ σ * R := by nlinarith
      calc (σ * u₀ / 2) ^ 3 ≤ (σ * R) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = σ ^ 3 * R ^ 3 := mul_pow _ _ _
    have h3 : σ * (u₀ - R) ≤ 2 * σ ^ 3 * R ^ 3 := by linarith
    have h4 : u₀ - R ≤ 2 * σ ^ 2 * R ^ 3 := by
      have : σ * (u₀ - R) ≤ σ * (2 * σ ^ 2 * R ^ 3) := by linarith [show σ * (2 * σ ^ 2 * R ^ 3) = 2 * σ ^ 3 * R ^ 3 by ring]
      exact le_of_mul_le_mul_left this hσ_pos
    exact h4
  refine ⟨hR_le, hu_le, hu_diff, fun u hu => ?_⟩
  have hu_abs : |u| ≤ 2 * R + 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hZ2_eq : circleZ2 r σ (σ * u) - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I) =
      (-(1 - r) / (2 * (1 + r)) + (1 - Real.cos (σ * u)) / σ : ℝ) +
      ((σ * u - Real.sin (σ * u)) / σ : ℝ) * Complex.I := by
    dsimp only [circleZ2]
    rw [Complex.exp_ofReal_mul_I]
    generalize Real.cos (σ * u) = c_u
    generalize Real.sin (σ * u) = s_u
    have hr1 : (1 + r : ℝ) ≠ 0 := ne_of_gt (by linarith [hr.1])
    have hre1 : (r - c_u) / σ - (-1 / 2) = -(1 - r) / (2 * (1 + r)) + (1 - c_u) / σ := by
      have hσ_eq : σ = (1 - r) * (1 + r) := by dsimp [σ]; ring
      have h1r : 1 - r ≠ 0 := ne_of_gt (by linarith [hr.2])
      rw [hσ_eq]; field_simp [h1r, hr1]; ring
    have him1 : (-s_u) / σ - (-u) = (σ * u - s_u) / σ := by
      field_simp [hσ_pos.ne']; ring
    rw [← hre1, ← him1]
    have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    push_cast
    field_simp [hσ_c]
    ring
  refine ⟨?_, ?_⟩
  · rw [hZ2_eq]
    calc ‖((-(1 - r) / (2 * (1 + r)) + (1 - Real.cos (σ * u)) / σ : ℝ) : ℂ) +
          ((σ * u - Real.sin (σ * u)) / σ : ℝ) * Complex.I‖
        ≤ ‖((-(1 - r) / (2 * (1 + r)) + (1 - Real.cos (σ * u)) / σ : ℝ) : ℂ)‖ +
          ‖((σ * u - Real.sin (σ * u)) / σ : ℝ) * Complex.I‖ := norm_add_le _ _
      _ = |-(1 - r) / (2 * (1 + r)) + (1 - Real.cos (σ * u)) / σ| +
          |(σ * u - Real.sin (σ * u)) / σ| := by
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
      _ ≤ (|-(1 - r) / (2 * (1 + r))| + |(1 - Real.cos (σ * u)) / σ|) + |(σ * u - Real.sin (σ * u)) / σ| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (1 - r) / 2 + σ * (2 * R + 1) ^ 2 + σ ^ 2 * (2 * R + 1) ^ 3 := by
          have h1 : |-(1 - r) / (2 * (1 + r))| ≤ (1 - r) / 2 := by
            rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (by linarith [hr.2]) (by linarith [hr.1]))]
            exact div_le_div_of_nonneg_left (by linarith [hr.2]) (by norm_num) (by linarith [hr.1])
          have h2 : |(1 - Real.cos (σ * u)) / σ| ≤ σ * (2 * R + 1) ^ 2 := by
            rw [abs_div, abs_of_pos hσ_pos]
            calc |1 - Real.cos (σ * u)| / σ ≤ (σ * u) ^ 2 / σ :=
                  div_le_div_of_nonneg_right (one_sub_cos_le_sq _) hσ_pos.le
              _ = σ * u ^ 2 := by field_simp [hσ_pos.ne']
              _ ≤ σ * (2 * R + 1) ^ 2 := by
                  have : u ^ 2 ≤ (2 * R + 1) ^ 2 := by
                    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
                  gcongr
          have h3 : |(σ * u - Real.sin (σ * u)) / σ| ≤ σ ^ 2 * (2 * R + 1) ^ 3 := by
            rw [abs_div, abs_of_pos hσ_pos]
            calc |σ * u - Real.sin (σ * u)| / σ ≤ |σ * u| ^ 3 / σ :=
                  div_le_div_of_nonneg_right (abs_sub_sin_le_cube _) hσ_pos.le
              _ = σ ^ 2 * |u| ^ 3 := by
                  rw [abs_mul, abs_of_pos hσ_pos, mul_pow]; field_simp [hσ_pos.ne']
              _ ≤ σ ^ 2 * (2 * R + 1) ^ 3 := by gcongr
          linarith
  · have hder_eq : circleZDeriv σ (σ * u) * (σ : ℂ) - (-Complex.I) =
        (-Complex.I) * (Complex.exp (((σ * u : ℝ) : ℂ) * Complex.I) - 1) := by
      dsimp [circleZDeriv]; field_simp [hσ_c0]; ring
    rw [hder_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_cexp_ofReal_mul_I_sub_one_le (σ * u)).trans (by
      rw [abs_mul, abs_of_pos hσ_pos]; exact mul_le_mul_of_nonneg_left hu_abs hσ_pos.le)

set_option maxHeartbeats 800000 in
lemma contraction_cell_integral_bound {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {Q_F : ℂ[X]}
    (hQ_Fm : Q_F.Monic) (hQ_Fd : Q_F.natDegree = n)
    {a_c b_c : ℝ} (hac_bc : a_c ≤ b_c)
    {z_inf : Fin n → ℝ → ℂ} (hz_cont : ∀ k, ContinuousOn (z_inf k) (Icc a_c b_c))
    (hz_eval : ∀ k, ∀ u ∈ Icc a_c b_c,
      Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval (z_inf k u) = (-1 / 2 : ℂ) - (u : ℂ) * Complex.I)
    (hz_der : ∀ k, ∀ u ∈ Icc a_c b_c, Q_F.derivative.eval (z_inf k u) ≠ 0)
    (hz_inj : ∀ u ∈ Icc a_c b_c, Function.Injective (fun k => z_inf k u)) :
    ∃ (M_z c₀ δ₀ L_lip : ℝ), 1 ≤ M_z ∧ 0 < c₀ ∧ 0 < δ₀ ∧ 0 ≤ L_lip ∧
      ∀ {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n) {γ γ' : ℝ → ℂ}
        {η_Q η_Q' η_γ η_d : ℝ}, 0 ≤ η_Q → 0 ≤ η_Q' → 0 ≤ η_γ → 0 ≤ η_d →
        η_Q + η_γ ≤ c₀ * δ₀ / 4 → η_Q' ≤ c₀ / 4 →
        (∀ w ∈ Metric.closedBall (0 : ℂ) (M_z + 1),
          ‖Q.eval w - Q_F.eval w‖ ≤ η_Q ∧ ‖Q.derivative.eval w - Q_F.derivative.eval w‖ ≤ η_Q') →
        (∀ u ∈ Icc a_c b_c, ‖γ u - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ ≤ η_γ ∧
          ‖γ' u - (-Complex.I)‖ ≤ η_d) →
        (∀ u ∈ Icc a_c b_c, ∀ x : ℂ, Q.derivative.IsRoot x →
          Complex.exp ((t : ℂ) * Complex.I) * Q.eval x ≠ γ u) ∧
        (IntervalIntegrable (fun u => ((Q - C (Complex.exp (-(t : ℂ) * Complex.I) * γ u)).roots.map
          (fun w : ℂ => ‖γ' u‖ / ‖Q.derivative.eval w‖)).sum) volume a_c b_c →
         |(∫ u in a_c..b_c, ((Q - C (Complex.exp (-(t : ℂ) * Complex.I) * γ u)).roots.map
            (fun w : ℂ => ‖γ' u‖ / ‖Q.derivative.eval w‖)).sum) -
          (∫ u in a_c..b_c, ∑ k : Fin n, (1 : ℝ) / ‖Q_F.derivative.eval (z_inf k u)‖)| ≤
            (b_c - a_c) * (n : ℝ) * (η_d / (c₀ / 2) +
              (η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) / (c₀ * (c₀ / 2)))) := by
  have hn1 : 1 ≤ n := by omega
  have hIcc_ne : (Icc a_c b_c).Nonempty := ⟨a_c, left_mem_Icc.mpr hac_bc⟩
  have hmin_der : ∀ k : Fin n, ∃ u_k ∈ Icc a_c b_c,
      IsMinOn (fun u => ‖Q_F.derivative.eval (z_inf k u)‖) (Icc a_c b_c) u_k := fun k =>
    isCompact_Icc.exists_isMinOn hIcc_ne
      (((poly_eval_continuous Q_F.derivative).norm).comp_continuousOn (hz_cont k))
  let c₀ : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    fun k => ‖Q_F.derivative.eval (z_inf k (hmin_der k).choose)‖
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun k _ =>
    norm_pos_iff.mpr (hz_der k _ (hmin_der k).choose_spec.1)
  have hc₀_le : ∀ k : Fin n, ∀ u ∈ Icc a_c b_c, c₀ ≤ ‖Q_F.derivative.eval (z_inf k u)‖ := fun k u hu =>
    (Finset.inf'_le _ (Finset.mem_univ k)).trans ((hmin_der k).choose_spec.2 hu)
  have hmax_z : ∀ k : Fin n, ∃ u_k ∈ Icc a_c b_c,
      IsMaxOn (fun u => ‖z_inf k u‖) (Icc a_c b_c) u_k := fun k =>
    isCompact_Icc.exists_isMaxOn hIcc_ne ((hz_cont k).norm)
  let M_z : ℝ := max 1 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    fun k => ‖z_inf k (hmax_z k).choose‖)
  have hMz_ge1 : 1 ≤ M_z := le_max_left _ _
  have hMz_bd : ∀ k : Fin n, ∀ u ∈ Icc a_c b_c, ‖z_inf k u‖ ≤ M_z := fun k u hu =>
    ((hmax_z k).choose_spec.2 hu).trans ((Finset.le_sup' (fun k => ‖z_inf k (hmax_z k).choose‖)
      (Finset.mem_univ k)).trans (le_max_right _ _))
  have hoff_ne : (Finset.univ : Finset (Fin n)).offDiag.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  have hmin_sep : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ∃ u_p ∈ Icc a_c b_c,
      IsMinOn (fun u => ‖z_inf p.1 u - z_inf p.2 u‖) (Icc a_c b_c) u_p := fun p _ =>
    isCompact_Icc.exists_isMinOn hIcc_ne (((hz_cont p.1).sub (hz_cont p.2)).norm)
  let d_sep : ℝ := (Finset.univ : Finset (Fin n)).offDiag.inf' hoff_ne fun p =>
    if hp : p ∈ (Finset.univ : Finset (Fin n)).offDiag then
      ‖z_inf p.1 (hmin_sep p hp).choose - z_inf p.2 (hmin_sep p hp).choose‖
    else 1
  have hd_sep_pos : 0 < d_sep := (Finset.lt_inf'_iff _).mpr fun p hp => by
    rw [dif_pos hp]
    have hne_idx : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hne : z_inf p.1 (hmin_sep p hp).choose ≠ z_inf p.2 (hmin_sep p hp).choose := fun h =>
      hne_idx (hz_inj _ (hmin_sep p hp).choose_spec.1 h)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd_sep_le : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ∀ u ∈ Icc a_c b_c,
      d_sep ≤ ‖z_inf k₁ u - z_inf k₂ u‖ := fun k₁ k₂ hne u hu => by
    have hp : (k₁, k₂) ∈ (Finset.univ : Finset (Fin n)).offDiag := by simp [hne]
    have h1 := Finset.inf'_le (f := fun p => if hp : p ∈ (Finset.univ : Finset (Fin n)).offDiag then
      ‖z_inf p.1 (hmin_sep p hp).choose - z_inf p.2 (hmin_sep p hp).choose‖ else 1) hp
    rw [dif_pos hp] at h1
    exact h1.trans ((hmin_sep (k₁, k₂) hp).choose_spec.2 hu)
  have hmax_der2 : ∃ w₀ ∈ Metric.closedBall (0 : ℂ) (M_z + 1),
      IsMaxOn (fun w : ℂ => ‖Q_F.derivative.derivative.eval w‖) (Metric.closedBall (0 : ℂ) (M_z + 1)) w₀ :=
    (isCompact_closedBall (0 : ℂ) (M_z + 1)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
      (poly_eval_continuous Q_F.derivative.derivative).norm.continuousOn
  let L_lip : ℝ := ‖Q_F.derivative.derivative.eval hmax_der2.choose‖
  have hL_nn : 0 ≤ L_lip := norm_nonneg _
  have hQF'_lip : ∀ z₁ ∈ Metric.closedBall (0 : ℂ) (M_z + 1),
      ∀ z₂ ∈ Metric.closedBall (0 : ℂ) (M_z + 1),
      ‖Q_F.derivative.eval z₁ - Q_F.derivative.eval z₂‖ ≤ L_lip * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun w _ => (hasStrictDerivAt_poly_eval Q_F.derivative w).hasDerivAt.differentiableAt)
      (fun w hw => by
        rw [(hasStrictDerivAt_poly_eval Q_F.derivative w).hasDerivAt.deriv]
        exact hmax_der2.choose_spec.2 hw)
      (convex_closedBall (0 : ℂ) (M_z + 1)) hz₂ hz₁
  let δ₀ : ℝ := min (min 1 (d_sep / 3)) (if hL : L_lip = 0 then 1 else (c₀ / 4) / L_lip)
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]; refine lt_min (lt_min one_pos (by positivity)) ?_
    split_ifs with hL
    · exact one_pos
    · exact div_pos (by positivity) (lt_of_le_of_ne hL_nn (Ne.symm hL))
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_sep : δ₀ ≤ d_sep / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀_lip : L_lip * δ₀ ≤ c₀ / 4 := by
    dsimp [δ₀]
    split_ifs with hL
    · rw [hL, zero_mul]; positivity
    · have h1 := min_le_right (min 1 (d_sep / 3)) ((c₀ / 4) / L_lip)
      calc L_lip * min (min 1 (d_sep / 3)) (c₀ / 4 / L_lip)
          ≤ L_lip * (c₀ / 4 / L_lip) := mul_le_mul_of_nonneg_left h1 hL_nn
        _ = c₀ / 4 := mul_div_cancel₀ _ hL
  refine ⟨M_z, c₀, δ₀, L_lip, hMz_ge1, hc₀_pos, hδ₀_pos, hL_nn, ?_⟩
  intro Q hQm hQd γ γ' η_Q η_Q' η_γ η_d hη_Q_nn hη_Q'_nn hη_γ_nn hη_d_nn hsum_le hQ'_le hQ_bd hγ_bd
  have hex_roots : ∀ u ∈ Icc a_c b_c, ∃ w : Fin n → ℂ,
      (∀ k : Fin n, ‖w k - z_inf k u‖ ≤ 2 * (η_Q + η_γ) / c₀ ∧
        Complex.exp ((t : ℂ) * Complex.I) * Q.eval (w k) = γ u ∧
        c₀ / 2 ≤ ‖Q.derivative.eval (w k)‖ ∧
        ‖Q.derivative.eval (w k) - Q_F.derivative.eval (z_inf k u)‖ ≤
          η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) ∧
      Function.Injective w ∧
      (Q - C (Complex.exp (-(t : ℂ) * Complex.I) * γ u)).roots = (Finset.univ.image w).val := by
    intro u hu
    have hex_k : ∀ k : Fin n, ∃ wk ∈ Metric.closedBall (z_inf k u) δ₀,
        Complex.exp ((t : ℂ) * Complex.I) * Q.eval wk = γ u ∧
        ‖wk - z_inf k u‖ ≤ 2 * (η_Q + η_γ) / c₀ := by
      intro k
      let s : Set ℂ := Metric.closedBall (z_inf k u) δ₀
      let d₀ : ℂ := Complex.exp ((t : ℂ) * Complex.I) * Q_F.derivative.eval (z_inf k u)
      have hd₀_norm : c₀ ≤ ‖d₀‖ := by
        dsimp [d₀]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hc₀_le k u hu
      have hd₀_ne : d₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc₀_pos hd₀_norm)
      let T : ℂ → ℂ := fun w => w - (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w - γ u) / d₀
      have hT_der : ∀ w : ℂ, HasDerivAt T (1 - Complex.exp ((t : ℂ) * Complex.I) * Q.derivative.eval w / d₀) w := by
        intro w
        have hQ_d : HasDerivAt (fun z => Complex.exp ((t : ℂ) * Complex.I) * Q.eval z - γ u)
            (Complex.exp ((t : ℂ) * Complex.I) * Q.derivative.eval w) w :=
          ((hasStrictDerivAt_poly_eval Q w).hasDerivAt.const_mul _).sub_const _
        exact (hasDerivAt_id w).sub (hQ_d.div_const d₀)
      have hs_sub : s ⊆ Metric.closedBall (0 : ℂ) (M_z + 1) := fun w hw => by
        rw [Metric.mem_closedBall] at hw ⊢
        rw [dist_zero_right]
        calc ‖w‖ ≤ ‖z_inf k u‖ + ‖w - z_inf k u‖ := by
              calc ‖w‖ = ‖z_inf k u + (w - z_inf k u)‖ := by ring_nf
                _ ≤ ‖z_inf k u‖ + ‖w - z_inf k u‖ := norm_add_le _ _
          _ ≤ M_z + δ₀ := add_le_add (hMz_bd k u hu) (by rwa [dist_eq_norm] at hw)
          _ ≤ M_z + 1 := add_le_add le_rfl hδ₀_le1
      have hT_der_bd : ∀ w ∈ s, ‖deriv T w‖ ≤ 1 / 2 := by
        intro w hw
        rw [(hT_der w).deriv]
        have h1 : 1 - Complex.exp ((t : ℂ) * Complex.I) * Q.derivative.eval w / d₀ =
            Complex.exp ((t : ℂ) * Complex.I) * (Q_F.derivative.eval (z_inf k u) - Q.derivative.eval w) / d₀ := by
          rw [one_sub_div hd₀_ne]; dsimp [d₀]; ring
        rw [h1, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hnum_le : ‖Q_F.derivative.eval (z_inf k u) - Q.derivative.eval w‖ ≤ c₀ / 2 := by
          have hz_in : z_inf k u ∈ Metric.closedBall (0 : ℂ) (M_z + 1) := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith [hMz_bd k u hu]
          have hw_in := hs_sub hw
          have hq1 := (hQ_bd w hw_in).2
          have hq2 := hQF'_lip (z_inf k u) hz_in w hw_in
          have hw_dist : ‖z_inf k u - w‖ ≤ δ₀ := by
            rw [Metric.mem_closedBall, dist_eq_norm] at hw; rw [norm_sub_rev]; exact hw
          calc ‖Q_F.derivative.eval (z_inf k u) - Q.derivative.eval w‖
              ≤ ‖Q_F.derivative.eval (z_inf k u) - Q_F.derivative.eval w‖ +
                  ‖Q_F.derivative.eval w - Q.derivative.eval w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ L_lip * ‖z_inf k u - w‖ + η_Q' := by rw [norm_sub_rev (Q_F.derivative.eval w)]; exact add_le_add hq2 hq1
            _ ≤ L_lip * δ₀ + η_Q' := add_le_add_left (mul_le_mul_of_nonneg_left hw_dist hL_nn) _
            _ ≤ c₀ / 4 + c₀ / 4 := add_le_add hδ₀_lip hQ'_le
            _ = c₀ / 2 := by ring
        rw [div_le_iff₀ (lt_of_lt_of_le hc₀_pos hd₀_norm)]
        calc ‖Q_F.derivative.eval (z_inf k u) - Q.derivative.eval w‖ ≤ c₀ / 2 := hnum_le
          _ = 1 / 2 * c₀ := by ring
          _ ≤ 1 / 2 * ‖d₀‖ := by gcongr
      have hT_lip : LipschitzOnWith (1 / 2 : NNReal) T s := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro x hx y hy
        simpa [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
          Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
            (fun w _ => (hT_der w).differentiableAt) hT_der_bd (convex_closedBall (z_inf k u) δ₀) hy hx
      have hT_z0 : ‖T (z_inf k u) - z_inf k u‖ ≤ (η_Q + η_γ) / c₀ := by
        have hTz : T (z_inf k u) - z_inf k u =
            -(Complex.exp ((t : ℂ) * Complex.I) * (Q.eval (z_inf k u) - Q_F.eval (z_inf k u)) -
              (γ u - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I))) / d₀ := by
          have hnum : Complex.exp ((t : ℂ) * Complex.I) * Q.eval (z_inf k u) - γ u =
              Complex.exp ((t : ℂ) * Complex.I) * (Q.eval (z_inf k u) - Q_F.eval (z_inf k u)) -
                (γ u - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I)) := by
            linear_combination hz_eval k u hu
          dsimp [T]; rw [sub_sub_cancel_left, hnum]; ring
        rw [hTz, norm_div, norm_neg]
        have hz_in : z_inf k u ∈ Metric.closedBall (0 : ℂ) (M_z + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [hMz_bd k u hu]
        have hnum : ‖Complex.exp ((t : ℂ) * Complex.I) * (Q.eval (z_inf k u) - Q_F.eval (z_inf k u)) -
            (γ u - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I))‖ ≤ η_Q + η_γ := by
          calc _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) * (Q.eval (z_inf k u) - Q_F.eval (z_inf k u))‖ +
                  ‖γ u - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ := norm_sub_le _ _
            _ = ‖Q.eval (z_inf k u) - Q_F.eval (z_inf k u)‖ +
                  ‖γ u - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ := by
                rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            _ ≤ η_Q + η_γ := add_le_add (hQ_bd _ hz_in).1 (hγ_bd u hu).1
        exact div_le_div₀ (by positivity) hnum hc₀_pos hd₀_norm
      have hT_z0_δ : ‖T (z_inf k u) - z_inf k u‖ ≤ δ₀ / 4 := by
        refine hT_z0.trans ?_; rw [div_le_div_iff₀ hc₀_pos (by norm_num)]; linarith
      have hT_maps : MapsTo T s s := fun w hw_s => by
        have hw : ‖w - z_inf k u‖ ≤ δ₀ := (Metric.mem_closedBall.trans (by rw [dist_eq_norm])).mp hw_s
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖T w - z_inf k u‖ ≤ ‖T w - T (z_inf k u)‖ + ‖T (z_inf k u) - z_inf k u‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (1 / 2 : ℝ) * ‖w - z_inf k u‖ + δ₀ / 4 := by
              have hLip := (lipschitzOnWith_iff_dist_le_mul.mp hT_lip) w hw_s
                (z_inf k u) (Metric.mem_closedBall_self hδ₀_pos.le)
              simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hLip
              exact add_le_add hLip hT_z0_δ
          _ ≤ (1 / 2 : ℝ) * δ₀ + δ₀ / 4 := by gcongr
          _ ≤ δ₀ := by linarith
      have hcontr : ContractingWith (1 / 2 : NNReal) (hT_maps.restrict T s s) := by
        refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), ?_⟩
        rw [lipschitzWith_iff_dist_le_mul]
        intro ⟨x, hx⟩ ⟨y, hy⟩
        exact (lipschitzOnWith_iff_dist_le_mul.mp hT_lip) x hx y hy
      obtain ⟨wk, hwk_mem, hwk_fix, _, _⟩ := hcontr.exists_fixedPoint'
        Metric.isClosed_closedBall.isComplete hT_maps (Metric.mem_closedBall_self hδ₀_pos.le) (edist_ne_top _ _)
      have hev_wk : Complex.exp ((t : ℂ) * Complex.I) * Q.eval wk = γ u := by
        change T wk = wk at hwk_fix
        have h0 : (Complex.exp ((t : ℂ) * Complex.I) * Q.eval wk - γ u) / d₀ = 0 := by
          dsimp [T] at hwk_fix; linear_combination -hwk_fix
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd₀_ne)
      have hdist_wk : ‖wk - z_inf k u‖ ≤ 2 * (η_Q + η_γ) / c₀ := by
        have hLip := (lipschitzOnWith_iff_dist_le_mul.mp hT_lip) wk hwk_mem
          (z_inf k u) (Metric.mem_closedBall_self hδ₀_pos.le)
        simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hLip
        have hfx : T wk = wk := hwk_fix
        rw [hfx] at hLip
        have htri : ‖wk - z_inf k u‖ ≤ ‖wk - T (z_inf k u)‖ + ‖T (z_inf k u) - z_inf k u‖ := by
          calc ‖wk - z_inf k u‖ = ‖(wk - T (z_inf k u)) + (T (z_inf k u) - z_inf k u)‖ := by ring_nf
            _ ≤ ‖wk - T (z_inf k u)‖ + ‖T (z_inf k u) - z_inf k u‖ := norm_add_le _ _
        rw [mul_div_assoc]; linarith [htri, hLip, hT_z0]
      exact ⟨wk, hwk_mem, hev_wk, hdist_wk⟩
    let w : Fin n → ℂ := fun k => (hex_k k).choose
    have hw_prop : ∀ k : Fin n, w k ∈ Metric.closedBall (z_inf k u) δ₀ ∧
        Complex.exp ((t : ℂ) * Complex.I) * Q.eval (w k) = γ u ∧
        ‖w k - z_inf k u‖ ≤ 2 * (η_Q + η_γ) / c₀ := fun k => (hex_k k).choose_spec
    have hw_inj : Function.Injective w := by
      intro k₁ k₂ heq; by_contra hne
      have h1 := (hw_prop k₁).1; have h2 := (hw_prop k₂).1
      rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
      have hsep := hd_sep_le k₁ k₂ hne u hu
      have htri : ‖z_inf k₁ u - z_inf k₂ u‖ ≤ ‖w k₁ - z_inf k₁ u‖ + ‖w k₂ - z_inf k₂ u‖ := by
        calc ‖z_inf k₁ u - z_inf k₂ u‖ = ‖(w k₂ - z_inf k₂ u) - (w k₁ - z_inf k₁ u)‖ := by rw [heq]; ring_nf
          _ ≤ ‖w k₂ - z_inf k₂ u‖ + ‖w k₁ - z_inf k₁ u‖ := norm_sub_le _ _
          _ = ‖w k₁ - z_inf k₁ u‖ + ‖w k₂ - z_inf k₂ u‖ := add_comm _ _
      linarith [hδ₀_sep]
    have hw_der_diff : ∀ k : Fin n, ‖Q.derivative.eval (w k) - Q_F.derivative.eval (z_inf k u)‖ ≤
        η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀) ∧ c₀ / 2 ≤ ‖Q.derivative.eval (w k)‖ := by
      intro k
      have hwk_in : w k ∈ Metric.closedBall (0 : ℂ) (M_z + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := (hw_prop k).1; rw [Metric.mem_closedBall, dist_eq_norm] at h1
        calc ‖w k‖ = ‖z_inf k u + (w k - z_inf k u)‖ := by ring_nf
          _ ≤ ‖z_inf k u‖ + ‖w k - z_inf k u‖ := norm_add_le _ _
          _ ≤ M_z + δ₀ := add_le_add (hMz_bd k u hu) h1
          _ ≤ M_z + 1 := add_le_add le_rfl hδ₀_le1
      have hz_in : z_inf k u ∈ Metric.closedBall (0 : ℂ) (M_z + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [hMz_bd k u hu]
      have hlip_bd := hQF'_lip (w k) hwk_in (z_inf k u) hz_in
      have hdiff1 := (hQ_bd (w k) hwk_in).2
      have htot : ‖Q.derivative.eval (w k) - Q_F.derivative.eval (z_inf k u)‖ ≤
          η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀) := by
        calc ‖Q.derivative.eval (w k) - Q_F.derivative.eval (z_inf k u)‖
            ≤ ‖Q.derivative.eval (w k) - Q_F.derivative.eval (w k)‖ +
                ‖Q_F.derivative.eval (w k) - Q_F.derivative.eval (z_inf k u)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ η_Q' + L_lip * ‖w k - z_inf k u‖ := add_le_add hdiff1 hlip_bd
          _ ≤ η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw_prop k).2.2 hL_nn)
      have hc2 : ‖Q.derivative.eval (w k) - Q_F.derivative.eval (z_inf k u)‖ ≤ c₀ / 2 := by
        have h1 : 2 * (η_Q + η_γ) / c₀ ≤ δ₀ / 2 := by
          rw [div_le_div_iff₀ hc₀_pos (by norm_num)]; linarith
        calc ‖Q.derivative.eval (w k) - Q_F.derivative.eval (z_inf k u)‖
            ≤ η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀) := htot
          _ ≤ c₀ / 4 + L_lip * (δ₀ / 2) := add_le_add hQ'_le (mul_le_mul_of_nonneg_left h1 hL_nn)
          _ = c₀ / 4 + (L_lip * δ₀) / 2 := by ring
          _ ≤ c₀ / 4 + (c₀ / 4) / 2 := by linarith [hδ₀_lip]
          _ ≤ c₀ / 2 := by linarith
      have hnorm_lo : c₀ / 2 ≤ ‖Q.derivative.eval (w k)‖ := by
        have htr := norm_sub_norm_le (Q_F.derivative.eval (z_inf k u)) (Q.derivative.eval (w k))
        rw [norm_sub_rev] at htr
        linarith [hc₀_le k u hu]
      exact ⟨htot, hnorm_lo⟩
    let p : ℂ[X] := Q - C (Complex.exp (-(t : ℂ) * Complex.I) * γ u)
    have hp_mon : p.Monic := hQm.sub_of_left (degree_C_le.trans_lt (by rw [degree_eq_natDegree hQm.ne_zero, hQd]; exact_mod_cast (by omega : 0 < n)))
    have hp_deg : p.natDegree = n := by
      have hc : (C (Complex.exp (-(t : ℂ) * Complex.I) * γ u)).natDegree < Q.natDegree := by
        rw [natDegree_C, hQd]; omega
      simpa [p, hQd] using natDegree_sub_eq_left_of_natDegree_lt hc
    have hp_card : p.roots.card = n := by
      rw [← hp_deg]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    let S_rt : Finset ℂ := Finset.univ.image w
    have hS_card : S_rt.card = n := by
      dsimp [S_rt]; rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
    have hS_sub : S_rt.val ≤ p.roots := by
      rw [Multiset.le_iff_count]; intro z
      by_cases hz : z ∈ S_rt
      · simp only [S_rt, Finset.mem_image, Finset.mem_univ, true_and] at hz; obtain ⟨k, rfl⟩ := hz
        have hroot : p.IsRoot (w k) := by
          simp only [IsRoot, p, eval_sub, eval_C, sub_eq_zero]
          rw [← (hw_prop k).2.1, ← mul_assoc, ← Complex.exp_add]; simp
        have hmem : w k ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hroot
        have hcnt1 : S_rt.val.count (w k) = 1 := Multiset.count_eq_one_of_mem S_rt.nodup (by simp [S_rt])
        have hcnt2 : 1 ≤ p.roots.count (w k) := Multiset.count_pos.mpr hmem
        omega
      · have hcnt0 : S_rt.val.count z = 0 := Multiset.count_eq_zero.mpr hz; omega
    have hroots_eq : p.roots = S_rt.val := by
      symm; exact Multiset.eq_of_le_of_card_le hS_sub (by simp [hp_card, hS_card])
    exact ⟨w, fun k => ⟨(hw_prop k).2.2, (hw_prop k).2.1, (hw_der_diff k).2, (hw_der_diff k).1⟩,
      hw_inj, hroots_eq⟩
  refine ⟨?_, ?_⟩
  · intro u hu x hx hq
    obtain ⟨w, hwp, _, hroots_eq⟩ := hex_roots u hu
    let p : ℂ[X] := Q - C (Complex.exp (-(t : ℂ) * Complex.I) * γ u)
    have hp_mon : p.Monic := hQm.sub_of_left (degree_C_le.trans_lt (by rw [degree_eq_natDegree hQm.ne_zero, hQd]; exact_mod_cast (by omega : 0 < n)))
    have hroot : x ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr (by
      simp only [IsRoot, p, eval_sub, eval_C, sub_eq_zero]
      rw [← hq, ← mul_assoc, ← Complex.exp_add]; simp)
    rw [hroots_eq] at hroot
    simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and] at hroot
    obtain ⟨k, rfl⟩ := hroot
    have hne0 := (hwp k).2.2.1
    have h0 : Q.derivative.eval (w k) = 0 := hx
    rw [h0, norm_zero] at hne0; linarith
  · intro hint_lhs
    have hcont_rhs : ContinuousOn (fun u => ∑ k : Fin n, (1 : ℝ) / ‖Q_F.derivative.eval (z_inf k u)‖)
        (Icc a_c b_c) :=
      continuousOn_finsetSum _ fun k _ =>
        ContinuousOn.div continuousOn_const
          (((poly_eval_continuous Q_F.derivative).comp_continuousOn (hz_cont k)).norm)
          fun u hu => norm_ne_zero_iff.mpr (hz_der k u hu)
    have hint_rhs : IntervalIntegrable
        (fun u => ∑ k : Fin n, (1 : ℝ) / ‖Q_F.derivative.eval (z_inf k u)‖) volume a_c b_c :=
      (hcont_rhs.mono (Set.uIcc_of_le hac_bc).subset).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint_lhs hint_rhs, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (n : ℝ) * (η_d / (c₀ / 2) +
        (η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) / (c₀ * (c₀ / 2))))
      fun u hu => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hac_bc] at hu
      have hu' : u ∈ Icc a_c b_c := Ioc_subset_Icc_self hu
      obtain ⟨w, hwp, hw_inj, hroots_eq⟩ := hex_roots u hu'
      have hsum_lhs : ((Q - C (Complex.exp (-(t : ℂ) * Complex.I) * γ u)).roots.map
          (fun w₀ : ℂ => ‖γ' u‖ / ‖Q.derivative.eval w₀‖)).sum =
          ∑ k : Fin n, ‖γ' u‖ / ‖Q.derivative.eval (w k)‖ := by
        rw [hroots_eq]
        change ∑ x ∈ Finset.univ.image w, ‖γ' u‖ / ‖Q.derivative.eval x‖ = _
        exact Finset.sum_image hw_inj.injOn
      rw [hsum_lhs, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
      calc |∑ k : Fin n, (‖γ' u‖ / ‖Q.derivative.eval (w k)‖ -
              1 / ‖Q_F.derivative.eval (z_inf k u)‖)|
          ≤ ∑ k : Fin n, |‖γ' u‖ / ‖Q.derivative.eval (w k)‖ -
              1 / ‖Q_F.derivative.eval (z_inf k u)‖| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, (η_d / (c₀ / 2) +
              (η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) / (c₀ * (c₀ / 2))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hb_lo : c₀ / 2 ≤ ‖Q.derivative.eval (w k)‖ := (hwp k).2.2.1
            have hb_pos : 0 < ‖Q.derivative.eval (w k)‖ := by linarith
            have hd_lo : c₀ ≤ ‖Q_F.derivative.eval (z_inf k u)‖ := hc₀_le k u hu'
            have hd_pos : 0 < ‖Q_F.derivative.eval (z_inf k u)‖ := by linarith
            have ha_diff : |‖γ' u‖ - 1| ≤ η_d := by
              have h1 : ‖(-Complex.I : ℂ)‖ = 1 := by simp
              calc |‖γ' u‖ - 1| = |‖γ' u‖ - ‖(-Complex.I : ℂ)‖| := by rw [h1]
                _ ≤ ‖γ' u - (-Complex.I)‖ := abs_norm_sub_norm_le _ _
                _ ≤ η_d := (hγ_bd u hu').2
            have hd_diff : |‖Q_F.derivative.eval (z_inf k u)‖ - ‖Q.derivative.eval (w k)‖| ≤
                η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀) := by
              calc |‖Q_F.derivative.eval (z_inf k u)‖ - ‖Q.derivative.eval (w k)‖|
                  ≤ ‖Q_F.derivative.eval (z_inf k u) - Q.derivative.eval (w k)‖ :=
                    abs_norm_sub_norm_le _ _
                _ = ‖Q.derivative.eval (w k) - Q_F.derivative.eval (z_inf k u)‖ := norm_sub_rev _ _
                _ ≤ η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀) := (hwp k).2.2.2
            have halg : ‖γ' u‖ / ‖Q.derivative.eval (w k)‖ -
                1 / ‖Q_F.derivative.eval (z_inf k u)‖ =
                (‖γ' u‖ - 1) / ‖Q.derivative.eval (w k)‖ +
                  (‖Q_F.derivative.eval (z_inf k u)‖ - ‖Q.derivative.eval (w k)‖) /
                    (‖Q_F.derivative.eval (z_inf k u)‖ * ‖Q.derivative.eval (w k)‖) := by
              field_simp [hb_pos.ne', hd_pos.ne']; ring
            rw [halg]
            have hterm1 : |(‖γ' u‖ - 1) / ‖Q.derivative.eval (w k)‖| ≤ η_d / (c₀ / 2) := by
              rw [abs_div, abs_of_pos hb_pos]
              calc |‖γ' u‖ - 1| / ‖Q.derivative.eval (w k)‖
                  ≤ η_d / ‖Q.derivative.eval (w k)‖ := div_le_div_of_nonneg_right ha_diff hb_pos.le
                _ ≤ η_d / (c₀ / 2) := div_le_div_of_nonneg_left hη_d_nn (by positivity) hb_lo
            have hterm2 : |(‖Q_F.derivative.eval (z_inf k u)‖ - ‖Q.derivative.eval (w k)‖) /
                  (‖Q_F.derivative.eval (z_inf k u)‖ * ‖Q.derivative.eval (w k)‖)| ≤
                (η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) / (c₀ * (c₀ / 2)) := by
              rw [abs_div, abs_of_pos (mul_pos hd_pos hb_pos)]
              have hnum_nn : 0 ≤ η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀) := by positivity
              calc |‖Q_F.derivative.eval (z_inf k u)‖ - ‖Q.derivative.eval (w k)‖| /
                    (‖Q_F.derivative.eval (z_inf k u)‖ * ‖Q.derivative.eval (w k)‖)
                  ≤ (η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) /
                      (‖Q_F.derivative.eval (z_inf k u)‖ * ‖Q.derivative.eval (w k)‖) :=
                    div_le_div_of_nonneg_right hd_diff (mul_pos hd_pos hb_pos).le
                _ ≤ (η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) / (c₀ * (c₀ / 2)) :=
                    div_le_div_of_nonneg_left hnum_nn (by positivity)
                      (mul_le_mul hd_lo hb_lo (by positivity) hd_pos.le)
            exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
        _ = (n : ℝ) * (η_d / (c₀ / 2) +
              (η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) / (c₀ * (c₀ / 2))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [abs_of_nonneg (sub_nonneg.mpr hac_bc)]; ring

lemma tendsto_finset_sum_nhds {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma G_monic_deg {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let G : ℂ[X] := C ((1 - r ^ 2 : ℂ)⁻¹) *
      (P.comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
        C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)))
    G.Monic ∧ G.natDegree = n := by
  intro G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hσ_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  have hσ_c0 : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hσ_c_eq : ((1 - r ^ 2 : ℝ) : ℂ) = (1 - r ^ 2 : ℂ) := by push_cast; ring
  have hσ_c0' : (1 - r ^ 2 : ℂ) ≠ 0 := hσ_c_eq ▸ hσ_c0
  let ρ : ℝ := (1 - r ^ 2) ^ (1 / (n : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hσ_pos _
  have hρ_c0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hρn : (ρ : ℂ) ^ n = (1 - r ^ 2 : ℂ) := by
    rw [← Complex.ofReal_pow, ← hσ_c_eq]; congr 1
    dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hσ_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  let L_lin : ℂ[X] := C (ρ : ℂ) * X
  have hL_deg : L_lin.natDegree = 1 := by
    dsimp [L_lin]; rw [natDegree_C_mul hρ_c0, natDegree_X]
  have hL_lead : L_lin.leadingCoeff = (ρ : ℂ) := by
    have hc : L_lin.coeff 1 = (ρ : ℂ) := by simp [L_lin]
    rw [leadingCoeff, hL_deg, hc]
  let q₁ : ℂ[X] := P.comp L_lin
  have hq₁_deg : q₁.natDegree = n := by
    dsimp [q₁]; rw [natDegree_comp, hPd, hL_deg, mul_one]
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0; have := congrArg natDegree h0; rw [hq₁_deg, natDegree_zero] at this; omega
  have hq₁_cn : q₁.coeff n = (1 - r ^ 2 : ℂ) := by
    have hlead : q₁.leadingCoeff = (1 - r ^ 2 : ℂ) := by
      dsimp [q₁]; rw [leadingCoeff_comp (by rw [hL_deg]; omega), hPm.leadingCoeff, one_mul,
        hL_lead, hPd, hρn]
    rwa [leadingCoeff, hq₁_deg] at hlead
  let c₀ : ℂ := (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)
  let q₂ : ℂ[X] := q₁ + C c₀
  have hdeg_lt : (C c₀).degree < q₁.degree := by
    calc (C c₀).degree ≤ 0 := degree_C_le
      _ < (n : WithBot ℕ) := by exact_mod_cast (by omega : 0 < n)
      _ = q₁.degree := by rw [degree_eq_natDegree hq₁_ne, hq₁_deg]
  have hq₂_deg : q₂.natDegree = n := by
    simpa [q₂, hq₁_deg] using natDegree_add_eq_left_of_degree_lt hdeg_lt
  have hq₂_cn : q₂.coeff n = (1 - r ^ 2 : ℂ) := by
    dsimp [q₂]; rw [coeff_add, coeff_C_ne_zero (by omega : n ≠ 0), add_zero, hq₁_cn]
  have hG_deg : G.natDegree = n := by
    change (C ((1 - r ^ 2 : ℂ)⁻¹) * q₂).natDegree = n
    rw [natDegree_C_mul (inv_ne_zero hσ_c0'), hq₂_deg]
  have hG_cn : G.coeff n = 1 := by
    dsimp [G]; change (C ((1 - r ^ 2 : ℂ)⁻¹) * q₂).coeff n = 1
    rw [coeff_C_mul, hq₂_cn, inv_mul_cancel₀ hσ_c0']
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hG_deg.le hG_cn, hG_deg⟩

lemma Q_coeff_tendsto {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {F_t : ℂ[X]}
    (hFm : F_t.Monic) (hFd : F_t.natDegree = n) {P : ℝ → ℂ[X]}
    (hP_reg : ∀ r ∈ Ioo (0 : ℝ) 1, (P r).Monic ∧ (P r).natDegree = n)
    (hP_lim : ∀ k, Tendsto (fun r : ℝ =>
      (C ((1 - r ^ 2 : ℂ)⁻¹) *
        ((P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
          C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)))).coeff k)
      (nhdsWithin 1 (Iio 1)) (nhds (F_t.coeff k))) :
    let G : ℝ → ℂ[X] := fun r =>
      C ((1 - r ^ 2 : ℂ)⁻¹) *
        ((P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
          C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)))
    let w_r : ℝ → ℂ := fun r => -(G r).coeff (n - 1) / (n : ℂ)
    let Q : ℝ → ℂ[X] := fun r => (G r).comp (X + C (w_r r))
    let w_F : ℂ := -F_t.coeff (n - 1) / (n : ℂ)
    let Q_F : ℂ[X] := F_t.comp (X + C w_F)
    ∀ k, Tendsto (fun r => (Q r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (Q_F.coeff k)) := by
  intro G w_r Q w_F Q_F k
  have hw_lim : Tendsto w_r (nhdsWithin 1 (Iio 1)) (nhds w_F) :=
    ((hP_lim (n - 1)).neg).div_const (n : ℂ)
  have hQ_F_coeff : Q_F.coeff k =
      ∑ m ∈ Finset.range (n + 1),
        F_t.coeff m * (w_F ^ (m - k) * ((m.choose k : ℕ) : ℂ)) := by
    have hF_sum : F_t = ∑ m ∈ Finset.range (n + 1), C (F_t.coeff m) * X ^ m := by
      have h := F_t.as_sum_range_C_mul_X_pow; rwa [hFd] at h
    have hcomp : Q_F = ∑ m ∈ Finset.range (n + 1), C (F_t.coeff m) * (X + C w_F) ^ m := by
      dsimp [Q_F]
      calc F_t.comp (X + C w_F) = compRingHom (X + C w_F) F_t := rfl
        _ = compRingHom (X + C w_F) (∑ m ∈ Finset.range (n + 1), C (F_t.coeff m) * X ^ m) := by
            conv_lhs => rw [hF_sum]
        _ = ∑ m ∈ Finset.range (n + 1), compRingHom (X + C w_F) (C (F_t.coeff m) * X ^ m) :=
            map_sum _ _ _
        _ = _ := Finset.sum_congr rfl fun m _ => by
            simp only [coe_compRingHom_apply, mul_comp, C_comp, pow_comp, X_comp]
    rw [hcomp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_C_mul, coeff_X_add_C_pow]
  have hQ_r_coeff : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), (Q r).coeff k =
      ∑ m ∈ Finset.range (n + 1),
        (G r).coeff m * (w_r r ^ (m - k) * ((m.choose k : ℕ) : ℂ)) := by
    have hev : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), r ∈ Ioo (0 : ℝ) 1 :=
      eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (isOpen_Ioi.mem_nhds zero_lt_one) fun r hr hr_iio => ⟨hr, hr_iio⟩)
    refine hev.mono fun r hr => ?_
    obtain ⟨_, hGd⟩ := G_monic_deg hn t (hP_reg r hr).1 (hP_reg r hr).2 hr
    have hG_sum : G r = ∑ m ∈ Finset.range (n + 1), C ((G r).coeff m) * X ^ m := by
      have h := (G r).as_sum_range_C_mul_X_pow; rwa [hGd] at h
    have hcomp : Q r = ∑ m ∈ Finset.range (n + 1), C ((G r).coeff m) * (X + C (w_r r)) ^ m := by
      dsimp [Q]
      calc (G r).comp (X + C (w_r r)) = compRingHom (X + C (w_r r)) (G r) := rfl
        _ = compRingHom (X + C (w_r r))
              (∑ m ∈ Finset.range (n + 1), C ((G r).coeff m) * X ^ m) := by
            conv_lhs => rw [hG_sum]
        _ = ∑ m ∈ Finset.range (n + 1),
              compRingHom (X + C (w_r r)) (C ((G r).coeff m) * X ^ m) := map_sum _ _ _
        _ = _ := Finset.sum_congr rfl fun m _ => by
            simp only [coe_compRingHom_apply, mul_comp, C_comp, pow_comp, X_comp]
    rw [hcomp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_C_mul, coeff_X_add_C_pow]
  rw [hQ_F_coeff]
  refine (tendsto_finset_sum_nhds (Finset.range (n + 1)) fun m _ => ?_).congr'
    (hQ_r_coeff.mono fun r hr => hr.symm)
  exact (hP_lim m).mul ((hw_lim.pow (m - k)).mul tendsto_const_nhds)

lemma poly_eval_diff_le_coeffs {n : ℕ} (p q : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ w ∈ Metric.closedBall (0 : ℂ) M,
      ‖p.eval w - q.eval w‖ ≤ ∑ m ∈ Finset.range (n + 1), ‖p.coeff m - q.coeff m‖ * M ^ m ∧
      ‖p.derivative.eval w - q.derivative.eval w‖ ≤
        ∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ) * ‖p.coeff (m + 1) - q.coeff (m + 1)‖ * M ^ m := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hp_sum : p = ∑ m ∈ Finset.range (n + 1), C (p.coeff m) * X ^ m :=
    p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)
  have hq_sum : q = ∑ m ∈ Finset.range (n + 1), C (q.coeff m) * X ^ m :=
    q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
  refine ⟨?_, ?_⟩
  · have heq : p.eval w - q.eval w =
        ∑ m ∈ Finset.range (n + 1), (p.coeff m - q.coeff m) * w ^ m := by
      conv_lhs => rw [hp_sum, hq_sum, eval_finsetSum, eval_finsetSum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [heq]
    calc ‖∑ m ∈ Finset.range (n + 1), (p.coeff m - q.coeff m) * w ^ m‖
        ≤ ∑ m ∈ Finset.range (n + 1), ‖(p.coeff m - q.coeff m) * w ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (n + 1), ‖p.coeff m - q.coeff m‖ * M ^ m := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw m) (norm_nonneg _)
  · have hp_der : p.derivative = ∑ m ∈ Finset.range n,
        C ((m + 1 : ℕ) : ℂ) * C (p.coeff (m + 1)) * X ^ m := by
      conv_lhs => rw [hp_sum, derivative_sum]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, derivative_C, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [derivative_C_mul_X_pow]; simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one, Nat.add_sub_cancel]; ring
    have hq_der : q.derivative = ∑ m ∈ Finset.range n,
        C ((m + 1 : ℕ) : ℂ) * C (q.coeff (m + 1)) * X ^ m := by
      conv_lhs => rw [hq_sum, derivative_sum]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, derivative_C, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [derivative_C_mul_X_pow]; simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one, Nat.add_sub_cancel]; ring
    have heq : p.derivative.eval w - q.derivative.eval w =
        ∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℂ) * (p.coeff (m + 1) - q.coeff (m + 1)) * w ^ m := by
      conv_lhs => rw [hp_der, hq_der, eval_finsetSum, eval_finsetSum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [heq]
    calc ‖∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℂ) * (p.coeff (m + 1) - q.coeff (m + 1)) * w ^ m‖
        ≤ ∑ m ∈ Finset.range n,
            ‖((m + 1 : ℕ) : ℂ) * (p.coeff (m + 1) - q.coeff (m + 1)) * w ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range n,
            ((m + 1 : ℕ) : ℝ) * ‖p.coeff (m + 1) - q.coeff (m + 1)‖ * M ^ m := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw m) (by positivity)

lemma bad_theta_finite {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ({θ ∈ Ioo (0 : ℝ) Real.pi | Real.cos (t + (n : ℝ) * θ) = 0}).Finite := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let k_lo : ℤ := Int.floor (t / Real.pi - 1)
  let k_hi : ℤ := Int.ceil ((t + (n : ℝ) * Real.pi) / Real.pi)
  have hsub : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.cos (t + (n : ℝ) * θ) = 0} ⊆
      (fun k : ℤ => ((2 * (k : ℝ) + 1) * Real.pi / 2 - t) / (n : ℝ)) ''
        (Set.Icc k_lo k_hi) := by
    rintro θ ⟨⟨hθ0, hθpi⟩, hcos⟩
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    have hk_lo_r : (k_lo : ℝ) < (k : ℝ) := by
      have h1 : t < (2 * (k : ℝ) + 1) * Real.pi / 2 := by nlinarith
      have h2 : t / Real.pi - 1 / 2 < (k : ℝ) := by
        have h1' : 2 * t < (2 * (k : ℝ) + 1) * Real.pi := by linarith
        have hpi := Real.pi_pos
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hpi]
        linarith
      have h3 : (k_lo : ℝ) ≤ t / Real.pi - 1 := Int.floor_le _
      linarith
    have hk_hi_r : (k : ℝ) < (k_hi : ℝ) := by
      have h1 : (2 * (k : ℝ) + 1) * Real.pi / 2 < t + (n : ℝ) * Real.pi := by nlinarith
      have h2 : (k : ℝ) < (t + (n : ℝ) * Real.pi) / Real.pi := by
        have hpi := Real.pi_pos
        rw [lt_div_iff₀ hpi]
        linarith
      have h3 : (t + (n : ℝ) * Real.pi) / Real.pi ≤ (k_hi : ℝ) := Int.le_ceil _
      linarith
    refine ⟨k, ⟨by exact_mod_cast hk_lo_r.le, by exact_mod_cast hk_hi_r.le⟩, ?_⟩
    have h2 : (n : ℝ) * θ = (2 * (k : ℝ) + 1) * Real.pi / 2 - t := by linarith
    field_simp [hn_pos.ne']; linarith
  exact ((Set.finite_Icc k_lo k_hi).image _).subset hsub

lemma circleZ2_line_curve_props {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {r R : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hR : 0 < R)
    (hσR2 : (1 - r ^ 2) * (2 * R + 1) ≤ 1) :
    let σ : ℝ := 1 - r ^ 2
    let γ : ℝ → ℂ := fun u => circleZ2 r σ (σ * u)
    let γ' : ℝ → ℂ := fun u => circleZDeriv σ (σ * u) * (σ : ℂ)
    let a : ℝ := -2 * R - 1
    let b : ℝ := 2 * R + 1
    AnalyticOnNhd ℝ γ (Ioo a b) ∧ AnalyticOnNhd ℝ γ' (Ioo a b) ∧
    (∀ u ∈ Ioo a b, HasDerivAt γ (γ' u) u) ∧
    InjOn γ (Ioo a b) ∧ (∀ u ∈ Ioo a b, ‖γ' u‖ = 1 ∧ γ' u ≠ 0) ∧
    (∀ c₀ d₀ : ℝ, Ioo c₀ d₀ ⊆ Ioo a b →
      ∀ θ ∈ Ioo (0 : ℝ) Real.pi \ (∅ : Set ℝ), ∀ h : ℝ,
        {x : ℝ | Complex.exp ((t : ℂ) * Complex.I) *
          Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀}.Finite ∧
        ({x : ℝ | Complex.exp ((t : ℂ) * Complex.I) *
          Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀}).ncard ≤ 2 * n) := by
  intro σ γ γ' a b
  have hσ_pos : 0 < σ := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  have hσ_c0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hγ_an : AnalyticOnNhd ℝ γ (Ioo a b) := fun u _ =>
    (circleZ2_analyticOnNhd r σ (σ * u) trivial).comp ((analyticAt_const.mul analyticAt_id) : AnalyticAt ℝ (fun v : ℝ => σ * v) u)
  have hγ'_an : AnalyticOnNhd ℝ γ' (Ioo a b) := fun u _ =>
    ((circleZDeriv_analyticOnNhd σ (σ * u) trivial).comp
      ((analyticAt_const.mul analyticAt_id) : AnalyticAt ℝ (fun v : ℝ => σ * v) u)).mul analyticAt_const
  have hγ_der : ∀ u ∈ Ioo a b, HasDerivAt γ (γ' u) u := fun u _ => by
    have hd := HasDerivAt.scomp u (circleZ2_hasDerivAt r σ (σ * u)) ((hasDerivAt_id u).const_mul σ)
    exact hd.congr_deriv (by dsimp [γ']; simp [Complex.real_smul]; ring)
  have hγ_inj : InjOn γ (Ioo a b) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : σ * u₁ ∈ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      have ha : -(2 * R + 1) < u₁ := by linarith [hu₁.1]
      have hb : u₁ < 2 * R + 1 := hu₁.2
      have hlo : -(Real.pi : ℝ) < σ * u₁ := by nlinarith [Real.two_le_pi]
      have hhi : σ * u₁ < -Real.pi + 2 * Real.pi := by nlinarith [Real.two_le_pi]
      exact ⟨hlo, hhi⟩
    have h2 : σ * u₂ ∈ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      have ha : -(2 * R + 1) < u₂ := by linarith [hu₂.1]
      have hb : u₂ < 2 * R + 1 := hu₂.2
      have hlo : -(Real.pi : ℝ) < σ * u₂ := by nlinarith [Real.two_le_pi]
      have hhi : σ * u₂ < -Real.pi + 2 * Real.pi := by nlinarith [Real.two_le_pi]
      exact ⟨hlo, hhi⟩
    have hmul : σ * u₁ = σ * u₂ := circleZ2_injOn_Ioo hσ_pos h1 h2 heq
    exact mul_left_cancel₀ hσ_pos.ne' hmul
  have hγ'_norm : ∀ u ∈ Ioo a b, ‖γ' u‖ = 1 ∧ γ' u ≠ 0 := fun u _ => by
    have hn1 : ‖γ' u‖ = 1 := by
      dsimp [γ']; rw [norm_mul, norm_circleZDeriv hσ_pos, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le,
        inv_mul_cancel₀ hσ_pos.ne']
    exact ⟨hn1, fun h0 => by rw [h0, norm_zero] at hn1; norm_num at hn1⟩
  refine ⟨hγ_an, hγ'_an, hγ_der, hγ_inj, hγ'_norm, fun c₀ d₀ _ θ _ h => ?_⟩
  let S_big : Set ℝ := {x : ℝ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) *
      Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) - (r : ℂ)‖ = 1}
  have hsub : {x : ℝ | Complex.exp ((t : ℂ) * Complex.I) *
      Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀} ⊆
      S_big := by
    rintro x ⟨u, _, huq⟩
    dsimp [S_big]; rw [← huq]
    dsimp [γ, circleZ2]; rw [mul_div_cancel₀ _ hσ_c0]
    rw [show (r : ℂ) - Complex.exp (((σ * u : ℝ) : ℂ) * Complex.I) - (r : ℂ) =
      -Complex.exp (((σ * u : ℝ) : ℂ) * Complex.I) by ring, norm_neg, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨hfin_big, hcard_big⟩ := circle_line_inter_card_le hn t hQm hQd hσ_pos.ne' θ h
  exact ⟨hfin_big.subset hsub, (Set.ncard_le_ncard hsub hfin_big).trans hcard_big⟩

lemma line_curve_props {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (R : ℝ) :
    let γ : ℝ → ℂ := fun u => (-1 / 2 : ℂ) - (u : ℂ) * Complex.I
    let γ' : ℝ → ℂ := fun _ => -Complex.I
    let a : ℝ := -2 * R - 1
    let b : ℝ := 2 * R + 1
    let badθ : Set ℝ := {θ ∈ Ioo (0 : ℝ) Real.pi | Real.cos (t + (n : ℝ) * θ) = 0}
    AnalyticOnNhd ℝ γ (Ioo a b) ∧ AnalyticOnNhd ℝ γ' (Ioo a b) ∧
    (∀ u ∈ Ioo a b, HasDerivAt γ (γ' u) u) ∧
    InjOn γ (Ioo a b) ∧ (∀ u ∈ Ioo a b, ‖γ' u‖ = 1 ∧ γ' u ≠ 0) ∧
    badθ.Finite ∧
    (∀ c₀ d₀ : ℝ, Ioo c₀ d₀ ⊆ Ioo a b →
      ∀ θ ∈ Ioo (0 : ℝ) Real.pi \ badθ, ∀ h : ℝ,
        {x : ℝ | Complex.exp ((t : ℂ) * Complex.I) *
          Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀}.Finite ∧
        ({x : ℝ | Complex.exp ((t : ℂ) * Complex.I) *
          Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀}).ncard ≤ 2 * n) := by
  intro γ γ' a b badθ
  have hγ_an : AnalyticOnNhd ℝ γ (Ioo a b) := fun u _ =>
    analyticAt_const.sub ((Complex.ofRealCLM.analyticAt u).mul analyticAt_const)
  have hγ'_an : AnalyticOnNhd ℝ γ' (Ioo a b) := fun _ _ => analyticAt_const
  have hγ_der : ∀ u ∈ Ioo a b, HasDerivAt γ (γ' u) u := fun u _ => by
    have hd := (hasDerivAt_const u (-1 / 2 : ℂ)).sub ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I)
    exact hd.congr_deriv (by dsimp [γ']; simp [Complex.ofRealCLM_apply])
  have hγ_inj : InjOn γ (Ioo a b) := fun u₁ _ u₂ _ heq => by
    have him := congrArg Complex.im heq
    dsimp [γ] at him
    simp only [Complex.sub_im, Complex.div_ofReal_im, Complex.neg_im, Complex.one_im,
      neg_zero, zero_div, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_sub] at him
    linarith
  have hγ'_norm : ∀ u ∈ Ioo a b, ‖γ' u‖ = 1 ∧ γ' u ≠ 0 := fun _ _ => by
    have hn1 : ‖(-Complex.I : ℂ)‖ = 1 := by simp
    exact ⟨hn1, by simp [γ']⟩
  refine ⟨hγ_an, hγ'_an, hγ_der, hγ_inj, hγ'_norm, bad_theta_finite hn t, fun c₀ d₀ _ θ hθ h => ?_⟩
  have hcos : Real.cos (t + (n : ℝ) * θ) ≠ 0 := fun h0 => hθ.2 ⟨hθ.1, h0⟩
  let S_big : Set ℝ := {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) *
      Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}
  have hsub : {x : ℝ | Complex.exp ((t : ℂ) * Complex.I) *
      Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ γ '' Ioo c₀ d₀} ⊆
      S_big := by
    rintro x ⟨u, _, huq⟩
    dsimp [S_big]; rw [← huq]; dsimp [γ]; simp
  obtain ⟨hfin_big, hcard_big⟩ := line_inter_card_le hn t hQm hQd hcos h
  exact ⟨hfin_big.subset hsub, (Set.ncard_le_ncard hsub hfin_big).trans (hcard_big.trans (by omega))⟩

lemma measure_preimage_piece_sum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {γ : ℝ → ℂ} {A : Set ℝ} (hγ_inj : InjOn γ A)
    {ι : Type*} (S_fin : Finset ι) (I : ι → Set ℝ)
    (hI_sub : ∀ i ∈ S_fin, I i ⊆ A)
    (hI_disj : Set.Pairwise (S_fin : Set ι) (fun i j => Disjoint (I i) (I j)))
    (hI_meas : ∀ i ∈ S_fin,
      MeasurableSet {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' I i})
    (E_pts : Finset ℝ) (hcov : A ⊆ (⋃ i ∈ S_fin, I i) ∪ (E_pts : Set ℝ)) :
    μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' A} =
      ∑ i ∈ S_fin, μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' I i} := by
  let T : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' A}
  let T_i : ι → Set ℂ := fun i => {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' I i}
  let E_cut : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q.eval w ∈ γ '' (E_pts : Set ℝ)}
  have hE_fin : E_cut.Finite := by
    have heq : E_cut = {w : ℂ | Q.eval w ∈
        (fun z => Complex.exp (-(t : ℂ) * Complex.I) * z) '' (γ '' (E_pts : Set ℝ))} := by
      ext w; simp only [E_cut, mem_setOf_eq, mem_image]; constructor
      · rintro ⟨u, hu, hq⟩; refine ⟨γ u, ⟨u, hu, rfl⟩, ?_⟩
        rw [hq, ← mul_assoc, ← Complex.exp_add]; simp
      · rintro ⟨z, ⟨u, hu, rfl⟩, hq⟩; refine ⟨u, hu, ?_⟩
        rw [← hq, ← mul_assoc, ← Complex.exp_add]; simp
    rw [heq]; exact finite_preimage_eval hn hQm hQd (((E_pts.finite_toSet).image γ).image _)
  have hE0 : μH[1] E_cut = 0 := hausdorffMeasure_one_finite_eq_zero hE_fin
  have hsub1 : (⋃ i ∈ S_fin, T_i i) ⊆ T := by
    intro w hw; simp only [mem_iUnion] at hw; obtain ⟨i, hi, u, hu, hq⟩ := hw
    exact ⟨u, hI_sub i hi hu, hq⟩
  have hsub2 : T ⊆ (⋃ i ∈ S_fin, T_i i) ∪ E_cut := by
    intro w hw; obtain ⟨u, huA, hq⟩ := hw
    rcases hcov huA with hu_iU | huE
    · simp only [mem_iUnion] at hu_iU; obtain ⟨i, hi, huI⟩ := hu_iU
      exact Or.inl (mem_iUnion₂.mpr ⟨i, hi, ⟨u, huI, hq⟩⟩)
    · exact Or.inr ⟨u, huE, hq⟩
  have hT_eq : μH[1] T = μH[1] (⋃ i ∈ S_fin, T_i i) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    calc μH[1] T ≤ μH[1] ((⋃ i ∈ S_fin, T_i i) ∪ E_cut) := measure_mono hsub2
      _ ≤ μH[1] (⋃ i ∈ S_fin, T_i i) + μH[1] E_cut := measure_union_le _ _
      _ = μH[1] (⋃ i ∈ S_fin, T_i i) := by rw [hE0, add_zero]
  have hdisj : (S_fin : Set ι).PairwiseDisjoint T_i := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro w hwi hwj
    obtain ⟨u₁, hu₁, hq₁⟩ := hwi
    obtain ⟨u₂, hu₂, hq₂⟩ := hwj
    have hu_eq : u₁ = u₂ := hγ_inj (hI_sub i hi hu₁) (hI_sub j hj hu₂) (hq₁.trans hq₂.symm)
    exact Set.disjoint_left.mp (hI_disj hi hj hij) hu₁ (hu_eq ▸ hu₂)
  rw [hT_eq, measure_biUnion_finset (μ := (μH[1] : Measure ℂ)) hdisj hI_meas]

set_option maxHeartbeats 2400000 in
lemma L_P_int_tendsto {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {F_t : ℂ[X]}
    (hFm : F_t.Monic) (hFd : F_t.natDegree = n) {P : ℝ → ℂ[X]}
    (hP_reg : ∀ r ∈ Ioo (0 : ℝ) 1, (P r).Monic ∧ (P r).natDegree = n)
    (hP_lim : ∀ k, Tendsto (fun r : ℝ =>
      (C ((1 - r ^ 2 : ℂ)⁻¹) *
        ((P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
          C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)))).coeff k)
      (nhdsWithin 1 (Iio 1)) (nhds (F_t.coeff k)))
    {R : ℝ} (hR : 4 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    let G : ℝ → ℂ[X] := fun r =>
      C ((1 - r ^ 2 : ℂ)⁻¹) *
        ((P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
          C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)))
    let w_r : ℝ → ℂ := fun r => -(G r).coeff (n - 1) / (n : ℂ)
    let Q : ℝ → ℂ[X] := fun r => (G r).comp (X + C (w_r r))
    let w_F : ℂ := -F_t.coeff (n - 1) / (n : ℂ)
    let Q_F : ℂ[X] := F_t.comp (X + C w_F)
    let B_Q : ℝ := ∑ m ∈ Finset.range n, ‖Q_F.coeff m‖ + 1
    let L_F_R : Set ℂ := {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re = -1 / 2 ∧
      |(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im| ≤ R}
    ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      r ∈ Ioo (0 : ℝ) 1 ∧ (1 - r ^ 2) * R ≤ 1 ∧
      ∑ m ∈ Finset.range n, ‖(Q r).coeff m‖ ≤ B_Q ∧
      let σ : ℝ := 1 - r ^ 2
      let ψ₀ : ℝ := 2 * Real.arcsin (σ * R / 2)
      let L_P_int : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈
        circleZ2 r σ '' Ioo (-ψ₀) ψ₀}
      μH[1] L_P_int ≠ ⊤ ∧ μH[1] L_F_R ≠ ⊤ ∧
      |(μH[1] L_P_int).toReal - (μH[1] L_F_R).toReal| ≤ δ := by
  intro G w_r Q w_F Q_F B_Q L_F_R
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨hQF_m, hQF_d, _⟩ := centered_shift_monic_deg_coeff hn hFm hFd
  have hB_Q_pos : 0 < B_Q := by
    have hnn : 0 ≤ ∑ m ∈ Finset.range n, ‖Q_F.coeff m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [B_Q]; linarith
  let γ_inf : ℝ → ℂ := fun u => (-1 / 2 : ℂ) - (u : ℂ) * Complex.I
  let γ_inf' : ℝ → ℂ := fun _ => -Complex.I
  obtain ⟨hγinf_an, hγinf'_an, hγinf_der, hγinf_inj, hγinf'_norm, hbadθ_fin, hline_inf⟩ :=
    line_curve_props hn1 t hQF_m hQF_d R
  let L_QF_R : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' Icc (-R) R}
  let L_QF_open : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' Ioo (-R) R}
  have hLF_eq_LQF : μH[1] L_F_R = μH[1] L_QF_R := by
    have hset1 : L_QF_R = {w : ℂ | w + w_F ∈ L_F_R} := by
      ext w
      have hQv : Q_F.eval w = F_t.eval (w + w_F) := by simp [Q_F]
      simp only [L_QF_R, L_F_R, mem_setOf_eq, mem_image, mem_Icc, hQv]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, hq⟩
        have hz : Complex.exp ((t : ℂ) * Complex.I) * F_t.eval (w + w_F) = γ_inf u := hq.symm
        rw [hz]
        dsimp [γ_inf]
        refine ⟨by simp [Complex.sub_re, Complex.div_ofReal_re], ?_⟩
        simpa [Complex.sub_im] using abs_le.mpr ⟨hu1, hu2⟩
      · rintro ⟨hre, him⟩
        refine ⟨-(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval (w + w_F)).im, ?_, ?_⟩
        · have h1 := abs_le.mp him; exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
        · dsimp [γ_inf]
          generalize Complex.exp ((t : ℂ) * Complex.I) * F_t.eval (w + w_F) = z at hre ⊢
          apply Complex.ext
          · simp [hre]
          · simp
    rw [hset1, hausdorffMeasure_one_add_preimage w_F L_F_R]
  have hLQF_open_eq : μH[1] L_QF_R = μH[1] L_QF_open := by
    let E_end : Set ℂ := {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ ({γ_inf (-R), γ_inf R} : Set ℂ)}
    have hE_fin : E_end.Finite := by
      have heq : E_end = {w : ℂ | Q_F.eval w ∈ (fun z => Complex.exp (-(t : ℂ) * Complex.I) * z) ''
          ({γ_inf (-R), γ_inf R} : Set ℂ)} := by
        ext w; simp only [E_end, mem_setOf_eq, mem_image, mem_insert_iff, mem_singleton_iff]; constructor
        · rintro (h | h)
          · exact ⟨γ_inf (-R), Or.inl rfl, by rw [← h, ← mul_assoc, ← Complex.exp_add]; simp⟩
          · exact ⟨γ_inf R, Or.inr rfl, by rw [← h, ← mul_assoc, ← Complex.exp_add]; simp⟩
        · rintro ⟨z, hz, hq⟩; refine hz.elim (fun h1 => ?_) (fun h2 => ?_)
          · left; rw [← h1, ← hq, ← mul_assoc, ← Complex.exp_add]; simp
          · right; rw [← h2, ← hq, ← mul_assoc, ← Complex.exp_add]; simp
      rw [heq]; exact finite_preimage_eval hn1 hQF_m hQF_d (((Set.finite_singleton _).insert _).image _)
    have hE0 : μH[1] E_end = 0 := hausdorffMeasure_one_finite_eq_zero hE_fin
    have hsub1 : L_QF_open ⊆ L_QF_R := fun w ⟨u, hu, hq⟩ => ⟨u, Ioo_subset_Icc_self hu, hq⟩
    have hsub2 : L_QF_R ⊆ L_QF_open ∪ E_end := by
      intro w ⟨u, hu, hq⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hlo
      · exact Or.inr (Or.inl hq.symm)
      · rcases eq_or_lt_of_le hu.2 with rfl | hhi
        · exact Or.inr (Or.inr hq.symm)
        · exact Or.inl ⟨u, ⟨hlo, hhi⟩, hq⟩
    refine le_antisymm ?_ (measure_mono hsub1)
    calc μH[1] L_QF_R ≤ μH[1] (L_QF_open ∪ E_end) := measure_mono hsub2
      _ ≤ μH[1] L_QF_open + μH[1] E_end := measure_union_le _ _
      _ = μH[1] L_QF_open := by rw [hE0, add_zero]
  let B_crit_all : Finset ℂ := Q_F.derivative.roots.toFinset.image
    (fun x => Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval x)
  let B_crit : Finset ℝ := (B_crit_all.image (fun z => -z.im)).filter (fun u => u ∈ Ioo (-R) R)
  have hQ_Fd_ne0 : Q_F.derivative ≠ 0 := by
    intro h0
    have hcn : Q_F.derivative.coeff (n - 1) = (n : ℂ) * Q_F.coeff n := by
      rw [Polynomial.coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, show n - 1 + 1 = n by omega, mul_comm]
    have hlead : Q_F.coeff n = 1 := by rw [← hQF_d]; exact hQF_m.coeff_natDegree
    rw [hlead, mul_one] at hcn
    have hn_c0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoeff0 : Q_F.derivative.coeff (n - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hcoeff0] at hcn
    exact hn_c0 hcn.symm
  have hB_crit_mem : ∀ u ∈ Ioo (-R) R \ (B_crit : Set ℝ), ∀ x : ℂ, Q_F.derivative.IsRoot x →
      Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval x ≠ γ_inf u := by
    intro u ⟨hu_Ioo, hu_notB⟩ x hx hq
    apply hu_notB
    simp only [B_crit, Finset.mem_coe, Finset.mem_filter, Finset.mem_image, B_crit_all,
      Multiset.mem_toFinset]
    refine ⟨⟨Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval x,
      ⟨x, (mem_roots hQ_Fd_ne0).mpr hx, rfl⟩, ?_⟩, hu_Ioo⟩
    rw [hq]; dsimp [γ_inf]; simp [Complex.sub_im, Complex.div_ofReal_im]
  obtain ⟨m, c, hm_ge1, hc0, hcm, hc_inc, hc_disj, hc_union⟩ :=
    partition_Ioo_diff_finset B_crit.card (-R) R B_crit rfl (by linarith)
      (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
  have hc_mono : ∀ i j : ℕ, i ≤ j → j ≤ m → c i ≤ c j := by
    intro i j hij hjm
    induction hij with
    | refl => exact le_rfl
    | @step j' hij' ih => exact (ih (by omega)).trans (hc_inc j' (by omega)).le
  let gap_min : ℝ := (Finset.range m).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun s => c (s + 1) - c s)
  have hgap_pos : 0 < gap_min := (Finset.lt_inf'_iff _).mpr fun s hs =>
    sub_pos.mpr (hc_inc s (Finset.mem_range.mp hs))
  have hgap_le : ∀ s : Fin m, gap_min ≤ c (s.1 + 1) - c s.1 := fun s =>
    Finset.inf'_le _ (Finset.mem_range.mpr s.2)
  let K_cov : ℝ := Real.pi * (2 * (n : ℝ)) * (n : ℝ)
  have hK_cov_pos : 0 < K_cov := by positivity
  let η : ℝ := min (min 1 (gap_min / 4))
    (((δ / 6) / ((2 * (m : ℝ) + 2) * K_cov)) ^ n)
  have hη_pos : 0 < η := by
    dsimp [η]
    exact lt_min (lt_min one_pos (by positivity)) (pow_pos (by positivity) n)
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_gap : η ≤ gap_min / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_rpow : (2 * (m : ℝ) + 2) * K_cov * η ^ (1 / (n : ℝ)) ≤ δ / 6 := by
    have hle : η ≤ ((δ / 6) / ((2 * (m : ℝ) + 2) * K_cov)) ^ n := min_le_right _ _
    have hpow : η ^ (1 / (n : ℝ)) ≤ (δ / 6) / ((2 * (m : ℝ) + 2) * K_cov) := by
      calc η ^ (1 / (n : ℝ))
          ≤ (((δ / 6) / ((2 * (m : ℝ) + 2) * K_cov)) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow hη_pos.le hle (by positivity)
        _ = (δ / 6) / ((2 * (m : ℝ) + 2) * K_cov) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have hpos_coef : 0 < (2 * (m : ℝ) + 2) * K_cov := by positivity
    calc (2 * (m : ℝ) + 2) * K_cov * η ^ (1 / (n : ℝ))
        ≤ (2 * (m : ℝ) + 2) * K_cov * ((δ / 6) / ((2 * (m : ℝ) + 2) * K_cov)) :=
          mul_le_mul_of_nonneg_left hpow hpos_coef.le
      _ = δ / 6 := mul_div_cancel₀ _ hpos_coef.ne'
  have hη_rpow_2m : 2 * (m : ℝ) * K_cov * η ^ (1 / (n : ℝ)) ≤ δ / 6 := by
    have h1 : 2 * (m : ℝ) * K_cov ≤ (2 * (m : ℝ) + 2) * K_cov := by nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hη_pos.le _)).trans hη_rpow
  let a_s : Fin m → ℝ := fun s => c s.1 + η
  let b_s : Fin m → ℝ := fun s => c (s.1 + 1) - η
  have ha_lt_b : ∀ s : Fin m, a_s s < b_s s := fun s => by
    have hg := hgap_le s
    dsimp [a_s, b_s]; linarith
  have hIcc_sub_Ioo : ∀ s : Fin m, Icc (a_s s) (b_s s) ⊆ Ioo (c s.1) (c (s.1 + 1)) := fun s u hu => by
    dsimp [a_s, b_s] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hIoo_sub_big : ∀ s : Fin m, Ioo (c s.1) (c (s.1 + 1)) ⊆ Ioo (-R) R := fun s u hu =>
    ⟨hc0 ▸ (hc_mono 0 s.1 (Nat.zero_le _) s.isLt.le).trans_lt hu.1,
     hu.2.trans_le ((hc_mono (s.1 + 1) m s.2 le_rfl).trans_eq hcm)⟩
  have hIoo_big_sub : Ioo (-R) R ⊆ Ioo (-2 * R - 1) (2 * R + 1) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hreg_s : ∀ s : Fin m, ∀ u ∈ Icc (a_s s) (b_s s), ∀ x : ℂ, Q_F.derivative.IsRoot x →
      Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval x ≠ γ_inf u := by
    intro s u hu x hx
    have hu_Ioo : u ∈ Ioo (c s.1) (c (s.1 + 1)) := hIcc_sub_Ioo s hu
    have hu_notB : u ∉ (B_crit : Set ℝ) :=
      Set.disjoint_left.mp (hc_disj s.1 s.2) hu_Ioo
    exact hB_crit_mem u ⟨hIoo_sub_big s hu_Ioo, hu_notB⟩ x hx
  have hbr_s := fun s : Fin m =>
    curve_Icc_grid_branches hn1 hQF_m hQF_d t hγinf_an hγinf'_an hγinf_der
      (ha_lt_b s).le ((hIcc_sub_Ioo s).trans (hIoo_sub_big s) |>.trans hIoo_big_sub) (hreg_s s)
  let Ms_s : Fin m → ℕ := fun s => (hbr_s s).choose
  let γs_s : ∀ s : Fin m, Fin (Ms_s s) → Fin n → ℝ → ℂ := fun s => (hbr_s s).choose_spec.choose
  have hbr_spec := fun s : Fin m => (hbr_s s).choose_spec.choose_spec.choose_spec
  let lo_s : ∀ s : Fin m, Fin (Ms_s s) → ℝ := fun s j₀ => gridPt (a_s s) (b_s s) (Ms_s s) j₀.1
  let hi_s : ∀ s : Fin m, Fin (Ms_s s) → ℝ := fun s j₀ => gridPt (a_s s) (b_s s) (Ms_s s) (j₀.1 + 1)
  have hlo_le_hi : ∀ (s : Fin m) (j₀ : Fin (Ms_s s)), lo_s s j₀ ≤ hi_s s j₀ := fun s j₀ =>
    gridPt_mono (ha_lt_b s).le (Ms_s s) (Nat.le_succ j₀.1)
  have hcell_data : ∀ (s : Fin m) (j₀ : Fin (Ms_s s)),
      ∃ (M_z c₀ δ₀ L_lip : ℝ), 1 ≤ M_z ∧ 0 < c₀ ∧ 0 < δ₀ ∧ 0 ≤ L_lip ∧
        ∀ {Q₀ : ℂ[X]} (hQm₀ : Q₀.Monic) (hQd₀ : Q₀.natDegree = n) {γ₀ γ₀' : ℝ → ℂ}
          {η_Q η_Q' η_γ η_d : ℝ}, 0 ≤ η_Q → 0 ≤ η_Q' → 0 ≤ η_γ → 0 ≤ η_d →
          η_Q + η_γ ≤ c₀ * δ₀ / 4 → η_Q' ≤ c₀ / 4 →
          (∀ w ∈ Metric.closedBall (0 : ℂ) (M_z + 1),
            ‖Q₀.eval w - Q_F.eval w‖ ≤ η_Q ∧ ‖Q₀.derivative.eval w - Q_F.derivative.eval w‖ ≤ η_Q') →
          (∀ u ∈ Icc (lo_s s j₀) (hi_s s j₀), ‖γ₀ u - ((-1 / 2 : ℂ) - (u : ℂ) * Complex.I)‖ ≤ η_γ ∧
            ‖γ₀' u - (-Complex.I)‖ ≤ η_d) →
          (∀ u ∈ Icc (lo_s s j₀) (hi_s s j₀), ∀ x : ℂ, Q₀.derivative.IsRoot x →
            Complex.exp ((t : ℂ) * Complex.I) * Q₀.eval x ≠ γ₀ u) ∧
          (IntervalIntegrable (fun u => ((Q₀ - C (Complex.exp (-(t : ℂ) * Complex.I) * γ₀ u)).roots.map
            (fun w : ℂ => ‖γ₀' u‖ / ‖Q₀.derivative.eval w‖)).sum) volume (lo_s s j₀) (hi_s s j₀) →
           |((∫ u in (lo_s s j₀)..(hi_s s j₀), ((Q₀ - C (Complex.exp (-(t : ℂ) * Complex.I) * γ₀ u)).roots.map
              (fun w : ℂ => ‖γ₀' u‖ / ‖Q₀.derivative.eval w‖)).sum) -
            (∫ u in (lo_s s j₀)..(hi_s s j₀), ∑ k : Fin n, (1 : ℝ) / ‖Q_F.derivative.eval (γs_s s j₀ k u)‖))| ≤
              (hi_s s j₀ - lo_s s j₀) * (n : ℝ) * (η_d / (c₀ / 2) +
                (η_Q' + L_lip * (2 * (η_Q + η_γ) / c₀)) / (c₀ * (c₀ / 2)))) := by
    intro s j₀
    have hMs_pos := (hbr_spec s).choose_spec.choose_spec.1
    have hbr_props := (hbr_spec s).choose_spec.choose_spec.2.2.1 j₀
    have hbr_inj := (hbr_spec s).choose_spec.choose_spec.2.2.2.1 j₀
    have hsub_j : Icc (lo_s s j₀) (hi_s s j₀) ⊆ Ioo ((hbr_spec s).choose j₀) ((hbr_spec s).choose_spec.choose j₀) := by
      have hlo_lt := ((hbr_spec s).choose_spec.choose_spec.2.1 j₀).1
      have hhi_lt := ((hbr_spec s).choose_spec.choose_spec.2.1 j₀).2.1
      exact fun u hu => ⟨lt_of_lt_of_le hlo_lt hu.1, lt_of_le_of_lt hu.2 hhi_lt⟩
    refine contraction_cell_integral_bound hn t hQF_m hQF_d (hlo_le_hi s j₀) (z_inf := γs_s s j₀) ?_ ?_ ?_ ?_
    · intro k; exact (hbr_props k).1.continuousOn.mono hsub_j
    · intro k u hu; exact ((hbr_props k).2.2.2 u hu).2.1
    · intro k u hu; exact ((hbr_props k).2.2.2 u hu).1
    · intro u hu; exact hbr_inj u hu
  let ι_cell := (s : Fin m) × Fin (Ms_s s)
  have hcell_ne : (Finset.univ : Finset ι_cell).Nonempty := by
    let s0 : Fin m := ⟨0, by omega⟩
    have hMs0 : 0 < Ms_s s0 := (hbr_spec s0).choose_spec.choose_spec.1
    exact ⟨⟨s0, ⟨0, hMs0⟩⟩, Finset.mem_univ _⟩
  let M_z_cell : ι_cell → ℝ := fun p => (hcell_data p.1 p.2).choose
  let c₀_cell : ι_cell → ℝ := fun p => (hcell_data p.1 p.2).choose_spec.choose
  let δ₀_cell : ι_cell → ℝ := fun p => (hcell_data p.1 p.2).choose_spec.choose_spec.choose
  let L_cell : ι_cell → ℝ := fun p => (hcell_data p.1 p.2).choose_spec.choose_spec.choose_spec.choose
  let M_max : ℝ := (Finset.univ : Finset ι_cell).sup' hcell_ne M_z_cell
  let c₀_min : ℝ := (Finset.univ : Finset ι_cell).inf' hcell_ne c₀_cell
  let δ₀_min : ℝ := (Finset.univ : Finset ι_cell).inf' hcell_ne δ₀_cell
  let L_max : ℝ := (Finset.univ : Finset ι_cell).sup' hcell_ne L_cell
  have hM_max_ge1 : 1 ≤ M_max := by
    obtain ⟨p0, hp0⟩ := hcell_ne
    exact ((hcell_data p0.1 p0.2).choose_spec.choose_spec.choose_spec.choose_spec.1).trans
      (Finset.le_sup' M_z_cell hp0)
  have hc₀_min_pos : 0 < c₀_min := (Finset.lt_inf'_iff _).mpr fun p _ =>
    (hcell_data p.1 p.2).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hδ₀_min_pos : 0 < δ₀_min := (Finset.lt_inf'_iff _).mpr fun p _ =>
    (hcell_data p.1 p.2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hL_max_nn : 0 ≤ L_max := by
    obtain ⟨p0, hp0⟩ := hcell_ne
    exact ((hcell_data p0.1 p0.2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1).trans
      (Finset.le_sup' L_cell hp0)
  let denom_cell : ℝ := max (2 * (n : ℝ) * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2)))) 1
  have hdenom_pos : 0 < denom_cell := by positivity
  let η_tol : ℝ := min (min (c₀_min * δ₀_min / 8) (c₀_min / 4)) ((δ / 6) / denom_cell)
  have hη_tol_pos : 0 < η_tol := by dsimp [η_tol]; positivity
  have h_G_ev : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), r ∈ Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr zero_lt_one)) fun r hr hr_iio => ⟨hr, hr_iio⟩)
  have h_Q_lim : ∀ k, Tendsto (fun r => (Q r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (Q_F.coeff k)) :=
    Q_coeff_tendsto hn t hFm hFd hP_reg hP_lim
  have h_coeff_B : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), ∑ m ∈ Finset.range n, ‖(Q r).coeff m‖ ≤ B_Q := by
    have htend : Tendsto (fun r => ∑ m ∈ Finset.range n, ‖(Q r).coeff m‖)
        (nhdsWithin 1 (Iio 1)) (nhds (∑ m ∈ Finset.range n, ‖Q_F.coeff m‖)) :=
      tendsto_finset_sum_nhds (Finset.range n) fun m _ => (h_Q_lim m).norm
    exact htend.eventually (gt_mem_nhds (by dsimp [B_Q]; linarith)) |>.mono fun r hr => hr.le
  have h_unif_Q : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      ∀ w ∈ Metric.closedBall (0 : ℂ) (M_max + 1),
        ‖(Q r).eval w - Q_F.eval w‖ ≤ η_tol ∧ ‖(Q r).derivative.eval w - Q_F.derivative.eval w‖ ≤ η_tol := by
    have h1 : Tendsto (fun r => ∑ m ∈ Finset.range (n + 1), ‖(Q r).coeff m - Q_F.coeff m‖ * (M_max + 1) ^ m)
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have hz : ∑ m ∈ Finset.range (n + 1), (0 : ℝ) * (M_max + 1) ^ m = 0 := by simp
      rw [← hz]
      refine tendsto_finset_sum_nhds _ fun m _ => ?_
      have h0 : Tendsto (fun r => ‖(Q r).coeff m - Q_F.coeff m‖)
          (nhdsWithin 1 (Iio 1)) (nhds 0) := by
        simpa [sub_self, norm_zero] using ((h_Q_lim m).sub (tendsto_const_nhds (x := Q_F.coeff m))).norm
      exact h0.mul tendsto_const_nhds
    have h2 : Tendsto (fun r => ∑ m ∈ Finset.range n,
          ((m + 1 : ℕ) : ℝ) * ‖(Q r).coeff (m + 1) - Q_F.coeff (m + 1)‖ * (M_max + 1) ^ m)
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have hz : ∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ) * (0 : ℝ) * (M_max + 1) ^ m = 0 := by simp
      rw [← hz]
      refine tendsto_finset_sum_nhds _ fun m _ => ?_
      have h0 : Tendsto (fun r => ‖(Q r).coeff (m + 1) - Q_F.coeff (m + 1)‖)
          (nhdsWithin 1 (Iio 1)) (nhds 0) := by
        simpa [sub_self, norm_zero] using ((h_Q_lim (m + 1)).sub (tendsto_const_nhds (x := Q_F.coeff (m + 1)))).norm
      exact (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
    have hev1 := h1.eventually (gt_mem_nhds hη_tol_pos)
    have hev2 := h2.eventually (gt_mem_nhds hη_tol_pos)
    refine (h_G_ev.and (hev1.and hev2)).mono fun r ⟨hr, hr1, hr2⟩ w hw => ?_
    obtain ⟨hGm, hGd⟩ := G_monic_deg hn t (hP_reg r hr).1 (hP_reg r hr).2 hr
    obtain ⟨hQm, hQd, _⟩ := centered_shift_monic_deg_coeff hn hGm hGd
    have hbd := poly_eval_diff_le_coeffs (Q r) Q_F hQd.le hQF_d.le (by positivity) w hw
    exact ⟨hbd.1.trans hr1.le, hbd.2.trans hr2.le⟩
  have hσ_lim : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h0 : (1 : ℝ) - 1 ^ 2 = 0 := by ring
    rw [← h0]
    exact (tendsto_const_nhds.sub (tendsto_id.pow 2)).mono_left nhdsWithin_le_nhds
  have h_small_r : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      (1 - r ^ 2) * (2 * R + 1) ≤ 1 ∧
      2 * (1 - r ^ 2) ^ 2 * R ^ 3 ≤ η / 2 ∧
      (1 - r) / 2 + (1 - r ^ 2) * (2 * R + 1) ^ 2 + (1 - r ^ 2) ^ 2 * (2 * R + 1) ^ 3 ≤ min 1 η_tol ∧
      (1 - r ^ 2) * (2 * R + 1) ≤ η_tol := by
    have h1r_lim : Tendsto (fun r : ℝ => (1 - r) / 2 + (1 - r ^ 2) * (2 * R + 1) ^ 2 +
        (1 - r ^ 2) ^ 2 * (2 * R + 1) ^ 3) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have h0 : (1 - (1 : ℝ)) / 2 + 0 * (2 * R + 1) ^ 2 + 0 ^ 2 * (2 * R + 1) ^ 3 = 0 := by ring
      rw [← h0]
      exact ((((tendsto_const_nhds.sub tendsto_id).div_const 2).mono_left nhdsWithin_le_nhds).add
        (hσ_lim.mul tendsto_const_nhds)).add ((hσ_lim.pow 2).mul tendsto_const_nhds)
    have h2r_lim : Tendsto (fun r : ℝ => 2 * (1 - r ^ 2) ^ 2 * R ^ 3) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have h0 : 2 * (0 : ℝ) ^ 2 * R ^ 3 = 0 := by ring
      rw [← h0]; exact (tendsto_const_nhds.mul (hσ_lim.pow 2)).mul tendsto_const_nhds
    have h3r_lim : Tendsto (fun r : ℝ => (1 - r ^ 2) * (2 * R + 1)) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have h0 : (0 : ℝ) * (2 * R + 1) = 0 := by ring
      rw [← h0]; exact hσ_lim.mul tendsto_const_nhds
    refine ((h3r_lim.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1))).and
      ((h2r_lim.eventually (gt_mem_nhds (by positivity))).and
        ((h1r_lim.eventually (gt_mem_nhds (lt_min one_pos hη_tol_pos))).and
          (h3r_lim.eventually (gt_mem_nhds hη_tol_pos))))).mono fun r ⟨h1, h2, h3, h4⟩ =>
      ⟨h1.le, h2.le, h3.le, h4.le⟩
  refine (h_G_ev.and (h_coeff_B.and (h_unif_Q.and h_small_r))).mono
    fun r ⟨hr, hcoeff_B, hunif_Q, hσR2, hu_diff_bd, hγ_err_bd, hγ'_err_bd⟩ => ?_
  have hσ_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  have hσR : (1 - r ^ 2) * R ≤ 1 := hσR2.trans' (mul_le_mul_of_nonneg_left (by linarith) hσ_pos.le)
  refine ⟨hr, hσR, hcoeff_B, ?_⟩
  dsimp only
  let σ : ℝ := 1 - r ^ 2
  let ψ₀ : ℝ := 2 * Real.arcsin (σ * R / 2)
  let u₀ : ℝ := ψ₀ / σ
  obtain ⟨hu_ge_R, hu_le_2R, hu_diff, hcu_bd⟩ := circle_u_bounds hr (by linarith : 0 < R) hσR
  have hu_sub_R_le : u₀ - R ≤ η / 2 := hu_diff.trans hu_diff_bd
  obtain ⟨hGm, hGd⟩ := G_monic_deg hn t (hP_reg r hr).1 (hP_reg r hr).2 hr
  obtain ⟨hQm, hQd, _⟩ := centered_shift_monic_deg_coeff hn hGm hGd
  let γ_r : ℝ → ℂ := fun u => circleZ2 r σ (σ * u)
  let γ_r' : ℝ → ℂ := fun u => circleZDeriv σ (σ * u) * (σ : ℂ)
  obtain ⟨hγr_an, hγr'_an, hγr_der, hγr_inj, hγr'_norm, hline_r⟩ :=
    circleZ2_line_curve_props hn1 t hQm hQd hr (by linarith : 0 < R) hσR2
  let M_in : ℝ := B_Q + 2 * R + 5
  have hM_in_pos : 0 < M_in := by dsimp [M_in]; linarith
  have hS_bd_F : ∀ c₀ d₀ : ℝ, Ioo c₀ d₀ ⊆ Ioo (-R - 1) (R + 1) →
      {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' Ioo c₀ d₀} ⊆
        Metric.closedBall 0 M_in := by
    intro c₀ d₀ hcd w ⟨u, hu, hq⟩
    have hu_in := hcd hu
    have hnorm_Q : ‖Q_F.eval w‖ ≤ R + 3 := by
      have h1 : ‖Q_F.eval w‖ = ‖Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h1, ← hq]; dsimp [γ_inf]
      calc ‖(-1 / 2 : ℂ) - (u : ℂ) * Complex.I‖
          ≤ ‖(-1 / 2 : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = 1 / 2 + |u| := by
            rw [norm_div, norm_neg, norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
              Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_mul, Complex.norm_I,
              mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 / 2 + (R + 1) := by linarith [(abs_le.mpr ⟨by linarith [hu_in.1], hu_in.2.le⟩ : |u| ≤ R + 1)]
        _ ≤ R + 3 := by linarith
    have hBF : ∑ m ∈ Finset.range n, ‖Q_F.coeff m‖ ≤ B_Q := by dsimp [B_Q]; linarith
    have hw_bd := (monic_eval_norm_le_explicit hn1 hQF_m hQF_d hBF (by linarith) w hnorm_Q).trans
      (max_le (show 1 ≤ M_in by dsimp [M_in]; linarith) (show B_Q + (R + 3) + 1 ≤ M_in by dsimp [M_in]; linarith))
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [M_in]; linarith
  have hS_bd_r : ∀ c₀ d₀ : ℝ, Ioo c₀ d₀ ⊆ Ioo (-2 * R - 1) (2 * R + 1) →
      {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Ioo c₀ d₀} ⊆
        Metric.closedBall 0 M_in := by
    intro c₀ d₀ hcd w ⟨u, hu, hq⟩
    have hu_in := hcd hu
    have hnorm_Q : ‖(Q r).eval w‖ ≤ 2 * R + 3 := by
      have h1 : ‖(Q r).eval w‖ = ‖Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h1, ← hq]
      have hdiff : ‖γ_r u - γ_inf u‖ ≤ 1 :=
        (hcu_bd u (Ioo_subset_Icc_self hu_in)).1.trans (hγ_err_bd.trans (min_le_left _ _))
      have hinf_bd : ‖γ_inf u‖ ≤ 1 / 2 + (2 * R + 1) := by
        dsimp [γ_inf]
        calc ‖(-1 / 2 : ℂ) - (u : ℂ) * Complex.I‖
            ≤ ‖(-1 / 2 : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_sub_le _ _
          _ = 1 / 2 + |u| := by
              rw [norm_div, norm_neg, norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
                Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 / 2 + (2 * R + 1) := by linarith [(abs_le.mpr ⟨by linarith [hu_in.1], hu_in.2.le⟩ : |u| ≤ 2 * R + 1)]
      calc ‖γ_r u‖ = ‖γ_inf u + (γ_r u - γ_inf u)‖ := by ring_nf
        _ ≤ ‖γ_inf u‖ + ‖γ_r u - γ_inf u‖ := norm_add_le _ _
        _ ≤ (1 / 2 + (2 * R + 1)) + 1 := add_le_add hinf_bd hdiff
        _ ≤ 2 * R + 3 := by linarith
    have hw_bd := (monic_eval_norm_le_explicit hn1 hQm hQd hcoeff_B (by linarith) w hnorm_Q).trans
      (max_le (show 1 ≤ M_in by dsimp [M_in]; linarith) (show B_Q + (2 * R + 3) + 1 ≤ M_in by dsimp [M_in]; linarith))
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [M_in]; linarith
  -- Partition `Ioo (-R) R` into `3 * m` pieces and `Ioo (-u₀) u₀` into `3 * m + 2` pieces
  let piece : Fin m × Fin 3 → Set ℝ := fun p =>
    if p.2 = 0 then Ioo (c p.1.1) (a_s p.1)
    else if p.2 = 1 then Icc (a_s p.1) (b_s p.1)
    else Ioo (b_s p.1) (c (p.1.1 + 1))
  have hpiece_sub_c : ∀ p : Fin m × Fin 3, piece p ⊆ Ioo (c p.1.1) (c (p.1.1 + 1)) := by
    intro ⟨s, j⟩ u hu
    have h1 := ha_lt_b s
    dsimp [piece] at hu
    fin_cases j <;> simp at hu
    · exact ⟨hu.1, hu.2.trans (h1.trans (by dsimp [b_s]; linarith))⟩
    · exact ⟨by dsimp [a_s] at hu; linarith [hu.1], by dsimp [b_s] at hu; linarith [hu.2]⟩
    · exact ⟨(by dsimp [a_s] at h1; linarith [h1, hu.1]), hu.2⟩
  have hpiece_disj : Set.Pairwise (Finset.univ : Finset (Fin m × Fin 3))
      (fun p q => Disjoint (piece p) (piece q)) := by
    rintro ⟨s₁, j₁⟩ _ ⟨s₂, j₂⟩ _ hne
    rw [Set.disjoint_left]; intro u hu₁ hu₂
    by_cases hs : s₁ = s₂
    · subst hs
      have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
      dsimp [piece] at hu₁ hu₂
      fin_cases j₁ <;> fin_cases j₂ <;> simp at hjne hu₁ hu₂ <;> linarith [ha_lt_b s₁]
    · have h1 := hpiece_sub_c ⟨s₁, j₁⟩ hu₁
      have h2 := hpiece_sub_c ⟨s₂, j₂⟩ hu₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with hlt | hgt
      · have := hc_mono (s₁.1 + 1) s₂.1 hlt (by omega); linarith [h1.2, h2.1]
      · have := hc_mono (s₂.1 + 1) s₁.1 hgt (by omega); linarith [h2.2, h1.1]
  let E_F : Finset ℝ :=
    ((Finset.range (m + 1)).image c) ∪ (Finset.univ.image a_s) ∪ (Finset.univ.image b_s)
  have hIoo_c_loc : ∀ u ∈ Ioo (-R) R, ∃ s : Fin m, u ∈ Ico (c s.1) (c (s.1 + 1)) := by
    intro u hu
    have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ m → u ∈ Ico (c 0) (c k) →
        ∃ s : Fin m, s.1 < k ∧ u ∈ Ico (c s.1) (c (s.1 + 1)) := by
      intro k hk1 hkm hmem
      induction k with
      | zero => omega
      | succ k' ih =>
        by_cases hk'0 : k' = 0
        · subst hk'0; exact ⟨⟨0, hm_ge1⟩, Nat.zero_lt_one, hmem⟩
        · by_cases hlt : u < c k'
          · obtain ⟨s, hsk, hs⟩ := ih (by omega) (by omega) ⟨hmem.1, hlt⟩
            exact ⟨s, by omega, hs⟩
          · exact ⟨⟨k', hkm⟩, Nat.lt_succ_self _, ⟨not_lt.mp hlt, hmem.2⟩⟩
    obtain ⟨s, _, hs⟩ := hrec m hm_ge1 le_rfl ⟨by rw [hc0]; exact hu.1.le, by rw [hcm]; exact hu.2⟩
    exact ⟨s, hs⟩
  have hcov_F : Ioo (-R) R ⊆
      (⋃ p ∈ (Finset.univ : Finset (Fin m × Fin 3)), piece p) ∪ (E_F : Set ℝ) := by
    intro u hu
    obtain ⟨s, hs⟩ := hIoo_c_loc u hu
    rcases eq_or_lt_of_le hs.1 with rfl | hlo
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨s.1, Finset.mem_range.mpr (by omega), rfl⟩))))
    · rcases lt_trichotomy u (a_s s) with hlt1 | rfl | hgt1
      · exact Or.inl (mem_iUnion₂.mpr ⟨(s, 0), Finset.mem_univ _, by simp [piece, hlo, hlt1]⟩)
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩))))
      · rcases lt_trichotomy u (b_s s) with hlt2 | rfl | hgt2
        · exact Or.inl (mem_iUnion₂.mpr ⟨(s, 1), Finset.mem_univ _, by simp [piece, hgt1.le, hlt2.le]⟩)
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)))
        · exact Or.inl (mem_iUnion₂.mpr ⟨(s, 2), Finset.mem_univ _, by simp [piece, hgt2, hs.2]⟩)
  let piece_r : Sum (Fin m × Fin 3) Bool → Set ℝ := fun q => match q with
    | Sum.inl p => piece p
    | Sum.inr true => Ioo (-u₀) (-R)
    | Sum.inr false => Ioo R u₀
  have hpiece_r_sub : ∀ q ∈ (Finset.univ : Finset (Sum (Fin m × Fin 3) Bool)),
      piece_r q ⊆ Ioo (-u₀) u₀ := by
    rintro (p | b) _ u hu
    · have h1 := hIoo_sub_big p.1 (hpiece_sub_c p hu)
      exact ⟨(neg_le_neg hu_ge_R).trans_lt h1.1, h1.2.trans_le hu_ge_R⟩
    · cases b <;> dsimp [piece_r] at hu
      · exact ⟨(by linarith [hu.1, hu_ge_R]), hu.2⟩
      · exact ⟨hu.1, by linarith [hu.2, hu_ge_R]⟩
  have hpiece_r_disj : Set.Pairwise (Finset.univ : Finset (Sum (Fin m × Fin 3) Bool))
      (fun q₁ q₂ => Disjoint (piece_r q₁) (piece_r q₂)) := by
    rintro (p₁ | b₁) _ (p₂ | b₂) _ hne
    · exact hpiece_disj (Finset.mem_univ p₁) (Finset.mem_univ p₂) (fun h => hne (by rw [h]))
    · cases b₂ <;> rw [Set.disjoint_left] <;> intro u hu₁ hu₂ <;>
        have h1 := hIoo_sub_big p₁.1 (hpiece_sub_c p₁ hu₁) <;> dsimp [piece_r] at hu₂ <;>
        linarith [h1.1, h1.2, hu₂.1, hu₂.2]
    · cases b₁ <;> rw [Set.disjoint_left] <;> intro u hu₁ hu₂ <;>
        have h2 := hIoo_sub_big p₂.1 (hpiece_sub_c p₂ hu₂) <;> dsimp [piece_r] at hu₁ <;>
        linarith [h2.1, h2.2, hu₁.1, hu₁.2]
    · cases b₁ <;> cases b₂
      · exact (hne rfl).elim
      · rw [Set.disjoint_left]; intro u hu₁ hu₂; dsimp [piece_r] at hu₁ hu₂; linarith [hu₁.1, hu₂.2]
      · rw [Set.disjoint_left]; intro u hu₁ hu₂; dsimp [piece_r] at hu₁ hu₂; linarith [hu₁.2, hu₂.1]
      · exact (hne rfl).elim
  let E_r : Finset ℝ := insert (-R) (insert R E_F)
  have hcov_r : Ioo (-u₀) u₀ ⊆
      (⋃ q ∈ (Finset.univ : Finset (Sum (Fin m × Fin 3) Bool)), piece_r q) ∪ (E_r : Set ℝ) := by
    intro u hu
    rcases lt_trichotomy u (-R) with hltL | rfl | hgtL
    · exact Or.inl (mem_iUnion₂.mpr ⟨Sum.inr true, Finset.mem_univ _, ⟨hu.1, hltL⟩⟩)
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    · rcases lt_trichotomy u R with hltR | rfl | hgtR
      · rcases hcov_F ⟨hgtL, hltR⟩ with h1 | h2
        · rcases mem_iUnion₂.mp h1 with ⟨p, _, hp⟩
          exact Or.inl (mem_iUnion₂.mpr ⟨Sum.inl p, Finset.mem_univ _, hp⟩)
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2)))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Or.inl (mem_iUnion₂.mpr ⟨Sum.inr false, Finset.mem_univ _, ⟨hgtR, hu.2⟩⟩)
  -- Split `μH[1] L_QF_open` and `μH[1] L_P_int` into pieces
  have hγinf_cont : Continuous γ_inf :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hγr_cont : ∀ u, ContinuousAt γ_r u := fun u => by
    exact ((circleZ2_analyticOnNhd r σ (σ * u) trivial).comp
      ((analyticAt_const.mul analyticAt_id) : AnalyticAt ℝ (fun v : ℝ => σ * v) u)).continuousAt
  have hγr_cont' : Continuous γ_r := continuous_iff_continuousAt.mpr hγr_cont
  have hI_meas_F : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin 3)),
      MeasurableSet {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece p} := by
    rintro ⟨s, j⟩ _; dsimp only [piece]
    fin_cases j <;> dsimp only
    · exact measurableSet_curve_preimage_Ioo t hγinf_cont.continuousOn
    · exact measurableSet_curve_preimage_Icc t hγinf_cont.continuousOn
    · exact measurableSet_curve_preimage_Ioo t hγinf_cont.continuousOn
  have hI_meas_r : ∀ q ∈ (Finset.univ : Finset (Sum (Fin m × Fin 3) Bool)),
      MeasurableSet {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece_r q} := by
    rintro (⟨s, j⟩ | b) _
    · dsimp only [piece_r, piece]
      fin_cases j <;> dsimp only
      · exact measurableSet_curve_preimage_Ioo t hγr_cont'.continuousOn
      · exact measurableSet_curve_preimage_Icc t hγr_cont'.continuousOn
      · exact measurableSet_curve_preimage_Ioo t hγr_cont'.continuousOn
    · cases b <;> dsimp only [piece_r] <;> exact measurableSet_curve_preimage_Ioo t hγr_cont'.continuousOn
  have hL_QF_sum : μH[1] L_QF_open =
      ∑ p : Fin m × Fin 3,
        μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece p} :=
    measure_preimage_piece_sum hn1 t hQF_m hQF_d (hγinf_inj.mono (hIoo_big_sub))
      Finset.univ piece (fun p _ => (hpiece_sub_c p).trans (hIoo_sub_big p.1))
      hpiece_disj hI_meas_F E_F hcov_F
  have hIoo_u0_sub : Ioo (-u₀) u₀ ⊆ Ioo (-2 * R - 1) (2 * R + 1) := fun u hu =>
    ⟨by linarith [hu.1, hu_le_2R], by linarith [hu.2, hu_le_2R]⟩
  have hL_P_int_eq : {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈
        circleZ2 r σ '' Ioo (-ψ₀) ψ₀} =
      {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Ioo (-u₀) u₀} := by
    ext w; simp only [mem_setOf_eq, mem_image, mem_Ioo]; constructor
    · rintro ⟨ψ, hψ, hq⟩
      refine ⟨ψ / σ, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hσ_pos, neg_mul]; dsimp [u₀]; rw [div_mul_cancel₀ _ hσ_pos.ne']; exact hψ.1
      · rw [div_lt_iff₀ hσ_pos]; dsimp [u₀]; rw [div_mul_cancel₀ _ hσ_pos.ne']; exact hψ.2
      · dsimp [γ_r]; rwa [mul_div_cancel₀ _ hσ_pos.ne']
    · rintro ⟨u, hu, hq⟩
      refine ⟨σ * u, ⟨?_, ?_⟩, hq⟩
      · have hmul := mul_lt_mul_of_pos_left hu.1 hσ_pos
        have hu0 : σ * u₀ = ψ₀ := by dsimp [u₀]; exact mul_div_cancel₀ _ hσ_pos.ne'
        linarith
      · have hmul := mul_lt_mul_of_pos_left hu.2 hσ_pos
        have hu0 : σ * u₀ = ψ₀ := by dsimp [u₀]; exact mul_div_cancel₀ _ hσ_pos.ne'
        linarith
  have hL_Pr_sum : μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈
        circleZ2 r σ '' Ioo (-ψ₀) ψ₀} =
      ∑ q : Sum (Fin m × Fin 3) Bool,
        μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece_r q} := by
    rw [hL_P_int_eq]
    exact measure_preimage_piece_sum hn1 t hQm hQd (hγr_inj.mono hIoo_u0_sub)
      Finset.univ piece_r hpiece_r_sub hpiece_r_disj hI_meas_r E_r hcov_r
  -- Bound each piece and compare the good intervals
  have hF_tiny0 : ∀ s : Fin m,
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 0)} ≠ ⊤ ∧
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 0)}).toReal ≤
        K_cov * η ^ (1 / (n : ℝ)) := by
    intro s
    have hpiece0 : piece (s, 0) = Ioo (c s.1) (a_s s) := if_pos rfl
    have hsub : Ioo (c s.1) (a_s s) ⊆ Ioo (-2 * R - 1) (2 * R + 1) :=
      (show Ioo (c s.1) (a_s s) ⊆ Ioo (c s.1) (c (s.1 + 1)) from
        fun u hu => hpiece_sub_c (s, 0) (hpiece0 ▸ hu)).trans
        ((hIoo_sub_big s).trans hIoo_big_sub)
    have hsub1 : Ioo (c s.1) (a_s s) ⊆ Ioo (-R - 1) (R + 1) :=
      (show Ioo (c s.1) (a_s s) ⊆ Ioo (c s.1) (c (s.1 + 1)) from
        fun u hu => hpiece_sub_c (s, 0) (hpiece0 ▸ hu)).trans
        ((hIoo_sub_big s).trans (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    have hcov_γ : ∀ u ∈ Ioo (c s.1) (a_s s), ‖γ_inf u - γ_inf ((c s.1 + a_s s) / 2)‖ ≤ η := by
      intro u hu
      have heq : ‖γ_inf u - γ_inf ((c s.1 + a_s s) / 2)‖ = |u - (c s.1 + a_s s) / 2| := by
        dsimp [γ_inf]
        rw [show (-1 / 2 : ℂ) - (u : ℂ) * Complex.I - ((-1 / 2 : ℂ) - (((c s.1 + a_s s) / 2 : ℝ) : ℂ) * Complex.I) =
          -(((u - (c s.1 + a_s s) / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [heq, abs_le]; dsimp [a_s] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
    rw [hpiece0]
    simpa only [K_cov, mul_assoc, Nat.cast_mul, Nat.cast_ofNat] using
      curve_ball_cover_le hn1 hQF_m hQF_d t hγinf_an hγinf'_an hγinf_der hγinf_inj
        (fun u hu => (hγinf'_norm u hu).2) hsub hη_pos.le hcov_γ hM_in_pos (hS_bd_F _ _ hsub1)
        hbadθ_fin (hline_inf _ _ hsub)
  have hF_tiny2 : ∀ s : Fin m,
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 2)} ≠ ⊤ ∧
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 2)}).toReal ≤
        K_cov * η ^ (1 / (n : ℝ)) := by
    intro s
    have hpiece2 : piece (s, 2) = Ioo (b_s s) (c (s.1 + 1)) := by
      simp [piece]
    have hsub : Ioo (b_s s) (c (s.1 + 1)) ⊆ Ioo (-2 * R - 1) (2 * R + 1) :=
      (show Ioo (b_s s) (c (s.1 + 1)) ⊆ Ioo (c s.1) (c (s.1 + 1)) from
        fun u hu => hpiece_sub_c (s, 2) (hpiece2 ▸ hu)).trans
        ((hIoo_sub_big s).trans hIoo_big_sub)
    have hsub1 : Ioo (b_s s) (c (s.1 + 1)) ⊆ Ioo (-R - 1) (R + 1) :=
      (show Ioo (b_s s) (c (s.1 + 1)) ⊆ Ioo (c s.1) (c (s.1 + 1)) from
        fun u hu => hpiece_sub_c (s, 2) (hpiece2 ▸ hu)).trans
        ((hIoo_sub_big s).trans (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    have hcov_γ : ∀ u ∈ Ioo (b_s s) (c (s.1 + 1)), ‖γ_inf u - γ_inf ((b_s s + c (s.1 + 1)) / 2)‖ ≤ η := by
      intro u hu
      have heq : ‖γ_inf u - γ_inf ((b_s s + c (s.1 + 1)) / 2)‖ = |u - (b_s s + c (s.1 + 1)) / 2| := by
        dsimp [γ_inf]
        rw [show (-1 / 2 : ℂ) - (u : ℂ) * Complex.I - ((-1 / 2 : ℂ) - (((b_s s + c (s.1 + 1)) / 2 : ℝ) : ℂ) * Complex.I) =
          -(((u - (b_s s + c (s.1 + 1)) / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [heq, abs_le]; dsimp [b_s] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
    rw [hpiece2]
    simpa only [K_cov, mul_assoc, Nat.cast_mul, Nat.cast_ofNat] using
      curve_ball_cover_le hn1 hQF_m hQF_d t hγinf_an hγinf'_an hγinf_der hγinf_inj
        (fun u hu => (hγinf'_norm u hu).2) hsub hη_pos.le hcov_γ hM_in_pos (hS_bd_F _ _ hsub1)
        hbadθ_fin (hline_inf _ _ hsub)
  have hγr_lip : ∀ u v : ℝ, u ∈ Ioo (-2 * R - 1) (2 * R + 1) → v ∈ Ioo (-2 * R - 1) (2 * R + 1) →
      ‖γ_r u - γ_r v‖ ≤ ‖u - v‖ := by
    intro u v hu hv
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x hx => (hγr_der x hx).differentiableAt)
      (fun x hx => by rw [(hγr_der x hx).deriv]; exact (hγr'_norm x hx).1.le)
      (convex_Ioo _ _) hv hu
    rwa [one_mul] at h1
  have hr_tiny0 : ∀ s : Fin m,
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 0)} ≠ ⊤ ∧
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 0)}).toReal ≤
        K_cov * η ^ (1 / (n : ℝ)) := by
    intro s
    have hpiece0 : piece (s, 0) = Ioo (c s.1) (a_s s) := if_pos rfl
    have hsub : Ioo (c s.1) (a_s s) ⊆ Ioo (-2 * R - 1) (2 * R + 1) :=
      (show Ioo (c s.1) (a_s s) ⊆ Ioo (c s.1) (c (s.1 + 1)) from
        fun u hu => hpiece_sub_c (s, 0) (hpiece0 ▸ hu)).trans
        ((hIoo_sub_big s).trans hIoo_big_sub)
    have hcov_γ : ∀ u ∈ Ioo (c s.1) (a_s s), ‖γ_r u - γ_r ((c s.1 + a_s s) / 2)‖ ≤ η := by
      intro u hu
      have hmid : (c s.1 + a_s s) / 2 ∈ Ioo (c s.1) (a_s s) := by
        dsimp [a_s] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
      refine (hγr_lip u ((c s.1 + a_s s) / 2) (hsub hu) (hsub hmid)).trans ?_
      rw [Real.norm_eq_abs, abs_le]; dsimp [a_s] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
    rw [hpiece0]
    simpa only [K_cov, mul_assoc, Nat.cast_mul, Nat.cast_ofNat] using
      curve_ball_cover_le hn1 hQm hQd t hγr_an hγr'_an hγr_der hγr_inj
        (fun u hu => (hγr'_norm u hu).2) hsub hη_pos.le hcov_γ hM_in_pos (hS_bd_r _ _ hsub)
        Set.finite_empty (hline_r _ _ hsub)
  have hr_tiny2 : ∀ s : Fin m,
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 2)} ≠ ⊤ ∧
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 2)}).toReal ≤
        K_cov * η ^ (1 / (n : ℝ)) := by
    intro s
    have hpiece2 : piece (s, 2) = Ioo (b_s s) (c (s.1 + 1)) := by
      simp [piece]
    have hsub : Ioo (b_s s) (c (s.1 + 1)) ⊆ Ioo (-2 * R - 1) (2 * R + 1) :=
      (show Ioo (b_s s) (c (s.1 + 1)) ⊆ Ioo (c s.1) (c (s.1 + 1)) from
        fun u hu => hpiece_sub_c (s, 2) (hpiece2 ▸ hu)).trans
        ((hIoo_sub_big s).trans hIoo_big_sub)
    have hcov_γ : ∀ u ∈ Ioo (b_s s) (c (s.1 + 1)), ‖γ_r u - γ_r ((b_s s + c (s.1 + 1)) / 2)‖ ≤ η := by
      intro u hu
      have hmid : (b_s s + c (s.1 + 1)) / 2 ∈ Ioo (b_s s) (c (s.1 + 1)) := by
        dsimp [b_s] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
      refine (hγr_lip u ((b_s s + c (s.1 + 1)) / 2) (hsub hu) (hsub hmid)).trans ?_
      rw [Real.norm_eq_abs, abs_le]; dsimp [b_s] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
    rw [hpiece2]
    simpa only [K_cov, mul_assoc, Nat.cast_mul, Nat.cast_ofNat] using
      curve_ball_cover_le hn1 hQm hQd t hγr_an hγr'_an hγr_der hγr_inj
        (fun u hu => (hγr'_norm u hu).2) hsub hη_pos.le hcov_γ hM_in_pos (hS_bd_r _ _ hsub)
        Set.finite_empty (hline_r _ _ hsub)
  have hr_overL :
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Ioo (-u₀) (-R)} ≠ ⊤ ∧
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Ioo (-u₀) (-R)}).toReal ≤
        K_cov * η ^ (1 / (n : ℝ)) := by
    have hsub : Ioo (-u₀) (-R) ⊆ Ioo (-2 * R - 1) (2 * R + 1) := fun u hu =>
      ⟨by linarith [hu.1, hu_le_2R], by linarith [hu.2, hR]⟩
    have hcov_γ : ∀ u ∈ Ioo (-u₀) (-R), ‖γ_r u - γ_r ((-u₀ + -R) / 2)‖ ≤ η := by
      intro u hu
      have hmid : (-u₀ + -R) / 2 ∈ Ioo (-u₀) (-R) := ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      refine (hγr_lip u ((-u₀ + -R) / 2) (hsub hu) (hsub hmid)).trans ?_
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2, hu_sub_R_le, hη_pos]
    simpa only [K_cov, mul_assoc, Nat.cast_mul, Nat.cast_ofNat] using
      curve_ball_cover_le hn1 hQm hQd t hγr_an hγr'_an hγr_der hγr_inj
        (fun u hu => (hγr'_norm u hu).2) hsub hη_pos.le hcov_γ hM_in_pos (hS_bd_r _ _ hsub)
        Set.finite_empty (hline_r _ _ hsub)
  have hr_overR :
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Ioo R u₀} ≠ ⊤ ∧
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Ioo R u₀}).toReal ≤
        K_cov * η ^ (1 / (n : ℝ)) := by
    have hsub : Ioo R u₀ ⊆ Ioo (-2 * R - 1) (2 * R + 1) := fun u hu =>
      ⟨by linarith [hu.1, hR], by linarith [hu.2, hu_le_2R]⟩
    have hcov_γ : ∀ u ∈ Ioo R u₀, ‖γ_r u - γ_r ((R + u₀) / 2)‖ ≤ η := by
      intro u hu
      have hmid : (R + u₀) / 2 ∈ Ioo R u₀ := ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      refine (hγr_lip u ((R + u₀) / 2) (hsub hu) (hsub hmid)).trans ?_
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2, hu_sub_R_le, hη_pos]
    simpa only [K_cov, mul_assoc, Nat.cast_mul, Nat.cast_ofNat] using
      curve_ball_cover_le hn1 hQm hQd t hγr_an hγr'_an hγr_der hγr_inj
        (fun u hu => (hγr'_norm u hu).2) hsub hη_pos.le hcov_γ hM_in_pos (hS_bd_r _ _ hsub)
        Set.finite_empty (hline_r _ _ hsub)
  -- Good intervals `s : Fin m`
  have hcell_Q_r_and_F : ∀ s : Fin m, ∀ j₀ : Fin (Ms_s s),
      (∀ u ∈ Icc (lo_s s j₀) (hi_s s j₀), ∀ x : ℂ, (Q r).derivative.IsRoot x →
        Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval x ≠ γ_r u) ∧
      (IntervalIntegrable (fun u => (((Q r) - C (Complex.exp (-(t : ℂ) * Complex.I) * γ_r u)).roots.map
        (fun w : ℂ => ‖γ_r' u‖ / ‖(Q r).derivative.eval w‖)).sum) volume (lo_s s j₀) (hi_s s j₀) →
       |((∫ u in (lo_s s j₀)..(hi_s s j₀), (((Q r) - C (Complex.exp (-(t : ℂ) * Complex.I) * γ_r u)).roots.map
          (fun w : ℂ => ‖γ_r' u‖ / ‖(Q r).derivative.eval w‖)).sum) -
        (∫ u in (lo_s s j₀)..(hi_s s j₀), ∑ k : Fin n, (1 : ℝ) / ‖Q_F.derivative.eval (γs_s s j₀ k u)‖))| ≤
          (hi_s s j₀ - lo_s s j₀) * (n : ℝ) * η_tol *
            (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2)))) ∧
      (IntervalIntegrable (fun u => ((Q_F - C (Complex.exp (-(t : ℂ) * Complex.I) * γ_inf u)).roots.map
        (fun w : ℂ => ‖γ_inf' u‖ / ‖Q_F.derivative.eval w‖)).sum) volume (lo_s s j₀) (hi_s s j₀) →
       ∫ u in (lo_s s j₀)..(hi_s s j₀), ((Q_F - C (Complex.exp (-(t : ℂ) * Complex.I) * γ_inf u)).roots.map
          (fun w : ℂ => ‖γ_inf' u‖ / ‖Q_F.derivative.eval w‖)).sum =
        ∫ u in (lo_s s j₀)..(hi_s s j₀), ∑ k : Fin n, (1 : ℝ) / ‖Q_F.derivative.eval (γs_s s j₀ k u)‖) := by
    intro s j₀
    let M_z := (hcell_data s j₀).choose
    let c₀ := (hcell_data s j₀).choose_spec.choose
    let δ₀ := (hcell_data s j₀).choose_spec.choose_spec.choose
    let L_lip := (hcell_data s j₀).choose_spec.choose_spec.choose_spec.choose
    have hcell_spec := (hcell_data s j₀).choose_spec.choose_spec.choose_spec.choose_spec
    have hMz_1 := hcell_spec.1
    have hc₀_p := hcell_spec.2.1
    have hδ₀_p := hcell_spec.2.2.1
    have hL_n := hcell_spec.2.2.2.1
    have hM_le : M_z ≤ M_max := Finset.le_sup' M_z_cell (Finset.mem_univ (⟨s, j₀⟩ : ι_cell))
    have hc₀_ge : c₀_min ≤ c₀ := Finset.inf'_le c₀_cell (Finset.mem_univ (⟨s, j₀⟩ : ι_cell))
    have hδ₀_ge : δ₀_min ≤ δ₀ := Finset.inf'_le δ₀_cell (Finset.mem_univ (⟨s, j₀⟩ : ι_cell))
    have hL_le : L_lip ≤ L_max := Finset.le_sup' L_cell (Finset.mem_univ (⟨s, j₀⟩ : ι_cell))
    have hsub_j : Icc (lo_s s j₀) (hi_s s j₀) ⊆ Icc (a_s s) (b_s s) :=
      gridPt_Icc_subset (ha_lt_b s).le (hbr_spec s).choose_spec.choose_spec.1 j₀.isLt
    have hsub_R : Icc (lo_s s j₀) (hi_s s j₀) ⊆ Icc (-2 * R - 1) (2 * R + 1) :=
      fun u hu => Ioo_subset_Icc_self (hIoo_big_sub (hIoo_sub_big s (hIcc_sub_Ioo s (hsub_j hu))))
    have hη_sum : η_tol + η_tol ≤ c₀ * δ₀ / 4 := by
      have h1 : η_tol ≤ c₀_min * δ₀_min / 8 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : c₀_min * δ₀_min ≤ c₀ * δ₀ :=
        mul_le_mul hc₀_ge hδ₀_ge hδ₀_min_pos.le hc₀_p.le
      linarith only [h1, h2]
    have hη_c0 : η_tol ≤ c₀ / 4 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (div_le_div_of_nonneg_right hc₀_ge (by norm_num))
    have hQr_spec := hcell_spec.2.2.2.2 hQm hQd hη_tol_pos.le hη_tol_pos.le hη_tol_pos.le hη_tol_pos.le
      hη_sum hη_c0 (fun w hw => hunif_Q w (Metric.closedBall_subset_closedBall (add_le_add hM_le (le_refl (1 : ℝ))) hw))
      (fun u hu => ⟨(hcu_bd u (hsub_R hu)).1.trans (hγ_err_bd.trans (min_le_right _ _)),
        (hcu_bd u (hsub_R hu)).2.trans hγ'_err_bd⟩)
    have hQF_spec := hcell_spec.2.2.2.2 hQF_m hQF_d le_rfl le_rfl le_rfl le_rfl
      (by rw [add_zero]; exact div_nonneg (mul_nonneg hc₀_p.le hδ₀_p.le) (by norm_num))
      (div_nonneg hc₀_p.le (by norm_num))
      (fun _ _ => ⟨by rw [sub_self]; exact norm_zero.le, by rw [sub_self]; exact norm_zero.le⟩)
      (fun u _ => by
        change ‖γ_inf u - (-1 / 2 - (u : ℂ) * Complex.I)‖ ≤ 0 ∧ ‖γ_inf' u - -Complex.I‖ ≤ 0
        exact ⟨by dsimp [γ_inf]; rw [sub_self]; exact norm_zero.le,
          by dsimp [γ_inf']; rw [sub_self]; exact norm_zero.le⟩)
    refine ⟨hQr_spec.1, fun hint_r => ?_, fun hint_F => ?_⟩
    · have hbd1 := hQr_spec.2 hint_r
      have hcoef_le : η_tol / (c₀ / 2) + (η_tol + L_lip * (2 * (η_tol + η_tol) / c₀)) / (c₀ * (c₀ / 2)) ≤
          η_tol * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
        have ht1 : η_tol / (c₀ / 2) ≤ η_tol * (2 / c₀_min) := by
          rw [show η_tol * (2 / c₀_min) = η_tol / (c₀_min / 2) by ring]
          exact div_le_div_of_nonneg_left hη_tol_pos.le (by positivity) (div_le_div_of_nonneg_right hc₀_ge (by norm_num))
        have ht2 : (η_tol + L_lip * (2 * (η_tol + η_tol) / c₀)) / (c₀ * (c₀ / 2)) ≤
            η_tol * ((1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
          have hnum : η_tol + L_lip * (2 * (η_tol + η_tol) / c₀) ≤ η_tol * (1 + 4 * L_max / c₀_min) := by
            have h1 : 2 * (η_tol + η_tol) / c₀ ≤ 4 * η_tol / c₀_min := by
              rw [show 2 * (η_tol + η_tol) = 4 * η_tol by ring]
              exact div_le_div_of_nonneg_left (by positivity) hc₀_min_pos hc₀_ge
            calc η_tol + L_lip * (2 * (η_tol + η_tol) / c₀)
                ≤ η_tol + L_max * (4 * η_tol / c₀_min) :=
                  add_le_add le_rfl (mul_le_mul hL_le h1 (by positivity) hL_max_nn)
              _ = η_tol * (1 + 4 * L_max / c₀_min) := by ring
          have hden : c₀_min * (c₀_min / 2) ≤ c₀ * (c₀ / 2) :=
            mul_le_mul hc₀_ge (div_le_div_of_nonneg_right hc₀_ge (by norm_num)) (by positivity) hc₀_p.le
          calc (η_tol + L_lip * (2 * (η_tol + η_tol) / c₀)) / (c₀ * (c₀ / 2))
              ≤ (η_tol * (1 + 4 * L_max / c₀_min)) / (c₀ * (c₀ / 2)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (η_tol * (1 + 4 * L_max / c₀_min)) / (c₀_min * (c₀_min / 2)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = η_tol * ((1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by ring
        linarith only [ht1, ht2]
      have hlen_nn : 0 ≤ (hi_s s j₀ - lo_s s j₀) * (n : ℝ) :=
        mul_nonneg (sub_nonneg.mpr (hlo_le_hi s j₀)) hn_pos.le
      calc _ ≤ (hi_s s j₀ - lo_s s j₀) * (n : ℝ) * (η_tol / (c₀ / 2) +
                (η_tol + L_lip * (2 * (η_tol + η_tol) / c₀)) / (c₀ * (c₀ / 2))) := hbd1
        _ ≤ (hi_s s j₀ - lo_s s j₀) * (n : ℝ) * (η_tol * (2 / c₀_min +
                (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2)))) :=
            mul_le_mul_of_nonneg_left hcoef_le hlen_nn
        _ = (hi_s s j₀ - lo_s s j₀) * (n : ℝ) * η_tol *
              (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by ring
    · have hbd0 := hQF_spec.2 hint_F
      have hz : (hi_s s j₀ - lo_s s j₀) * (n : ℝ) * ((0 : ℝ) / (c₀ / 2) +
          ((0 : ℝ) + L_lip * (2 * ((0 : ℝ) + 0) / c₀)) / (c₀ * (c₀ / 2))) = 0 := by ring
      rw [hz] at hbd0
      have hle0 : |((∫ u in (lo_s s j₀)..(hi_s s j₀), ((Q_F - C (Complex.exp (-(t : ℂ) * Complex.I) * γ_inf u)).roots.map
          (fun w : ℂ => ‖γ_inf' u‖ / ‖Q_F.derivative.eval w‖)).sum) -
          (∫ u in (lo_s s j₀)..(hi_s s j₀), ∑ k : Fin n, (1 : ℝ) / ‖Q_F.derivative.eval (γs_s s j₀ k u)‖))| = 0 :=
        le_antisymm hbd0 (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hle0)
  have hgood_compare : ∀ s : Fin m,
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 1)} ≠ ⊤ ∧
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 1)} ≠ ⊤ ∧
      |(μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 1)}).toReal -
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 1)}).toReal| ≤
        (b_s s - a_s s) * (n : ℝ) * η_tol *
          (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
    intro s
    have hsub : Icc (a_s s) (b_s s) ⊆ Ioo (-2 * R - 1) (2 * R + 1) :=
      (hIcc_sub_Ioo s).trans ((hIoo_sub_big s).trans hIoo_big_sub)
    obtain ⟨hF_fin, hF_int, hF_eq⟩ := curve_regular_Icc_measure_eq_integral hn1 hQF_m hQF_d t
      hγinf_an hγinf'_an hγinf_der hγinf_inj (ha_lt_b s).le hsub (hreg_s s)
    have hreg_r_s : ∀ u ∈ Icc (a_s s) (b_s s), ∀ x : ℂ, (Q r).derivative.IsRoot x →
        Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval x ≠ γ_r u := by
      intro u hu x hx
      have hMs_pos := (hbr_spec s).choose_spec.choose_spec.1
      have hcov := Icc_eq_biUnion_grid (ha_lt_b s).le hMs_pos
      have hu' : u ∈ ⋃ j ∈ Finset.range (Ms_s s),
          Icc (gridPt (a_s s) (b_s s) (Ms_s s) j) (gridPt (a_s s) (b_s s) (Ms_s s) (j + 1)) := by
        rw [← hcov]; exact hu
      simp only [mem_iUnion, Finset.mem_range] at hu'
      obtain ⟨j, hj, huj⟩ := hu'
      exact (hcell_Q_r_and_F s ⟨j, hj⟩).1 u huj x hx
    obtain ⟨hr_fin, hr_int, hr_eq⟩ := curve_regular_Icc_measure_eq_integral hn1 hQm hQd t
      hγr_an hγr'_an hγr_der hγr_inj (ha_lt_b s).le hsub hreg_r_s
    have hF_piece_eq : {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 1)} =
        {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' Icc (a_s s) (b_s s)} := by
      simp [piece]
    have hr_piece_eq : {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 1)} =
        {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Icc (a_s s) (b_s s)} := by
      simp [piece]
    refine ⟨by rwa [hF_piece_eq], by rwa [hr_piece_eq], ?_⟩
    rw [hF_piece_eq, hr_piece_eq, hr_eq, hF_eq]
    have hMs_pos := (hbr_spec s).choose_spec.choose_spec.1
    rw [← gridPt_sum_intervalIntegral hMs_pos hr_int (ha_lt_b s).le,
        ← gridPt_sum_intervalIntegral hMs_pos hF_int (ha_lt_b s).le, ← Finset.sum_sub_distrib]
    have hcell_sub : ∀ j₀ : Fin (Ms_s s),
        Set.uIcc (lo_s s j₀) (hi_s s j₀) ⊆ Set.uIcc (a_s s) (b_s s) := fun j₀ => by
      have hj := gridPt_Icc_subset (ha_lt_b s).le hMs_pos j₀.isLt
      rw [Set.uIcc_of_le (hlo_le_hi s j₀), Set.uIcc_of_le (ha_lt_b s).le]; exact hj
    calc |∑ j₀ : Fin (Ms_s s), ((∫ u in (lo_s s j₀)..(hi_s s j₀), _) - (∫ u in (lo_s s j₀)..(hi_s s j₀), _))|
        ≤ ∑ j₀ : Fin (Ms_s s), |(∫ u in (lo_s s j₀)..(hi_s s j₀), _) - (∫ u in (lo_s s j₀)..(hi_s s j₀), _)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j₀ : Fin (Ms_s s), (hi_s s j₀ - lo_s s j₀) * (n : ℝ) * η_tol *
            (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
          refine Finset.sum_le_sum fun j₀ _ => ?_
          have hint_rj := hr_int.mono_set (hcell_sub j₀)
          have hint_Fj := hF_int.mono_set (hcell_sub j₀)
          rw [(hcell_Q_r_and_F s j₀).2.2 hint_Fj]
          exact (hcell_Q_r_and_F s j₀).2.1 hint_rj
      _ = (∑ j₀ : Fin (Ms_s s), (hi_s s j₀ - lo_s s j₀)) * (n : ℝ) * η_tol *
            (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
          simp_rw [← Finset.sum_mul]
      _ = (b_s s - a_s s) * (n : ℝ) * η_tol *
            (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
          have hsum_len : ∑ j₀ : Fin (Ms_s s), (hi_s s j₀ - lo_s s j₀) = b_s s - a_s s := by
            rw [Fin.sum_univ_eq_sum_range (fun j => gridPt (a_s s) (b_s s) (Ms_s s) (j + 1) -
                gridPt (a_s s) (b_s s) (Ms_s s) j) (Ms_s s),
              Finset.sum_range_sub (fun j => gridPt (a_s s) (b_s s) (Ms_s s) j) (Ms_s s),
              gridPt_zero, gridPt_end (a_s s) (b_s s) hMs_pos]
          rw [hsum_len]
  -- Assemble finiteness and triangle inequality over all pieces
  have hF_all_fin : ∀ p : Fin m × Fin 3,
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece p} ≠ ⊤ := by
    rintro ⟨s, j⟩; fin_cases j
    · exact (hF_tiny0 s).1
    · exact (hgood_compare s).1
    · exact (hF_tiny2 s).1
  have hr_all_fin : ∀ q : Sum (Fin m × Fin 3) Bool,
      μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece_r q} ≠ ⊤ := by
    rintro (⟨s, j⟩ | b)
    · fin_cases j
      · exact (hr_tiny0 s).1
      · exact (hgood_compare s).2.1
      · exact (hr_tiny2 s).1
    · cases b
      · exact hr_overR.1
      · exact hr_overL.1
  have hLF_ne_top : μH[1] L_F_R ≠ ⊤ := by
    rw [hLF_eq_LQF, hLQF_open_eq, hL_QF_sum]
    exact ENNReal.sum_ne_top.mpr fun p _ => hF_all_fin p
  have hLP_ne_top : μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈
      circleZ2 r σ '' Ioo (-ψ₀) ψ₀} ≠ ⊤ := by
    rw [hL_Pr_sum]
    exact ENNReal.sum_ne_top.mpr fun q _ => hr_all_fin q
  refine ⟨hLP_ne_top, hLF_ne_top, ?_⟩
  rw [hLF_eq_LQF, hLQF_open_eq, hL_QF_sum, hL_Pr_sum]
  rw [ENNReal.toReal_sum (fun q _ => hr_all_fin q), ENNReal.toReal_sum (fun p _ => hF_all_fin p)]
  rw [Fintype.sum_sum_type]
  have h_sum_split_r : ∑ p : Fin m × Fin 3,
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece_r (Sum.inl p)}).toReal =
      ∑ s : Fin m, (
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 0)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 1)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 2)}).toReal) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Fin.sum_univ_three, piece_r]; try ring
  have h_sum_split_F : ∑ p : Fin m × Fin 3,
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece p}).toReal =
      ∑ s : Fin m, (
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 0)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 1)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 2)}).toReal) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Fin.sum_univ_three]; try ring
  rw [h_sum_split_r, h_sum_split_F, Fintype.sum_bool]
  let g_r := ∑ s : Fin m,
    (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 1)}).toReal
  let g_F := ∑ s : Fin m,
    (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 1)}).toReal
  let t0_r := ∑ s : Fin m,
    (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 0)}).toReal
  let t2_r := ∑ s : Fin m,
    (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 2)}).toReal
  let t0_F := ∑ s : Fin m,
    (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 0)}).toReal
  let t2_F := ∑ s : Fin m,
    (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 2)}).toReal
  let oL_r := (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Ioo (-u₀) (-R)}).toReal
  let oR_r := (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' Ioo R u₀}).toReal
  have heq_alg :
      (∑ s : Fin m, (
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 0)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 1)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 2)}).toReal) +
       ((μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece_r (Sum.inr true)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece_r (Sum.inr false)}).toReal)) -
      (∑ s : Fin m, (
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 0)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 1)}).toReal +
        (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 2)}).toReal)) =
      (g_r - g_F) + (t0_r + t2_r + oL_r + oR_r) - (t0_F + t2_F) := by
    simp only [g_r, g_F, t0_r, t2_r, t0_F, t2_F, oL_r, oR_r, piece_r, Finset.sum_add_distrib]; ring
  rw [heq_alg]
  have hgood_tot : |g_r - g_F| ≤ δ / 6 := by
    rw [show g_r - g_F = ∑ s : Fin m,
      ((μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 1)}).toReal -
       (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 1)}).toReal)
      by rw [Finset.sum_sub_distrib]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s : Fin m, |((μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ γ_r '' piece (s, 1)}).toReal -
          (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * Q_F.eval w ∈ γ_inf '' piece (s, 1)}).toReal)|
      _ ≤ ∑ s : Fin m, (b_s s - a_s s) * (n : ℝ) * η_tol *
            (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) :=
          Finset.sum_le_sum fun s _ => (hgood_compare s).2.2
      _ ≤ ∑ s : Fin m, (c (s.1 + 1) - c s.1) * (n : ℝ) * η_tol *
            (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hba : b_s s - a_s s ≤ c (s.1 + 1) - c s.1 := by dsimp [a_s, b_s]; linarith [hη_pos]
          gcongr
      _ = 2 * R * (n : ℝ) * η_tol * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
          simp_rw [← Finset.sum_mul]
          have hsum_c : ∑ s : Fin m, (c (s.1 + 1) - c s.1) = 2 * R := by
            rw [Fin.sum_univ_eq_sum_range (fun s => c (s + 1) - c s) m,
              Finset.sum_range_sub c m, hc0, hcm]; ring
          rw [hsum_c]
      _ ≤ denom_cell * η_tol := by
          have hden_le : 2 * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) ≤
              denom_cell := by
            have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            have hbig : 2 * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) ≤
                2 * (n : ℝ) * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by
              calc 2 * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2)))
                  = 1 * (2 * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2)))) := by ring
                _ ≤ (n : ℝ) * (2 * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2)))) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = 2 * (n : ℝ) * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2))) := by ring
            exact hbig.trans (le_max_left _ _)
          calc 2 * R * (n : ℝ) * η_tol * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2)))
              = (2 * R * (n : ℝ) * (2 / c₀_min + (1 + 4 * L_max / c₀_min) / (c₀_min * (c₀_min / 2)))) * η_tol := by ring
            _ ≤ denom_cell * η_tol := mul_le_mul_of_nonneg_right hden_le hη_tol_pos.le
      _ ≤ δ / 6 := by
          have hle : η_tol ≤ (δ / 6) / denom_cell := min_le_right _ _
          calc denom_cell * η_tol ≤ denom_cell * ((δ / 6) / denom_cell) :=
                mul_le_mul_of_nonneg_left hle hdenom_pos.le
            _ = δ / 6 := mul_div_cancel₀ _ hdenom_pos.ne'
  have hr_tiny_tot : t0_r + t2_r + oL_r + oR_r ≤ δ / 6 := by
    have ht0 : t0_r ≤ (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) := by
      calc t0_r ≤ ∑ _s : Fin m, K_cov * η ^ (1 / (n : ℝ)) := Finset.sum_le_sum fun s _ => (hr_tiny0 s).2
        _ = (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
    have ht2 : t2_r ≤ (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) := by
      calc t2_r ≤ ∑ _s : Fin m, K_cov * η ^ (1 / (n : ℝ)) := Finset.sum_le_sum fun s _ => (hr_tiny2 s).2
        _ = (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc t0_r + t2_r + oL_r + oR_r
        ≤ (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) + (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) +
          K_cov * η ^ (1 / (n : ℝ)) + K_cov * η ^ (1 / (n : ℝ)) :=
          add_le_add (add_le_add (add_le_add ht0 ht2) hr_overL.2) hr_overR.2
      _ = (2 * (m : ℝ) + 2) * K_cov * η ^ (1 / (n : ℝ)) := by ring
      _ ≤ δ / 6 := hη_rpow
  have hF_tiny_tot : t0_F + t2_F ≤ δ / 6 := by
    have ht0 : t0_F ≤ (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) := by
      calc t0_F ≤ ∑ _s : Fin m, K_cov * η ^ (1 / (n : ℝ)) := Finset.sum_le_sum fun s _ => (hF_tiny0 s).2
        _ = (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
    have ht2 : t2_F ≤ (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) := by
      calc t2_F ≤ ∑ _s : Fin m, K_cov * η ^ (1 / (n : ℝ)) := Finset.sum_le_sum fun s _ => (hF_tiny2 s).2
        _ = (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc t0_F + t2_F
        ≤ (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) + (m : ℝ) * (K_cov * η ^ (1 / (n : ℝ))) :=
          add_le_add ht0 ht2
      _ = 2 * (m : ℝ) * K_cov * η ^ (1 / (n : ℝ)) := by ring
      _ ≤ δ / 6 := hη_rpow_2m
  have hr_nn : 0 ≤ t0_r + t2_r + oL_r + oR_r := by
    have h0 : 0 ≤ t0_r := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have h2 : 0 ≤ t2_r := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hL : 0 ≤ oL_r := ENNReal.toReal_nonneg
    have hR' : 0 ≤ oR_r := ENNReal.toReal_nonneg
    linarith
  have hF_nn : 0 ≤ t0_F + t2_F :=
    add_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  rw [abs_le] at hgood_tot ⊢
  constructor <;> linarith

end InteriorConvergence

section ProveH1

open Polynomial Complex MeasureTheory Set Filter Real Erdos114
open scoped BigOperators Topology ENNReal

set_option maxHeartbeats 800000 in
lemma prove_H1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn t F_t P hFm hFd hP_reg_full hP_lim ε hε
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hP_reg : ∀ r ∈ Ioo (0 : ℝ) 1, (P r).Monic ∧ (P r).natDegree = n := fun r hr =>
    ⟨(hP_reg_full r hr).1, (hP_reg_full r hr).2.1⟩
  let G : ℝ → ℂ[X] := fun r =>
    C ((1 - r ^ 2 : ℂ)⁻¹) *
      ((P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
        C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)))
  let w_r : ℝ → ℂ := fun r => -(G r).coeff (n - 1) / (n : ℂ)
  let Q : ℝ → ℂ[X] := fun r => (G r).comp (X + C (w_r r))
  let w_F : ℂ := -F_t.coeff (n - 1) / (n : ℂ)
  let Q_F : ℂ[X] := F_t.comp (X + C w_F)
  let B_Q : ℝ := ∑ m ∈ Finset.range n, ‖Q_F.coeff m‖ + 1
  have hB_Q_nn : 0 ≤ B_Q := by
    have hnn : 0 ≤ ∑ m ∈ Finset.range n, ‖Q_F.coeff m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [B_Q]; linarith
  let C_tail : ℝ :=
    2 * (n : ℝ) ^ 2 * extCircleConst n B_Q * (Real.pi / 2) ^ (1 + 1 / (n : ℝ))
  have hC_tail_nn : 0 ≤ C_tail := by
    have h1 : 0 ≤ extCircleConst n B_Q := by
      dsimp [extCircleConst]; positivity
    dsimp [C_tail]; positivity
  let R₀ : ℝ := max (max 4 (extCircleRMin n B_Q)) ((3 * max C_tail 1 / ε) ^ n + 1)
  have hR₀_pos : 0 < R₀ := by
    have : 4 ≤ R₀ := (le_max_left 4 _).trans (le_max_left _ _)
    linarith
  refine ⟨R₀, hR₀_pos, fun R hR => ?_⟩
  have hR_ge4 : 4 ≤ R := ((le_max_left 4 _).trans (le_max_left _ _)).trans hR
  have hR_min : extCircleRMin n B_Q ≤ R :=
    ((le_max_right 4 _).trans (le_max_left _ _)).trans hR
  have hR_tail : C_tail * R ^ (-1 / (n : ℝ)) ≤ ε / 3 := by
    have hR_pow : (3 * max C_tail 1 / ε) ^ n ≤ R :=
      ((le_max_right _ _).trans hR).trans' (by linarith)
    have hM_nn : 0 ≤ 3 * max C_tail 1 / ε := by positivity
    have hM_pos : 0 < 3 * max C_tail 1 / ε := by positivity
    have hR_rpow : 3 * max C_tail 1 / ε ≤ R ^ (1 / (n : ℝ)) := by
      calc 3 * max C_tail 1 / ε
          = ((3 * max C_tail 1 / ε) ^ n) ^ (1 / (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn, mul_one_div_cancel hn_pos.ne',
              Real.rpow_one]
        _ ≤ R ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (pow_nonneg hM_nn n) hR_pow (by positivity)
    have hR_rpow_pos : 0 < R ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hinv : R ^ (-1 / (n : ℝ)) = (R ^ (1 / (n : ℝ)))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by linarith)]
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hR_rpow_pos]
    calc C_tail ≤ max C_tail 1 := le_max_left _ _
      _ = (ε / 3) * (3 * max C_tail 1 / ε) := by field_simp [hε.ne']
      _ ≤ (ε / 3) * R ^ (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hR_rpow (by positivity)
  have hLP_ev := L_P_int_tendsto hn t hFm hFd hP_reg hP_lim hR_ge4 (by positivity : 0 < ε / 3)
  have hσ_lim : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h0 : (1 : ℝ) - 1 ^ 2 = 0 := by ring
    rw [← h0]; exact (tendsto_const_nhds.sub (tendsto_id.pow 2)).mono_left nhdsWithin_le_nhds
  have hX_err_ev : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      (n : ℝ) * R ^ (1 / (n : ℝ)) * ((1 - r ^ 2) * R) ^ 2 ≤ ε / 3 := by
    have htend : Tendsto (fun r : ℝ => (n : ℝ) * R ^ (1 / (n : ℝ)) * ((1 - r ^ 2) * R) ^ 2)
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have h0 : (n : ℝ) * R ^ (1 / (n : ℝ)) * (0 * R) ^ 2 = 0 := by ring
      rw [← h0]
      exact tendsto_const_nhds.mul ((hσ_lim.mul tendsto_const_nhds).pow 2)
    exact (htend.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).mono fun r hr => hr.le
  refine (hLP_ev.and hX_err_ev).mono fun r ⟨⟨hr, hσR, hcoeff_B, hLP_fin, hLF_fin, hLP_diff⟩, hX_err⟩ => ?_
  let σ : ℝ := 1 - r ^ 2
  let ψ₀ : ℝ := 2 * Real.arcsin (σ * R / 2)
  have hσ_pos : 0 < σ := sub_pos.mpr (by nlinarith [hr.1, hr.2])
  obtain ⟨hGm, hGd⟩ := G_monic_deg hn t (hP_reg r hr).1 (hP_reg r hr).2 hr
  obtain ⟨hQm, hQd, hQc⟩ := centered_shift_monic_deg_coeff hn hGm hGd
  -- Scaling formulas for `X^n - 1` and `P r`
  have hscale_X : (1 - r ^ 2) ^ (-(1 / (n : ℝ))) * (lemniscateLength (X ^ n - 1)).toReal =
      (μH[1] {w : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval w) - (1 : ℝ)‖ = 1}).toReal := by
    simpa [σ, eval_pow, eval_X] using lemniscateLength_X_pow_sub_one_eq_scaled hn1 t hr
  have hscale_P : (1 - r ^ 2) ^ (-(1 / (n : ℝ))) * (lemniscateLength (P r)).toReal =
      (μH[1] {w : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w) - (r : ℂ)‖ = 1}).toReal := by
    simpa [σ, G, w_r, Q] using lemniscateLength_P_eq_scaled hn1 t hr (P r) (w_r r)
  -- Split `X^n` and `Q r` into interior + exterior
  have hXn_m : (X ^ n : ℂ[X]).Monic := monic_X_pow n
  have hXn_d : (X ^ n : ℂ[X]).natDegree = n := natDegree_X_pow n
  have hXn_c : (X ^ n : ℂ[X]).coeff (n - 1) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have hXn_B : ∑ m ∈ Finset.range n, ‖(X ^ n : ℂ[X]).coeff m‖ ≤ B_Q := by
    have hz : ∑ m ∈ Finset.range n, ‖(X ^ n : ℂ[X]).coeff m‖ = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [coeff_X_pow, if_neg hm.ne, norm_zero]
    linarith [hB_Q_nn]
  obtain ⟨hLX_int_fin, hLX_int_bd⟩ := L_X_int_bound hn t hr (by linarith : 1 ≤ R) hσR
  obtain ⟨hLX_ext_fin, hLP_ext_fin, hext_bd⟩ :=
    exterior_tail_bound hn t hQm hQd hQc hB_Q_nn hcoeff_B hr hR_min hσR
  have hsplit_X := circle_preimage_split hn1 t hXn_m hXn_d (a := (1 : ℝ)) hr (by linarith : 0 < R) hσR
    (γ := circleZ1 σ) (fun ψ => by simp [circleZ1, σ])
    (continuous_iff_continuousAt.mpr fun ψ => (circleZ1_analyticOnNhd σ ψ trivial).continuousAt)
    (fun c => circleZ1_injOn_Ioo hσ_pos)
  have hsplit_P := circle_preimage_split hn1 t hQm hQd (a := r) hr (by linarith : 0 < R) hσR
    (γ := circleZ2 r σ) (fun ψ => rfl)
    (continuous_iff_continuousAt.mpr fun ψ => (circleZ2_analyticOnNhd r σ ψ trivial).continuousAt)
    (fun c => circleZ2_injOn_Ioo hσ_pos)
  have hLX_int_fin' : μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval w ∈
      circleZ1 σ '' Ioo (-ψ₀) ψ₀} ≠ ⊤ := by simpa [eval_pow, eval_X] using hLX_int_fin
  have hLX_ext_fin' : μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval w ∈
      circleZ1 σ '' Icc ψ₀ (2 * Real.pi - ψ₀)} ≠ ⊤ := by simpa [eval_pow, eval_X] using hLX_ext_fin
  have hX_split_eq := (hsplit_X hLX_int_fin' hLX_ext_fin').2
  have hP_split_eq := (hsplit_P hLP_fin hLP_ext_fin).2
  have hX_ext_eq : {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval w ∈
      circleZ1 σ '' Icc ψ₀ (2 * Real.pi - ψ₀)} =
      {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * w ^ n ∈
      circleZ1 σ '' Icc ψ₀ (2 * Real.pi - ψ₀)} := by simp [eval_pow, eval_X]
  have hX_int_eq : {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval w ∈
      circleZ1 σ '' Ioo (-ψ₀) ψ₀} =
      {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * w ^ n ∈
      circleZ1 σ '' Ioo (-ψ₀) ψ₀} := by simp [eval_pow, eval_X]
  dsimp only [σ, ψ₀] at hX_int_eq hX_ext_eq hX_split_eq
  rw [hX_int_eq, hX_ext_eq] at hX_split_eq
  have hLHS_alg :
      (μH[1] {w : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval w) - (1 : ℝ)‖ = 1}).toReal -
      (μH[1] {w : ℂ | ‖(σ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w) - (r : ℂ)‖ = 1}).toReal -
      (2 * (n : ℝ) * R ^ (1 / (n : ℝ)) -
        (μH[1] {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re = -1 / 2 ∧
          |(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im| ≤ R}).toReal) =
      ((μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * w ^ n ∈ circleZ1 σ '' Ioo (-ψ₀) ψ₀}).toReal -
        2 * (n : ℝ) * R ^ (1 / (n : ℝ))) -
      ((μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ circleZ2 r σ '' Ioo (-ψ₀) ψ₀}).toReal -
        (μH[1] {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re = -1 / 2 ∧
          |(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im| ≤ R}).toReal) +
      ((μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * w ^ n ∈ circleZ1 σ '' Icc ψ₀ (2 * Real.pi - ψ₀)}).toReal -
       (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ circleZ2 r σ '' Icc ψ₀ (2 * Real.pi - ψ₀)}).toReal) := by
    dsimp only [σ, ψ₀, Q, G, w_r] at hX_split_eq hP_split_eq ⊢
    simp only [Complex.ofReal_one] at hX_split_eq hP_split_eq ⊢
    rw [hX_split_eq, hP_split_eq]; ring
  rw [mul_sub, hscale_X, hscale_P, hLHS_alg]
  have h1 : |(μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * w ^ n ∈ circleZ1 σ '' Ioo (-ψ₀) ψ₀}).toReal -
      2 * (n : ℝ) * R ^ (1 / (n : ℝ))| ≤ ε / 3 := hLX_int_bd.trans hX_err
  have h2 : |(μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ circleZ2 r σ '' Ioo (-ψ₀) ψ₀}).toReal -
      (μH[1] {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re = -1 / 2 ∧
        |(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im| ≤ R}).toReal| ≤ ε / 3 := hLP_diff
  have h3 : |(μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * w ^ n ∈ circleZ1 σ '' Icc ψ₀ (2 * Real.pi - ψ₀)}).toReal -
      (μH[1] {w : ℂ | Complex.exp ((t : ℂ) * Complex.I) * (Q r).eval w ∈ circleZ2 r σ '' Icc ψ₀ (2 * Real.pi - ψ₀)}).toReal| ≤ ε / 3 :=
    hext_bd.trans hR_tail
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

end ProveH1

end NewCroftonH1Helpers

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  NewCroftonH1Helpers.prove_H1
