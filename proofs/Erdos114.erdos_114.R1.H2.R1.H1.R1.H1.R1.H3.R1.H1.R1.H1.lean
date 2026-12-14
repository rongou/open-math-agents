import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1`:
Crofton length identity for lemniscates:
`(2 * τ)^(-1/n) * (ℓ(X^n - 1) - ℓ(1 + 2iτ G(X / σ))) = D (N (X^n) (Mb '' Rset) - N G (Mb '' Rset))`.
-/

namespace CurvH1H1Helpers

namespace Lemma4Core

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal


-- ============================================================================
-- Section 1: 1D Hausdorff measure of injective C^1 curves in ℂ
-- ============================================================================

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

-- ============================================================================
-- Section 2: Lemma 1 (line intersections <= 2n), Lemma 2 (1D projection),
--            and Weak Cartan Lemma 3 (root-ball covering)
-- ============================================================================

/-- Every horizontal line `Im z = y₀` meets `Erdos114.lemniscate q` in at most `2 * n` points. -/
theorem lemniscate_inter_im_subset_finset {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdeg : q.natDegree = n) (y₀ : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z ∈ Erdos114.lemniscate q | z.im = y₀} ⊆ (F : Set ℂ) := by
  let qbar : ℂ[X] := q.map (starRingEnd ℂ)
  have hqbar_monic : qbar.Monic := hq.map (starRingEnd ℂ)
  have hqbar_deg : qbar.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hdeg]
  let p₁ : ℂ[X] := q.comp (X + C ((y₀ : ℂ) * Complex.I))
  let p₂ : ℂ[X] := qbar.comp (X - C ((y₀ : ℂ) * Complex.I))
  have hp1_monic : p₁.Monic :=
    hq.comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
  have hp2_monic : p₂.Monic :=
    hqbar_monic.comp (Polynomial.monic_X_sub_C _) (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
  have hp1_deg : p₁.natDegree = n := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, hdeg, mul_one]
  have hp2_deg : p₂.natDegree = n := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, hqbar_deg, mul_one]
  let R : ℂ[X] := p₁ * p₂ - 1
  have hprod_deg : (p₁ * p₂).natDegree = 2 * n := by
    rw [hp1_monic.natDegree_mul hp2_monic, hp1_deg, hp2_deg]; omega
  have hR_deg : R.natDegree = 2 * n := by
    have : (1 : ℂ[X]).natDegree < (p₁ * p₂).natDegree := by simp [hprod_deg]; omega
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt this).trans hprod_deg
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hR_deg; omega
  refine ⟨R.roots.toFinset.image (fun x => x + (y₀ : ℂ) * Complex.I), ?_, ?_⟩
  · calc (R.roots.toFinset.image (fun x => x + (y₀ : ℂ) * Complex.I)).card
        ≤ R.roots.toFinset.card := Finset.card_image_le
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ = 2 * n := hR_deg
  · rintro z ⟨hz_lem, hz_im⟩
    have hz_eq : z = (z.re : ℂ) + (y₀ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_im]
    have hconj : starRingEnd ℂ z = (z.re : ℂ) - (y₀ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_im]
    have hhom : Polynomial.eval₂ (starRingEnd ℂ) (starRingEnd ℂ z) q = starRingEnd ℂ (q.eval z) :=
      (Polynomial.hom_eval₂ q (RingHom.id ℂ) (starRingEnd ℂ) z).symm
    have hR_eval : R.eval (z.re : ℂ) = 0 := by
      simp only [R, p₁, p₂, qbar, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [← hz_eq, ← hconj, Polynomial.eval_map, hhom]
      have hnorm : ‖q.eval z‖ = 1 := hz_lem
      have hmul : q.eval z * starRingEnd ℂ (q.eval z) = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, hnorm]
      simp
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z.re : ℂ), ?_, hz_eq.symm⟩)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr hR_eval)

/-- Every vertical line `Re z = x₀` meets `Erdos114.lemniscate q` in at most `2 * n` points. -/
theorem lemniscate_inter_re_subset_finset {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdeg : q.natDegree = n) (x₀ : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z ∈ Erdos114.lemniscate q | z.re = x₀} ⊆ (F : Set ℂ) := by
  let lin : ℂ[X] := C (-Complex.I) * X
  have hlin_deg : lin.natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by simp), Polynomial.natDegree_X]
  have hlin_lc : lin.leadingCoeff = -Complex.I := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  let rot : ℂ[X] := C (Complex.I ^ n) * q.comp lin
  have hIn_ne : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
  have hcomp_lc : (q.comp lin).leadingCoeff = (-Complex.I) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; exact Nat.one_ne_zero),
      hq.leadingCoeff, one_mul, hdeg, hlin_lc]
  have hrot_deg : rot.natDegree = n := by
    rw [Polynomial.natDegree_C_mul hIn_ne, Polynomial.natDegree_comp, hlin_deg, hdeg, mul_one]
  have hrot_monic : rot.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, ← mul_pow]
    simp
  obtain ⟨F, hF_card, hF_sub⟩ := lemniscate_inter_im_subset_finset hn hrot_monic hrot_deg x₀
  refine ⟨F.image (fun w => -Complex.I * w), Finset.card_image_le.trans hF_card, ?_⟩
  rintro z ⟨hz_lem, hz_re⟩
  have hw_lem : Complex.I * z ∈ Erdos114.lemniscate rot := by
    change ‖rot.eval (Complex.I * z)‖ = 1
    simp only [rot, lin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    have hcancel : -Complex.I * (Complex.I * z) = z := by
      calc -Complex.I * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
        _ = z := by simp
    rw [hcancel, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact hz_lem
  have hw_im : (Complex.I * z).im = x₀ := by simp [hz_re]
  have hw_mem : Complex.I * z ∈ F := hF_sub ⟨hw_lem, hw_im⟩
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Complex.I * z, hw_mem, ?_⟩)
  calc -Complex.I * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
    _ = z := by simp

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Weak Cartan covering lemma (pigeonhole): if `|q(z) - w₀| ≤ δ` for a monic degree-`n`
polynomial `q`, then `z` lies within `δ^(1/n)` of some root of `q - C w₀`. -/
theorem monic_sub_eval_le_exists_root {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdeg : q.natDegree = n) (w₀ : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    {z : ℂ} (hz : ‖q.eval z - w₀‖ ≤ δ) :
    ∃ r ∈ (q - C w₀).roots, ‖z - r‖ ≤ δ ^ ((n : ℝ)⁻¹) := by
  let p := q - C w₀
  have hp_deg : p.natDegree = n := by
    rw [Polynomial.natDegree_sub_C, hdeg]
  have hp_monic : p.Monic := hq.sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
    rw [Polynomial.degree_eq_natDegree hq.ne_zero, hdeg]
    exact_mod_cast hn
  have hcard : p.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hp_deg]
  have hfac := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp_monic
  have heval : p.eval z = (p.roots.map (fun r => z - r)).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  have hprod : (p.roots.map (fun r => ‖z - r‖)).prod ≤ δ := by
    have hnorm : ‖p.eval z‖ = (p.roots.map (fun r => ‖z - r‖)).prod := by
      rw [heval, norm_multiset_prod_eq, Multiset.map_map]
      rfl
    rw [← hnorm]
    simpa [p] using hz
  by_contra hall
  push Not at hall
  have hlt : (p.roots.map (fun _ => δ ^ ((n : ℝ)⁻¹))).prod < (p.roots.map (fun r => ‖z - r‖)).prod := by
    have hne : p.roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    have aux : ∀ (s : Multiset ℂ), s ≠ 0 → (∀ r ∈ s, δ ^ ((n : ℝ)⁻¹) < ‖z - r‖) →
        (s.map (fun _ => δ ^ ((n : ℝ)⁻¹))).prod < (s.map (fun r => ‖z - r‖)).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro h; exact (h rfl).elim
      | cons a s ih =>
        intro _ hgt
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have ha := hgt a (Multiset.mem_cons_self a s)
        have hnn : 0 ≤ δ ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg hδ _
        by_cases hs : s = 0
        · subst hs; simpa using ha
        · have hs_lt := ih hs fun r hr => hgt r (Multiset.mem_cons_of_mem hr)
          have hs_nn : 0 ≤ (s.map (fun _ => δ ^ ((n : ℝ)⁻¹))).prod :=
            Multiset.prod_nonneg fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact hnn
          exact mul_lt_mul_of_nonneg_of_pos' (le_of_lt ha) hs_lt hs_nn (lt_of_le_of_lt hnn ha)
    exact aux p.roots hne hall
  have hconst : (p.roots.map (fun _ => δ ^ ((n : ℝ)⁻¹))).prod = δ := by
    rw [Multiset.map_const', Multiset.prod_replicate, hcard, ← Real.rpow_natCast,
      ← Real.rpow_mul hδ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  linarith

/-- Elementary 1D projection / Banach-indicatrix upper bound for a finite family of `C^1` real
functions whose open-interval fibers have combined multiplicity at most `M`. -/
theorem sum_integral_abs_deriv_le {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ k, a k ≤ b k)
    {f f' : ι → ℝ → ℝ}
    (hderiv : ∀ k, ∀ t ∈ Icc (a k) (b k), HasDerivAt (f k) (f' k t) t)
    (hcont' : ∀ k, ContinuousOn (f' k) (Icc (a k) (b k)))
    {U : Set ℝ} (hU_meas : MeasurableSet U) (hU_fin : volume U ≠ ⊤)
    {M : ℕ}
    (hU_sub : ∀ k, ∀ t ∈ Ioo (a k) (b k), f k t ∈ U)
    (hmult : ∀ x ∈ U, ∃ S : Finset (ι × ℝ), S.card ≤ M ∧
      ∀ k, ∀ t ∈ Ioo (a k) (b k), f k t = x → (k, t) ∈ S) :
    ∑ k : ι, ∫ t in (a k)..(b k), |f' k t| ≤ (M : ℝ) * (volume U).toReal := by
  have hlen_nn : 0 ≤ ∑ k : ι, (b k - a k) :=
    Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hab k)
  suffices hε : ∀ ε > 0,
      ∑ k : ι, ∫ t in (a k)..(b k), |f' k t| ≤
        (M : ℝ) * (volume U).toReal + 2 * ε * ∑ k : ι, (b k - a k) by
    rcases eq_or_lt_of_le hlen_nn with hzero | hpos
    · have h0 := hε 1 one_pos
      rw [← hzero, mul_zero, add_zero] at h0
      exact h0
    · refine le_of_forall_pos_le_add fun η hη => ?_
      have h1 := hε (η / (2 * ∑ k : ι, (b k - a k))) (div_pos hη (by linarith))
      have hcalc : 2 * (η / (2 * ∑ k : ι, (b k - a k))) * ∑ k : ι, (b k - a k) = η := by
        have : ∑ k : ι, (b k - a k) ≠ 0 := ne_of_gt hpos
        field_simp
      linarith
  intro ε hε
  have hex_grid : ∀ k : ι, ∃ N : ℕ, 0 < N ∧
      ∀ j ∈ Finset.range N, ∀ s ∈ Icc (gridPt (a k) (b k) N j) (gridPt (a k) (b k) N (j + 1)),
        ∀ t ∈ Icc (gridPt (a k) (b k) N j) (gridPt (a k) (b k) N (j + 1)),
          |f' k s - f' k t| < ε / 2 := by
    intro k
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hcont' k)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b k - a k) / δ + 1)
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < (b k - a k) / δ + 1 := by
        have := div_nonneg (sub_nonneg.mpr (hab k)) (le_of_lt hδ_pos); linarith
      exact Nat.cast_pos.mp (this.trans hN_gt)
    refine ⟨N, hN_pos, fun j hj s hs t ht => ?_⟩
    have hj' : j < N := Finset.mem_range.mp hj
    have hsub := gridPt_Icc_subset (hab k) hN_pos hj'
    have hstep_lt : (b k - a k) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have h1 : (b k - a k) / δ < (N : ℝ) := by linarith
      have := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hlen := gridPt_sub_succ (a k) (b k) N j
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    simpa [Real.dist_eq] using hδ s (hsub hs) t (hsub ht) hdist
  choose N hN_pos hN_osc using hex_grid
  let isSteep (k : ι) (j : ℕ) : Prop :=
    a k < b k ∧ ∀ t ∈ Icc (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1)),
      ε ≤ |f' k t|
  classical
  have hsteep_cell : ∀ k : ι, ∀ j ∈ Finset.range (N k), isSteep k j →
      ∫ t in (gridPt (a k) (b k) (N k) j)..(gridPt (a k) (b k) (N k) (j + 1)), |f' k t| =
        (volume (f k '' Ioo (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1)))).toReal ∧
      MeasurableSet (f k '' Ioo (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1))) := by
    intro k j hj hst
    have hj' : j < N k := Finset.mem_range.mp hj
    have hsub := gridPt_Icc_subset (hab k) (hN_pos k) hj'
    set t₀ := gridPt (a k) (b k) (N k) j
    set t₁ := gridPt (a k) (b k) (N k) (j + 1)
    have ht_lt : t₀ < t₁ := by
      have hlen := gridPt_sub_succ (a k) (b k) (N k) j
      have : 0 < (b k - a k) / (N k : ℝ) := div_pos (sub_pos.mpr hst.1) (Nat.cast_pos.mpr (hN_pos k))
      linarith
    have hosc := hN_osc k j hj
    have hsign : (∀ t ∈ Icc t₀ t₁, 0 < f' k t) ∨ (∀ t ∈ Icc t₀ t₁, f' k t < 0) := by
      have ht0_ge := hst.2 t₀ (left_mem_Icc.mpr (le_of_lt ht_lt))
      rcases le_or_gt 0 (f' k t₀) with hpos | hneg
      · left
        intro t ht
        have ho := hosc t ht t₀ (left_mem_Icc.mpr (le_of_lt ht_lt))
        rw [abs_of_nonneg hpos] at ht0_ge
        rw [abs_lt] at ho
        linarith
      · right
        intro t ht
        have ho := hosc t ht t₀ (left_mem_Icc.mpr (le_of_lt ht_lt))
        rw [abs_of_neg hneg] at ht0_ge
        rw [abs_lt] at ho
        linarith
    have hint' : IntervalIntegrable (f' k) volume t₀ t₁ := by
      have hsub_u : uIcc t₀ t₁ ⊆ Icc (a k) (b k) := by rw [uIcc_of_le (le_of_lt ht_lt)]; exact hsub
      exact ((hcont' k).mono hsub_u).intervalIntegrable
    have hcont_f : ContinuousOn (f k) (Icc t₀ t₁) :=
      fun t ht => (hderiv k t (hsub ht)).continuousAt.continuousWithinAt
    rcases hsign with hpos | hneg
    · have hmono : StrictMonoOn (f k) (Icc t₀ t₁) :=
        strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) hcont_f fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv k t (hsub (Ioo_subset_Icc_self ht))).deriv]
          exact hpos t (Ioo_subset_Icc_self ht)
      have himg : f k '' Ioo t₀ t₁ = Ioo (f k t₀) (f k t₁) := by
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨hmono (left_mem_Icc.mpr (le_of_lt ht_lt)) (Ioo_subset_Icc_self ht) ht.1,
            hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr (le_of_lt ht_lt)) ht.2⟩
        · intro hy
          exact intermediate_value_Ioo (le_of_lt ht_lt) hcont_f hy
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv k t (hsub (by rwa [uIcc_of_le (le_of_lt ht_lt)] at ht))) hint'
      have habs_eq : ∫ t in t₀..t₁, |f' k t| = ∫ t in t₀..t₁, f' k t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le (le_of_lt ht_lt)] at ht
          exact abs_of_pos (hpos t ht)
      rw [habs_eq, hftc, himg, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt (hmono (left_mem_Icc.mpr (le_of_lt ht_lt))
          (right_mem_Icc.mpr (le_of_lt ht_lt)) ht_lt)))]
      exact ⟨rfl, measurableSet_Ioo⟩
    · have hanti : StrictAntiOn (f k) (Icc t₀ t₁) :=
        strictAntiOn_of_deriv_neg (convex_Icc t₀ t₁) hcont_f fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv k t (hsub (Ioo_subset_Icc_self ht))).deriv]
          exact hneg t (Ioo_subset_Icc_self ht)
      have himg : f k '' Ioo t₀ t₁ = Ioo (f k t₁) (f k t₀) := by
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨hanti (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr (le_of_lt ht_lt)) ht.2,
            hanti (left_mem_Icc.mpr (le_of_lt ht_lt)) (Ioo_subset_Icc_self ht) ht.1⟩
        · intro hy
          exact intermediate_value_Ioo' (le_of_lt ht_lt) hcont_f hy
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv k t (hsub (by rwa [uIcc_of_le (le_of_lt ht_lt)] at ht))) hint'
      have habs_eq : ∫ t in t₀..t₁, |f' k t| = -(∫ t in t₀..t₁, f' k t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le (le_of_lt ht_lt)] at ht
          exact abs_of_neg (hneg t ht)
      rw [habs_eq, hftc, neg_sub, himg, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt (hanti (left_mem_Icc.mpr (le_of_lt ht_lt))
          (right_mem_Icc.mpr (le_of_lt ht_lt)) ht_lt)))]
      exact ⟨rfl, measurableSet_Ioo⟩
  have hflat_cell : ∀ k : ι, ∀ j ∈ Finset.range (N k), ¬ isSteep k j →
      ∫ t in (gridPt (a k) (b k) (N k) j)..(gridPt (a k) (b k) (N k) (j + 1)), |f' k t| ≤
        2 * ε * ((b k - a k) / (N k : ℝ)) := by
    intro k j hj hnot
    have hj' : j < N k := Finset.mem_range.mp hj
    set t₀ := gridPt (a k) (b k) (N k) j
    set t₁ := gridPt (a k) (b k) (N k) (j + 1)
    rcases eq_or_lt_of_le (hab k) with heq | hlt
    · simp [t₀, t₁, gridPt, heq]
    · have hle : t₀ ≤ t₁ := gridPt_mono (hab k) (N k) (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b k - a k) / (N k : ℝ) := gridPt_sub_succ (a k) (b k) (N k) j
      have hex : ∃ s ∈ Icc t₀ t₁, |f' k s| < ε := by
        by_contra hall; push Not at hall; exact hnot ⟨hlt, hall⟩
      obtain ⟨s, hs, hs_lt⟩ := hex
      have hsub := gridPt_Icc_subset (hab k) (hN_pos k) hj'
      have hi1 : IntervalIntegrable (fun t => |f' k t|) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc (a k) (b k) := by rw [uIcc_of_le hle]; exact hsub
        exact (((hcont' k).abs).mono hsub_u).intervalIntegrable
      have hbd : ∀ t ∈ Icc t₀ t₁, |f' k t| ≤ 2 * ε := by
        intro t ht
        have ho := hN_osc k j hj t ht s hs
        have htri : |f' k t| - |f' k s| ≤ |f' k t - f' k s| := abs_sub_abs_le_abs_sub _ _
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hbd
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
  let steepPairs : Finset (Σ k : ι, ℕ) :=
    Finset.univ.sigma (fun k => (Finset.range (N k)).filter (fun j => isSteep k j))
  have hsteep_sum :
      ∑ p ∈ steepPairs,
        (volume (f p.1 '' Ioo (gridPt (a p.1) (b p.1) (N p.1) p.2)
          (gridPt (a p.1) (b p.1) (N p.1) (p.2 + 1)))).toReal ≤
        (M : ℝ) * (volume U).toReal := by
    let img (p : Σ k : ι, ℕ) : Set ℝ :=
      f p.1 '' Ioo (gridPt (a p.1) (b p.1) (N p.1) p.2) (gridPt (a p.1) (b p.1) (N p.1) (p.2 + 1))
    have hpt : ∀ x : ℝ, (∑ p ∈ steepPairs, (img p).indicator (1 : ℝ → ℝ≥0∞) x) ≤
        (M : ℝ≥0∞) * U.indicator (1 : ℝ → ℝ≥0∞) x := by
      intro x
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, Pi.one_apply, mul_one]
        obtain ⟨S, hS_card, hS_mem⟩ := hmult x hxU
        let hit := steepPairs.filter (fun p => x ∈ img p)
        have hsum_hit : ∑ p ∈ steepPairs, (img p).indicator (1 : ℝ → ℝ≥0∞) x = (hit.card : ℝ≥0∞) := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := steepPairs) (p := fun p => x ∈ img p)]
          have h0 : ∑ p ∈ steepPairs.filter (fun p => x ∉ img p),
              (img p).indicator (1 : ℝ → ℝ≥0∞) x = 0 :=
            Finset.sum_eq_zero fun p hp => indicator_of_notMem (Finset.mem_filter.mp hp).2 _
          have h1 : ∑ p ∈ hit, (img p).indicator (1 : ℝ → ℝ≥0∞) x = (hit.card : ℝ≥0∞) := by
            calc ∑ p ∈ hit, (img p).indicator (1 : ℝ → ℝ≥0∞) x
                = ∑ _p ∈ hit, (1 : ℝ≥0∞) :=
                  Finset.sum_congr rfl fun p hp => by rw [indicator_of_mem (Finset.mem_filter.mp hp).2]; rfl
              _ = (hit.card : ℝ≥0∞) := by simp
          rw [h0, add_zero, h1]
        rw [hsum_hit]
        have hcard_le : hit.card ≤ S.card := by
          have hchoose : ∀ p : Σ k : ι, ℕ, p ∈ hit →
              ∃ t ∈ Ioo (gridPt (a p.1) (b p.1) (N p.1) p.2)
                (gridPt (a p.1) (b p.1) (N p.1) (p.2 + 1)), f p.1 t = x :=
            fun p hp => (Finset.mem_filter.mp hp).2
          let wit : (p : Σ k : ι, ℕ) → ι × ℝ := fun p =>
            if hp : p ∈ hit then (p.1, (hchoose p hp).choose) else (p.1, 0)
          refine Finset.card_le_card_of_injOn wit ?_ ?_
          · intro p hp
            have hpmem : p ∈ hit := hp
            dsimp only [wit]; rw [dif_pos hpmem]
            have hsp : p ∈ steepPairs := (Finset.mem_filter.mp hpmem).1
            simp only [steepPairs, Finset.mem_sigma, Finset.mem_univ, true_and,
              Finset.mem_filter, Finset.mem_range] at hsp
            have htw := (hchoose p hpmem).choose_spec
            exact hS_mem p.1 _ (gridPt_Ioo_subset (hab p.1) (hN_pos p.1) hsp.1 htw.1) htw.2
          · intro p₁ hp₁ p₂ hp₂ heq
            have hp1 : p₁ ∈ hit := hp₁
            have hp2 : p₂ ∈ hit := hp₂
            dsimp only [wit] at heq
            rw [dif_pos hp1, dif_pos hp2] at heq
            have hk_eq : p₁.1 = p₂.1 := congrArg Prod.fst heq
            rcases p₁ with ⟨k₁, j₁⟩; rcases p₂ with ⟨k₂, j₂⟩
            dsimp only at hk_eq; subst hk_eq
            have ht_eq : (hchoose ⟨k₁, j₁⟩ hp1).choose = (hchoose ⟨k₁, j₂⟩ hp2).choose :=
              congrArg Prod.snd heq
            have ht1 := (hchoose ⟨k₁, j₁⟩ hp1).choose_spec.1
            have ht2 := (hchoose ⟨k₁, j₂⟩ hp2).choose_spec.1
            rw [ht_eq] at ht1
            have hj_eq : j₁ = j₂ := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := gridPt_mono (hab k₁) (N k₁) (show j₁ + 1 ≤ j₂ by omega)
                linarith [ht1.2, ht2.1]
              · have := gridPt_mono (hab k₁) (N k₁) (show j₂ + 1 ≤ j₁ by omega)
                linarith [ht2.2, ht1.1]
            subst hj_eq; rfl
        exact_mod_cast hcard_le.trans hS_card
      · rw [indicator_of_notMem hxU, mul_zero]
        have hzero : ∑ p ∈ steepPairs, (img p).indicator (1 : ℝ → ℝ≥0∞) x = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          apply indicator_of_notMem
          rintro ⟨t, ht, rfl⟩
          simp only [steepPairs, Finset.mem_sigma, Finset.mem_univ, true_and,
            Finset.mem_filter, Finset.mem_range] at hp
          exact hxU (hU_sub p.1 t (gridPt_Ioo_subset (hab p.1) (hN_pos p.1) hp.1 ht))
        rw [hzero]
    have hlint : (∑ p ∈ steepPairs, volume (img p)) ≤ (M : ℝ≥0∞) * volume U := by
      have hmeas_p : ∀ p ∈ steepPairs, MeasurableSet (img p) := by
        intro p hp
        simp only [steepPairs, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        exact (hsteep_cell p.1 p.2 hp.1 hp.2).2
      calc ∑ p ∈ steepPairs, volume (img p)
          = ∑ p ∈ steepPairs, ∫⁻ x, (img p).indicator (1 : ℝ → ℝ≥0∞) x ∂volume := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [lintegral_indicator_one (hmeas_p p hp)]
        _ = ∫⁻ x, ∑ p ∈ steepPairs, (img p).indicator (1 : ℝ → ℝ≥0∞) x ∂volume := by
            rw [lintegral_finsetSum]
            intro p hp
            exact measurable_const.indicator (hmeas_p p hp)
        _ ≤ ∫⁻ x, (M : ℝ≥0∞) * U.indicator (1 : ℝ → ℝ≥0∞) x ∂volume :=
            lintegral_mono hpt
        _ = (M : ℝ≥0∞) * volume U := by
            rw [lintegral_const_mul _ (measurable_one.indicator hU_meas),
              lintegral_indicator_one hU_meas]
    have hfin_rhs : (M : ℝ≥0∞) * volume U ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hU_fin
    have hfin_p : ∀ p ∈ steepPairs, volume (img p) ≠ ⊤ := fun p hp =>
      ne_top_of_le_ne_top hfin_rhs ((Finset.single_le_sum (fun _ _ => bot_le) hp).trans hlint)
    calc ∑ p ∈ steepPairs, (volume (img p)).toReal
        = (∑ p ∈ steepPairs, volume (img p)).toReal := (ENNReal.toReal_sum hfin_p).symm
      _ ≤ ((M : ℝ≥0∞) * volume U).toReal := ENNReal.toReal_mono hfin_rhs hlint
      _ = (M : ℝ) * (volume U).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hsplit_all : ∀ k : ι,
      ∫ t in (a k)..(b k), |f' k t| ≤
        (∑ j ∈ (Finset.range (N k)).filter (fun j => isSteep k j),
          (volume (f k '' Ioo (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1)))).toReal) +
        2 * ε * (b k - a k) := by
    intro k
    have hgrid := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun t => |f' k t|) (a := gridPt (a k) (b k) (N k)) (n := N k) fun j hj => by
        have hsub_u : uIcc (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1)) ⊆
            Icc (a k) (b k) := by
          rw [uIcc_of_le (gridPt_mono (hab k) (N k) (Nat.le_succ j))]
          exact gridPt_Icc_subset (hab k) (hN_pos k) hj
        exact (((hcont' k).abs).mono hsub_u).intervalIntegrable
    rw [gridPt_zero, gridPt_end (a k) (b k) (hN_pos k)] at hgrid
    rw [← hgrid, ← Finset.sum_filter_add_sum_filter_not (s := Finset.range (N k)) (p := isSteep k)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_filter] at hj
      exact le_of_eq (hsteep_cell k j hj.1 hj.2).1
    · calc ∑ j ∈ (Finset.range (N k)).filter (fun j => ¬ isSteep k j),
              ∫ t in (gridPt (a k) (b k) (N k) j)..(gridPt (a k) (b k) (N k) (j + 1)), |f' k t|
          ≤ ∑ _j ∈ (Finset.range (N k)).filter (fun j => ¬ isSteep k j),
              2 * ε * ((b k - a k) / (N k : ℝ)) :=
            Finset.sum_le_sum fun j hj => by
              rw [Finset.mem_filter] at hj
              exact hflat_cell k j hj.1 hj.2
        _ ≤ ∑ _j ∈ Finset.range (N k), 2 * ε * ((b k - a k) / (N k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (by linarith) (div_nonneg (sub_nonneg.mpr (hab k)) (Nat.cast_nonneg _))
        _ = 2 * ε * (b k - a k) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hN0 : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN_pos k; omega)
            field_simp
  calc ∑ k : ι, ∫ t in (a k)..(b k), |f' k t|
      ≤ ∑ k : ι, ((∑ j ∈ (Finset.range (N k)).filter (fun j => isSteep k j),
          (volume (f k '' Ioo (gridPt (a k) (b k) (N k) j)
            (gridPt (a k) (b k) (N k) (j + 1)))).toReal) + 2 * ε * (b k - a k)) :=
        Finset.sum_le_sum fun k _ => hsplit_all k
    _ = (∑ p ∈ steepPairs,
          (volume (f p.1 '' Ioo (gridPt (a p.1) (b p.1) (N p.1) p.2)
            (gridPt (a p.1) (b p.1) (N p.1) (p.2 + 1)))).toReal) +
        2 * ε * ∑ k : ι, (b k - a k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sigma]
    _ ≤ (M : ℝ) * (volume U).toReal + 2 * ε * ∑ k : ι, (b k - a k) := by
        linarith

-- ============================================================================
-- Section 3: Monic polynomial coordinates, complex IFT, local inverse branches,
--            and circle-integral representation on regular arcs
-- ============================================================================

/-- The monic degree-`n` polynomial `X^n + ∑_{j < n} a_j X^j`. -/
noncomputable def monicPoly (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + ∑ j : Fin n, C (a j) * X ^ (j : ℕ)

/-- Critical values of a complex polynomial `p`. -/
noncomputable def critVals (p : ℂ[X]) : Set ℂ :=
  {w | ∃ z : ℂ, p.derivative.eval z = 0 ∧ p.eval z = w}

/-- The subset of the lemniscate of `p` mapping into the unit-circle arc `{e^{iθ} : θ ∈ I}`. -/
noncomputable def arcSet (p : ℂ[X]) (I : Set ℝ) : Set ℂ :=
  {z : ℂ | ∃ θ ∈ I, p.eval z = Complex.exp ((θ : ℂ) * Complex.I)}

/-- Circle-integral integrand in `ℝ≥0∞` (taking `∞` at critical values). -/
noncomputable def circleIntegrandENN (p : ℂ[X]) (θ : ℝ) : ℝ≥0∞ :=
  ((p - C (Complex.exp ((θ : ℂ) * Complex.I))).roots.map
    (fun z => (ENNReal.ofReal ‖p.derivative.eval z‖)⁻¹)).sum

/-- Real-valued circle-integral integrand (equals `∑ 1/|p'(z)|` away from critical values). -/
noncomputable def circleIntegrand (p : ℂ[X]) (θ : ℝ) : ℝ :=
  ((p - C (Complex.exp ((θ : ℂ) * Complex.I))).roots.map
    (fun z => ‖p.derivative.eval z‖⁻¹)).sum

lemma monicPoly_eval (n : ℕ) (a : Fin n → ℂ) (z : ℂ) :
    (monicPoly n a).eval z = z ^ n + ∑ j : Fin n, a j * z ^ (j : ℕ) := by
  simp [monicPoly, Polynomial.eval_finsetSum]

lemma monicPoly_natDegree_lt_sum (n : ℕ) (a : Fin n → ℂ) :
    (∑ j : Fin n, C (a j) * X ^ (j : ℕ)).degree < (X ^ n : ℂ[X]).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ => ?_
  calc (C (a j) * X ^ (j : ℕ)).degree
      ≤ (C (a j)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + (j : ℕ) := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
    _ < (n : WithBot ℕ) := by rw [zero_add]; exact_mod_cast j.isLt

lemma monicPoly_monic (n : ℕ) (a : Fin n → ℂ) : (monicPoly n a).Monic :=
  (Polynomial.monic_X_pow n).add_of_left (monicPoly_natDegree_lt_sum n a)

lemma monicPoly_natDegree (n : ℕ) (a : Fin n → ℂ) : (monicPoly n a).natDegree = n := by
  have hlt := monicPoly_natDegree_lt_sum n a
  have hdeg : (monicPoly n a).degree = (n : WithBot ℕ) := by
    unfold monicPoly
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

lemma monicPoly_coeff (n : ℕ) (a : Fin n → ℂ) (k : Fin n) :
    (monicPoly n a).coeff (k : ℕ) = a k := by
  simp only [monicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [if_neg (ne_of_lt k.isLt), zero_add]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : (k : ℕ) ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
    simp [hne]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma eq_monicPoly_of_monic {n : ℕ} {p : ℂ[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    p = monicPoly n (fun j => p.coeff (j : ℕ)) := by
  have hsum := hp.as_sum
  rw [hdeg] at hsum
  conv_lhs => rw [hsum]
  rw [monicPoly]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) n).symm

lemma monicPoly_derivative_eval (n : ℕ) (a : Fin n → ℂ) (z : ℂ) :
    (monicPoly n a).derivative.eval z =
      (n : ℂ) * z ^ (n - 1) + ∑ j : Fin n, a j * ((j : ℕ) : ℂ) * z ^ ((j : ℕ) - 1) := by
  have h1 : HasDerivAt (fun w => (monicPoly n a).eval w) ((monicPoly n a).derivative.eval z) z :=
    (monicPoly n a).hasDerivAt z
  have h2 : HasDerivAt (fun w => w ^ n + ∑ j : Fin n, a j * w ^ (j : ℕ))
      ((n : ℂ) * z ^ (n - 1) + ∑ j : Fin n, a j * ((j : ℕ) : ℂ) * z ^ ((j : ℕ) - 1)) z := by
    refine (hasDerivAt_pow n z).add ?_
    have hsum : HasDerivAt (fun w => ∑ j : Fin n, a j * w ^ (j : ℕ))
        (∑ j : Fin n, a j * (((j : ℕ) : ℂ) * z ^ ((j : ℕ) - 1))) z :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow (j : ℕ) z).const_mul (a j)
    simpa [mul_assoc] using hsum
  have heq : (fun w => (monicPoly n a).eval w) = (fun w => w ^ n + ∑ j : Fin n, a j * w ^ (j : ℕ)) := by
    funext w; exact monicPoly_eval n a w
  rw [heq] at h1
  exact h1.unique h2

lemma continuous_monicPoly_eval (n : ℕ) :
    Continuous (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).eval p.2) := by
  have h : (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).eval p.2) =
      fun p => p.2 ^ n + ∑ j : Fin n, p.1 j * p.2 ^ (j : ℕ) := by
    funext p; exact monicPoly_eval n p.1 p.2
  rw [h]
  exact (continuous_snd.pow n).add (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_fst).mul (continuous_snd.pow (j : ℕ)))

lemma continuous_monicPoly_deriv_eval (n : ℕ) :
    Continuous (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).derivative.eval p.2) := by
  have h : (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).derivative.eval p.2) =
      fun p => (n : ℂ) * p.2 ^ (n - 1) + ∑ j : Fin n, p.1 j * ((j : ℕ) : ℂ) * p.2 ^ ((j : ℕ) - 1) := by
    funext p; exact monicPoly_derivative_eval n p.1 p.2
  rw [h]
  exact (continuous_const.mul (continuous_snd.pow (n - 1))).add
    (continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp continuous_fst).mul continuous_const).mul
        (continuous_snd.pow ((j : ℕ) - 1)))

/-- The smooth map `(a, z) ↦ (a, p_a(z))` used for the complex Implicit Function Theorem. -/
private noncomputable def polyMap (n : ℕ) (p : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × ℂ :=
  (p.1, (monicPoly n p.1).eval p.2)

private lemma contDiff_polyMap (n : ℕ) : ContDiff ℂ 1 (polyMap n) := by
  have h : polyMap n = fun p => (p.1, p.2 ^ n + ∑ j : Fin n, p.1 j * p.2 ^ (j : ℕ)) := by
    funext p; simp [polyMap, monicPoly_eval]
  rw [h]
  refine contDiff_fst.prodMk ?_
  refine (contDiff_snd.pow n).add (ContDiff.sum fun j _ => ?_)
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).contDiff.comp contDiff_fst).mul
    (contDiff_snd.pow (j : ℕ))

private noncomputable def polyMapLin (n : ℕ) (z₀ : ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ j : Fin n, (z₀ ^ (j : ℕ)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j

private lemma polyMapLin_apply (n : ℕ) (z₀ : ℂ) (da : Fin n → ℂ) :
    polyMapLin n z₀ da = ∑ j : Fin n, da j * z₀ ^ (j : ℕ) := by
  simp [polyMapLin, mul_comm]

private noncomputable def polyMapDerivEquiv (n : ℕ) (a₀ : Fin n → ℂ) (z₀ : ℂ)
    (hd : (monicPoly n a₀).derivative.eval z₀ ≠ 0) :
    ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) where
  toFun v := (v.1, polyMapLin n z₀ v.1 + (monicPoly n a₀).derivative.eval z₀ * v.2)
  invFun v := (v.1, ((monicPoly n a₀).derivative.eval z₀)⁻¹ * (v.2 - polyMapLin n z₀ v.1))
  map_add' u v := by
    ext <;> simp [map_add, mul_add]; ring
  map_smul' c v := by
    ext <;> simp [map_smul, smul_eq_mul]; ring
  left_inv v := by
    ext
    · rfl
    · dsimp only
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hd]
  right_inv v := by
    ext
    · rfl
    · dsimp only
      rw [mul_inv_cancel_left₀ hd, add_sub_cancel]
  continuous_toFun :=
    continuous_fst.prodMk (((polyMapLin n z₀).continuous.comp continuous_fst).add
      (continuous_const.mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_const.mul
      (continuous_snd.sub ((polyMapLin n z₀).continuous.comp continuous_fst)))

private lemma hasFDerivAt_polyMap (n : ℕ) (a₀ : Fin n → ℂ) (z₀ : ℂ)
    (hd : (monicPoly n a₀).derivative.eval z₀ ≠ 0) :
    HasFDerivAt (polyMap n) ((polyMapDerivEquiv n a₀ z₀ hd : ((Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)))
      (a₀, z₀) := by
  have heval : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).eval p.2)
      ((polyMapLin n z₀).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) +
        ((monicPoly n a₀).derivative.eval z₀) • ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) (a₀, z₀) := by
    have hfun : (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).eval p.2) =
        fun p => p.2 ^ n + ∑ j : Fin n, p.1 j * p.2 ^ (j : ℕ) := by
      funext p; exact monicPoly_eval n p.1 p.2
    rw [hfun]
    have hpow : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => p.2 ^ n)
        (((n : ℂ) * z₀ ^ (n - 1)) • ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) (a₀, z₀) := by
      have h1 := ((hasDerivAt_pow n z₀).hasFDerivAt).comp (a₀, z₀)
        (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ))
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul]; ring)
    have hterm : ∀ j : Fin n,
        HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => p.1 j * p.2 ^ (j : ℕ))
          ((z₀ ^ (j : ℕ)) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
              (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)) +
            (a₀ j * ((j : ℕ) : ℂ) * z₀ ^ ((j : ℕ) - 1)) • ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ)
          (a₀, z₀) := by
      intro j
      have hf1 : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => p.1 j)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
            (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ))
          (a₀, z₀) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt).comp (a₀, z₀)
          (hasFDerivAt_fst (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ))
      have hf2 : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => p.2 ^ (j : ℕ))
          ((((j : ℕ) : ℂ) * z₀ ^ ((j : ℕ) - 1)) • ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) (a₀, z₀) := by
        have h1 := ((hasDerivAt_pow (j : ℕ) z₀).hasFDerivAt).comp (a₀, z₀)
          (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ))
        exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul]; ring)
      refine (hf1.mul hf2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    refine (hpow.add hsum).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_apply, sum_apply, ContinuousLinearMap.proj_apply, polyMapLin_apply,
      monicPoly_derivative_eval, smul_eq_mul]
    rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    ring
  have hprod := (hasFDerivAt_fst (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ) (p := (a₀, z₀))).prodMk heval
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  ext <;> simp [polyMapDerivEquiv, smul_eq_mul]

/-- Local smooth inverse branch around a single simple root `(a₀, z₀)` of `monicPoly n a₀`. -/
private lemma exists_single_local_branch {n : ℕ} (a₀ : Fin n → ℂ) (z₀ : ℂ)
    (hd : (monicPoly n a₀).derivative.eval z₀ ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ (U : Set (Fin n → ℂ)) (V : Set ℂ) (g : (Fin n → ℂ) → ℂ → ℂ),
      IsOpen U ∧ a₀ ∈ U ∧ IsOpen V ∧ (monicPoly n a₀).eval z₀ ∈ V ∧
      ContinuousOn (fun p : (Fin n → ℂ) × ℂ => g p.1 p.2) (U ×ˢ V) ∧
      g a₀ ((monicPoly n a₀).eval z₀) = z₀ ∧
      (∀ a ∈ U, ∀ w ∈ V, g a w ∈ Metric.ball z₀ r) ∧
      (∀ a ∈ U, ∀ w ∈ V, (monicPoly n a).eval (g a w) = w) ∧
      (∀ a ∈ U, ∀ w ∈ V, (monicPoly n a).derivative.eval (g a w) ≠ 0) ∧
      (∀ a ∈ U, ∀ w ∈ V, HasDerivAt (g a) (((monicPoly n a).derivative.eval (g a w))⁻¹) w) := by
  have hcd : ContDiffAt ℂ 1 (polyMap n) (a₀, z₀) := (contDiff_polyMap n).contDiffAt
  have hf' := hasFDerivAt_polyMap n a₀ z₀ hd
  have h1ne0 : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let e := hcd.toOpenPartialHomeomorph (polyMap n) hf' h1ne0
  set w₀ := (monicPoly n a₀).eval z₀
  have hmem_tgt : (a₀, w₀) ∈ e.target :=
    hcd.image_mem_toOpenPartialHomeomorph_target hf' h1ne0
  have hsymm_cd : ContDiffAt ℂ 1 e.symm (a₀, w₀) :=
    hcd.to_localInverse hf' h1ne0
  have hsymm_at0 : e.symm (a₀, w₀) = (a₀, z₀) :=
    hcd.localInverse_apply_image hf' h1ne0
  have hev_cd : ∀ᶠ y in 𝓝 (a₀, w₀), ContDiffAt ℂ 1 e.symm y :=
    hsymm_cd.eventually (by simp)
  have hev_tgt : ∀ᶠ y in 𝓝 (a₀, w₀), y ∈ e.target := e.open_target.mem_nhds hmem_tgt
  have hev_ball : ∀ᶠ y in 𝓝 (a₀, w₀), (e.symm y).2 ∈ Metric.ball z₀ r := by
    have hc : ContinuousAt (fun y => (e.symm y).2) (a₀, w₀) :=
      continuous_snd.continuousAt.comp hsymm_cd.continuousAt
    exact hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hsymm_at0]; exact Metric.mem_ball_self hr))
  have hev_dne : ∀ᶠ y in 𝓝 (a₀, w₀), (monicPoly n (e.symm y).1).derivative.eval (e.symm y).2 ≠ 0 := by
    have hc : ContinuousAt (fun y => (monicPoly n (e.symm y).1).derivative.eval (e.symm y).2) (a₀, w₀) :=
      (continuous_monicPoly_deriv_eval n).continuousAt.comp hsymm_cd.continuousAt
    exact hc.eventually_ne (by simpa [hsymm_at0] using hd)
  have hev_all := hev_cd.and (hev_tgt.and (hev_ball.and hev_dne))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_all
  obtain ⟨pa, hpa, pw, hpw, hprod⟩ := hev_all
  obtain ⟨U, hU_sub, hU_open, ha₀_U⟩ := mem_nhds_iff.mp hpa
  obtain ⟨V, hV_sub, hV_open, hw₀_V⟩ := mem_nhds_iff.mp hpw
  let g : (Fin n → ℂ) → ℂ → ℂ := fun a w => (e.symm (a, w)).2
  have hUV : ∀ a ∈ U, ∀ w ∈ V,
      ContDiffAt ℂ 1 e.symm (a, w) ∧ (a, w) ∈ e.target ∧
        g a w ∈ Metric.ball z₀ r ∧ (monicPoly n (e.symm (a, w)).1).derivative.eval (g a w) ≠ 0 :=
    fun a ha w hw => hprod (hU_sub ha) (hV_sub hw)
  have hfst_eq : ∀ a ∈ U, ∀ w ∈ V, (e.symm (a, w)).1 = a ∧ (monicPoly n a).eval (g a w) = w := by
    intro a ha w hw
    have hrt := e.right_inv (hUV a ha w hw).2.1
    have h1 : polyMap n (e.symm (a, w)) = (a, w) := hrt
    have hf1 : (e.symm (a, w)).1 = a := congrArg Prod.fst h1
    have hf2 : (monicPoly n (e.symm (a, w)).1).eval (e.symm (a, w)).2 = w := congrArg Prod.snd h1
    rw [hf1] at hf2
    exact ⟨hf1, hf2⟩
  refine ⟨U, V, g, hU_open, ha₀_U, hV_open, hw₀_V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (continuous_snd.continuousAt.comp (hUV p.1 hp.1 p.2 hp.2).1.continuousAt).continuousWithinAt
  · simp [g, hsymm_at0]
  · intro a ha w hw; exact (hUV a ha w hw).2.2.1
  · intro a ha w hw; exact (hfst_eq a ha w hw).2
  · intro a ha w hw
    have hne := (hUV a ha w hw).2.2.2
    rwa [(hfst_eq a ha w hw).1] at hne
  · intro a ha w hw
    have hcd' := (hUV a ha w hw).1
    have hdiff_g : DifferentiableAt ℂ (g a) w := by
      have h1 : DifferentiableAt ℂ e.symm (a, w) := hcd'.differentiableAt (by simp)
      have h2 : DifferentiableAt ℂ (fun ζ : ℂ => (a, ζ)) w :=
        (differentiableAt_const a).prodMk differentiableAt_id
      exact differentiableAt_snd.comp w (h1.comp w h2)
    have hderiv_g : HasDerivAt (g a) (deriv (g a) w) w := hdiff_g.hasDerivAt
    have hcomp : HasDerivAt (fun ζ => (monicPoly n a).eval (g a ζ))
        ((monicPoly n a).derivative.eval (g a w) * deriv (g a) w) w :=
      ((monicPoly n a).hasDerivAt (g a w)).comp w hderiv_g
    have hev_id : (fun ζ => (monicPoly n a).eval (g a ζ)) =ᶠ[𝓝 w] id := by
      filter_upwards [hV_open.mem_nhds hw] with ζ hζ
      exact (hfst_eq a ha ζ hζ).2
    have hid : HasDerivAt (fun ζ => (monicPoly n a).eval (g a ζ)) 1 w :=
      (hasDerivAt_id w).congr_of_eventuallyEq hev_id
    have hmul : (monicPoly n a).derivative.eval (g a w) * deriv (g a) w = 1 :=
      hcomp.unique hid
    have hd_eq : deriv (g a) w = ((monicPoly n a).derivative.eval (g a w))⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    rwa [hd_eq] at hderiv_g

private lemma rootMultiplicity_eq_one_of_deriv_ne_zero {p : ℂ[X]} {z : ℂ}
    (hr : p.eval z = 0) (hd : p.derivative.eval z ≠ 0) :
    p.rootMultiplicity z = 1 := by
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at hd; exact hd rfl
  have hge1 : 1 ≤ p.rootMultiplicity z :=
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hp_ne).mpr hr)
  have hd_mult : p.derivative.rootMultiplicity z = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hd)
  have hrel := Polynomial.derivative_rootMultiplicity_of_root hr
  omega

/-- All `n` smooth local inverse branches simultaneously on a neighborhood `U ×ˢ V` around any
`(a₀, w₀)` where `w₀` is not a critical value of `monicPoly n a₀`. -/
theorem exists_local_inverse_branches {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n → ℂ) (w₀ : ℂ)
    (hreg : w₀ ∉ critVals (monicPoly n a₀)) :
    ∃ (U : Set (Fin n → ℂ)) (V : Set ℂ) (g : Fin n → (Fin n → ℂ) → ℂ → ℂ),
      IsOpen U ∧ a₀ ∈ U ∧ IsOpen V ∧ w₀ ∈ V ∧
      (∀ j, ContinuousOn (fun p : (Fin n → ℂ) × ℂ => g j p.1 p.2) (U ×ˢ V)) ∧
      (∀ a ∈ U, ∀ w ∈ V, Function.Injective (fun j => g j a w)) ∧
      (∀ j, ∀ a ∈ U, ∀ w ∈ V, (monicPoly n a).eval (g j a w) = w) ∧
      (∀ j, ∀ a ∈ U, ∀ w ∈ V, (monicPoly n a).derivative.eval (g j a w) ≠ 0) ∧
      (∀ j, ∀ a ∈ U, ∀ w ∈ V, HasDerivAt (g j a) (((monicPoly n a).derivative.eval (g j a w))⁻¹) w) ∧
      (∀ a ∈ U, ∀ w ∈ V, (monicPoly n a - C w).roots = Finset.univ.val.map (fun j => g j a w)) := by
  let q₀ := monicPoly n a₀ - C w₀
  have hq0_deg : q₀.natDegree = n := by
    rw [Polynomial.natDegree_sub_C, monicPoly_natDegree]
  have hq0_monic : q₀.Monic :=
    (monicPoly_monic n a₀).sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
      rw [Polynomial.degree_eq_natDegree (monicPoly_monic n a₀).ne_zero, monicPoly_natDegree]
      exact_mod_cast hn
  have hq0_card : q₀.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hq0_deg]
  have hq0_nodup : q₀.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro ζ
    by_cases hmem : ζ ∈ q₀.roots
    · have hev : (monicPoly n a₀).eval ζ = w₀ := by
        have := (Polynomial.mem_roots hq0_monic.ne_zero).mp hmem
        simpa [q₀, sub_eq_zero] using this
      have hd_ne : (monicPoly n a₀).derivative.eval ζ ≠ 0 :=
        fun hd0 => hreg ⟨ζ, hd0, hev⟩
      have hq_deriv : q₀.derivative = (monicPoly n a₀).derivative := by
        simp [q₀]
      have hmult1 : q₀.rootMultiplicity ζ = 1 :=
        rootMultiplicity_eq_one_of_deriv_ne_zero ((Polynomial.mem_roots hq0_monic.ne_zero).mp hmem)
          (by rwa [hq_deriv])
      rw [Polynomial.count_roots, hmult1]
    · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le 1
  -- Enumerate the n distinct roots of q₀
  have hcard_finset : q₀.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hq0_nodup, hq0_card]
  let zEquiv : Fin n ≃ q₀.roots.toFinset := (Fintype.equivFinOfCardEq (by simpa using hcard_finset)).symm
  let z : Fin n → ℂ := fun j => (zEquiv j).1
  have hz_inj : Function.Injective z := fun i j hij => zEquiv.injective (Subtype.ext hij)
  have hz_eval : ∀ j, (monicPoly n a₀).eval (z j) = w₀ := by
    intro j
    have hmem : z j ∈ q₀.roots := Multiset.mem_toFinset.mp (zEquiv j).2
    have := (Polynomial.mem_roots hq0_monic.ne_zero).mp hmem
    simpa [q₀, sub_eq_zero] using this
  have hz_dne : ∀ j, (monicPoly n a₀).derivative.eval (z j) ≠ 0 :=
    fun j hd0 => hreg ⟨z j, hd0, hz_eval j⟩
  -- Pick r > 0 so balls B(z j, r) are pairwise disjoint
  have hex_r : ∃ r : ℝ, 0 < r ∧ ∀ i j : Fin n, i ≠ j → 2 * r ≤ dist (z i) (z j) := by
    let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    by_cases hpe : pairs.Nonempty
    · let dmin := pairs.inf' hpe (fun p => dist (z p.1) (z p.2))
      have hd_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        exact dist_pos.mpr fun h => hne (hz_inj h)
      refine ⟨dmin / 2, half_pos hd_pos, fun i j hij => ?_⟩
      have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
      have hle : dmin ≤ dist (z i) (z j) := Finset.inf'_le _ hmem
      linarith
    · refine ⟨1, one_pos, fun i j hij => ?_⟩
      exfalso; exact hpe ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩⟩
  obtain ⟨r, hr_pos, hr_sep⟩ := hex_r
  have hsingle : ∀ j : Fin n, ∃ (Uj : Set (Fin n → ℂ)) (Vj : Set ℂ) (gj : (Fin n → ℂ) → ℂ → ℂ),
      IsOpen Uj ∧ a₀ ∈ Uj ∧ IsOpen Vj ∧ w₀ ∈ Vj ∧
      ContinuousOn (fun p : (Fin n → ℂ) × ℂ => gj p.1 p.2) (Uj ×ˢ Vj) ∧
      (∀ a ∈ Uj, ∀ w ∈ Vj, gj a w ∈ Metric.ball (z j) r) ∧
      (∀ a ∈ Uj, ∀ w ∈ Vj, (monicPoly n a).eval (gj a w) = w) ∧
      (∀ a ∈ Uj, ∀ w ∈ Vj, (monicPoly n a).derivative.eval (gj a w) ≠ 0) ∧
      (∀ a ∈ Uj, ∀ w ∈ Vj, HasDerivAt (gj a) (((monicPoly n a).derivative.eval (gj a w))⁻¹) w) := by
    intro j
    obtain ⟨Uj, Vj, gj, hUo, haU, hVo, hwV, hcont, _, hball, hev, hdne, hder⟩ :=
      exists_single_local_branch a₀ (z j) (hz_dne j) hr_pos
    rw [hz_eval j] at hwV
    exact ⟨Uj, Vj, gj, hUo, haU, hVo, hwV, hcont, hball, hev, hdne, hder⟩
  choose Uj Vj g hUo haU hVo hwV hcont hball hev hdne hder using hsingle
  let U : Set (Fin n → ℂ) := ⋂ j : Fin n, Uj j
  let V : Set ℂ := ⋂ j : Fin n, Vj j
  have hU_open : IsOpen U := isOpen_iInter_of_finite hUo
  have ha₀_U : a₀ ∈ U := mem_iInter.mpr haU
  have hV_open : IsOpen V := isOpen_iInter_of_finite hVo
  have hw₀_V : w₀ ∈ V := mem_iInter.mpr hwV
  have hU_sub : ∀ j, U ⊆ Uj j := fun j => iInter_subset _ j
  have hV_sub : ∀ j, V ⊆ Vj j := fun j => iInter_subset _ j
  have hg_inj : ∀ a ∈ U, ∀ w ∈ V, Function.Injective (fun j => g j a w) := by
    intro a ha w hw i j hij
    dsimp only at hij
    by_contra hne
    have hi : dist (g i a w) (z i) < r := Metric.mem_ball.mp (hball i a (hU_sub i ha) w (hV_sub i hw))
    have hj : dist (g j a w) (z j) < r := Metric.mem_ball.mp (hball j a (hU_sub j ha) w (hV_sub j hw))
    have htri := dist_triangle (z i) (g i a w) (z j)
    rw [dist_comm (z i) (g i a w)] at htri
    rw [hij] at hi htri
    linarith [hr_sep i j hne]
  refine ⟨U, V, g, hU_open, ha₀_U, hV_open, hw₀_V, ?_, hg_inj, ?_, ?_, ?_, ?_⟩
  · intro j; exact (hcont j).mono (prod_mono (hU_sub j) (hV_sub j))
  · intro j a ha w hw; exact hev j a (hU_sub j ha) w (hV_sub j hw)
  · intro j a ha w hw; exact hdne j a (hU_sub j ha) w (hV_sub j hw)
  · intro j a ha w hw; exact hder j a (hU_sub j ha) w (hV_sub j hw)
  · intro a ha w hw
    let q := monicPoly n a - C w
    have hq_deg : q.natDegree = n := by rw [Polynomial.natDegree_sub_C, monicPoly_natDegree]
    have hq_monic : q.Monic :=
      (monicPoly_monic n a).sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
        rw [Polynomial.degree_eq_natDegree (monicPoly_monic n a).ne_zero, monicPoly_natDegree]
        exact_mod_cast hn
    have hq_card : q.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hq_deg]
    let m : Multiset ℂ := Finset.univ.val.map (fun j => g j a w)
    have hm_nodup : m.Nodup :=
      Multiset.Nodup.map (hg_inj a ha w hw) Finset.univ.nodup
    have hm_le : m ≤ q.roots := by
      rw [Multiset.le_iff_subset hm_nodup]
      intro ζ hζ
      rcases Multiset.mem_map.mp hζ with ⟨j, _, rfl⟩
      exact (Polynomial.mem_roots hq_monic.ne_zero).mpr
        (by simp [q, hev j a (hU_sub j ha) w (hV_sub j hw)])
    have hm_card : m.card = q.roots.card := by
      simp [m, hq_card]
    exact (Multiset.eq_of_le_of_card_le hm_le (le_of_eq hm_card.symm)).symm

private lemma exp_mul_I_injOn_Ioo : InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    (Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨k, hk⟩
  have hreal : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have hmul : ((θ₁ : ℂ) - (θ₂ : ℂ) - (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast
      linear_combination hk
    have h0 : (θ₁ : ℂ) - (θ₂ : ℂ) - (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.1, h₂.2]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [h₁.2, h₂.1]
  rw [hk0] at hreal; simp at hreal; exact hreal

private lemma finite_preimage_eval {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (_hp : p.Monic) (hdeg : p.natDegree = n) {S : Set ℂ} (hS : S.Finite) :
    {z : ℂ | p.eval z ∈ S}.Finite := by
  have h1 : ∀ w : ℂ, {z : ℂ | p.eval z = w}.Finite := by
    intro w
    have hq_ne : p - C w ≠ 0 := by
      have hd : (p - C w).natDegree = n := by rw [Polynomial.natDegree_sub_C, hdeg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    refine ((p - C w).roots.toFinset.finite_toSet).subset fun z hz => ?_
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (by simpa [sub_eq_zero] using hz)))
  have heq : {z : ℂ | p.eval z ∈ S} = ⋃ w ∈ S, {z : ℂ | p.eval z = w} := by
    ext z; simp
  rw [heq]
  exact hS.biUnion fun w _ => h1 w

private lemma arcSet_Icc_eq_integral_of_branch {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ)
    {u v : ℝ} (huv : u ≤ v) (hsub : Icc u v ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    {g : Fin n → ℂ → ℂ}
    (hcont : ∀ j, ContinuousOn (fun t : ℝ => g j (Complex.exp ((t : ℂ) * Complex.I))) (Icc u v))
    (hinj_j : ∀ t ∈ Icc u v, Function.Injective (fun j => g j (Complex.exp ((t : ℂ) * Complex.I))))
    (hev : ∀ j, ∀ t ∈ Icc u v, (monicPoly n a).eval (g j (Complex.exp ((t : ℂ) * Complex.I))) =
      Complex.exp ((t : ℂ) * Complex.I))
    (hdne : ∀ j, ∀ t ∈ Icc u v, (monicPoly n a).derivative.eval (g j (Complex.exp ((t : ℂ) * Complex.I))) ≠ 0)
    (hder : ∀ j, ∀ t ∈ Icc u v, HasDerivAt (g j)
      (((monicPoly n a).derivative.eval (g j (Complex.exp ((t : ℂ) * Complex.I))))⁻¹)
      (Complex.exp ((t : ℂ) * Complex.I)))
    (hroots : ∀ t ∈ Icc u v, (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).roots =
      Finset.univ.val.map (fun j => g j (Complex.exp ((t : ℂ) * Complex.I)))) :
    (μH[1] : Measure ℂ) (arcSet (monicPoly n a) (Icc u v)) =
      ENNReal.ofReal (∫ t in u..v, circleIntegrand (monicPoly n a) t) := by
  let γ : Fin n → ℝ → ℂ := fun j t => g j (Complex.exp ((t : ℂ) * Complex.I))
  let γ' : Fin n → ℝ → ℂ := fun j t =>
    ((monicPoly n a).derivative.eval (γ j t))⁻¹ * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
  have hγ_deriv : ∀ j, ∀ t ∈ Icc u v, HasDerivAt (γ j) (γ' j t) t := by
    intro j t ht
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
    exact (hder j t ht).comp t hexp
  have hγ'_norm : ∀ j, ∀ t ∈ Icc u v, ‖γ' j t‖ = ‖(monicPoly n a).derivative.eval (γ j t)‖⁻¹ := by
    intro j t _
    simp only [γ', norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hγ'_cont : ∀ j, ContinuousOn (γ' j) (Icc u v) := by
    intro j
    have h1 : ContinuousOn (fun t : ℝ => (monicPoly n a).derivative.eval (γ j t)) (Icc u v) :=
      ((monicPoly n a).derivative.continuous.comp_continuousOn (hcont j))
    have h2 : ContinuousOn (fun t : ℝ => ((monicPoly n a).derivative.eval (γ j t))⁻¹) (Icc u v) :=
      h1.inv₀ fun t ht => hdne j t ht
    have h3 : ContinuousOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I) (Icc u v) :=
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const).continuousOn
    exact h2.mul h3
  have hγ_inj : ∀ j, InjOn (γ j) (Icc u v) := by
    intro j t₁ ht₁ t₂ ht₂ heq
    dsimp only [γ] at heq
    have h1 := hev j t₁ ht₁
    have h2 := hev j t₂ ht₂
    rw [heq] at h1
    exact exp_mul_I_injOn_Ioo (hsub ht₁) (hsub ht₂) (h1.symm.trans h2)
  have harc_eq : arcSet (monicPoly n a) (Icc u v) = ⋃ j : Fin n, γ j '' Icc u v := by
    ext z
    constructor
    · rintro ⟨t, ht, htz⟩
      have hq_ne : monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 := by
        have hd : (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).natDegree = n := by
          rw [Polynomial.natDegree_sub_C, monicPoly_natDegree]
        intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
      have hmem : z ∈ (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).roots :=
        (Polynomial.mem_roots hq_ne).mpr (by simp [htz])
      rw [hroots t ht] at hmem
      rcases Multiset.mem_map.mp hmem with ⟨j, _, rfl⟩
      exact mem_iUnion.mpr ⟨j, ⟨t, ht, rfl⟩⟩
    · intro hz
      rcases mem_iUnion.mp hz with ⟨j, t, ht, rfl⟩
      exact ⟨t, ht, hev j t ht⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin n => γ j '' Icc u v) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h2⟩
    dsimp only [γ] at h2
    have he1 := hev i t₁ ht₁
    have he2 := hev j t₂ ht₂
    rw [h2] at he2
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (hsub ht₁) (hsub ht₂) (he1.symm.trans he2)
    subst ht_eq
    exact hij (hinj_j t₁ ht₁ h2.symm)
  have hmeas : ∀ j : Fin n, MeasurableSet (γ j '' Icc u v) := fun j =>
    (isCompact_Icc.image_of_continuousOn (hcont j)).measurableSet
  have hci_eq : ∀ t ∈ Icc u v, circleIntegrand (monicPoly n a) t = ∑ j : Fin n, ‖γ' j t‖ := by
    intro t ht
    unfold circleIntegrand
    rw [hroots t ht, Multiset.map_map]
    change (Finset.univ.val.map (fun j : Fin n => ‖(monicPoly n a).derivative.eval (γ j t)‖⁻¹)).sum = _
    change ∑ j : Fin n, ‖(monicPoly n a).derivative.eval (γ j t)‖⁻¹ = ∑ j : Fin n, ‖γ' j t‖
    exact Finset.sum_congr rfl fun j _ => (hγ'_norm j t ht).symm
  rw [harc_eq, measure_iUnion hdisj hmeas, tsum_fintype]
  have hsum_meas : ∑ j : Fin n, (μH[1] : Measure ℂ) (γ j '' Icc u v) =
      ∑ j : Fin n, ENNReal.ofReal (∫ t in u..v, ‖γ' j t‖) :=
    Finset.sum_congr rfl fun j _ =>
      hausdorffMeasure_one_image_Icc_eq_integral huv (hγ_inj j) (hγ_deriv j) (hγ'_cont j)
  rw [hsum_meas, ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    intervalIntegral.integral_nonneg huv fun t _ => norm_nonneg _)]
  congr 1
  rw [← intervalIntegral.integral_finsetSum]
  · exact intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le huv] at ht; exact (hci_eq t ht).symm
  · intro j _
    have hsub_u : uIcc u v ⊆ Icc u v := by rw [uIcc_of_le huv]
    exact ((hγ'_cont j).norm.mono hsub_u).intervalIntegrable

private lemma arcSet_Icc_grid_sum {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n)
    {α β : ℝ} (hαβ : α ≤ β) (hsub : Icc α β ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    {M : ℕ} (hM_pos : 0 < M) :
    (μH[1] : Measure ℂ) (arcSet p (Icc α β)) =
      ∑ k ∈ Finset.range M,
        (μH[1] : Measure ℂ) (arcSet p (Icc (gridPt α β M k) (gridPt α β M (k + 1)))) := by
  have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  let Epts : Set ℂ := {z : ℂ | p.eval z ∈
    (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
      (Finset.image (gridPt α β M) (Finset.range (M + 1)) : Set ℝ)}
  have hEpts_zero : (μH[1] : Measure ℂ) Epts = 0 :=
    hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval hn hp hdeg ((Finset.finite_toSet _).image _))
  have hpiece_eq : ∀ k ∈ Finset.range M,
      (μH[1] : Measure ℂ) (arcSet p (Icc (gridPt α β M k) (gridPt α β M (k + 1)))) =
        (μH[1] : Measure ℂ) (arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) := by
    intro k hk
    have hk' : k < M := Finset.mem_range.mp hk
    have hdiff : arcSet p (Icc (gridPt α β M k) (gridPt α β M (k + 1))) ⊆
        arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1))) ∪ Epts := by
      rintro z ⟨t, ht, htz⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact Or.inr ⟨gridPt α β M k, Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (by omega), rfl⟩), htz.symm⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact Or.inr ⟨gridPt α β M (k + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩), htz.symm⟩
        · exact Or.inl ⟨t, ⟨h1, h2⟩, htz⟩
    refine le_antisymm ?_ (measure_mono fun z ⟨t, ht, htz⟩ => ⟨t, Ioo_subset_Icc_self ht, htz⟩)
    calc (μH[1] : Measure ℂ) (arcSet p (Icc (gridPt α β M k) (gridPt α β M (k + 1))))
        ≤ (μH[1] : Measure ℂ) (arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1))) ∪ Epts) :=
          measure_mono hdiff
      _ ≤ (μH[1] : Measure ℂ) (arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) +
            (μH[1] : Measure ℂ) Epts := measure_union_le _ _
      _ = _ := by rw [hEpts_zero, add_zero]
  have hmeas_oo : ∀ k ∈ Finset.range M,
      MeasurableSet (arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) := by
    intro k hk
    have hk' : k < M := Finset.mem_range.mp hk
    have hcell_sub := gridPt_Icc_subset hαβ hM_pos hk'
    have hpre : arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1))) =
        (fun z => p.eval z) ⁻¹'
          ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
            Ioo (gridPt α β M k) (gridPt α β M (k + 1))) := by
      ext z; simp [arcSet, eq_comm]
    rw [hpre]
    have hset : (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
          Ioo (gridPt α β M k) (gridPt α β M (k + 1)) =
        ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
          Icc (gridPt α β M k) (gridPt α β M (k + 1))) \
        {Complex.exp ((gridPt α β M k : ℂ) * Complex.I),
          Complex.exp ((gridPt α β M (k + 1) : ℂ) * Complex.I)} := by
      have hle : gridPt α β M k ≤ gridPt α β M (k + 1) := gridPt_mono hαβ M (Nat.le_succ k)
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := exp_mul_I_injOn_Ioo (hsub (hcell_sub (Ioo_subset_Icc_self ht)))
            (hsub (hcell_sub (left_mem_Icc.mpr hle))) h1
          linarith [ht.1]
        · have := exp_mul_I_injOn_Ioo (hsub (hcell_sub (Ioo_subset_Icc_self ht)))
            (hsub (hcell_sub (right_mem_Icc.mpr hle))) h2
          linarith [ht.2]
      · rintro ⟨⟨t, ht, rfl⟩, hne⟩
        refine ⟨t, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne ht.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne ht.2 fun h => hne (Or.inr (by rw [h]; rfl))
    have hmeas_img : MeasurableSet ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
        Ioo (gridPt α β M k) (gridPt α β M (k + 1))) := by
      rw [hset]
      exact (isCompact_Icc.image hcont_exp).measurableSet.diff
        ((Set.finite_singleton _).insert _).measurableSet
    exact hmeas_img.preimage p.continuous.measurable
  have hdisj_oo : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun k => arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo
      (hsub (gridPt_Icc_subset hαβ hM_pos hi' (Ioo_subset_Icc_self ht₁)))
      (hsub (gridPt_Icc_subset hαβ hM_pos hj' (Ioo_subset_Icc_self ht₂))) (h1.symm.trans h2)
    subst ht_eq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hαβ M (show i + 1 ≤ j by omega); linarith [ht₁.2, ht₂.1]
    · have := gridPt_mono hαβ M (show j + 1 ≤ i by omega); linarith [ht₂.2, ht₁.1]
  have hunion : arcSet p (Icc α β) ⊆
      (⋃ k ∈ Finset.range M, arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) ∪ Epts := by
    rintro z ⟨t, ht, htz⟩
    rw [Icc_eq_biUnion_grid hαβ hM_pos] at ht
    rcases mem_iUnion₂.mp ht with ⟨k, hk, htk⟩
    rw [Finset.mem_range] at hk
    rcases eq_or_lt_of_le htk.1 with rfl | h1
    · exact Or.inr ⟨gridPt α β M k, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (by omega), rfl⟩), htz.symm⟩
    · rcases eq_or_lt_of_le htk.2 with rfl | h2
      · exact Or.inr ⟨gridPt α β M (k + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩), htz.symm⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, ⟨t, ⟨h1, h2⟩, htz⟩⟩)
  have hrev : (⋃ k ∈ Finset.range M, arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) ⊆
      arcSet p (Icc α β) :=
    iUnion₂_subset fun k hk z ⟨t, ht, htz⟩ =>
      ⟨t, gridPt_Icc_subset hαβ hM_pos (Finset.mem_range.mp hk) (Ioo_subset_Icc_self ht), htz⟩
  have heq : (μH[1] : Measure ℂ) (arcSet p (Icc α β)) =
      (μH[1] : Measure ℂ) (⋃ k ∈ Finset.range M,
        arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (arcSet p (Icc α β))
        ≤ (μH[1] : Measure ℂ) ((⋃ k ∈ Finset.range M,
            arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) ∪ Epts) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ k ∈ Finset.range M,
            arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) +
            (μH[1] : Measure ℂ) Epts := measure_union_le _ _
      _ = _ := by rw [hEpts_zero, add_zero]
  rw [heq, measure_biUnion_finset hdisj_oo hmeas_oo]
  exact Finset.sum_congr rfl fun k hk => (hpiece_eq k hk).symm

private structure RegularBranchBall (n : ℕ) (a₀ : Fin n → ℂ) (θ : ℝ) where
  U : Set (Fin n → ℂ)
  δ : ℝ
  g : Fin n → (Fin n → ℂ) → ℂ → ℂ
  hU_open : IsOpen U
  ha₀_U : a₀ ∈ U
  hδ_pos : 0 < δ
  hcont : ∀ j, ContinuousOn (fun p : (Fin n → ℂ) × ℝ => g j p.1 (Complex.exp ((p.2 : ℂ) * Complex.I)))
    (U ×ˢ Metric.ball θ δ)
  hinj : ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ, Function.Injective (fun j => g j a (Complex.exp ((t : ℂ) * Complex.I)))
  hev : ∀ j, ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ,
    (monicPoly n a).eval (g j a (Complex.exp ((t : ℂ) * Complex.I))) = Complex.exp ((t : ℂ) * Complex.I)
  hdne : ∀ j, ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ,
    (monicPoly n a).derivative.eval (g j a (Complex.exp ((t : ℂ) * Complex.I))) ≠ 0
  hder : ∀ j, ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ,
    HasDerivAt (g j a) (((monicPoly n a).derivative.eval (g j a (Complex.exp ((t : ℂ) * Complex.I))))⁻¹)
      (Complex.exp ((t : ℂ) * Complex.I))
  hroots : ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ,
    (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).roots =
      Finset.univ.val.map (fun j => g j a (Complex.exp ((t : ℂ) * Complex.I)))

private lemma exists_regularBranchBall {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n → ℂ) (θ : ℝ)
    (hreg : Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a₀)) :
    Nonempty (RegularBranchBall n a₀ θ) := by
  have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨Uθ, Vθ, g, hUo, haU, hVo, hwV, hcont, hinj, hev, hdne, hder, hroots⟩ :=
    exists_local_inverse_branches hn a₀ (Complex.exp ((θ : ℂ) * Complex.I)) hreg
  have hpre_open : IsOpen ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ⁻¹' Vθ) :=
    hVo.preimage hcont_exp
  obtain ⟨δθ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hpre_open θ hwV
  refine ⟨⟨Uθ, δθ, g, hUo, haU, hδ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    have hmap : Continuous (fun p : (Fin n → ℂ) × ℝ => (p.1, Complex.exp ((p.2 : ℂ) * Complex.I))) :=
      continuous_fst.prodMk (hcont_exp.comp continuous_snd)
    refine (hcont j).comp hmap.continuousOn ?_
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    exact ⟨ha, hball_sub ht⟩
  · intro a ha t ht; exact hinj a ha _ (hball_sub ht)
  · intro j a ha t ht; exact hev j a ha _ (hball_sub ht)
  · intro j a ha t ht; exact hdne j a ha _ (hball_sub ht)
  · intro j a ha t ht; exact hder j a ha _ (hball_sub ht)
  · intro a ha t ht; exact hroots a ha _ (hball_sub ht)

private lemma continuousOn_snd_of_prod {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : α → β → γ} {s : Set α} {t : Set β}
    {a : α} (ha : a ∈ s) (hf : ContinuousOn (fun p : α × β => f p.1 p.2) (s ×ˢ t)) :
    ContinuousOn (f a) t :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hb => ⟨ha, hb⟩

private lemma regular_Icc_continuous_and_reg {n : ℕ} (hn : 1 ≤ n) {a₀ : Fin n → ℂ} {α β : ℝ}
    (B : (θ : Icc α β) → RegularBranchBall n a₀ θ.1)
    {s : Finset (Icc α β)} (hs_cov : Icc α β ⊆ ⋃ θ ∈ s, Metric.ball θ.1 ((B θ).δ / 2)) :
    let U : Set (Fin n → ℂ) := ⋂ θ ∈ s, (B θ).U
    ContinuousOn (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2) (U ×ˢ Icc α β) ∧
    (∀ a ∈ U, ∀ θ ∈ Icc α β, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a)) := by
  intro U
  have hU_sub : ∀ θ ∈ s, U ⊆ (B θ).U := fun θ hθ => biInter_subset_of_mem hθ
  constructor
  · intro ⟨a, t⟩ ⟨ha, ht⟩
    have ht_cov := hs_cov ht
    simp only [mem_iUnion] at ht_cov
    rcases ht_cov with ⟨θ, hθs, ht_ball⟩
    have ht_ball' : t ∈ Metric.ball θ.1 (B θ).δ :=
      Metric.ball_subset_ball (by linarith [(B θ).hδ_pos]) ht_ball
    let F : (Fin n → ℂ) × ℝ → ℝ := fun p =>
      ∑ j : Fin n, ‖(monicPoly n p.1).derivative.eval ((B θ).g j p.1 (Complex.exp ((p.2 : ℂ) * Complex.I)))‖⁻¹
    have hF_cont : ContinuousOn F ((B θ).U ×ˢ Metric.ball θ.1 (B θ).δ) := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      have h1 : ContinuousOn (fun p : (Fin n → ℂ) × ℝ =>
          (monicPoly n p.1).derivative.eval ((B θ).g j p.1 (Complex.exp ((p.2 : ℂ) * Complex.I))))
          ((B θ).U ×ˢ Metric.ball θ.1 (B θ).δ) :=
        (continuous_monicPoly_deriv_eval n).comp_continuousOn
          (continuous_fst.continuousOn.prodMk ((B θ).hcont j))
      exact h1.norm.inv₀ fun p hp => norm_ne_zero_iff.mpr ((B θ).hdne j p.1 hp.1 p.2 hp.2)
    have heq_on : EqOn (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2) F
        ((B θ).U ×ˢ Metric.ball θ.1 (B θ).δ) := by
      rintro ⟨a', t'⟩ ⟨ha', ht'⟩
      dsimp only [circleIntegrand, F]
      rw [(B θ).hroots a' ha' t' ht', Multiset.map_map]
      rfl
    have hopen_nbhd : IsOpen ((B θ).U ×ˢ Metric.ball θ.1 (B θ).δ) :=
      (B θ).hU_open.prod Metric.isOpen_ball
    have hmem_nbhd : (a, t) ∈ (B θ).U ×ˢ Metric.ball θ.1 (B θ).δ := ⟨hU_sub θ hθs ha, ht_ball'⟩
    exact ((hF_cont.congr heq_on).continuousAt (hopen_nbhd.mem_nhds hmem_nbhd)).continuousWithinAt
  · intro a ha t ht ⟨ζ, hd0, hevζ⟩
    have ht_cov := hs_cov ht
    simp only [mem_iUnion] at ht_cov
    rcases ht_cov with ⟨θ, hθs, ht_ball⟩
    have ht_ball' : t ∈ Metric.ball θ.1 (B θ).δ :=
      Metric.ball_subset_ball (by linarith [(B θ).hδ_pos]) ht_ball
    have hq_ne : monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 := by
      have hd : (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).natDegree = n := by
        rw [Polynomial.natDegree_sub_C, monicPoly_natDegree]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    have hmem : ζ ∈ (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).roots :=
      (Polynomial.mem_roots hq_ne).mpr (by simp [hevζ])
    rw [(B θ).hroots a (hU_sub θ hθs ha) t ht_ball'] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨j, _, rfl⟩
    exact (B θ).hdne j a (hU_sub θ hθs ha) t ht_ball' hd0

/-- On a regular compact interval `[α, β] ⊆ (0, 2π)` avoiding critical values of `monicPoly n a₀`,
there is an open neighborhood `U ∋ a₀` where `arcSet` has exact Hausdorff measure equal to
the circle integral, and the integrand is jointly continuous on `U ×ˢ [α, β]`. -/
theorem regular_Icc_measure_and_continuity {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n → ℂ)
    {α β : ℝ} (hαβ : α ≤ β) (hsub : Icc α β ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    (hreg : ∀ θ ∈ Icc α β, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a₀)) :
    ∃ U : Set (Fin n → ℂ), IsOpen U ∧ a₀ ∈ U ∧
      ContinuousOn (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2) (U ×ˢ Icc α β) ∧
      (∀ a ∈ U, ∀ θ ∈ Icc α β, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a)) ∧
      (∀ a ∈ U, (μH[1] : Measure ℂ) (arcSet (monicPoly n a) (Icc α β)) =
        ENNReal.ofReal (∫ θ in α..β, circleIntegrand (monicPoly n a) θ)) := by
  obtain ⟨B⟩ : Nonempty ((θ : Icc α β) → RegularBranchBall n a₀ θ.1) :=
    ⟨fun θ => Classical.choice (exists_regularBranchBall hn a₀ θ.1 (hreg θ.1 θ.2))⟩
  have hcov : Icc α β ⊆ ⋃ θ : Icc α β, Metric.ball θ.1 ((B θ).δ / 2) := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (B ⟨t, ht⟩).hδ_pos)⟩
  obtain ⟨s, hs_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : Icc α β => Metric.ball θ.1 ((B θ).δ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    have hα_mem := hs_cov (left_mem_Icc.mpr hαβ)
    simp only [mem_iUnion] at hα_mem
    rcases hα_mem with ⟨θ, hθs, _⟩
    exact ⟨θ, hθs⟩
  let U : Set (Fin n → ℂ) := ⋂ θ ∈ s, (B θ).U
  have hU_open : IsOpen U := isOpen_biInter_finset fun θ _ => (B θ).hU_open
  have ha₀_U : a₀ ∈ U := mem_iInter₂.mpr fun θ _ => (B θ).ha₀_U
  have hU_sub : ∀ θ ∈ s, U ⊆ (B θ).U := fun θ hθ => biInter_subset_of_mem hθ
  obtain ⟨hci_cont, hreg_U⟩ := regular_Icc_continuous_and_reg hn B hs_cov
  let δmin : ℝ := s.inf' hs_ne (fun θ => (B θ).δ / 2)
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hs_ne).mpr fun θ _ => half_pos (B θ).hδ_pos
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((β - α) / δmin + 1)
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (β - α) / δmin + 1 := by
      have := div_nonneg (sub_nonneg.mpr hαβ) (le_of_lt hδmin_pos); linarith
    exact Nat.cast_pos.mp (this.trans hM_gt)
  have hstep_lt : (β - α) / (M : ℝ) < δmin := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have h1 : (β - α) / δmin < (M : ℝ) := by linarith
    have := (div_lt_iff₀ hδmin_pos).mp h1
    linarith
  refine ⟨U, hU_open, ha₀_U, hci_cont, hreg_U, ?_⟩
  intro a ha
  have hcell_meas : ∀ k ∈ Finset.range M,
      (μH[1] : Measure ℂ) (arcSet (monicPoly n a) (Icc (gridPt α β M k) (gridPt α β M (k + 1)))) =
        ENNReal.ofReal (∫ t in (gridPt α β M k)..(gridPt α β M (k + 1)), circleIntegrand (monicPoly n a) t) := by
    intro k hk
    have hk' : k < M := Finset.mem_range.mp hk
    have hcell_sub := gridPt_Icc_subset hαβ hM_pos hk'
    have hle : gridPt α β M k ≤ gridPt α β M (k + 1) := gridPt_mono hαβ M (Nat.le_succ k)
    have ht0_cov := hs_cov (hcell_sub (left_mem_Icc.mpr hle))
    simp only [mem_iUnion] at ht0_cov
    rcases ht0_cov with ⟨θ, hθs, ht0_ball⟩
    have hcell_ball : Icc (gridPt α β M k) (gridPt α β M (k + 1)) ⊆ Metric.ball θ.1 (B θ).δ := by
      intro t ht
      have hdt0 : dist t (gridPt α β M k) < δmin := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hlen := gridPt_sub_succ α β M k
        linarith [ht.2, hstep_lt]
      have hdmin_le : δmin ≤ (B θ).δ / 2 := Finset.inf'_le _ hθs
      have htri := dist_triangle t (gridPt α β M k) θ.1
      rw [Metric.mem_ball] at ht0_ball ⊢
      linarith
    have haθ : a ∈ (B θ).U := hU_sub θ hθs ha
    exact arcSet_Icc_eq_integral_of_branch hn a hle (hcell_sub.trans hsub)
      (fun j => (((B θ).hcont j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨haθ, hcell_ball ht⟩))
      (fun t ht => (B θ).hinj a haθ t (hcell_ball ht))
      (fun j t ht => (B θ).hev j a haθ t (hcell_ball ht))
      (fun j t ht => (B θ).hdne j a haθ t (hcell_ball ht))
      (fun j t ht => (B θ).hder j a haθ t (hcell_ball ht))
      (fun t ht => (B θ).hroots a haθ t (hcell_ball ht))
  have htot_meas := arcSet_Icc_grid_sum hn (monicPoly_monic n a) (monicPoly_natDegree n a) hαβ hsub hM_pos
  have hci_nn : ∀ t, 0 ≤ circleIntegrand (monicPoly n a) t := fun t => by
    unfold circleIntegrand
    exact Multiset.sum_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩
      exact inv_nonneg.mpr (norm_nonneg _)
  have hci_cont_a : ContinuousOn (fun t : ℝ => circleIntegrand (monicPoly n a) t) (Icc α β) :=
    continuousOn_snd_of_prod (f := fun a' t => circleIntegrand (monicPoly n a') t) ha hci_cont
  have hint_grid : ∫ t in α..β, circleIntegrand (monicPoly n a) t =
      ∑ k ∈ Finset.range M,
        ∫ t in (gridPt α β M k)..(gridPt α β M (k + 1)), circleIntegrand (monicPoly n a) t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun t => circleIntegrand (monicPoly n a) t) (a := gridPt α β M) (n := M) fun k hk => by
        have hsub_u : uIcc (gridPt α β M k) (gridPt α β M (k + 1)) ⊆ Icc α β := by
          rw [uIcc_of_le (gridPt_mono hαβ M (Nat.le_succ k))]
          exact gridPt_Icc_subset hαβ hM_pos hk
        exact (hci_cont_a.mono hsub_u).intervalIntegrable
    rw [gridPt_zero, gridPt_end α β hM_pos] at h
    exact h.symm
  rw [htot_meas, Finset.sum_congr rfl hcell_meas, ← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    intervalIntegral.integral_nonneg (gridPt_mono hαβ M (Nat.le_succ k)) fun t _ => hci_nn t),
    ← hint_grid]

-- ============================================================================
-- Section 4: Universal ball-cover bound, circle-integral identity,
--            Eremenko-Hayman Lemma 4 continuity & extremizer existence
-- ============================================================================

private lemma critVals_finite {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) : (critVals p).Finite := by
  have hd_ne : p.derivative ≠ 0 := by
    intro h0
    have hc : p.derivative.coeff (n - 1) = (n : ℂ) := by
      have h1 : n - 1 + 1 = n := by omega
      rw [Polynomial.coeff_derivative, h1, show p.coeff n = 1 from hdeg ▸ hp.coeff_natDegree, one_mul]
      norm_cast
    rw [h0, Polynomial.coeff_zero] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc.symm
  refine ((p.derivative.roots.toFinset.finite_toSet).image p.eval).subset ?_
  rintro w ⟨z, hz0, rfl⟩
  exact ⟨z, Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd_ne).mpr hz0)), rfl⟩

private lemma badAngles_finite {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ 2 * Real.pi) :
    {θ ∈ Ioo α β | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p}.Finite := by
  let S := {θ ∈ Ioo α β | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p}
  have hS_sub : S ⊆ Ioo (0 : ℝ) (2 * Real.pi) := fun θ ⟨⟨h1, h2⟩, _⟩ =>
    ⟨lt_of_le_of_lt hα h1, lt_of_lt_of_le h2 hβ⟩
  have hImg_sub : (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' S ⊆ critVals p := by
    rintro w ⟨θ, ⟨_, hcrit⟩, rfl⟩; exact hcrit
  exact Set.Finite.of_finite_image ((critVals_finite hn hp hdeg).subset hImg_sub)
    (exp_mul_I_injOn_Ioo.mono hS_sub)

/-- Partition an open interval `(α, β)` minus a finite set `B ⊆ (α, β)` into `m ≥ 1`
adjacent pairwise-disjoint open subintervals `(c 0, c 1), ..., (c (m-1), c m)`. -/
private lemma partition_Ioo_diff_finset :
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

/-- Split a single regular compact interval `[u, v]` into `Ms` smooth grid branch cells. -/
private lemma regular_Icc_grid_branches {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ) {u v : ℝ}
    (huv : u ≤ v)
    (hreg : ∀ θ ∈ Icc u v, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a)) :
    ∃ (Ms : ℕ) (γs : Fin Ms → Fin n → ℝ → ℂ) (γs' : Fin Ms → Fin n → ℝ → ℂ),
      0 < Ms ∧
      (∀ k : Fin Ms, ∀ j : Fin n, ∀ t ∈ Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)),
        HasDerivAt (γs k j) (γs' k j t) t ∧
        (monicPoly n a).eval (γs k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
        ‖γs' k j t‖ = ‖(monicPoly n a).derivative.eval (γs k j t)‖⁻¹) ∧
      (∀ k : Fin Ms, ∀ j : Fin n, ContinuousOn (γs' k j)
        (Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)))) ∧
      (∀ k : Fin Ms, ∀ t ∈ Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)),
        Function.Injective (fun j => γs k j t)) ∧
      ∫ θ in u..v, circleIntegrand (monicPoly n a) θ =
        ∑ k : Fin Ms, ∑ j : Fin n,
          ∫ t in (gridPt u v Ms k.1)..(gridPt u v Ms (k.1 + 1)), ‖γs' k j t‖ := by
  obtain ⟨B⟩ : Nonempty ((θ : Icc u v) → RegularBranchBall n a θ.1) :=
    ⟨fun θ => Classical.choice (exists_regularBranchBall hn a θ.1 (hreg θ.1 θ.2))⟩
  have hcov : Icc u v ⊆ ⋃ θ : Icc u v, Metric.ball θ.1 ((B θ).δ / 2) := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (B ⟨t, ht⟩).hδ_pos)⟩
  obtain ⟨sf, hsf_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : Icc u v => Metric.ball θ.1 ((B θ).δ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hsf_ne : sf.Nonempty := by
    have hmem := hsf_cov (left_mem_Icc.mpr huv)
    simp only [mem_iUnion] at hmem; rcases hmem with ⟨θ, hθ, _⟩; exact ⟨θ, hθ⟩
  let δmin := sf.inf' hsf_ne (fun θ => (B θ).δ / 2)
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hsf_ne).mpr fun θ _ => half_pos (B θ).hδ_pos
  obtain ⟨Ms, hMs_gt⟩ := exists_nat_gt ((v - u) / δmin + 1)
  have hMs_pos : 0 < Ms := by
    have : (0 : ℝ) < (v - u) / δmin + 1 := by
      have := div_nonneg (sub_nonneg.mpr huv) (le_of_lt hδmin_pos); linarith
    exact Nat.cast_pos.mp (this.trans hMs_gt)
  have hstep_lt : (v - u) / (Ms : ℝ) < δmin := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMs_pos)]
    have h1 : (v - u) / δmin < (Ms : ℝ) := by linarith
    have := (div_lt_iff₀ hδmin_pos).mp h1
    linarith
  have hpick : ∀ k : Fin Ms, ∃ θ ∈ sf,
      Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)) ⊆ Metric.ball θ.1 (B θ).δ := by
    intro k
    have hcell_sub := gridPt_Icc_subset huv hMs_pos k.isLt
    have hle := gridPt_mono huv Ms (Nat.le_succ k.1)
    have hmem := hsf_cov (hcell_sub (left_mem_Icc.mpr hle))
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨θ, hθs, ht0_ball⟩
    refine ⟨θ, hθs, fun t ht => ?_⟩
    have hdt0 : dist t (gridPt u v Ms k.1) < δmin := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hlen := gridPt_sub_succ u v Ms k.1
      linarith [ht.2, hstep_lt]
    have hdmin_le : δmin ≤ (B θ).δ / 2 := Finset.inf'_le _ hθs
    have htri := dist_triangle t (gridPt u v Ms k.1) θ.1
    rw [Metric.mem_ball] at ht0_ball ⊢
    linarith
  choose θk hθk_mem hθk_ball using hpick
  let γs : Fin Ms → Fin n → ℝ → ℂ := fun k j t =>
    (B (θk k)).g j a (Complex.exp ((t : ℂ) * Complex.I))
  let γs' : Fin Ms → Fin n → ℝ → ℂ := fun k j t =>
    ((monicPoly n a).derivative.eval (γs k j t))⁻¹ * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
  have hγs_der : ∀ k : Fin Ms, ∀ j : Fin n,
      ∀ t ∈ Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)),
        HasDerivAt (γs k j) (γs' k j t) t ∧
        (monicPoly n a).eval (γs k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
        ‖γs' k j t‖ = ‖(monicPoly n a).derivative.eval (γs k j t)‖⁻¹ := by
    intro k j t ht
    have ht_b := hθk_ball k ht
    have hexp : HasDerivAt (fun τ : ℝ => Complex.exp ((τ : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
    refine ⟨((B (θk k)).hder j a (B (θk k)).ha₀_U t ht_b).comp t hexp,
      (B (θk k)).hev j a (B (θk k)).ha₀_U t ht_b, ?_⟩
    simp only [γs', norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hγs'_cont : ∀ k : Fin Ms, ∀ j : Fin n, ContinuousOn (γs' k j)
      (Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1))) := by
    intro k j
    have hcont_g : ContinuousOn (γs k j) (Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1))) :=
      ((B (θk k)).hcont j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨(B (θk k)).ha₀_U, hθk_ball k ht⟩
    have h1 := (monicPoly n a).derivative.continuous.comp_continuousOn hcont_g
    have h2 := h1.inv₀ fun t ht => (B (θk k)).hdne j a (B (θk k)).ha₀_U t (hθk_ball k ht)
    have h3 : ContinuousOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
        (Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1))) :=
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const).continuousOn
    exact h2.mul h3
  obtain ⟨hci_cont, _⟩ := regular_Icc_continuous_and_reg hn B hsf_cov
  have hci_cont_a : ContinuousOn (fun t : ℝ => circleIntegrand (monicPoly n a) t) (Icc u v) :=
    continuousOn_snd_of_prod (f := fun a' t => circleIntegrand (monicPoly n a') t)
      (mem_iInter₂.mpr fun θ _ => (B θ).ha₀_U) hci_cont
  refine ⟨Ms, γs, γs', hMs_pos, hγs_der, hγs'_cont,
    fun k t ht => (B (θk k)).hinj a (B (θk k)).ha₀_U t (hθk_ball k ht), ?_⟩
  have hgrid := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => circleIntegrand (monicPoly n a) t) (a := gridPt u v Ms) (n := Ms) fun k hk => by
      have hsub_u : uIcc (gridPt u v Ms k) (gridPt u v Ms (k + 1)) ⊆ Icc u v := by
        rw [uIcc_of_le (gridPt_mono huv Ms (Nat.le_succ k))]
        exact gridPt_Icc_subset huv hMs_pos hk
      exact (hci_cont_a.mono hsub_u).intervalIntegrable
  rw [gridPt_zero, gridPt_end u v hMs_pos] at hgrid
  rw [← hgrid, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle := gridPt_mono huv Ms (Nat.le_succ k.1)
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hle] at ht
    unfold circleIntegrand
    rw [(B (θk k)).hroots a (B (θk k)).ha₀_U t (hθk_ball k ht), Multiset.map_map]
    change ∑ j : Fin n, ‖(monicPoly n a).derivative.eval (γs k j t)‖⁻¹ = ∑ j : Fin n, ‖γs' k j t‖
    exact Finset.sum_congr rfl fun j _ => (hγs_der k j t ht).2.2.symm
  · intro j _
    have hsub_u : uIcc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)) ⊆
        Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)) := by rw [uIcc_of_le hle]
    exact ((hγs'_cont k j).norm.mono hsub_u).intervalIntegrable

/-- Universal ball-cover projection bound on a finite collection of pairwise-disjoint regular
compact intervals `Icc (u s) (v s) ⊆ Ioo 0 (2π)`. -/
private lemma regular_Icc_finset_ball_bound {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ)
    {m : ℕ} {u v : Fin m → ℝ}
    (huv : ∀ s, u s ≤ v s)
    (hsub : ∀ s, Icc (u s) (v s) ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    (hdisj_uv : Pairwise (Function.onFun Disjoint fun s : Fin m => Ioo (u s) (v s)))
    (hreg : ∀ s, ∀ θ ∈ Icc (u s) (v s), Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a))
    {Z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hcov_ball : ∀ s, ∀ z ∈ arcSet (monicPoly n a) (Icc (u s) (v s)), ∃ i : Fin n, ‖z - Z i‖ ≤ r) :
    ∑ s : Fin m, ∫ θ in (u s)..(v s), circleIntegrand (monicPoly n a) θ ≤ 8 * (n : ℝ) ^ 2 * r := by
  choose Ms γs γs' hMs_pos hγs_der hγs'_cont hγs_inj hγs_sum using
    fun s : Fin m => regular_Icc_grid_branches hn a (huv s) (hreg s)
  -- Assemble all branches into one Fintype ι = (s : Fin m) × (Fin (Ms s) × Fin n)
  let ι := (s : Fin m) × (Fin (Ms s) × Fin n)
  let lo : ι → ℝ := fun idx => gridPt (u idx.1) (v idx.1) (Ms idx.1) idx.2.1.1
  let hi : ι → ℝ := fun idx => gridPt (u idx.1) (v idx.1) (Ms idx.1) (idx.2.1.1 + 1)
  let Γ : ι → ℝ → ℂ := fun idx => γs idx.1 idx.2.1 idx.2.2
  let Γ' : ι → ℝ → ℂ := fun idx => γs' idx.1 idx.2.1 idx.2.2
  have hlohi : ∀ idx : ι, lo idx ≤ hi idx := fun idx => gridPt_mono (huv idx.1) (Ms idx.1) (Nat.le_succ _)
  -- Global injectivity of (idx, t) ↦ Γ idx t on open intervals Ioo (lo idx) (hi idx)
  have hΓ_inj : ∀ idx₁ idx₂ : ι, ∀ t₁ ∈ Ioo (lo idx₁) (hi idx₁), ∀ t₂ ∈ Ioo (lo idx₂) (hi idx₂),
      Γ idx₁ t₁ = Γ idx₂ t₂ → idx₁ = idx₂ ∧ t₁ = t₂ := by
    intro ⟨s₁, k₁, j₁⟩ ⟨s₂, k₂, j₂⟩ t₁ ht₁ t₂ ht₂ heq
    have h1 := (hγs_der s₁ k₁ j₁ t₁ (Ioo_subset_Icc_self ht₁)).2.1
    have h2 := (hγs_der s₂ k₂ j₂ t₂ (Ioo_subset_Icc_self ht₂)).2.1
    have ht1_Ioo : t₁ ∈ Ioo (u s₁) (v s₁) := gridPt_Ioo_subset (huv s₁) (hMs_pos s₁) k₁.isLt ht₁
    have ht2_Ioo : t₂ ∈ Ioo (u s₂) (v s₂) := gridPt_Ioo_subset (huv s₂) (hMs_pos s₂) k₂.isLt ht₂
    dsimp only [Γ] at heq
    rw [heq] at h1
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (hsub s₁ (Ioo_subset_Icc_self ht1_Ioo))
      (hsub s₂ (Ioo_subset_Icc_self ht2_Ioo)) (h1.symm.trans h2)
    subst ht_eq
    have hs_eq : s₁ = s₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_uv hne) ht1_Ioo ht2_Ioo
    subst hs_eq
    have hk_eq : k₁ = k₂ := by
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := gridPt_mono (huv s₁) (Ms s₁) (show k₁.1 + 1 ≤ k₂.1 by omega)
        linarith [ht₁.2, ht₂.1]
      · have := gridPt_mono (huv s₁) (Ms s₁) (show k₂.1 + 1 ≤ k₁.1 by omega)
        linarith [ht₂.2, ht₁.1]
    subst hk_eq
    have hj_eq : j₁ = j₂ := hγs_inj s₁ k₁ t₁ (Ioo_subset_Icc_self ht₁) heq
    subst hj_eq
    exact ⟨rfl, rfl⟩
  have hΓ_lem : ∀ idx : ι, ∀ t ∈ Ioo (lo idx) (hi idx), Γ idx t ∈ Erdos114.lemniscate (monicPoly n a) := by
    intro idx t ht
    change ‖(monicPoly n a).eval (Γ idx t)‖ = 1
    rw [(hγs_der idx.1 idx.2.1 idx.2.2 t (Ioo_subset_Icc_self ht)).2.1, Complex.norm_exp_ofReal_mul_I]
  have hΓ_arc : ∀ idx : ι, ∀ t ∈ Ioo (lo idx) (hi idx),
      Γ idx t ∈ arcSet (monicPoly n a) (Icc (u idx.1) (v idx.1)) := by
    intro idx t ht
    exact ⟨t, gridPt_Icc_subset (huv idx.1) (hMs_pos idx.1) idx.2.1.isLt (Ioo_subset_Icc_self ht),
      (hγs_der idx.1 idx.2.1 idx.2.2 t (Ioo_subset_Icc_self ht)).2.1⟩
  -- Bound Re projection sum
  let Ure : Set ℝ := ⋃ i : Fin n, Icc ((Z i).re - r) ((Z i).re + r)
  have hUre_meas : MeasurableSet Ure := MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hUre_vol : volume Ure ≤ ENNReal.ofReal (2 * (n : ℝ) * r) := by
    calc volume Ure
        ≤ ∑ i : Fin n, volume (Icc ((Z i).re - r) ((Z i).re + r)) := measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin n, ENNReal.ofReal (2 * r) := by
          refine Finset.sum_congr rfl fun i _ => by rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (2 * (n : ℝ) * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1; ring
  have hre_bound : ∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).re| ≤ 4 * (n : ℝ) ^ 2 * r := by
    have h1 := sum_integral_abs_deriv_le (ι := ι) hlohi
      (f := fun idx t => (Γ idx t).re) (f' := fun idx t => (Γ' idx t).re)
      (fun idx t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγs_der idx.1 idx.2.1 idx.2.2 t ht).1)
      (fun idx => Complex.continuous_re.comp_continuousOn (hγs'_cont idx.1 idx.2.1 idx.2.2))
      hUre_meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUre_vol) (M := 2 * n)
      (fun idx t ht => by
        obtain ⟨i, hi_r⟩ := hcov_ball idx.1 (Γ idx t) (hΓ_arc idx t ht)
        refine mem_iUnion.mpr ⟨i, ?_⟩
        have habs : |(Γ idx t).re - (Z i).re| ≤ r :=
          (Complex.abs_re_le_norm (Γ idx t - Z i)).trans hi_r
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith⟩)
      (fun x _ => by
        obtain ⟨F, hF_card, hF_sub⟩ := lemniscate_inter_re_subset_finset hn
          (monicPoly_monic n a) (monicPoly_natDegree n a) x
        classical
        let P (z : ℂ) : Prop := ∃ p : ι × ℝ, p.2 ∈ Ioo (lo p.1) (hi p.1) ∧ Γ p.1 p.2 = z
        by_cases hP_ne : ∃ z ∈ F, P z
        · obtain ⟨z₀, _, hz₀⟩ := hP_ne
          let lift' : ℂ → ι × ℝ := fun z => if h : P z then h.choose else hz₀.choose
          refine ⟨F.image lift', Finset.card_image_le.trans hF_card, fun idx t ht htx => ?_⟩
          have hz_mem : Γ idx t ∈ F := hF_sub ⟨hΓ_lem idx t ht, htx⟩
          have hPz : P (Γ idx t) := ⟨(idx, t), ht, rfl⟩
          have heq_p : lift' (Γ idx t) = (idx, t) := by
            dsimp only [lift']; rw [dif_pos hPz]
            have hspec := hPz.choose_spec
            have huniq := hΓ_inj hPz.choose.1 idx hPz.choose.2 hspec.1 t ht hspec.2
            exact Prod.ext huniq.1 huniq.2
          exact Finset.mem_image.mpr ⟨Γ idx t, hz_mem, heq_p⟩
        · refine ⟨∅, by simp, fun idx t ht htx => ?_⟩
          have hz_mem : Γ idx t ∈ F := hF_sub ⟨hΓ_lem idx t ht, htx⟩
          exfalso; exact hP_ne ⟨Γ idx t, hz_mem, ⟨(idx, t), ht, rfl⟩⟩)
    have hvol_tr : (volume Ure).toReal ≤ 2 * (n : ℝ) * r := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUre_vol
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    calc ∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).re|
        ≤ ((2 * n : ℕ) : ℝ) * (volume Ure).toReal := h1
      _ ≤ ((2 * n : ℕ) : ℝ) * (2 * (n : ℝ) * r) := mul_le_mul_of_nonneg_left hvol_tr (Nat.cast_nonneg _)
      _ = 4 * (n : ℝ) ^ 2 * r := by push_cast; ring
  -- Bound Im projection sum identically
  let Uim : Set ℝ := ⋃ i : Fin n, Icc ((Z i).im - r) ((Z i).im + r)
  have hUim_meas : MeasurableSet Uim := MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hUim_vol : volume Uim ≤ ENNReal.ofReal (2 * (n : ℝ) * r) := by
    calc volume Uim
        ≤ ∑ i : Fin n, volume (Icc ((Z i).im - r) ((Z i).im + r)) := measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin n, ENNReal.ofReal (2 * r) := by
          refine Finset.sum_congr rfl fun i _ => by rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (2 * (n : ℝ) * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1; ring
  have him_bound : ∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).im| ≤ 4 * (n : ℝ) ^ 2 * r := by
    have h1 := sum_integral_abs_deriv_le (ι := ι) hlohi
      (f := fun idx t => (Γ idx t).im) (f' := fun idx t => (Γ' idx t).im)
      (fun idx t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγs_der idx.1 idx.2.1 idx.2.2 t ht).1)
      (fun idx => Complex.continuous_im.comp_continuousOn (hγs'_cont idx.1 idx.2.1 idx.2.2))
      hUim_meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUim_vol) (M := 2 * n)
      (fun idx t ht => by
        obtain ⟨i, hi_r⟩ := hcov_ball idx.1 (Γ idx t) (hΓ_arc idx t ht)
        refine mem_iUnion.mpr ⟨i, ?_⟩
        have habs : |(Γ idx t).im - (Z i).im| ≤ r :=
          (Complex.abs_im_le_norm (Γ idx t - Z i)).trans hi_r
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith⟩)
      (fun y _ => by
        obtain ⟨F, hF_card, hF_sub⟩ := lemniscate_inter_im_subset_finset hn
          (monicPoly_monic n a) (monicPoly_natDegree n a) y
        classical
        let P (z : ℂ) : Prop := ∃ p : ι × ℝ, p.2 ∈ Ioo (lo p.1) (hi p.1) ∧ Γ p.1 p.2 = z
        by_cases hP_ne : ∃ z ∈ F, P z
        · obtain ⟨z₀, _, hz₀⟩ := hP_ne
          let lift' : ℂ → ι × ℝ := fun z => if h : P z then h.choose else hz₀.choose
          refine ⟨F.image lift', Finset.card_image_le.trans hF_card, fun idx t ht hty => ?_⟩
          have hz_mem : Γ idx t ∈ F := hF_sub ⟨hΓ_lem idx t ht, hty⟩
          have hPz : P (Γ idx t) := ⟨(idx, t), ht, rfl⟩
          have heq_p : lift' (Γ idx t) = (idx, t) := by
            dsimp only [lift']; rw [dif_pos hPz]
            have hspec := hPz.choose_spec
            have huniq := hΓ_inj hPz.choose.1 idx hPz.choose.2 hspec.1 t ht hspec.2
            exact Prod.ext huniq.1 huniq.2
          exact Finset.mem_image.mpr ⟨Γ idx t, hz_mem, heq_p⟩
        · refine ⟨∅, by simp, fun idx t ht hty => ?_⟩
          have hz_mem : Γ idx t ∈ F := hF_sub ⟨hΓ_lem idx t ht, hty⟩
          exfalso; exact hP_ne ⟨Γ idx t, hz_mem, ⟨(idx, t), ht, rfl⟩⟩)
    have hvol_tr : (volume Uim).toReal ≤ 2 * (n : ℝ) * r := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUim_vol
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    calc ∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).im|
        ≤ ((2 * n : ℕ) : ℝ) * (volume Uim).toReal := h1
      _ ≤ ((2 * n : ℕ) : ℝ) * (2 * (n : ℝ) * r) := mul_le_mul_of_nonneg_left hvol_tr (Nat.cast_nonneg _)
      _ = 4 * (n : ℝ) ^ 2 * r := by push_cast; ring
  -- Combine via ‖w‖ ≤ |w.re| + |w.im|
  have hsum_eq : ∑ s : Fin m, ∫ θ in (u s)..(v s), circleIntegrand (monicPoly n a) θ =
      ∑ idx : ι, ∫ t in (lo idx)..(hi idx), ‖Γ' idx t‖ := by
    rw [Finset.sum_congr rfl fun s _ => hγs_sum s]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hsum_eq]
  have hnorm_le : ∀ idx : ι,
      ∫ t in (lo idx)..(hi idx), ‖Γ' idx t‖ ≤
        (∫ t in (lo idx)..(hi idx), |(Γ' idx t).re|) + (∫ t in (lo idx)..(hi idx), |(Γ' idx t).im|) := by
    intro idx
    have hsub_u : uIcc (lo idx) (hi idx) ⊆ Icc (lo idx) (hi idx) := by rw [uIcc_of_le (hlohi idx)]
    have hcont := hγs'_cont idx.1 idx.2.1 idx.2.2
    have hi_norm : IntervalIntegrable (fun t => ‖Γ' idx t‖) volume (lo idx) (hi idx) :=
      (hcont.norm.mono hsub_u).intervalIntegrable
    have hi_re : IntervalIntegrable (fun t => |(Γ' idx t).re|) volume (lo idx) (hi idx) :=
      (((Complex.continuous_re.comp_continuousOn hcont).abs).mono hsub_u).intervalIntegrable
    have hi_im : IntervalIntegrable (fun t => |(Γ' idx t).im|) volume (lo idx) (hi idx) :=
      (((Complex.continuous_im.comp_continuousOn hcont).abs).mono hsub_u).intervalIntegrable
    rw [← intervalIntegral.integral_add hi_re hi_im]
    exact intervalIntegral.integral_mono_on (hlohi idx) hi_norm (hi_re.add hi_im) fun t _ =>
      Complex.norm_le_abs_re_add_abs_im (Γ' idx t)
  calc ∑ idx : ι, ∫ t in (lo idx)..(hi idx), ‖Γ' idx t‖
      ≤ ∑ idx : ι, ((∫ t in (lo idx)..(hi idx), |(Γ' idx t).re|) +
          (∫ t in (lo idx)..(hi idx), |(Γ' idx t).im|)) := Finset.sum_le_sum fun idx _ => hnorm_le idx
    _ = (∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).re|) +
          (∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).im|) := Finset.sum_add_distrib
    _ ≤ 4 * (n : ℝ) ^ 2 * r + 4 * (n : ℝ) ^ 2 * r := add_le_add hre_bound him_bound
    _ = 8 * (n : ℝ) ^ 2 * r := by ring

private lemma ofReal_multiset_sum_of_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) :
    ENNReal.ofReal s.sum = (s.map ENNReal.ofReal).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
      ENNReal.ofReal_add ha (Multiset.sum_nonneg ht), ih ht]

private lemma circleIntegrandENN_eq_ofReal_of_reg {p : ℂ[X]} {θ : ℝ}
    (hreg : Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p) (hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0) :
    circleIntegrandENN p θ = ENNReal.ofReal (circleIntegrand p θ) := by
  unfold circleIntegrandENN circleIntegrand
  rw [ofReal_multiset_sum_of_nonneg]
  · congr 1
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z hz => ?_
    have hev : p.eval z = Complex.exp ((θ : ℂ) * Complex.I) := by
      have := (Polynomial.mem_roots hp_ne).mp hz
      simpa [sub_eq_zero] using this
    have hd_ne : p.derivative.eval z ≠ 0 := fun h0 => hreg ⟨z, h0, hev⟩
    exact (ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hd_ne)).symm
  · intro x hx
    rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩
    exact inv_nonneg.mpr (norm_nonneg _)

/-- On a single regular open interval `(c, d) ⊆ (0, 2π)` avoiding `critVals p`,
the Hausdorff measure of `arcSet p (Ioo c d)` equals the `lintegral` of `circleIntegrandENN p`. -/
private lemma arcSet_measure_regular_Ioo_eq_lintegral {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {c d : ℝ} (hcd : c < d)
    (hsub : Ioo c d ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    (hreg : ∀ θ ∈ Ioo c d, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo c d)) = ∫⁻ θ in Ioo c d, circleIntegrandENN p θ := by
  let a : Fin n → ℂ := fun j => p.coeff (j : ℕ)
  have hp_eq : p = monicPoly n a := eq_monicPoly_of_monic hp hdeg
  let u : ℕ → ℝ := fun k => c + (d - c) / ((k : ℝ) + 3)
  let v : ℕ → ℝ := fun k => d - (d - c) / ((k : ℝ) + 3)
  have huv_lt : ∀ k : ℕ, u k < v k := by
    intro k
    have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : (d - c) / ((k : ℝ) + 3) ≤ (d - c) / 3 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hcd)) (by norm_num) hk
    dsimp only [u, v]; linarith
  have hJ_sub : ∀ k : ℕ, Icc (u k) (v k) ⊆ Ioo c d := by
    intro k θ hθ
    have hstep : 0 < (d - c) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hcd) (by positivity)
    exact ⟨lt_of_lt_of_le (by dsimp only [u]; linarith) hθ.1,
      lt_of_le_of_lt hθ.2 (by dsimp only [v]; linarith)⟩
  have hJ_mono : Monotone (fun k : ℕ => Icc (u k) (v k)) := by
    intro i j hij θ hθ
    have hle : (d - c) / ((j : ℝ) + 3) ≤ (d - c) / ((i : ℝ) + 3) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hcd)) (by positivity) (by gcongr)
    exact ⟨(by dsimp only [u]; linarith : u j ≤ u i).trans hθ.1,
      hθ.2.trans (by dsimp only [v]; linarith : v i ≤ v j)⟩
  have hJ_union : (⋃ k : ℕ, Icc (u k) (v k)) = Ioo c d := by
    ext θ
    simp only [mem_iUnion, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨k, hk⟩; exact hJ_sub k hk
    · rintro ⟨hcθ, hθd⟩
      let δ := min (θ - c) (d - θ)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hcθ) (sub_pos.mpr hθd)
      obtain ⟨k, hk⟩ := exists_nat_gt ((d - c) / δ)
      refine ⟨k, ?_, ?_⟩
      · have h1 : (d - c) / ((k : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hδ_pos).mp hk
          nlinarith
        have : δ ≤ θ - c := min_le_left _ _
        dsimp only [u]; linarith
      · have h1 : (d - c) / ((k : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hδ_pos).mp hk
          nlinarith
        have : δ ≤ d - θ := min_le_right _ _
        dsimp only [v]; linarith
  have harc_union : arcSet p (Ioo c d) = ⋃ k : ℕ, arcSet p (Icc (u k) (v k)) := by
    ext z; simp only [arcSet, mem_iUnion, mem_ofPred_eq, ← hJ_union]; tauto
  have harc_mono : Monotone (fun k : ℕ => arcSet p (Icc (u k) (v k))) :=
    fun i j hij z ⟨θ, hθ, hz⟩ => ⟨θ, hJ_mono hij hθ, hz⟩
  have hstep_and_cont : ∀ k : ℕ,
      ContinuousOn (circleIntegrand p) (Icc (u k) (v k)) ∧
      (μH[1] : Measure ℂ) (arcSet p (Icc (u k) (v k))) =
        ∫⁻ θ in Icc (u k) (v k), circleIntegrandENN p θ := by
    intro k
    obtain ⟨U, _, ha_U, hci_cont, _, hmeas⟩ := regular_Icc_measure_and_continuity hn a
      (le_of_lt (huv_lt k)) ((hJ_sub k).trans hsub)
      (fun θ hθ => by rw [← hp_eq]; exact hreg θ (hJ_sub k hθ))
    have hci_cont_p : ContinuousOn (circleIntegrand p) (Icc (u k) (v k)) := by
      rw [hp_eq]
      exact continuousOn_snd_of_prod (f := fun a' θ => circleIntegrand (monicPoly n a') θ) ha_U hci_cont
    refine ⟨hci_cont_p, ?_⟩
    rw [hp_eq, hmeas a ha_U, ← hp_eq]
    have hci_nn : ∀ θ, 0 ≤ circleIntegrand p θ := fun θ => by
      unfold circleIntegrand
      exact Multiset.sum_nonneg fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _)
    rw [intervalIntegral.integral_of_le (le_of_lt (huv_lt k)),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hci_cont_p.integrableOn_Icc)
        (Filter.Eventually.of_forall hci_nn)]
    refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
    have hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
      have hd : (p - C (Complex.exp ((θ : ℂ) * Complex.I))).natDegree = n := by
        rw [Polynomial.natDegree_sub_C, hdeg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    exact (circleIntegrandENN_eq_ofReal_of_reg (hreg θ (hJ_sub k hθ)) hp_ne).symm
  have hmeas_ind : ∀ k : ℕ, AEMeasurable ((Icc (u k) (v k)).indicator (fun θ => ENNReal.ofReal (circleIntegrand p θ))) volume :=
    fun k => (aemeasurable_indicator_iff measurableSet_Icc).mpr
      ((ENNReal.continuous_ofReal.comp_continuousOn (hstep_and_cont k).1).aemeasurable measurableSet_Icc)
  have hlint_iSup : ∫⁻ θ in Ioo c d, circleIntegrandENN p θ =
      ⨆ k : ℕ, ∫⁻ θ in Icc (u k) (v k), circleIntegrandENN p θ := by
    have hmono_ind : ∀ θ : ℝ, Monotone (fun k : ℕ => (Icc (u k) (v k)).indicator (fun τ => ENNReal.ofReal (circleIntegrand p τ)) θ) := by
      intro θ i j hij
      dsimp only
      by_cases hθ : θ ∈ Icc (u i) (v i)
      · rw [indicator_of_mem hθ, indicator_of_mem (hJ_mono hij hθ)]
      · rw [indicator_of_notMem hθ]; exact zero_le
    have hpt_sup : ∀ θ : ℝ,
        (Ioo c d).indicator (circleIntegrandENN p) θ =
          ⨆ k : ℕ, (Icc (u k) (v k)).indicator (fun τ => ENNReal.ofReal (circleIntegrand p τ)) θ := by
      intro θ
      by_cases hθ : θ ∈ Ioo c d
      · rw [indicator_of_mem hθ]
        rw [← hJ_union] at hθ
        rcases mem_iUnion.mp hθ with ⟨k₀, hk₀⟩
        have hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
          have hd : (p - C (Complex.exp ((θ : ℂ) * Complex.I))).natDegree = n := by
            rw [Polynomial.natDegree_sub_C, hdeg]
          intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
        have heq_enn := circleIntegrandENN_eq_ofReal_of_reg (hreg θ (hJ_sub k₀ hk₀)) hp_ne
        refine le_antisymm ?_ ?_
        · refine le_iSup_of_le k₀ ?_
          rw [indicator_of_mem hk₀, heq_enn]
        · refine iSup_le fun k => ?_
          by_cases hk : θ ∈ Icc (u k) (v k)
          · rw [indicator_of_mem hk, heq_enn]
          · rw [indicator_of_notMem hk]; exact zero_le
      · rw [indicator_of_notMem hθ]
        symm
        exact le_antisymm (iSup_le fun k => by rw [indicator_of_notMem (fun hk => hθ (hJ_sub k hk))]) zero_le
    rw [← lintegral_indicator measurableSet_Ioo]
    simp_rw [hpt_sup]
    rw [lintegral_iSup' hmeas_ind (Filter.Eventually.of_forall hmono_ind)]
    refine iSup_congr fun k => ?_
    rw [lintegral_indicator measurableSet_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
    have hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
      have hd : (p - C (Complex.exp ((θ : ℂ) * Complex.I))).natDegree = n := by
        rw [Polynomial.natDegree_sub_C, hdeg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    exact (circleIntegrandENN_eq_ofReal_of_reg (hreg θ (hJ_sub k hθ)) hp_ne).symm
  rw [harc_union, harc_mono.measure_iUnion, hlint_iSup]
  exact iSup_congr fun k => (hstep_and_cont k).2

/-- For any monic degree-`n` polynomial `p` and any open angle interval `(α, β) ⊆ (0, 2π)`
(even containing critical values!), the Hausdorff measure of `arcSet p (Ioo α β)` equals
the `lintegral` of `circleIntegrandENN p` on `(α, β)`. -/
theorem arcSet_measure_Ioo_eq_lintegral {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ 2 * Real.pi) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) = ∫⁻ θ in Ioo α β, circleIntegrandENN p θ := by
  by_cases hαβ : α < β
  · let Bset := {θ ∈ Ioo α β | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p}
    have hB_fin : Bset.Finite := badAngles_finite hn hp hdeg hα hβ
    let B : Finset ℝ := hB_fin.toFinset
    have hB_sub : ∀ x ∈ B, x ∈ Ioo α β := fun x hx => (hB_fin.mem_toFinset.mp hx).1
    obtain ⟨m, c, hm, hc0, hcm, hinc, hdisjB, hunion⟩ :=
      partition_Ioo_diff_finset B.card α β B rfl hαβ hB_sub
    have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
      intro i j hij hjm
      induction hij with
      | refl => exact le_rfl
      | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
    have hIoo_sub : ∀ s ∈ Finset.range m, Ioo (c s) (c (s + 1)) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
      intro s hs θ hθ
      rw [Finset.mem_range] at hs
      have hlo : α ≤ c s := hc0 ▸ hmono_c 0 s (Nat.zero_le s) (by omega)
      have hhi : c (s + 1) ≤ β := hcm ▸ hmono_c (s + 1) m (by omega) le_rfl
      exact ⟨lt_of_le_of_lt (hα.trans hlo) hθ.1, lt_of_lt_of_le hθ.2 (hhi.trans hβ)⟩
    have hreg_s : ∀ s ∈ Finset.range m, ∀ θ ∈ Ioo (c s) (c (s + 1)),
        Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p := by
      intro s hs θ hθ hcrit
      rw [Finset.mem_range] at hs
      have hlo : α ≤ c s := hc0 ▸ hmono_c 0 s (Nat.zero_le s) (by omega)
      have hhi : c (s + 1) ≤ β := hcm ▸ hmono_c (s + 1) m (by omega) le_rfl
      have hmemB : θ ∈ B := hB_fin.mem_toFinset.mpr ⟨⟨lt_of_le_of_lt hlo hθ.1, lt_of_lt_of_le hθ.2 hhi⟩, hcrit⟩
      exact Set.disjoint_left.mp (hdisjB s hs) hθ (Finset.mem_coe.mpr hmemB)
    have hdisj_Ioo : PairwiseDisjoint (Finset.range m : Set ℕ) (fun s => Ioo (c s) (c (s + 1))) := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hxi hxj
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := hmono_c (i + 1) j (by omega) (by omega); linarith [hxi.2, hxj.1]
      · have := hmono_c (j + 1) i (by omega) (by omega); linarith [hxj.2, hxi.1]
    have hdisj_arc : PairwiseDisjoint (Finset.range m : Set ℕ)
        (fun s => arcSet p (Ioo (c s) (c (s + 1)))) := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro z ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
      have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (hIoo_sub i hi ht₁) (hIoo_sub j hj ht₂) (h1.symm.trans h2)
      subst ht_eq
      exact Set.disjoint_left.mp (hdisj_Ioo hi hj hij) ht₁ ht₂
    have hmeas_arc : ∀ s ∈ Finset.range m, MeasurableSet (arcSet p (Ioo (c s) (c (s + 1)))) := by
      intro s hs
      have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
      have hpre : arcSet p (Ioo (c s) (c (s + 1))) =
          (fun z => p.eval z) ⁻¹' ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Ioo (c s) (c (s + 1))) := by
        ext z; simp [arcSet, eq_comm]
      rw [hpre]
      have hlt_s : c s < c (s + 1) := hinc s (Finset.mem_range.mp hs)
      -- Express Ioo as countable union of Icc so image is F_sigma (measurable!)
      let u : ℕ → ℝ := fun k => c s + (c (s + 1) - c s) / ((k : ℝ) + 3)
      let v : ℕ → ℝ := fun k => c (s + 1) - (c (s + 1) - c s) / ((k : ℝ) + 3)
      have hJ_u : (⋃ k : ℕ, Icc (u k) (v k)) = Ioo (c s) (c (s + 1)) := by
        ext θ
        simp only [mem_iUnion, mem_Icc, mem_Ioo]
        constructor
        · rintro ⟨k, hk1, hk2⟩
          have hstep : 0 < (c (s + 1) - c s) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hlt_s) (by positivity)
          exact ⟨lt_of_lt_of_le (by dsimp only [u]; linarith) hk1,
            lt_of_le_of_lt hk2 (by dsimp only [v]; linarith)⟩
        · rintro ⟨h1, h2⟩
          let δ := min (θ - c s) (c (s + 1) - θ)
          have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
          obtain ⟨k, hk⟩ := exists_nat_gt ((c (s + 1) - c s) / δ)
          have hstep : (c (s + 1) - c s) / ((k : ℝ) + 3) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hδ).mp hk
            nlinarith
          exact ⟨k, by dsimp only [u]; linarith [min_le_left (θ - c s) (c (s + 1) - θ)],
            by dsimp only [v]; linarith [min_le_right (θ - c s) (c (s + 1) - θ)]⟩
      have himg_u : ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Ioo (c s) (c (s + 1))) =
          ⋃ k : ℕ, ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Icc (u k) (v k)) := by
        rw [← hJ_u, image_iUnion]
      have hmeas_img : MeasurableSet ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Ioo (c s) (c (s + 1))) := by
        rw [himg_u]
        exact MeasurableSet.iUnion fun k => (isCompact_Icc.image hcont_exp).measurableSet
      exact hmeas_img.preimage p.continuous.measurable
    -- Split μH[1] (arcSet p (Ioo α β))
    have hE_zero : (μH[1] : Measure ℂ) (arcSet p (B : Set ℝ)) = 0 := by
      refine hausdorffMeasure_one_finite_eq_zero ?_
      have hsubE : arcSet p (B : Set ℝ) ⊆ {z | p.eval z ∈ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' (B : Set ℝ)} := by
        rintro z ⟨t, ht, hz⟩; exact ⟨t, ht, hz.symm⟩
      exact (finite_preimage_eval hn hp hdeg (B.finite_toSet.image _)).subset hsubE
    have harc_lhs : (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) =
        ∑ s ∈ Finset.range m, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s) (c (s + 1)))) := by
      have hunion_arc : arcSet p (Ioo α β) ⊆
          (⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) ∪ arcSet p (B : Set ℝ) := by
        rintro z ⟨t, ht, hz⟩
        by_cases htB : t ∈ (B : Set ℝ)
        · exact Or.inr ⟨t, htB, hz⟩
        · have ht' : t ∈ Ioo α β \ (B : Set ℝ) := ⟨ht, htB⟩
          rw [hunion] at ht'
          rcases mem_iUnion₂.mp ht' with ⟨s, hs, hts⟩
          exact Or.inl (mem_iUnion₂.mpr ⟨s, hs, ⟨t, hts, hz⟩⟩)
      have hrev_arc : (⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) ⊆ arcSet p (Ioo α β) :=
        iUnion₂_subset fun s hs z ⟨t, ht, hz⟩ => by
          have ht' : t ∈ Ioo α β \ (B : Set ℝ) := by
            rw [hunion]; exact mem_iUnion₂.mpr ⟨s, hs, ht⟩
          exact ⟨t, ht'.1, hz⟩
      have heq_u : (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) =
          (μH[1] : Measure ℂ) (⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) := by
        refine le_antisymm ?_ (measure_mono hrev_arc)
        calc (μH[1] : Measure ℂ) (arcSet p (Ioo α β))
            ≤ (μH[1] : Measure ℂ) ((⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) ∪ arcSet p (B : Set ℝ)) :=
              measure_mono hunion_arc
          _ ≤ (μH[1] : Measure ℂ) (⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) +
                (μH[1] : Measure ℂ) (arcSet p (B : Set ℝ)) := measure_union_le _ _
          _ = _ := by rw [hE_zero, add_zero]
      rw [heq_u, measure_biUnion_finset hdisj_arc hmeas_arc]
    -- Split lintegral on Ioo α β
    have hlint_rhs : ∫⁻ θ in Ioo α β, circleIntegrandENN p θ =
        ∑ s ∈ Finset.range m, ∫⁻ θ in Ioo (c s) (c (s + 1)), circleIntegrandENN p θ := by
      have hae : (Ioo α β \ (B : Set ℝ) : Set ℝ) =ᵐ[volume] Ioo α β := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨by simp, measure_mono_null (fun x hx => by by_contra h; exact hx.2 ⟨hx.1, h⟩)
          (B.finite_toSet.measure_zero volume)⟩
      rw [← setLIntegral_congr hae, hunion, lintegral_biUnion_finset hdisj_Ioo (fun _ _ => measurableSet_Ioo)]
    rw [harc_lhs, hlint_rhs]
    refine Finset.sum_congr rfl fun s hs =>
      arcSet_measure_regular_Ioo_eq_lintegral hn hp hdeg (hinc s (Finset.mem_range.mp hs))
        (hIoo_sub s hs) (hreg_s s hs)
  · have hemp : Ioo α β = ∅ := Ioo_eq_empty hαβ
    simp [hemp, arcSet]

/-- Universal ball-cover projection bound for ANY open interval `(α, β) ⊆ (0, 2π)` (even containing
critical values of `p`): if `arcSet p (Ioo α β)` is covered by `n` closed balls of radius `r`,
then its 1D Hausdorff measure is at most `8 * n^2 * r`. -/
theorem arcSet_measure_Ioo_le_of_ball_cover {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ 2 * Real.pi)
    {Z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hcov : ∀ z ∈ arcSet p (Ioo α β), ∃ i : Fin n, ‖z - Z i‖ ≤ r) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) ≤ ENNReal.ofReal (8 * (n : ℝ) ^ 2 * r) := by
  by_cases hαβ : α < β
  · let a : Fin n → ℂ := fun j => p.coeff (j : ℕ)
    have hp_eq : p = monicPoly n a := eq_monicPoly_of_monic hp hdeg
    let Bset := {θ ∈ Ioo α β | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p}
    have hB_fin : Bset.Finite := badAngles_finite hn hp hdeg hα hβ
    let B : Finset ℝ := hB_fin.toFinset
    have hB_sub : ∀ x ∈ B, x ∈ Ioo α β := fun x hx => (hB_fin.mem_toFinset.mp hx).1
    obtain ⟨m, c, hm, hc0, hcm, hinc, hdisjB, hunion⟩ :=
      partition_Ioo_diff_finset B.card α β B rfl hαβ hB_sub
    have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
      intro i j hij hjm
      induction hij with
      | refl => exact le_rfl
      | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
    have hIoo_sub : ∀ s : Fin m, Ioo (c s.1) (c (s.1 + 1)) ⊆ Ioo α β := by
      intro s θ hθ
      have hlo : α ≤ c s.1 := hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)
      have hhi : c (s.1 + 1) ≤ β := hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl
      exact ⟨lt_of_le_of_lt hlo hθ.1, lt_of_lt_of_le hθ.2 hhi⟩
    have hreg_s : ∀ s : Fin m, ∀ θ ∈ Ioo (c s.1) (c (s.1 + 1)),
        Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p := by
      intro s θ hθ hcrit
      have hmemB : θ ∈ B := hB_fin.mem_toFinset.mpr ⟨hIoo_sub s hθ, hcrit⟩
      exact Set.disjoint_left.mp (hdisjB s.1 s.isLt) hθ (Finset.mem_coe.mpr hmemB)
    -- Shrunk compact intervals u_k s, v_k s inside Ioo (c s) (c (s + 1))
    let uk : ℕ → Fin m → ℝ := fun k s => c s.1 + (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3)
    let vk : ℕ → Fin m → ℝ := fun k s => c (s.1 + 1) - (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3)
    have huk_lt : ∀ k s, uk k s < vk k s := by
      intro k s
      have hcd := hinc s.1 s.isLt
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep : (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) ≤ (c (s.1 + 1) - c s.1) / 3 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hcd)) (by norm_num) hk3
      dsimp only [uk, vk]; linarith
    have hJ_sub : ∀ k s, Icc (uk k s) (vk k s) ⊆ Ioo (c s.1) (c (s.1 + 1)) := by
      intro k s θ hθ
      have hstep : 0 < (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) :=
        div_pos (sub_pos.mpr (hinc s.1 s.isLt)) (by positivity)
      exact ⟨lt_of_lt_of_le (by dsimp only [uk]; linarith) hθ.1,
        lt_of_le_of_lt hθ.2 (by dsimp only [vk]; linarith)⟩
    have hk_bound : ∀ k : ℕ,
        ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Icc (uk k s) (vk k s))) ≤
          ENNReal.ofReal (8 * (n : ℝ) ^ 2 * r) := by
      intro k
      have hterm : ∀ s : Fin m,
          (μH[1] : Measure ℂ) (arcSet p (Icc (uk k s) (vk k s))) =
            ENNReal.ofReal (∫ θ in (uk k s)..(vk k s), circleIntegrand (monicPoly n a) θ) := by
        intro s
        have hIoo_02 : Ioo (c s.1) (c (s.1 + 1)) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := fun θ hθ =>
          ⟨lt_of_le_of_lt hα (hIoo_sub s hθ).1, lt_of_lt_of_le (hIoo_sub s hθ).2 hβ⟩
        obtain ⟨U, _, ha_U, _, _, hmeas⟩ := regular_Icc_measure_and_continuity hn a
          (le_of_lt (huk_lt k s)) ((hJ_sub k s).trans hIoo_02)
          (fun θ hθ => by rw [← hp_eq]; exact hreg_s s θ (hJ_sub k s hθ))
        rw [hp_eq, hmeas a ha_U]
      rw [Finset.sum_congr rfl fun s _ => hterm s,
        ← ENNReal.ofReal_sum_of_nonneg (fun s _ =>
          intervalIntegral.integral_nonneg (le_of_lt (huk_lt k s)) fun θ _ => by
            unfold circleIntegrand
            exact Multiset.sum_nonneg fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      refine regular_Icc_finset_ball_bound hn a (fun s => le_of_lt (huk_lt k s))
        (fun s => (hJ_sub k s).trans fun θ hθ =>
          ⟨lt_of_le_of_lt hα (hIoo_sub s hθ).1, lt_of_lt_of_le (hIoo_sub s hθ).2 hβ⟩)
        (fun s₁ s₂ hne => by
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro x hx1 hx2
          have h1 := hJ_sub k s₁ (Ioo_subset_Icc_self hx1)
          have h2 := hJ_sub k s₂ (Ioo_subset_Icc_self hx2)
          have hne_val : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have := hmono_c (s₁.1 + 1) s₂.1 (by omega) (by omega); linarith [h1.2, h2.1]
          · have := hmono_c (s₂.1 + 1) s₁.1 (by omega) (by omega); linarith [h2.2, h1.1])
        (fun s θ hθ => by rw [← hp_eq]; exact hreg_s s θ (hJ_sub k s hθ)) hr
        (fun s z ⟨θ, hθ, hz⟩ => hcov z ⟨θ, hIoo_sub s (hJ_sub k s hθ), by rwa [hp_eq]⟩)
    -- Pass to the limit k → ∞ for each piece and sum over s : Fin m
    have hlim_s : ∀ s : Fin m,
        Tendsto (fun k : ℕ => (μH[1] : Measure ℂ) (arcSet p (Icc (uk k s) (vk k s))))
          atTop (𝓝 ((μH[1] : Measure ℂ) (arcSet p (Ioo (c s.1) (c (s.1 + 1)))))) := by
      intro s
      have hmono_k : Monotone (fun k : ℕ => arcSet p (Icc (uk k s) (vk k s))) := by
        intro i j hij z ⟨θ, hθ, hz⟩
        have hle : (c (s.1 + 1) - c s.1) / ((j : ℝ) + 3) ≤ (c (s.1 + 1) - c s.1) / ((i : ℝ) + 3) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt (hinc s.1 s.isLt))) (by positivity) (by gcongr)
        exact ⟨θ, ⟨(show uk j s ≤ uk i s by dsimp only [uk]; linarith).trans hθ.1,
          hθ.2.trans (show vk i s ≤ vk j s by dsimp only [vk]; linarith)⟩, hz⟩
      have hunion_k : (⋃ k : ℕ, arcSet p (Icc (uk k s) (vk k s))) = arcSet p (Ioo (c s.1) (c (s.1 + 1))) := by
        ext z
        simp only [mem_iUnion, arcSet, mem_ofPred_eq]
        constructor
        · rintro ⟨k, θ, hθ, hz⟩; exact ⟨θ, hJ_sub k s hθ, hz⟩
        · rintro ⟨θ, ⟨h1, h2⟩, hz⟩
          let δ := min (θ - c s.1) (c (s.1 + 1) - θ)
          have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
          obtain ⟨k, hk⟩ := exists_nat_gt ((c (s.1 + 1) - c s.1) / δ)
          have hstep : (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hδ).mp hk; nlinarith
          exact ⟨k, θ, ⟨by dsimp only [uk]; linarith [min_le_left (θ - c s.1) (c (s.1 + 1) - θ)],
            by dsimp only [vk]; linarith [min_le_right (θ - c s.1) (c (s.1 + 1) - θ)]⟩, hz⟩
      rw [← hunion_k, hmono_k.measure_iUnion]
      exact tendsto_atTop_iSup (fun i j hij => measure_mono (hmono_k hij))
    have hlim_sum : Tendsto (fun k : ℕ => ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Icc (uk k s) (vk k s))))
        atTop (𝓝 (∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s.1) (c (s.1 + 1)))))) :=
      tendsto_finsetSum _ fun s _ => hlim_s s
    have hsum_le : ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s.1) (c (s.1 + 1)))) ≤
        ENNReal.ofReal (8 * (n : ℝ) ^ 2 * r) :=
      le_of_tendsto hlim_sum (Filter.Eventually.of_forall hk_bound)
    have hE_zero : (μH[1] : Measure ℂ) (arcSet p (B : Set ℝ)) = 0 := by
      refine hausdorffMeasure_one_finite_eq_zero ?_
      have hsubE : arcSet p (B : Set ℝ) ⊆ {z | p.eval z ∈ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' (B : Set ℝ)} := by
        rintro z ⟨t, ht, hz⟩; exact ⟨t, ht, hz.symm⟩
      exact (finite_preimage_eval hn hp hdeg (B.finite_toSet.image _)).subset hsubE
    have hcov_arc : arcSet p (Ioo α β) ⊆
        (⋃ s : Fin m, arcSet p (Ioo (c s.1) (c (s.1 + 1)))) ∪ arcSet p (B : Set ℝ) := by
      rintro z ⟨t, ht, hz⟩
      by_cases htB : t ∈ (B : Set ℝ)
      · exact Or.inr ⟨t, htB, hz⟩
      · have ht' : t ∈ Ioo α β \ (B : Set ℝ) := ⟨ht, htB⟩
        rw [hunion] at ht'
        rcases mem_iUnion₂.mp ht' with ⟨s, hs, hts⟩
        exact Or.inl (mem_iUnion.mpr ⟨⟨s, Finset.mem_range.mp hs⟩, ⟨t, hts, hz⟩⟩)
    calc (μH[1] : Measure ℂ) (arcSet p (Ioo α β))
        ≤ (μH[1] : Measure ℂ) ((⋃ s : Fin m, arcSet p (Ioo (c s.1) (c (s.1 + 1)))) ∪ arcSet p (B : Set ℝ)) :=
          measure_mono hcov_arc
      _ ≤ (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet p (Ioo (c s.1) (c (s.1 + 1)))) +
            (μH[1] : Measure ℂ) (arcSet p (B : Set ℝ)) := measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet p (Ioo (c s.1) (c (s.1 + 1)))) := by rw [hE_zero, add_zero]
      _ ≤ ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s.1) (c (s.1 + 1)))) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ENNReal.ofReal (8 * (n : ℝ) ^ 2 * r) := hsum_le
  · have hemp : Ioo α β = ∅ := Ioo_eq_empty hαβ
    simp [hemp, arcSet]

/-- Uniform small-arc tail bound (independent of the monic degree-`n` polynomial `p`):
if `β - α ≤ δ`, then `μH[1] (arcSet p (Ioo α β)) ≤ 8 * n^2 * δ^(1/n)`. -/
theorem arcSet_measure_Ioo_le {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ 2 * Real.pi) (hδ : 0 ≤ δ) (hwidth : β - α ≤ δ) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) ≤ ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ ^ ((n : ℝ)⁻¹)) := by
  let θ₀ : ℝ := (α + β) / 2
  let w₀ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  let q := p - C w₀
  have hq_deg : q.natDegree = n := by rw [Polynomial.natDegree_sub_C, hdeg]
  have hq_card : q.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hq_deg]
  obtain ⟨l, hl⟩ := Quotient.exists_rep q.roots
  change (l : Multiset ℂ) = q.roots at hl
  have hlen : l.length = n := by rw [← Multiset.coe_card, hl, hq_card]
  let Z : Fin n → ℂ := fun i => l[i.1]'(by omega)
  have hZ_mem : ∀ r ∈ q.roots, ∃ i : Fin n, Z i = r := by
    intro r hr
    rw [← hl, Multiset.mem_coe] at hr
    rcases List.getElem_of_mem hr with ⟨k, hk, rfl⟩
    exact ⟨⟨k, by omega⟩, rfl⟩
  refine arcSet_measure_Ioo_le_of_ball_cover hn hp hdeg hα hβ (Z := Z) (Real.rpow_nonneg hδ _) ?_
  rintro z ⟨θ, hθ, hz⟩
  have hdist : ‖p.eval z - w₀‖ ≤ δ := by
    rw [hz]
    have hlip : ∀ x y : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ ‖x - y‖ := by
      intro x y
      have hconv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (C := 1)
        (fun t _ => ((Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t
          (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I)).differentiableAt)
        (fun t _ => by
          have hd : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
              (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t :=
            (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t
              (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I)
          rw [hd.deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
        (mem_univ y) (mem_univ x)
      simpa using hconv
    have h2 : |θ - θ₀| ≤ δ := by
      rw [abs_le]
      dsimp only [θ₀]; constructor <;> linarith [hθ.1, hθ.2]
    exact (hlip θ θ₀).trans (by simpa [Real.norm_eq_abs] using h2)
  obtain ⟨r, hr_mem, hr_le⟩ := monic_sub_eval_le_exists_root hn hp hdeg w₀ hδ hdist
  obtain ⟨i, rfl⟩ := hZ_mem r hr_mem
  exact ⟨i, hr_le⟩

lemma lemniscateLength_eq_arcSet_Ioo {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    Erdos114.lemniscateLength p = (μH[1] : Measure ℂ) (arcSet p (Ioo (0 : ℝ) (2 * Real.pi))) := by
  have h1_zero : (μH[1] : Measure ℂ) {z : ℂ | p.eval z = 1} = 0 := by
    have hfin := finite_preimage_eval hn hp hdeg (Set.finite_singleton (1 : ℂ))
    exact hausdorffMeasure_one_finite_eq_zero (by simpa using hfin)
  have hsub1 : arcSet p (Ioo (0 : ℝ) (2 * Real.pi)) ⊆ Erdos114.lemniscate p := by
    rintro z ⟨θ, _, hz⟩
    change ‖p.eval z‖ = 1
    rw [hz, Complex.norm_exp_ofReal_mul_I]
  have hsub2 : Erdos114.lemniscate p ⊆ arcSet p (Ioo (0 : ℝ) (2 * Real.pi)) ∪ {z : ℂ | p.eval z = 1} := by
    intro z hz
    change ‖p.eval z‖ = 1 at hz
    by_cases h1 : p.eval z = 1
    · exact Or.inr h1
    · left
      have harg := Complex.norm_mul_exp_arg_mul_I (p.eval z)
      rw [hz, Complex.ofReal_one, one_mul] at harg
      have harg_ne0 : Complex.arg (p.eval z) ≠ 0 := by
        intro h0; rw [h0] at harg; simp at harg; exact h1 harg.symm
      by_cases hpos : 0 < Complex.arg (p.eval z)
      · refine ⟨Complex.arg (p.eval z), ⟨hpos, ?_⟩, harg.symm⟩
        linarith [Complex.arg_le_pi (p.eval z), Real.pi_pos]
      · have hneg : Complex.arg (p.eval z) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) harg_ne0
        refine ⟨Complex.arg (p.eval z) + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
        · linarith [Complex.neg_pi_lt_arg (p.eval z), Real.pi_pos]
        · linarith
        · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
            show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
            Complex.exp_two_pi_mul_I, mul_one, harg]
  unfold Erdos114.lemniscateLength
  refine le_antisymm ?_ (measure_mono hsub1)
  calc (μH[1] : Measure ℂ) (Erdos114.lemniscate p)
      ≤ (μH[1] : Measure ℂ) (arcSet p (Ioo (0 : ℝ) (2 * Real.pi)) ∪ {z : ℂ | p.eval z = 1}) :=
        measure_mono hsub2
    _ ≤ (μH[1] : Measure ℂ) (arcSet p (Ioo (0 : ℝ) (2 * Real.pi))) +
          (μH[1] : Measure ℂ) {z : ℂ | p.eval z = 1} := measure_union_le _ _
    _ = _ := by rw [h1_zero, add_zero]

/-- Circle-integral identity in `ℝ≥0∞` for every nonconstant monic polynomial `p`. -/
theorem lemniscateLength_eq_lintegral {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    Erdos114.lemniscateLength p =
      ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), circleIntegrandENN p θ := by
  rw [lemniscateLength_eq_arcSet_Ioo hn hp hdeg]
  exact arcSet_measure_Ioo_eq_lintegral hn hp hdeg le_rfl le_rfl

/-- Every nonconstant monic polynomial has finite lemniscate length. -/
theorem lemniscateLength_lt_top {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    Erdos114.lemniscateLength p < ⊤ := by
  rw [lemniscateLength_eq_arcSet_Ioo hn hp hdeg]
  refine lt_of_le_of_lt (arcSet_measure_Ioo_le hn hp hdeg le_rfl le_rfl
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (by linarith)) ENNReal.ofReal_lt_top

/-- Real-valued Bochner circle-integral identity + `IntegrableOn` for every nonconstant monic `p`. -/
theorem lemniscateLength_eq_ofReal_integral {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    IntegrableOn (circleIntegrand p) (Ioo (0 : ℝ) (2 * Real.pi)) volume ∧
    Erdos114.lemniscateLength p =
      ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), circleIntegrand p θ) := by
  let a : Fin n → ℂ := fun j => p.coeff (j : ℕ)
  have hp_eq : p = monicPoly n a := eq_monicPoly_of_monic hp hdeg
  have hB_fin := badAngles_finite hn hp hdeg (le_refl 0) (le_refl (2 * Real.pi))
  have hae_reg : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))),
      Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hnull : volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p} = 0 :=
      hB_fin.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ hmem hcrit
    exact hθ ⟨hmem, hcrit⟩
  have hci_nn : ∀ θ, 0 ≤ circleIntegrand p θ := fun θ => by
    unfold circleIntegrand
    exact Multiset.sum_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _)
  have hae_eq : (fun θ => ENNReal.ofReal (circleIntegrand p θ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))]
      circleIntegrandENN p := by
    filter_upwards [hae_reg] with θ hreg
    have hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
      have hd : (p - C (Complex.exp ((θ : ℂ) * Complex.I))).natDegree = n := by
        rw [Polynomial.natDegree_sub_C, hdeg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    exact (circleIntegrandENN_eq_ofReal_of_reg hreg hp_ne).symm
  -- AEStronglyMeasurable of circleIntegrand p on Ioo 0 (2π) via continuity on regular pieces
  have hmeas : AEStronglyMeasurable (circleIntegrand p) (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) := by
    let B : Finset ℝ := hB_fin.toFinset
    have hB_sub : ∀ x ∈ B, x ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun x hx => (hB_fin.mem_toFinset.mp hx).1
    obtain ⟨m, c, _, hc0, hcm, hinc, hdisjB, hunion⟩ :=
      partition_Ioo_diff_finset B.card 0 (2 * Real.pi) B rfl Real.two_pi_pos hB_sub
    have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
      intro i j hij hjm
      induction hij with
      | refl => exact le_rfl
      | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
    have hpiece_cont : ∀ s ∈ Finset.range m,
        ContinuousOn (circleIntegrand p) (Ioo (c s) (c (s + 1))) := by
      intro s hs θ hθ
      rw [Finset.mem_range] at hs
      have hlo : 0 ≤ c s := hc0 ▸ hmono_c 0 s (Nat.zero_le s) (by omega)
      have hhi : c (s + 1) ≤ 2 * Real.pi := hcm ▸ hmono_c (s + 1) m (by omega) le_rfl
      have hθ02 : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨lt_of_le_of_lt hlo hθ.1, lt_of_lt_of_le hθ.2 hhi⟩
      have hreg_θ : Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p := fun hcrit =>
        Set.disjoint_left.mp (hdisjB s hs) hθ (Finset.mem_coe.mpr (hB_fin.mem_toFinset.mpr ⟨hθ02, hcrit⟩))
      obtain ⟨U, _, ha_U, hci_cont, _, _⟩ := regular_Icc_measure_and_continuity hn a
        le_rfl (by simpa using hθ02) (by intro t ht; simp at ht; subst ht; rwa [← hp_eq])
      -- Actually use a tiny open interval around θ inside Ioo (c s) (c (s + 1))
      let η := min (θ - c s) (c (s + 1) - θ) / 2
      have hη_pos : 0 < η := half_pos (lt_min (sub_pos.mpr hθ.1) (sub_pos.mpr hθ.2))
      have hIcc_sub : Icc (θ - η) (θ + η) ⊆ Ioo (c s) (c (s + 1)) := by
        intro t ht
        have h1 : η ≤ (θ - c s) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have h2 : η ≤ (c (s + 1) - θ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        exact ⟨by linarith [ht.1, hθ.1], by linarith [ht.2, hθ.2]⟩
      obtain ⟨U', _, ha_U', hci_cont', _, _⟩ := regular_Icc_measure_and_continuity hn a
        (by linarith) (hIcc_sub.trans fun t ht => ⟨lt_of_le_of_lt hlo ht.1, lt_of_lt_of_le ht.2 hhi⟩)
        (fun t ht => by
          rw [← hp_eq]
          have ht' := hIcc_sub ht
          exact fun hcrit => Set.disjoint_left.mp (hdisjB s hs) ht'
            (Finset.mem_coe.mpr (hB_fin.mem_toFinset.mpr ⟨⟨lt_of_le_of_lt hlo ht'.1, lt_of_lt_of_le ht'.2 hhi⟩, hcrit⟩)))
      have hc' : ContinuousOn (circleIntegrand p) (Icc (θ - η) (θ + η)) := by
        rw [hp_eq]
        exact continuousOn_snd_of_prod (f := fun a' t => circleIntegrand (monicPoly n a') t) ha_U' hci_cont'
      exact (hc'.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
    have hcont_diff : ContinuousOn (circleIntegrand p) (Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ)) := by
      rw [hunion]
      intro θ hθ
      rcases mem_iUnion₂.mp hθ with ⟨s, hs, hθs⟩
      exact ((hpiece_cont s hs).continuousAt (isOpen_Ioo.mem_nhds hθs)).continuousWithinAt
    have hmeas_diff : AEStronglyMeasurable (circleIntegrand p)
        (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ))) :=
      hcont_diff.aestronglyMeasurable (measurableSet_Ioo.diff B.finite_toSet.measurableSet)
    have hae_set : (Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ) : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) (2 * Real.pi) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp, measure_mono_null (fun x hx => by by_contra h; exact hx.2 ⟨hx.1, h⟩)
        (B.finite_toSet.measure_zero volume)⟩
    rwa [Measure.restrict_congr_set hae_set] at hmeas_diff
  have hlint_lt : ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (circleIntegrand p θ) < ⊤ := by
    rw [lintegral_congr_ae hae_eq, ← lemniscateLength_eq_lintegral hn hp hdeg]
    exact lemniscateLength_lt_top hn hp hdeg
  have hint : IntegrableOn (circleIntegrand p) (Ioo (0 : ℝ) (2 * Real.pi)) volume := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ θ, ‖circleIntegrand p θ‖ₑ = ENNReal.ofReal (circleIntegrand p θ) := fun θ => by
      rw [Real.enorm_eq_ofReal (hci_nn θ)]
    simpa only [hnorm] using hlint_lt
  refine ⟨hint, ?_⟩
  rw [lemniscateLength_eq_lintegral hn hp hdeg, ← lintegral_congr_ae hae_eq,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hci_nn)]


end Lemma4Core

namespace ElemIntHelpers

open MeasureTheory Set Filter Real
open scoped Topology

section ElementaryIntegrals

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
    ((MeasureTheory.integrableOn_const (C := (1 : ℝ)) (s := Ioo (f a) (f b)) (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo)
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
    exact (diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (MeasureTheory.measure_singleton b))).symm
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

end ElementaryIntegrals

lemma integral_abs_rot_im_Ioo (z : ℂ) :
    ∫ θ in Ioo (0 : ℝ) Real.pi, |(z * Complex.exp (-(θ : ℂ) * Complex.I)).im| = 2 * ‖z‖ := by
  have him : ∀ θ : ℝ, (z * Complex.exp (-(θ : ℂ) * Complex.I)).im =
      ‖z‖ * Real.sin (Complex.arg z - θ) := by
    intro θ
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add, show (Complex.arg z : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
      ((Complex.arg z - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have habs : ∀ θ : ℝ, |(z * Complex.exp (-(θ : ℂ) * Complex.I)).im| =
      ‖z‖ * |Real.sin (Complex.arg z - θ)| := by
    intro θ; rw [him θ, abs_mul, abs_of_nonneg (norm_nonneg z)]
  simp_rw [habs]
  rw [integral_const_mul, integral_abs_sin_sub_Ioo, mul_comm]

end ElemIntHelpers

section ReusedFromH2
open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators

section SetsAndMobius

noncomputable def linePt (θ h x : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)

def Rset : Set ℂ := {w | w.im = 0}

def Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}

def Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}

noncomputable def Mb (τ : ℝ) (w : ℂ) : ℂ := w / (1 - Complex.I * (τ : ℂ) * w)

def U_theta (n : ℕ) : Set ℝ :=
  {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) ≠ 0}

lemma continuous_linePt : Continuous (fun p : (ℝ × ℝ) × ℝ => linePt p.1.1 p.1.2 p.2) := by
  dsimp [linePt]
  fun_prop

lemma linePt_norm_ge_abs_h (θ h x : ℝ) : |h| ≤ ‖linePt θ h x‖ := by
  have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have him : |((x : ℂ) + (h : ℂ) * Complex.I).im| = |h| := by simp
  calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := him.symm
    _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    _ = ‖Complex.exp ((θ : ℂ) * Complex.I)‖ * ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by rw [hexp, one_mul]
    _ = ‖linePt θ h x‖ := by rw [← norm_mul, linePt]

lemma U_theta_measurableSet (n : ℕ) : MeasurableSet (U_theta n) := by
  have hcont : Continuous (fun θ : ℝ => Real.sin ((n : ℝ) * θ)) := by fun_prop
  exact (isOpen_Ioo.inter ((isClosed_singleton.isOpen_compl).preimage hcont)).measurableSet

lemma ae_mem_U_theta {n : ℕ} (hn : 0 < n) :
    ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ U_theta n := by
  let Z : Set ℝ := Set.range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))
  have hZ : Z.Countable := Set.countable_range _
  have haeZ : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∉ Z :=
    hZ.ae_notMem (volume.restrict (Ioo (0 : ℝ) Real.pi))
  have haeIoo : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ Ioo (0 : ℝ) Real.pi :=
    ae_restrict_mem measurableSet_Ioo
  refine (haeIoo.and haeZ).mono fun θ ⟨hθ_ioo, hθ_notZ⟩ => ?_
  refine ⟨hθ_ioo, fun hsin => hθ_notZ ?_⟩
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨k, ?_⟩
  rw [div_eq_iff hn0]
  linarith [hk]

lemma one_sub_I_mul_tau_mul_ne_zero (τ : ℝ) {w : ℂ} (hw : w ∈ Rset) :
    1 - Complex.I * (τ : ℂ) * w ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him : w.im = 0 := hw
  simp [him] at hre

lemma Mb_injOn (τ : ℝ) : Set.InjOn (Mb τ) Rset := by
  intro w₁ hw₁ w₂ hw₂ h
  dsimp [Mb] at h
  rw [div_eq_div_iff (one_sub_I_mul_tau_mul_ne_zero τ hw₁)
    (one_sub_I_mul_tau_mul_ne_zero τ hw₂)] at h
  linear_combination h

lemma Rset_eq_union : Rset = Ib ∪ Jr := by
  ext w
  simp only [Rset, Ib, Jr, mem_setOf_eq, mem_union]
  constructor
  · intro him
    rcases le_or_gt |w.re| 3 with hle | hgt
    · exact Or.inl ⟨him, hle⟩
    · exact Or.inr ⟨him, hgt⟩
  · rintro (⟨him, _⟩ | ⟨him, _⟩) <;> exact him

lemma disjoint_Ib_Jr : Disjoint Ib Jr := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  exact not_lt_of_ge hw1.2 hw2.2

lemma Mb_image_Rset_eq_union (τ : ℝ) : Mb τ '' Rset = Mb τ '' Ib ∪ Mb τ '' Jr := by
  rw [Rset_eq_union, Set.image_union]

lemma disjoint_Mb_Ib_Jr (τ : ℝ) : Disjoint (Mb τ '' Ib) (Mb τ '' Jr) := by
  rw [Set.disjoint_left]
  rintro w ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  have h1 : w₁ ∈ Rset := hw₁.1
  have h2 : w₂ ∈ Rset := hw₂.1
  have hweq : w₁ = w₂ := Mb_injOn τ h1 h2 heq.symm
  subst hweq
  exact not_lt_of_ge hw₁.2 hw₂.2

lemma mem_Mb_image_Rset_iff {τ : ℝ} (hτ : 0 < τ) (w : ℂ) :
    w ∈ Mb τ '' Rset ↔ w ≠ Complex.I / (τ : ℂ) ∧ w.im - τ * (w.re ^ 2 + w.im ^ 2) = 0 := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz_im : z.im = 0 := hz
    have hden := one_sub_I_mul_tau_mul_ne_zero τ hz
    refine ⟨?_, ?_⟩
    · intro hEq
      dsimp [Mb] at hEq
      rw [div_eq_div_iff hden hτc] at hEq
      have hI : Complex.I = 0 := by
        have hIsq : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        have hEq' : z * (τ : ℂ) = Complex.I - (Complex.I * Complex.I) * (τ : ℂ) * z := by
          linear_combination hEq
        rw [hIsq] at hEq'
        linear_combination -hEq'
      exact Complex.I_ne_zero hI
    · set r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl hz_im
      set d : ℝ := 1 + τ ^ 2 * r ^ 2
      have hd_pos : 0 < d := by positivity
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have hmul : (1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (1 + Complex.I * (τ : ℂ) * (r : ℂ)) =
          (d : ℂ) := by
        dsimp [d]
        push_cast
        linear_combination (norm := skip) (-(τ : ℂ) ^ 2 * (r : ℂ) ^ 2) * Complex.I_sq
        ring
      have hwd : Mb τ z * (d : ℂ) = (r : ℂ) + Complex.I * ((τ * r ^ 2 : ℝ) : ℂ) := by
        dsimp [Mb]
        rw [hz_eq]
        have hden' : 1 - Complex.I * (τ : ℂ) * (r : ℂ) ≠ 0 := hz_eq ▸ hden
        calc
          (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (d : ℂ)
              = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) *
                  ((1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (1 + Complex.I * (τ : ℂ) * (r : ℂ))) := by
                rw [hmul]
          _ = (r : ℂ) * (1 + Complex.I * (τ : ℂ) * (r : ℂ)) := by
                rw [← mul_assoc, div_mul_cancel₀ _ hden']
          _ = (r : ℂ) + Complex.I * ((τ * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hre := congrArg Complex.re hwd
      have him := congrArg Complex.im hwd
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.add_re, Complex.I_re, zero_mul, add_zero] at hre
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.add_im, Complex.I_im, one_mul, zero_add] at him
      have hpoly : d ^ 2 * ((Mb τ z).im - τ * ((Mb τ z).re ^ 2 + (Mb τ z).im ^ 2)) = 0 := by
        calc
          d ^ 2 * ((Mb τ z).im - τ * ((Mb τ z).re ^ 2 + (Mb τ z).im ^ 2))
              = d * ((Mb τ z).im * d) - τ * (((Mb τ z).re * d) ^ 2 + ((Mb τ z).im * d) ^ 2) := by
                ring
          _ = d * (τ * r ^ 2) - τ * (r ^ 2 + (τ * r ^ 2) ^ 2) := by rw [hre, him]
          _ = (1 + τ ^ 2 * r ^ 2) * (τ * r ^ 2) - τ * (r ^ 2 + (τ * r ^ 2) ^ 2) := by dsimp [d]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 2 (hd_ne_zero_of_pos hd_pos))
  · rintro ⟨hne, heq⟩
    have hden : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := by
      intro h0
      apply hne
      have hIτ : Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hτc
      apply mul_left_cancel₀ hIτ
      calc
        Complex.I * (τ : ℂ) * w = -1 := by linear_combination h0
        _ = Complex.I * Complex.I := by rw [← Complex.I_sq]; ring
        _ = Complex.I * (τ : ℂ) * (Complex.I / (τ : ℂ)) := by
              rw [mul_assoc, mul_div_cancel₀ _ hτc]
    let den : ℂ := 1 + Complex.I * (τ : ℂ) * w
    let z : ℂ := w / den
    have hns : 0 < Complex.normSq den := Complex.normSq_pos.mpr hden
    have hmul_conj : z * (Complex.normSq den : ℂ) = w * starRingEnd ℂ den := by
      dsimp [z]
      rw [div_mul_eq_mul_div, ← Complex.mul_conj den, mul_comm den _, ← mul_assoc,
        mul_div_cancel_right₀ _ (show den ≠ 0 from hden)]
    have him_eq : z.im * Complex.normSq den = 0 := by
      have h1 := congrArg Complex.im hmul_conj
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
        Complex.conj_re, Complex.conj_im, den, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        one_mul, Complex.add_im, Complex.one_im, zero_add] at h1
      nlinarith [heq]
    have hz : z ∈ Rset := by
      dsimp [Rset]
      exact (mul_eq_zero.mp him_eq).resolve_right hns.ne'
    refine ⟨z, hz, ?_⟩
    dsimp [Mb]
    have h1z : 1 - Complex.I * (τ : ℂ) * z ≠ 0 := one_sub_I_mul_tau_mul_ne_zero τ hz
    have hden_eq : 1 - Complex.I * (τ : ℂ) * z = 1 / den := by
      dsimp [z, den]
      have hden' : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := hden
      field_simp [hden']
      ring
    rw [hden_eq, div_div_eq_mul_div, div_one]
    dsimp [z]
    rw [div_mul_cancel₀ _ hden]
where
  hd_ne_zero_of_pos {d : ℝ} (hd : 0 < d) : d ≠ 0 := hd.ne'

lemma norm_le_of_mem_Mb_image_Rset {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : w ∈ Mb τ '' Rset) :
    ‖w‖ ≤ 1 / τ := by
  obtain ⟨_, heq⟩ := (mem_Mb_image_Rset_iff hτ w).mp hw
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have him : w.im ≤ ‖w‖ := (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
  have hτn : τ * ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hτ]
    nlinarith

lemma Ib_subset_closedBall : Ib ⊆ Metric.closedBall (0 : ℂ) 3 := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw.1]
    ring
  have hle : ‖w‖ ^ 2 ≤ 3 ^ 2 := by
    rw [hsq, ← sq_abs]
    nlinarith [hw.2, abs_nonneg w.re]
  nlinarith [norm_nonneg w]

lemma sigmaClosed_Ib : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Ib = ⋃ k, K k := by
  refine ⟨fun _ => Ib, fun _ => ?_, (Set.iUnion_const Ib).symm⟩
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re.abs continuous_const)

lemma sigmaClosed_Rset : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Rset = ⋃ k, K k :=
  ⟨fun _ => Rset, fun _ => isClosed_eq Complex.continuous_im continuous_const,
    (Set.iUnion_const Rset).symm⟩

lemma sigmaClosed_Jr : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Jr = ⋃ k, K k := by
  let K : ℕ → Set ℂ := fun k => {w | w.im = 0 ∧ 3 + 1 / ((k : ℝ) + 1) ≤ |w.re|}
  refine ⟨K, fun k => ?_, ?_⟩
  · exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re.abs)
  · ext w
    simp only [Jr, K, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨him, hgt⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      exact ⟨k, him, by linarith⟩
    · rintro ⟨k, him, hle⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨him, by linarith⟩

lemma continuousOn_Mb (τ : ℝ) : ContinuousOn (Mb τ) Rset := by
  refine continuousOn_id.div ?_ fun w hw => one_sub_I_mul_tau_mul_ne_zero τ hw
  exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id))

lemma isCompact_Ib : IsCompact Ib := by
  have heq : Ib = (fun x : ℝ => (x : ℂ)) '' Icc (-3 : ℝ) 3 := by
    ext w
    simp only [Ib, mem_setOf_eq, mem_image, mem_Icc]
    constructor
    · rintro ⟨him, hle⟩
      exact ⟨w.re, abs_le.mp hle, Complex.ext rfl him.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, abs_le.mpr hx⟩
  rw [heq]
  exact isCompact_Icc.image Complex.continuous_ofReal

lemma sigmaClosed_Mb_Ib (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Ib = ⋃ k, K k := by
  have hsub : Ib ⊆ Rset := fun _ hw => hw.1
  have hcomp : IsCompact (Mb τ '' Ib) :=
    isCompact_Ib.image_of_continuousOn ((continuousOn_Mb τ).mono hsub)
  exact ⟨fun _ => Mb τ '' Ib, fun _ => hcomp.isClosed, (Set.iUnion_const _).symm⟩

lemma sigmaClosed_Mb_Jr (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Jr = ⋃ k, K k := by
  let Jk : ℕ → Set ℝ := fun k =>
    Icc (3 + 1 / ((k : ℝ) + 1)) ((k : ℝ) + 4) ∪
      Icc (-((k : ℝ) + 4)) (-(3 + 1 / ((k : ℝ) + 1)))
  let K : ℕ → Set ℂ := fun k => Mb τ '' ((fun x : ℝ => (x : ℂ)) '' Jk k)
  refine ⟨K, fun k => ?_, ?_⟩
  · have hcomp_real : IsCompact (Jk k) := isCompact_Icc.union isCompact_Icc
    have hcomp_c : IsCompact ((fun x : ℝ => (x : ℂ)) '' Jk k) :=
      hcomp_real.image Complex.continuous_ofReal
    have hsub : (fun x : ℝ => (x : ℂ)) '' Jk k ⊆ Rset := by
      rintro w ⟨x, _, rfl⟩
      rfl
    exact (hcomp_c.image_of_continuousOn ((continuousOn_Mb τ).mono hsub)).isClosed
  · have hJr_eq : Jr = ⋃ k : ℕ, (fun x : ℝ => (x : ℂ)) '' Jk k := by
      ext w
      simp only [Jr, Jk, mem_setOf_eq, mem_iUnion, mem_image, mem_union, mem_Icc]
      constructor
      · rintro ⟨him, hgt⟩
        obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        obtain ⟨k₂, hk₂⟩ := exists_nat_ge |w.re|
        let k := max k₁ k₂
        have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by
          gcongr
          exact_mod_cast le_max_left k₁ k₂
        have h3 : 3 + 1 / ((k : ℝ) + 1) ≤ |w.re| := by linarith
        have h4 : |w.re| ≤ (k : ℝ) + 4 := by
          have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
          linarith
        refine ⟨k, w.re, ?_, Complex.ext rfl him.symm⟩
        rcases le_total 0 w.re with hnn | hnp
        · left
          rw [abs_of_nonneg hnn] at h3 h4
          exact ⟨h3, h4⟩
        · right
          rw [abs_of_nonpos hnp] at h3 h4
          exact ⟨by linarith, by linarith⟩
      · rintro ⟨k, x, hx, rfl⟩
        refine ⟨rfl, ?_⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        rcases hx with ⟨hlo, _⟩ | ⟨_, hhi⟩
        · have hx0 : 0 ≤ x := by linarith
          rw [Complex.ofReal_re, abs_of_nonneg hx0]
          linarith
        · have hx0 : x ≤ 0 := by linarith
          rw [Complex.ofReal_re, abs_of_nonpos hx0]
          linarith
    rw [hJr_eq, Set.image_iUnion]

lemma sigmaClosed_Mb_Rset (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Rset = ⋃ k, K k := by
  obtain ⟨K₁, hK₁, hU₁⟩ := sigmaClosed_Mb_Ib τ
  obtain ⟨K₂, hK₂, hU₂⟩ := sigmaClosed_Mb_Jr τ
  refine ⟨fun k => K₁ k ∪ K₂ k, fun k => (hK₁ k).union (hK₂ k), ?_⟩
  rw [Mb_image_Rset_eq_union, hU₁, hU₂]
  ext w
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, Or.inl hk⟩
    · exact ⟨k, Or.inr hk⟩
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, hk⟩

end SetsAndMobius

section SigmaClosedMeasurability

private lemma sum_range_ite_le (k M : ℕ) (hk : k ≤ M) :
    ∑ m ∈ Finset.range M, (if m + 1 ≤ k then (1 : ℝ) else 0) = (k : ℝ) := by
  induction M generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have h1 : (if M + 1 ≤ M + 1 then (1 : ℝ) else 0) = 1 := if_pos le_rfl
      have h2 : ∑ m ∈ Finset.range M, (if m + 1 ≤ M + 1 then (1 : ℝ) else 0) =
          ∑ m ∈ Finset.range M, (if m + 1 ≤ M then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have ha : m + 1 ≤ M + 1 := by omega
        have hb : m + 1 ≤ M := by omega
        simp [ha, hb]
      rw [h1, h2, ih M le_rfl]
      push_cast
      ring
    · have hkM : k ≤ M := by omega
      have h1 : (if M + 1 ≤ k then (1 : ℝ) else 0) = 0 := if_neg (by omega)
      rw [h1, add_zero, ih k hkM]

private lemma exists_disjoint_rat_Icc_of_finset (t : Finset ℝ) :
    ∃ F : Finset (ℚ × ℚ), F.card = t.card ∧ (∀ ab ∈ F, ab.1 ≤ ab.2) ∧
      (F : Set (ℚ × ℚ)).PairwiseDisjoint (fun ab => Icc (ab.1 : ℝ) (ab.2 : ℝ)) ∧
      ∀ ab ∈ F, ∃ x ∈ t, x ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) := by
  by_cases hle1 : t.card ≤ 1
  · rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, rfl, by simp, by simp, by simp⟩
    · have hcard1 : t.card = 1 := le_antisymm hle1 (Finset.card_pos.mpr hne)
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_one_lt x)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_one x)
      refine ⟨{(a, b)}, by simp, ?_, by simp, ?_⟩
      · intro ab hab
        rw [Finset.mem_singleton] at hab
        subst hab
        exact_mod_cast (ha2.trans hb1).le
      · intro ab hab
        rw [Finset.mem_singleton] at hab
        subst hab
        exact ⟨x, Finset.mem_singleton_self x, ha2.le, hb1.le⟩
  · have h1lt : 1 < t.card := Nat.lt_of_not_ge hle1
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp h1lt
    let P : Finset (ℝ × ℝ) := t.offDiag
    have hP : P.Nonempty := ⟨(x₀, y₀), Finset.mem_offDiag.mpr ⟨hx₀, hy₀, hxy₀⟩⟩
    let d : ℝ := P.inf' hP (fun p => |p.1 - p.2|)
    have hd_pos : 0 < d := (Finset.lt_inf'_iff hP).mpr fun p hp =>
      abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
    let δ : ℝ := d / 3
    have hδ_pos : 0 < δ := by positivity
    let aq : ℝ → ℚ := fun x => Classical.choose (exists_rat_btwn (sub_lt_self x hδ_pos))
    let bq : ℝ → ℚ := fun x => Classical.choose (exists_rat_btwn (lt_add_of_pos_right x hδ_pos))
    have haq : ∀ x, x - δ < (aq x : ℝ) ∧ (aq x : ℝ) < x := fun x =>
      Classical.choose_spec (exists_rat_btwn (sub_lt_self x hδ_pos))
    have hbq : ∀ x, x < (bq x : ℝ) ∧ (bq x : ℝ) < x + δ := fun x =>
      Classical.choose_spec (exists_rat_btwn (lt_add_of_pos_right x hδ_pos))
    let iv : ℝ → ℚ × ℚ := fun x => (aq x, bq x)
    have hiv_disj : ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
        Disjoint (Icc ((iv x).1 : ℝ) ((iv x).2 : ℝ)) (Icc ((iv y).1 : ℝ) ((iv y).2 : ℝ)) := by
      intro x hx y hy hxy
      have hd_le : 3 * δ ≤ |x - y| := by
        have hmem : (x, y) ∈ P := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
        have hinf := Finset.inf'_le (fun p : ℝ × ℝ => |p.1 - p.2|) hmem
        dsimp [δ, d]
        linarith
      rw [Set.disjoint_left]
      intro z hzx hzy
      have hzx1 : x - δ < z := (haq x).1.trans_le hzx.1
      have hzx2 : z < x + δ := hzx.2.trans_lt (hbq x).2
      have hzy1 : y - δ < z := (haq y).1.trans_le hzy.1
      have hzy2 : z < y + δ := hzy.2.trans_lt (hbq y).2
      have h1 : |x - z| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : |z - y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have htri : |x - y| ≤ |x - z| + |z - y| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x - z) (z - y)
      linarith
    have hiv_inj : Set.InjOn iv (t : Set ℝ) := by
      intro x hx y hy heq
      by_contra hne
      have hdisj := hiv_disj x hx y hy hne
      have hx_mem : x ∈ Icc ((iv x).1 : ℝ) ((iv x).2 : ℝ) := ⟨(haq x).2.le, (hbq x).1.le⟩
      have hy_mem : x ∈ Icc ((iv y).1 : ℝ) ((iv y).2 : ℝ) := by rw [← heq]; exact hx_mem
      exact Set.disjoint_left.mp hdisj hx_mem hy_mem
    refine ⟨t.image iv, Finset.card_image_of_injOn hiv_inj, ?_, ?_, ?_⟩
    · intro ab hab
      rw [Finset.mem_image] at hab
      obtain ⟨x, _, rfl⟩ := hab
      exact_mod_cast ((haq x).2.trans (hbq x).1).le
    · intro ab₁ hab₁ ab₂ hab₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hab₁ hab₂
      obtain ⟨x, hx, rfl⟩ := hab₁
      obtain ⟨y, hy, rfl⟩ := hab₂
      have hxy : x ≠ y := fun h => hne (by rw [h])
      exact hiv_disj x hx y hy hxy
    · intro ab hab
      rw [Finset.mem_image] at hab
      obtain ⟨x, hx, rfl⟩ := hab
      exact ⟨x, hx, (haq x).2.le, (hbq x).1.le⟩

open Classical in
lemma stronglyMeasurable_ncard_indicator_of_sigmaClosed
    {U : Set ℝ} (hU : MeasurableSet U)
    {M : ℕ} {g : ℝ × ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    {S : Set ℂ} (hS : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ S = ⋃ k, K k)
    (hfin : ∀ θ ∈ U, ∀ h : ℝ, {x : ℝ | g (θ, h) x ∈ S}.Finite)
    (hle : ∀ θ ∈ U, ∀ h : ℝ, {x : ℝ | g (θ, h) x ∈ S}.ncard ≤ M) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      if p.1 ∈ U then (({x : ℝ | g p x ∈ S}).ncard : ℝ) else 0) := by
  classical
  obtain ⟨K, hK_closed, hS_eq⟩ := hS
  let hitK : ℕ → ℚ → ℚ → Set (ℝ × ℝ) := fun k a b =>
    {p | ∃ x ∈ Icc (a : ℝ) (b : ℝ), g p x ∈ K k}
  have hitK_closed : ∀ k a b, IsClosed (hitK k a b) := by
    intro k a b
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p₀ hp₀
    have hsub : ({p₀} : Set (ℝ × ℝ)) ×ˢ Icc (a : ℝ) (b : ℝ) ⊆
        (Function.uncurry g ⁻¹' K k)ᶜ := by
      rintro ⟨p, x⟩ ⟨hp, hx⟩ hmem
      rw [mem_singleton_iff] at hp
      subst hp
      exact hp₀ ⟨x, hx, hmem⟩
    have hopen : IsOpen (Function.uncurry g ⁻¹' K k)ᶜ :=
      ((hK_closed k).preimage hg).isOpen_compl
    obtain ⟨u, v, huo, _, hpu, hIv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
    refine mem_nhds_iff.mpr ⟨u, ?_, huo, hpu rfl⟩
    intro p hp ⟨x, hx, hgx⟩
    exact huv (Set.mk_mem_prod hp (hIv hx)) hgx
  let hit : ℚ → ℚ → Set (ℝ × ℝ) := fun a b =>
    {p | ∃ x ∈ Icc (a : ℝ) (b : ℝ), g p x ∈ S}
  have hit_meas : ∀ a b, MeasurableSet (hit a b) := by
    intro a b
    have heq : hit a b = ⋃ k : ℕ, hitK k a b := by
      ext p
      simp only [hit, hitK, hS_eq, mem_setOf_eq, mem_iUnion]
      exact ⟨fun ⟨x, hx, k, hxk⟩ => ⟨k, x, hx, hxk⟩, fun ⟨k, x, hx, hxk⟩ => ⟨x, hx, k, hxk⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k => (hitK_closed k a b).measurableSet
  let goodF : ℕ → Finset (ℚ × ℚ) → Prop := fun m F =>
    F.card = m ∧ (∀ ab ∈ F, ab.1 ≤ ab.2) ∧
      (F : Set (ℚ × ℚ)).PairwiseDisjoint (fun ab => Icc (ab.1 : ℝ) (ab.2 : ℝ))
  let B : ℕ → Set (ℝ × ℝ) := fun m =>
    {p | p.1 ∈ U} ∩ ⋃ (F : Finset (ℚ × ℚ)) (_ : goodF m F), ⋂ ab ∈ F, hit ab.1 ab.2
  have hB_meas : ∀ m, MeasurableSet (B m) := by
    intro m
    refine (hU.preimage measurable_fst).inter ?_
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    exact Finset.measurableSet_biInter F fun ab _ => hit_meas ab.1 ab.2
  have hB_iff : ∀ m, ∀ p : ℝ × ℝ, p.1 ∈ U → 1 ≤ m →
      (p ∈ B m ↔ m ≤ ({x : ℝ | g p x ∈ S}).ncard) := by
    intro m p hpU hm
    let A : Set ℝ := {x : ℝ | g p x ∈ S}
    have hA_fin : A.Finite := hfin p.1 hpU p.2
    constructor
    · intro hpB
      simp only [B, mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_iInter] at hpB
      obtain ⟨_, F, ⟨hcard, _, hdisj⟩, hhit⟩ := hpB
      let ψ : ℚ × ℚ → ℝ := fun ab =>
        if h : p ∈ hit ab.1 ab.2 then Classical.choose h else 0
      have hψ_mem : ∀ ab ∈ (F : Set (ℚ × ℚ)), ψ ab ∈ A := by
        intro ab hab
        have hp_hit : p ∈ hit ab.1 ab.2 := hhit ab hab
        dsimp [ψ]
        rw [dif_pos hp_hit]
        exact (Classical.choose_spec hp_hit).2
      have hψ_inj : Set.InjOn ψ (F : Set (ℚ × ℚ)) := by
        intro ab₁ hab₁ ab₂ hab₂ heq
        by_contra hne
        have hp₁ : p ∈ hit ab₁.1 ab₁.2 := hhit ab₁ hab₁
        have hp₂ : p ∈ hit ab₂.1 ab₂.2 := hhit ab₂ hab₂
        have hx₁ : ψ ab₁ ∈ Icc (ab₁.1 : ℝ) (ab₁.2 : ℝ) := by
          dsimp [ψ]; rw [dif_pos hp₁]; exact (Classical.choose_spec hp₁).1
        have hx₂ : ψ ab₂ ∈ Icc (ab₂.1 : ℝ) (ab₂.2 : ℝ) := by
          dsimp [ψ]; rw [dif_pos hp₂]; exact (Classical.choose_spec hp₂).1
        rw [← heq] at hx₂
        exact Set.disjoint_left.mp (hdisj hab₁ hab₂ hne) hx₁ hx₂
      have hle_nc : (F : Set (ℚ × ℚ)).ncard ≤ A.ncard :=
        Set.ncard_le_ncard_of_injOn ψ hψ_mem hψ_inj hA_fin
      rwa [Set.ncard_coe_finset, hcard] at hle_nc
    · intro hm_le
      have hm_le_card : m ≤ hA_fin.toFinset.card := by
        rwa [← Set.ncard_coe_finset, hA_fin.coe_toFinset]
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hm_le_card
      obtain ⟨F, hF_card, hF_le, hF_disj, hF_hit⟩ := exists_disjoint_rat_Icc_of_finset t
      refine ⟨hpU, mem_iUnion.mpr ⟨F, mem_iUnion.mpr ⟨⟨hF_card.trans ht_card, hF_le, hF_disj⟩, ?_⟩⟩⟩
      refine mem_iInter₂.mpr fun ab hab => ?_
      obtain ⟨x, hxt, hx_Icc⟩ := hF_hit ab hab
      have hxA : x ∈ A := by
        have := ht_sub hxt
        rwa [Set.Finite.mem_toFinset] at this
      exact ⟨x, hx_Icc, hxA⟩
  have heq_sum : (fun p : ℝ × ℝ => if p.1 ∈ U then (({x : ℝ | g p x ∈ S}).ncard : ℝ) else 0) =
      fun p : ℝ × ℝ => ∑ m ∈ Finset.range M, (B (m + 1)).indicator (fun _ => (1 : ℝ)) p := by
    ext p
    by_cases hpU : p.1 ∈ U
    · rw [if_pos hpU]
      have hkM : ({x : ℝ | g p x ∈ S}).ncard ≤ M := hle p.1 hpU p.2
      have hsum : ∑ m ∈ Finset.range M, (B (m + 1)).indicator (fun _ => (1 : ℝ)) p =
          ∑ m ∈ Finset.range M, (if m + 1 ≤ ({x : ℝ | g p x ∈ S}).ncard then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmem : p ∈ B (m + 1)
        · have hle_m := (hB_iff (m + 1) p hpU (by omega)).mp hmem
          rw [indicator_of_mem hmem, if_pos hle_m]
        · have hnot : ¬ (m + 1 ≤ ({x : ℝ | g p x ∈ S}).ncard) :=
            fun h => hmem ((hB_iff (m + 1) p hpU (by omega)).mpr h)
          rw [indicator_of_notMem hmem, if_neg hnot]
      rw [hsum, sum_range_ite_le _ M hkM]
    · rw [if_neg hpU]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      have hnot : p ∉ B (m + 1) := fun h => hpU h.1
      exact indicator_of_notMem hnot _
  rw [heq_sum]
  refine Finset.stronglyMeasurable_fun_sum _ fun m _ => ?_
  exact (measurable_const.indicator (hB_meas (m + 1))).stronglyMeasurable

end SigmaClosedMeasurability

section PolynomialRootsAndBounds

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

noncomputable def Q_rot (Q : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  Q.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I)))

noncomputable def uPoly (q : ℂ[X]) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (q.coeff k).re * X ^ k

noncomputable def vPoly (q : ℂ[X]) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (q.coeff k).im * X ^ k

lemma eval_Q_rot (Q : ℂ[X]) (θ h x : ℝ) :
    (Q_rot Q θ h).eval (x : ℂ) = Q.eval (linePt θ h x) := by
  simp [Q_rot, linePt, Polynomial.eval_comp]

lemma Q_rot_natDegree_and_coeff {Q : ℂ[X]} {n : ℕ} (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    (θ h : ℝ) :
    (Q_rot Q θ h).natDegree = n ∧
      (Q_rot Q θ h).coeff n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let b : ℂ := a * ((h : ℂ) * Complex.I)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hlin_eq : C a * (X + C ((h : ℂ) * Complex.I)) = C a * X + C b := by
    rw [mul_add, ← C_mul]
  have hlin_deg : (C a * (X + C ((h : ℂ) * Complex.I))).natDegree = 1 := by
    rw [hlin_eq, natDegree_linear ha]
  have hlin_lc : (C a * (X + C ((h : ℂ) * Complex.I))).leadingCoeff = a := by
    rw [hlin_eq, leadingCoeff_linear ha]
  have hdeg : (Q_rot Q θ h).natDegree = n := by
    rw [Q_rot, natDegree_comp, hQ_deg, hlin_deg, mul_one]
  refine ⟨hdeg, ?_⟩
  conv_lhs => rw [← hdeg, coeff_natDegree]
  have hlc : (Q_rot Q θ h).leadingCoeff = a ^ n := by
    rw [Q_rot, leadingCoeff_comp (hlin_deg ▸ one_ne_zero), hQ_monic.leadingCoeff, one_mul,
      hlin_lc, hQ_deg]
  rw [hlc]
  dsimp [a]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma uPoly_eval {q : ℂ[X]} {n : ℕ} (hq : q.natDegree = n) (x : ℝ) :
    (uPoly q n).eval x = (q.eval (x : ℂ)).re := by
  have hsum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hq]
  conv_rhs => rw [hsum]
  simp only [uPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, re_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma vPoly_eval {q : ℂ[X]} {n : ℕ} (hq : q.natDegree = n) (x : ℝ) :
    (vPoly q n).eval x = (q.eval (x : ℂ)).im := by
  have hsum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hq]
  conv_rhs => rw [hsum]
  simp only [vPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, im_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma uPoly_coeff (q : ℂ[X]) (n k : ℕ) :
    (uPoly q n).coeff k = if k < n + 1 then (q.coeff k).re else 0 := by
  simp [uPoly, finsetSum_coeff]

lemma vPoly_coeff (q : ℂ[X]) (n k : ℕ) :
    (vPoly q n).coeff k = if k < n + 1 then (q.coeff k).im else 0 := by
  simp [vPoly, finsetSum_coeff]

lemma uPoly_natDegree_le (q : ℂ[X]) (n : ℕ) : (uPoly q n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [uPoly_coeff, if_neg (by omega)]

lemma vPoly_natDegree_le (q : ℂ[X]) (n : ℕ) : (vPoly q n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [vPoly_coeff, if_neg (by omega)]

private lemma sq_coeff_two_mul {p : ℝ[X]} {n : ℕ} (hdeg : p.natDegree ≤ n) :
    (p ^ 2).coeff (2 * n) = p.coeff n ^ 2 := by
  rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (n, n)]
  · ring
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hlt : n < i ∨ n < j := by
      by_cases hi : n < i
      · exact Or.inl hi
      · refine Or.inr ?_
        by_contra hj
        exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with hi | hj
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj), mul_zero]
  · intro hmem
    exfalso
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    omega

lemma N_Rset_finite_and_le {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n) {θ : ℝ} (hθ : θ ∈ U_theta n) (h : ℝ) :
    {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.Finite ∧
      {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.ncard ≤ n := by
  obtain ⟨hq_deg, hq_coeff⟩ := Q_rot_natDegree_and_coeff hQ_monic hQ_deg θ h
  let v := vPoly (Q_rot Q θ h) n
  have hv_deg : v.natDegree ≤ n := vPoly_natDegree_le _ _
  have hv_coeff_n : v.coeff n = Real.sin ((n : ℝ) * θ) := by
    rw [vPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_im]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hv_coeff_n
    exact hθ.2 hv_coeff_n.symm
  have hsub : {x : ℝ | Q.eval (linePt θ h x) ∈ Rset} ⊆ (v.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hv_ne]
    show v.eval x = 0
    rw [vPoly_eval hq_deg x, eval_Q_rot]
    exact hx
  have hfin : {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.Finite :=
    v.roots.toFinset.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  calc
    {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.ncard
        ≤ (v.roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub v.roots.toFinset.finite_toSet
    _ = v.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ v.roots.card := Multiset.toFinset_card_le _
    _ ≤ v.natDegree := Polynomial.card_roots' v
    _ ≤ n := hv_deg

lemma N_Mb_Rset_finite_and_le {τ : ℝ} (hτ : 0 < τ) {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n) (θ h : ℝ) :
    {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.Finite ∧
      {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.ncard ≤ 2 * n := by
  obtain ⟨hq_deg, hq_coeff⟩ := Q_rot_natDegree_and_coeff hQ_monic hQ_deg θ h
  let u := uPoly (Q_rot Q θ h) n
  let v := vPoly (Q_rot Q θ h) n
  let P : ℝ[X] := v - C τ * (u ^ 2 + v ^ 2)
  have hu_deg : u.natDegree ≤ n := uPoly_natDegree_le _ _
  have hv_deg : v.natDegree ≤ n := vPoly_natDegree_le _ _
  have hu_coeff_n : u.coeff n = Real.cos ((n : ℝ) * θ) := by
    rw [uPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_re]
  have hv_coeff_n : v.coeff n = Real.sin ((n : ℝ) * θ) := by
    rw [vPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_im]
  have hv_coeff_2n : v.coeff (2 * n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hu2_coeff_2n : (u ^ 2).coeff (2 * n) = Real.cos ((n : ℝ) * θ) ^ 2 := by
    rw [sq_coeff_two_mul hu_deg, hu_coeff_n]
  have hv2_coeff_2n : (v ^ 2).coeff (2 * n) = Real.sin ((n : ℝ) * θ) ^ 2 := by
    rw [sq_coeff_two_mul hv_deg, hv_coeff_n]
  have hP_coeff_2n : P.coeff (2 * n) = -τ := by
    simp only [P, coeff_sub, coeff_C_mul, coeff_add]
    rw [hv_coeff_2n, hu2_coeff_2n, hv2_coeff_2n, Real.cos_sq_add_sin_sq]
    ring
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hP_coeff_2n
    linarith
  have hP_deg : P.natDegree ≤ 2 * n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hv_k : v.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hu2_deg : (u ^ 2).natDegree ≤ 2 * n := by
      calc
        (u ^ 2).natDegree ≤ 2 * u.natDegree := natDegree_pow_le
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hu_deg
    have hv2_deg : (v ^ 2).natDegree ≤ 2 * n := by
      calc
        (v ^ 2).natDegree ≤ 2 * v.natDegree := natDegree_pow_le
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hv_deg
    have hu2_k : (u ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hv2_k : (v ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [P, hv_k, hu2_k, hv2_k]
  have hsub : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset} ⊆ (P.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    have hmem := (mem_Mb_image_Rset_iff hτ _).mp hx
    show P.eval x = 0
    simp only [P, eval_sub, eval_C, eval_mul, eval_add, eval_pow]
    rw [uPoly_eval hq_deg x, vPoly_eval hq_deg x, eval_Q_rot]
    exact hmem.2
  have hfin : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.Finite :=
    P.roots.toFinset.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  calc
    {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.ncard
        ≤ (P.roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub P.roots.toFinset.finite_toSet
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 * n := hP_deg
lemma N_eq_zero_of_subset_closedBall {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    {R : ℝ} (hR : 0 ≤ R) {S : Set ℂ} (hS : S ⊆ Metric.closedBall (0 : ℂ) R)
    {θ h : ℝ} (hh : max 1 (∑ k ∈ Finset.range n, ‖Q.coeff k‖ + R + 1) ≤ |h|) :
    ({x : ℝ | Q.eval (linePt θ h x) ∈ S}).ncard = 0 := by
  set M_Q : ℝ := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hempty : {x : ℝ | Q.eval (linePt θ h x) ∈ S} = ∅ := by
    ext x
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro hxS
    have hball := hS hxS
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    let z := linePt θ h x
    have hz_ge : max 1 (M_Q + R + 1) ≤ ‖z‖ := hh.trans (linePt_norm_ge_abs_h θ h x)
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz_ge
    have hz_gt : M_Q + R < ‖z‖ := by linarith [(le_max_right _ _).trans hz_ge]
    have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
      have h0 := congrArg (Polynomial.eval z) hQ_monic.as_sum
      simpa [hQ_deg, Polynomial.eval_finsetSum] using h0
    have hle : ‖z‖ ^ n ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by
      calc
        ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
        _ = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by
              rw [hsum, add_sub_cancel_right]
        _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
        _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
              gcongr; exact norm_sum_le _ _
        _ = ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, norm_pow]
    have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k ≤ M_Q * ‖z‖ ^ (n - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkn) (norm_nonneg _)
    have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have h1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
    have hpos : 0 < ‖z‖ ^ (n - 1) := by positivity
    nlinarith
  rw [hempty, Set.ncard_empty]
end PolynomialRootsAndBounds

section CroftonLinearity

noncomputable def D_fn (g : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h

def DIntegrable (n : ℕ) (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ θ ∈ U_theta n, Integrable (g θ)) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, g θ h) (Ioo (0 : ℝ) Real.pi)

lemma DIntegrable.add {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    DIntegrable n (fun θ h => f θ h + g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).add (hg.1 θ hθ), ?_⟩
  have hae : (fun θ => ∫ h : ℝ, f θ h + g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) + (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_add (hf.1 θ hθ) (hg.1 θ hθ)
  exact (hf.2.add hg.2).congr_fun_ae hae.symm

lemma DIntegrable.sub {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    DIntegrable n (fun θ h => f θ h - g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).sub (hg.1 θ hθ), ?_⟩
  have hae : (fun θ => ∫ h : ℝ, f θ h - g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) - (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_sub (hf.1 θ hθ) (hg.1 θ hθ)
  exact (hf.2.sub hg.2).congr_fun_ae hae.symm

lemma D_fn_add {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    D_fn (fun θ h => f θ h + g θ h) = D_fn f + D_fn g := by
  dsimp [D_fn]
  have hae : (fun θ => ∫ h : ℝ, f θ h + g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) + (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_add (hf.1 θ hθ) (hg.1 θ hθ)
  rw [integral_congr_ae hae, integral_add hf.2 hg.2]
  ring

lemma D_fn_sub {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    D_fn (fun θ h => f θ h - g θ h) = D_fn f - D_fn g := by
  dsimp [D_fn]
  have hae : (fun θ => ∫ h : ℝ, f θ h - g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) - (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_sub (hf.1 θ hθ) (hg.1 θ hθ)
  rw [integral_congr_ae hae, integral_sub hf.2 hg.2]
  ring

lemma D_fn_congr_ae {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ θ ∈ U_theta n, f θ =ᵐ[volume] g θ) :
    D_fn f = D_fn g := by
  dsimp [D_fn]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_U_theta hn] with θ hθ
  exact integral_congr_ae (hfg θ hθ)

open Classical in
lemma dIntegrable_of_bound_support_meas {n : ℕ} (hn : 0 < n) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) {g : ℝ → ℝ → ℝ}
    (hmeas : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 ∈ U_theta n then g p.1 p.2 else 0))
    (hbdd : ∀ θ ∈ U_theta n, ∀ h : ℝ, ‖g θ h‖ ≤ C)
    (hsupp : ∀ θ ∈ U_theta n, ∀ h : ℝ, H < |h| → g θ h = 0) :
    DIntegrable n g := by
  classical
  let Φ : ℝ × ℝ → ℝ := fun p => if p.1 ∈ U_theta n then g p.1 p.2 else 0
  let bd : ℝ → ℝ := (Icc (-H) H).indicator (fun _ => C)
  have hbd_int : Integrable bd := by
    have hci : IntegrableOn (fun _ : ℝ => C) (Icc (-H) H) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    exact hci.integrable_indicator measurableSet_Icc
  have hslice_int : ∀ θ ∈ U_theta n, Integrable (g θ) := by
    intro θ hθ
    have hsm : StronglyMeasurable (g θ) := by
      have heq : g θ = fun h => Φ (θ, h) := by
        ext h; dsimp [Φ]; rw [if_pos hθ]
      rw [heq]
      exact hmeas.comp_measurable measurable_prodMk_left
    refine hbd_int.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun h => ?_)
    by_cases hmem : h ∈ Icc (-H) H
    · dsimp [bd]
      rw [indicator_of_mem hmem]
      exact hbdd θ hθ h
    · have hgt : H < |h| := by
        by_contra hle
        push Not at hle
        exact hmem (abs_le.mp hle)
      dsimp [bd]
      rw [indicator_of_notMem hmem, hsupp θ hθ h hgt, abs_zero]
  refine ⟨hslice_int, ?_⟩
  have houter_sm : StronglyMeasurable (fun θ => ∫ h : ℝ, Φ (θ, h)) :=
    hmeas.integral_prod_right'
  have houter_ae : (fun θ => ∫ h : ℝ, g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => ∫ h : ℝ, Φ (θ, h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    congr 1
    ext h
    dsimp [Φ]
    rw [if_pos hθ]
  have houter_aesm : AEStronglyMeasurable (fun θ => ∫ h : ℝ, g θ h)
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    houter_sm.aestronglyMeasurable.congr houter_ae.symm
  let B : ℝ := ∫ h : ℝ, bd h
  have houter_bd : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      ‖∫ h : ℝ, g θ h‖ ≤ B := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    refine norm_integral_le_of_norm_le hbd_int (Eventually.of_forall fun h => ?_)
    by_cases hmem : h ∈ Icc (-H) H
    · dsimp [bd]
      rw [indicator_of_mem hmem]
      exact hbdd θ hθ h
    · have hgt : H < |h| := by
        by_contra hle
        push Not at hle
        exact hmem (abs_le.mp hle)
      dsimp [bd]
      rw [indicator_of_notMem hmem, hsupp θ hθ h hgt, abs_zero]
  have hIoo_lt : volume (Ioo (0 : ℝ) Real.pi) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact ⟨houter_aesm, HasFiniteIntegral.restrict_of_bounded B hIoo_lt houter_bd⟩
end CroftonLinearity

private lemma lemniscateLength_affine_eq {q : ℂ[X]} {ω u c : ℂ}
    (hω : ‖ω‖ = 1) (hu : ‖u‖ = 1) :
    Erdos114.lemniscateLength q =
      Erdos114.lemniscateLength (C ω * q.comp (C u * X + C c)) := by
  set p : ℂ[X] := C ω * q.comp (C u * X + C c)
  set f : ℂ → ℂ := fun z => u * z + c
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp only [f, Complex.dist_eq]
    have hsub : u * x + c - (u * y + c) = u * (x - y) := by ring
    rw [hsub, norm_mul, hu, one_mul]
  have hf_img : f '' Erdos114.lemniscate p = Erdos114.lemniscate q := by
    ext w
    simp only [Set.mem_image, Erdos114.lemniscate, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hev : p.eval z = ω * q.eval (f z) := by
        simp [p, f, eval_mul, eval_comp, eval_add, eval_C, eval_X]
      rw [hev, norm_mul, hω, one_mul] at hz
      exact hz
    · intro hw
      refine ⟨u⁻¹ * (w - c), ?_, ?_⟩
      · have hfz : f (u⁻¹ * (w - c)) = w := by
          simp only [f]
          field_simp [hu0]
          ring
        have hev : p.eval (u⁻¹ * (w - c)) = ω * q.eval w := by
          have : p.eval (u⁻¹ * (w - c)) = ω * q.eval (f (u⁻¹ * (w - c))) := by
            simp [p, f, eval_mul, eval_comp, eval_add, eval_C, eval_X]
          rw [this, hfz]
        rw [hev, norm_mul, hω, one_mul]
        exact hw
      · simp only [f]
        field_simp [hu0]
        ring
  unfold Erdos114.lemniscateLength
  rw [← hf_img, hf_iso.hausdorffMeasure_image (Or.inl zero_le_one)]
end ReusedFromH2

section ExtendedRegularBranches

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

lemma regular_Icc_grid_branches_analytic {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ) {u v : ℝ}
    (huv : u ≤ v)
    (hreg : ∀ θ ∈ Icc u v, Complex.exp ((θ : ℂ) * Complex.I) ∉ Lemma4Core.critVals (Lemma4Core.monicPoly n a)) :
    ∃ (Ms : ℕ) (γs : Fin Ms → Fin n → ℝ → ℂ) (γs' : Fin Ms → Fin n → ℝ → ℂ)
      (δs : Fin Ms → ℝ),
      0 < Ms ∧
      (∀ k : Fin Ms, 0 < δs k) ∧
      (∀ k : Fin Ms, ∀ j : Fin n,
        ∀ t ∈ Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1)),
          HasDerivAt (γs k j) (γs' k j t) t ∧
          (Lemma4Core.monicPoly n a).eval (γs k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
          ‖γs' k j t‖ = ‖(Lemma4Core.monicPoly n a).derivative.eval (γs k j t)‖⁻¹) ∧
      (∀ k : Fin Ms, ∀ j : Fin n, ContinuousOn (γs' k j)
        (Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1)))) ∧
      (∀ k : Fin Ms, ∀ j : Fin n, AnalyticOnNhd ℝ (γs' k j)
        (Ioo (Lemma4Core.gridPt u v Ms k.1 - δs k) (Lemma4Core.gridPt u v Ms (k.1 + 1) + δs k))) ∧
      (∀ k : Fin Ms, ∀ t ∈ Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1)),
        Function.Injective (fun j => γs k j t)) ∧
      ∫ θ in u..v, Lemma4Core.circleIntegrand (Lemma4Core.monicPoly n a) θ =
        ∑ k : Fin Ms, ∑ j : Fin n,
          ∫ t in (Lemma4Core.gridPt u v Ms k.1)..(Lemma4Core.gridPt u v Ms (k.1 + 1)), ‖γs' k j t‖ := by
  obtain ⟨B⟩ : Nonempty ((θ : Icc u v) → Lemma4Core.RegularBranchBall n a θ.1) :=
    ⟨fun θ => Classical.choice (Lemma4Core.exists_regularBranchBall hn a θ.1 (hreg θ.1 θ.2))⟩
  have hcov : Icc u v ⊆ ⋃ θ : Icc u v, Metric.ball θ.1 ((B θ).δ / 2) := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (B ⟨t, ht⟩).hδ_pos)⟩
  obtain ⟨sf, hsf_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : Icc u v => Metric.ball θ.1 ((B θ).δ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hsf_ne : sf.Nonempty := by
    have hmem := hsf_cov (left_mem_Icc.mpr huv)
    simp only [mem_iUnion] at hmem; rcases hmem with ⟨θ, hθ, _⟩; exact ⟨θ, hθ⟩
  let δmin := sf.inf' hsf_ne (fun θ => (B θ).δ / 2)
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hsf_ne).mpr fun θ _ => half_pos (B θ).hδ_pos
  obtain ⟨Ms, hMs_gt⟩ := exists_nat_gt ((v - u) / δmin + 1)
  have hMs_pos : 0 < Ms := by
    have : (0 : ℝ) < (v - u) / δmin + 1 := by
      have := div_nonneg (sub_nonneg.mpr huv) (le_of_lt hδmin_pos); linarith
    exact Nat.cast_pos.mp (this.trans hMs_gt)
  have hstep_lt : (v - u) / (Ms : ℝ) < δmin := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMs_pos)]
    have h1 : (v - u) / δmin < (Ms : ℝ) := by linarith
    have := (div_lt_iff₀ hδmin_pos).mp h1
    linarith
  have hpick : ∀ k : Fin Ms, ∃ θ ∈ sf,
      Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1)) ⊆ Metric.ball θ.1 (B θ).δ := by
    intro k
    have hcell_sub := Lemma4Core.gridPt_Icc_subset huv hMs_pos k.isLt
    have hle := Lemma4Core.gridPt_mono huv Ms (Nat.le_succ k.1)
    have hmem := hsf_cov (hcell_sub (left_mem_Icc.mpr hle))
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨θ, hθs, ht0_ball⟩
    refine ⟨θ, hθs, fun t ht => ?_⟩
    have hdt0 : dist t (Lemma4Core.gridPt u v Ms k.1) < δmin := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hlen := Lemma4Core.gridPt_sub_succ u v Ms k.1
      linarith [ht.2, hstep_lt]
    have hdmin_le : δmin ≤ (B θ).δ / 2 := Finset.inf'_le _ hθs
    have htri := dist_triangle t (Lemma4Core.gridPt u v Ms k.1) θ.1
    rw [Metric.mem_ball] at ht0_ball ⊢
    linarith
  choose θk hθk_mem hθk_ball using hpick
  let γs : Fin Ms → Fin n → ℝ → ℂ := fun k j t =>
    (B (θk k)).g j a (Complex.exp ((t : ℂ) * Complex.I))
  let γs' : Fin Ms → Fin n → ℝ → ℂ := fun k j t =>
    ((Lemma4Core.monicPoly n a).derivative.eval (γs k j t))⁻¹ * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
  let δs : Fin Ms → ℝ := fun k =>
    min (Lemma4Core.gridPt u v Ms k.1 - ((θk k).1 - (B (θk k)).δ))
        (((θk k).1 + (B (θk k)).δ) - Lemma4Core.gridPt u v Ms (k.1 + 1)) / 2
  have hδs_pos : ∀ k : Fin Ms, 0 < δs k := by
    intro k
    have hle := Lemma4Core.gridPt_mono huv Ms (Nat.le_succ k.1)
    have hlo_b := Metric.mem_ball.mp (hθk_ball k (left_mem_Icc.mpr hle))
    have hhi_b := Metric.mem_ball.mp (hθk_ball k (right_mem_Icc.mpr hle))
    rw [Real.dist_eq, abs_lt] at hlo_b hhi_b
    dsimp [δs]
    have h1 : 0 < Lemma4Core.gridPt u v Ms k.1 - ((θk k).1 - (B (θk k)).δ) := by linarith
    have h2 : 0 < ((θk k).1 + (B (θk k)).δ) - Lemma4Core.gridPt u v Ms (k.1 + 1) := by linarith
    exact half_pos (lt_min h1 h2)
  have hIoo_ball : ∀ k : Fin Ms,
      Ioo (Lemma4Core.gridPt u v Ms k.1 - δs k) (Lemma4Core.gridPt u v Ms (k.1 + 1) + δs k) ⊆
        Metric.ball (θk k).1 (B (θk k)).δ := by
    intro k t ht
    have h1 : δs k ≤ (Lemma4Core.gridPt u v Ms k.1 - ((θk k).1 - (B (θk k)).δ)) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δs k ≤ (((θk k).1 + (B (θk k)).δ) - Lemma4Core.gridPt u v Ms (k.1 + 1)) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hδp := hδs_pos k
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hγs_der : ∀ k : Fin Ms, ∀ j : Fin n,
      ∀ t ∈ Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1)),
        HasDerivAt (γs k j) (γs' k j t) t ∧
        (Lemma4Core.monicPoly n a).eval (γs k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
        ‖γs' k j t‖ = ‖(Lemma4Core.monicPoly n a).derivative.eval (γs k j t)‖⁻¹ := by
    intro k j t ht
    have ht_b := hθk_ball k ht
    have hexp : HasDerivAt (fun τ : ℝ => Complex.exp ((τ : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
    refine ⟨((B (θk k)).hder j a (B (θk k)).ha₀_U t ht_b).comp t hexp,
      (B (θk k)).hev j a (B (θk k)).ha₀_U t ht_b, ?_⟩
    simp only [γs', norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hγs'_cont : ∀ k : Fin Ms, ∀ j : Fin n, ContinuousOn (γs' k j)
      (Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1))) := by
    intro k j
    have hcont_g : ContinuousOn (γs k j) (Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1))) :=
      ((B (θk k)).hcont j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨(B (θk k)).ha₀_U, hθk_ball k ht⟩
    have h1 := (Lemma4Core.monicPoly n a).derivative.continuous.comp_continuousOn hcont_g
    have h2 := h1.inv₀ fun t ht => (B (θk k)).hdne j a (B (θk k)).ha₀_U t (hθk_ball k ht)
    have h3 : ContinuousOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
        (Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1))) :=
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const).continuousOn
    exact h2.mul h3
  have hγs'_an : ∀ k : Fin Ms, ∀ j : Fin n, AnalyticOnNhd ℝ (γs' k j)
      (Ioo (Lemma4Core.gridPt u v Ms k.1 - δs k) (Lemma4Core.gridPt u v Ms (k.1 + 1) + δs k)) := by
    intro k j t₀ ht₀
    have ht₀_b : t₀ ∈ Metric.ball (θk k).1 (B (θk k)).δ := hIoo_ball k ht₀
    let P := Lemma4Core.monicPoly n a
    let z₀ := γs k j t₀
    have hdne₀ : P.derivative.eval z₀ ≠ 0 := (B (θk k)).hdne j a (B (θk k)).ha₀_U t₀ ht₀_b
    have hcont_ball : ContinuousOn (γs k j) (Metric.ball (θk k).1 (B (θk k)).δ) :=
      ((B (θk k)).hcont j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨(B (θk k)).ha₀_U, ht⟩
    have hcont_at : ContinuousAt (γs k j) t₀ :=
      (hcont_ball t₀ ht₀_b).continuousAt (Metric.isOpen_ball.mem_nhds ht₀_b)
    have ha_P : AnalyticAt ℂ (fun w => P.eval w) z₀ :=
      AnalyticOnNhd.eval_polynomial P z₀ trivial
    have hder_ne : deriv (fun w => P.eval w) z₀ ≠ 0 := by
      rwa [Polynomial.deriv]
    let g_loc := ha_P.hasStrictDerivAt.localInverse (fun w => P.eval w) (deriv (fun w => P.eval w) z₀) z₀ hder_ne
    have hg_an_c : AnalyticAt ℂ g_loc (Complex.exp ((t₀ : ℂ) * Complex.I)) := by
      have h1 := ha_P.analyticAt_localInverse hder_ne
      rwa [(B (θk k)).hev j a (B (θk k)).ha₀_U t₀ ht₀_b] at h1
    have hexp_an : AnalyticAt ℝ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) t₀ :=
      (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp ((Complex.ofRealCLM.analyticAt t₀).mul analyticAt_const)
    have hcomp_an : AnalyticAt ℝ (fun t : ℝ => g_loc (Complex.exp ((t : ℂ) * Complex.I))) t₀ :=
      (hg_an_c.restrictScalars (𝕜 := ℝ)).comp_of_eq hexp_an rfl
    have hev_eq : (fun t : ℝ => g_loc (Complex.exp ((t : ℂ) * Complex.I))) =ᶠ[𝓝 t₀] γs k j := by
      have hev_w : ∀ᶠ w in 𝓝 z₀, g_loc (P.eval w) = w :=
        ha_P.hasStrictDerivAt.eventually_left_inverse hder_ne
      have hev_t1 : ∀ᶠ t in 𝓝 t₀, g_loc (P.eval (γs k j t)) = γs k j t := hcont_at.eventually hev_w
      have hev_t2 : ∀ᶠ t in 𝓝 t₀, t ∈ Metric.ball (θk k).1 (B (θk k)).δ :=
        Metric.isOpen_ball.mem_nhds ht₀_b
      filter_upwards [hev_t1, hev_t2] with t ht1 ht2
      rw [← ht1, (B (θk k)).hev j a (B (θk k)).ha₀_U t ht2]
    have hγ_an : AnalyticAt ℝ (γs k j) t₀ := hcomp_an.congr hev_eq
    have ha_Pd : AnalyticAt ℝ (fun w => P.derivative.eval w) z₀ :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P.derivative z₀ trivial).restrictScalars (𝕜 := ℝ)
    have ha_comp : AnalyticAt ℝ (fun t => P.derivative.eval (γs k j t)) t₀ := ha_Pd.comp_of_eq hγ_an rfl
    have ha_inv : AnalyticAt ℝ (fun t => (P.derivative.eval (γs k j t))⁻¹) t₀ := ha_comp.inv hdne₀
    exact ha_inv.mul (hexp_an.mul analyticAt_const)
  obtain ⟨hci_cont, _⟩ := Lemma4Core.regular_Icc_continuous_and_reg hn B hsf_cov
  have hci_cont_a : ContinuousOn (fun t : ℝ => Lemma4Core.circleIntegrand (Lemma4Core.monicPoly n a) t) (Icc u v) :=
    Lemma4Core.continuousOn_snd_of_prod (f := fun a' t => Lemma4Core.circleIntegrand (Lemma4Core.monicPoly n a') t)
      (mem_iInter₂.mpr fun θ _ => (B θ).ha₀_U) hci_cont
  refine ⟨Ms, γs, γs', δs, hMs_pos, hδs_pos, hγs_der, hγs'_cont, hγs'_an,
    fun k t ht => (B (θk k)).hinj a (B (θk k)).ha₀_U t (hθk_ball k ht), ?_⟩
  have hgrid := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => Lemma4Core.circleIntegrand (Lemma4Core.monicPoly n a) t)
    (a := Lemma4Core.gridPt u v Ms) (n := Ms) fun k hk => by
      have hsub_u : uIcc (Lemma4Core.gridPt u v Ms k) (Lemma4Core.gridPt u v Ms (k + 1)) ⊆ Icc u v := by
        rw [uIcc_of_le (Lemma4Core.gridPt_mono huv Ms (Nat.le_succ k))]
        exact Lemma4Core.gridPt_Icc_subset huv hMs_pos hk
      exact (hci_cont_a.mono hsub_u).intervalIntegrable
  rw [Lemma4Core.gridPt_zero, Lemma4Core.gridPt_end u v hMs_pos] at hgrid
  rw [← hgrid, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle := Lemma4Core.gridPt_mono huv Ms (Nat.le_succ k.1)
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hle] at ht
    unfold Lemma4Core.circleIntegrand
    rw [(B (θk k)).hroots a (B (θk k)).ha₀_U t (hθk_ball k ht), Multiset.map_map]
    change ∑ j : Fin n, ‖(Lemma4Core.monicPoly n a).derivative.eval (γs k j t)‖⁻¹ = ∑ j : Fin n, ‖γs' k j t‖
    exact Finset.sum_congr rfl fun j _ => (hγs_der k j t ht).2.2.symm
  · intro j _
    have hsub_u : uIcc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1)) ⊆
        Icc (Lemma4Core.gridPt u v Ms k.1) (Lemma4Core.gridPt u v Ms (k.1 + 1)) := by rw [uIcc_of_le hle]
    exact ((hγs'_cont k j).norm.mono hsub_u).intervalIntegrable

lemma roots_of_monic_eq_image {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) {w : ℂ}
    {γ : Fin n → ℂ} (hinj : Function.Injective γ) (hev : ∀ j : Fin n, P.eval (γ j) = w)
    {z : ℂ} (hz : P.eval z = w) : ∃ j : Fin n, z = γ j := by
  let q := P - C w
  have hq_deg : q.natDegree = n := by rw [Polynomial.natDegree_sub_C, hPd]
  have hq_mon : q.Monic := hPm.sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
    rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; exact_mod_cast hn
  let S : Finset ℂ := Finset.univ.image γ
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : S ⊆ q.roots.toFinset := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨j, _, rfl⟩ := hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_mon.ne_zero]
    simp [q, hev j]
  have hcard_le : q.roots.toFinset.card ≤ n := by
    calc q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ = n := hq_deg
  have hS_eq : S = q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by linarith)
  have hz_mem : z ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_mon.ne_zero]
    simp [q, hz]
  rw [← hS_eq, Finset.mem_image] at hz_mem
  obtain ⟨j, _, hjeq⟩ := hz_mem
  exact ⟨j, hjeq.symm⟩

end ExtendedRegularBranches

section LemniscateCrofton

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology

lemma integral_ncard_finite_zeros_Ioo {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hcont' : ContinuousOn f' (Icc a b))
    (hfin_z : ({r ∈ Ioo a b | f' r = 0}).Finite) :
    Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| ∧
      ∀ h : ℝ, {r ∈ Ioo a b | f r = h}.Finite := by
  obtain ⟨hint_ioc, heq_ioc, hfin_ioc⟩ :=
    ElemIntHelpers.integral_ncard_finite_zeros ({r ∈ Ioo a b | f' r = 0}).ncard hab hcont hf'
      hcont' hfin_z le_rfl
  have hae : (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) =ᵐ[volume]
      fun h : ℝ => (({r ∈ Ioc a b | f r = h}).ncard : ℝ) := by
    have hsub : {h : ℝ | (({r ∈ Ioo a b | f r = h}).ncard : ℝ) ≠
        (({r ∈ Ioc a b | f r = h}).ncard : ℝ)} ⊆ {f b} := by
      intro h hne
      by_contra hnot
      have heq : {r ∈ Ioo a b | f r = h} = {r ∈ Ioc a b | f r = h} := by
        ext r; simp only [mem_setOf_eq, mem_Ioo, mem_Ioc]; constructor
        · rintro ⟨⟨h1, h2⟩, hfr⟩; exact ⟨⟨h1, h2.le⟩, hfr⟩
        · rintro ⟨⟨h1, h2⟩, hfr⟩
          refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hfr⟩
          rintro rfl; exact hnot (Set.mem_singleton_iff.mpr hfr.symm)
      exact hne (by rw [heq])
    exact eventuallyEq_iff_exists_mem.mpr
      ⟨({f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), fun h hh => by
        by_contra hne; exact hh (hsub hne)⟩
  refine ⟨hint_ioc.congr hae.symm, (integral_congr_ae hae).trans heq_ioc, fun h => ?_⟩
  exact (hfin_ioc h).subset fun r hr => ⟨⟨hr.1.1, hr.1.2.le⟩, hr.2⟩

lemma lemniscate_line_finite_and_le {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (θ h : ℝ) :
    {x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}.Finite ∧
      {x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}.ncard ≤ 2 * n := by
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let L : ℂ[X] := C e * X + C (e * ((h : ℂ) * Complex.I))
  have hL_deg : L.natDegree = 1 := natDegree_linear he_ne
  have hL_lc : L.leadingCoeff = e := leadingCoeff_linear he_ne
  let Q : ℂ[X] := C (e⁻¹ ^ n) * P.comp L
  have hQ_comp_deg : (P.comp L).natDegree = n := by
    rw [natDegree_comp, hPd, hL_deg, mul_one]
  have hQ_comp_lc : (P.comp L).leadingCoeff = e ^ n := by
    rw [leadingCoeff_comp (hL_deg ▸ one_ne_zero), hPm.leadingCoeff, one_mul, hPd, hL_lc]
  have heinv_ne : e⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero he_ne)
  have hQ_deg : Q.natDegree = n := by
    rw [natDegree_C_mul heinv_ne, hQ_comp_deg]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, hQ_comp_lc, ← mul_pow,
      inv_mul_cancel₀ he_ne, one_pow]
  have hQ_eval : ∀ x : ℝ, ‖Q.eval (x : ℂ)‖ = ‖P.eval (linePt θ h x)‖ := by
    intro x
    have hLx : L.eval (x : ℂ) = linePt θ h x := by
      simp [L, linePt, e]; ring
    simp only [Q, eval_mul, eval_C, eval_comp, hLx, norm_mul, norm_pow, norm_inv, he_norm,
      inv_one, one_pow, one_mul]
  obtain ⟨F, hF_card, hF_sub⟩ := Lemma4Core.lemniscate_inter_im_subset_finset hn hQ_monic hQ_deg 0
  have hmem : ∀ x ∈ {x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}, (x : ℂ) ∈ (F : Set ℂ) := by
    intro x hx
    apply hF_sub
    refine ⟨?_, Complex.ofReal_im x⟩
    change ‖Q.eval (x : ℂ)‖ = 1
    rw [hQ_eval x]
    exact hx
  have hfin : {x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}.Finite :=
    Set.Finite.of_finite_image (F.finite_toSet.subset (by rintro _ ⟨x, hx, rfl⟩; exact hmem x hx))
      (Complex.ofReal_injective.injOn)
  refine ⟨hfin, ?_⟩
  have hnc := Set.ncard_le_ncard_of_injOn (fun x : ℝ => (x : ℂ)) hmem
    (fun a _ b _ hab => Complex.ofReal_injective hab) F.finite_toSet
  rw [Set.ncard_coe_finset] at hnc
  exact hnc.trans hF_card

lemma lemniscate_subset_closedBall {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    Erdos114.lemniscate P ⊆ Metric.closedBall (0 : ℂ) (max 1 (∑ k ∈ Finset.range n, ‖P.coeff k‖ + 2)) := by
  set M_P : ℝ := ∑ k ∈ Finset.range n, ‖P.coeff k‖
  set R_P : ℝ := max 1 (M_P + 2)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hgt.le
  have hz_gt : M_P + 1 < ‖z‖ := by linarith [(le_max_right (1 : ℝ) (M_P + 2)).trans_lt hgt]
  have hsum : P.eval z = z ^ n + ∑ k ∈ Finset.range n, P.coeff k * z ^ k := by
    have h0 := congrArg (Polynomial.eval z) hPm.as_sum
    simpa [hPd, Polynomial.eval_finsetSum] using h0
  have hle : ‖z‖ ^ n ≤ ‖P.eval z‖ + ∑ k ∈ Finset.range n, ‖P.coeff k‖ * ‖z‖ ^ k := by
    calc ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
      _ = ‖P.eval z - ∑ k ∈ Finset.range n, P.coeff k * z ^ k‖ := by
            rw [hsum, add_sub_cancel_right]
      _ ≤ ‖P.eval z‖ + ‖∑ k ∈ Finset.range n, P.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖P.eval z‖ + ∑ k ∈ Finset.range n, ‖P.coeff k * z ^ k‖ := by gcongr; exact norm_sum_le _ _
      _ = ‖P.eval z‖ + ∑ k ∈ Finset.range n, ‖P.coeff k‖ * ‖z‖ ^ k := by
            congr 1; refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
  have hterm : ∑ k ∈ Finset.range n, ‖P.coeff k‖ * ‖z‖ ^ k ≤ M_P * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkn) (norm_nonneg _)
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hp1 : ‖P.eval z‖ = 1 := hz
  have h1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpos : 0 < ‖z‖ ^ (n - 1) := by positivity
  nlinarith

lemma lemniscate_line_integrable {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let R_P : ℝ := max 1 (∑ k ∈ Finset.range n, ‖P.coeff k‖ + 2)
    let g_dom : ℝ → ℝ := (Icc (-R_P) R_P).indicator (fun _ => (2 * n : ℝ))
    Integrable g_dom ∧
    (∀ θ ∈ Ioo (0 : ℝ) Real.pi, ∀ h : ℝ,
      (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ) ≤ g_dom h) ∧
    (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      Integrable (fun h : ℝ => (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ))) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ))
      (Ioo (0 : ℝ) Real.pi) := by
  intro R_P g_dom
  have hR_pos : 0 < R_P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_dom_int : Integrable g_dom := by
    have hci : IntegrableOn (fun _ : ℝ => (2 * n : ℝ)) (Icc (-R_P) R_P) :=
      integrableOn_const (C := (2 * n : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)
    exact hci.integrable_indicator measurableSet_Icc
  have hbound : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ∀ h : ℝ,
      (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ) ≤ g_dom h := by
    intro θ _ h
    by_cases hmem : h ∈ Icc (-R_P) R_P
    · dsimp [g_dom]; rw [Set.indicator_of_mem hmem]
      exact_mod_cast (lemniscate_line_finite_and_le hn hPm hPd θ h).2
    · dsimp [g_dom]; rw [Set.indicator_of_notMem hmem]
      have hgt : R_P < |h| := by
        by_contra hle; push Not at hle; exact hmem (abs_le.mp hle)
      have hemp : {x : ℝ | ‖P.eval (linePt θ h x)‖ = 1} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hx
        have hball := lemniscate_subset_closedBall hn hPm hPd hx
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        linarith [linePt_norm_ge_abs_h θ h x]
      rw [hemp, Set.ncard_empty, Nat.cast_zero]
  have hS_closed : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Erdos114.lemniscate P = ⋃ k, K k :=
    ⟨fun _ => Erdos114.lemniscate P,
      fun _ => isClosed_eq P.continuous.norm continuous_const,
      (Set.iUnion_const _).symm⟩
  have hcont : Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ => linePt p.1 p.2 x) :=
    continuous_linePt
  have hsm := stronglyMeasurable_ncard_indicator_of_sigmaClosed (U := Ioo (0 : ℝ) Real.pi)
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) Real.pi)) (M := 2 * n)
    hcont hS_closed (fun θ _ h => (lemniscate_line_finite_and_le hn hPm hPd θ h).1)
    (fun θ _ h => (lemniscate_line_finite_and_le hn hPm hPd θ h).2)
  let Φ : ℝ × ℝ → ℝ := fun p =>
    if p.1 ∈ Ioo (0 : ℝ) Real.pi then (({x : ℝ | linePt p.1 p.2 x ∈ Erdos114.lemniscate P}).ncard : ℝ) else 0
  have hsm_Φ : StronglyMeasurable Φ := by convert hsm
  have hslice : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      Integrable (fun h : ℝ => (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ)) := by
    intro θ hθ
    have hsm_θ : StronglyMeasurable (fun h : ℝ => (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ)) := by
      have heq : (fun h : ℝ => (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ)) =
          Φ ∘ Prod.mk θ := by
        ext h; dsimp [Φ]; rw [if_pos hθ]; rfl
      rw [heq]
      exact hsm_Φ.comp_measurable (measurable_const.prodMk measurable_id)
    refine hg_dom_int.mono' hsm_θ.aestronglyMeasurable (Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hbound θ hθ h
  refine ⟨hg_dom_int, hbound, hslice, ?_⟩
  have houter_sm : StronglyMeasurable (fun θ => ∫ h : ℝ, Φ (θ, h)) :=
    hsm_Φ.integral_prod_right' (ν := volume)
  have houter_ae : (fun θ => ∫ h : ℝ, (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => ∫ h : ℝ, Φ (θ, h) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    congr 1; ext h; dsimp [Φ]; rw [if_pos hθ]; rfl
  have houter_aesm : AEStronglyMeasurable
      (fun θ => ∫ h : ℝ, (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ))
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    houter_sm.aestronglyMeasurable.congr houter_ae.symm
  let B : ℝ := ∫ h : ℝ, g_dom h
  have houter_bd : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      ‖∫ h : ℝ, (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ)‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    refine norm_integral_le_of_norm_le hg_dom_int (Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hbound θ hθ h
  have hIoo_lt : volume (Ioo (0 : ℝ) Real.pi) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  exact ⟨houter_aesm, HasFiniteIntegral.restrict_of_bounded B hIoo_lt houter_bd⟩

lemma single_arc_crofton {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {γ γ' : ℝ → ℂ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b))
    (han' : AnalyticOnNhd ℝ γ' (Ioo (a - δ) (b + δ)))
    (hinj : InjOn γ (Ioo a b))
    (hlem : ∀ t ∈ Ioo a b, γ t ∈ Erdos114.lemniscate P)
    (θ : ℝ) :
    let f : ℝ → ℝ := fun t => (γ t * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let f' : ℝ → ℝ := fun t => (γ' t * Complex.exp (-(θ : ℂ) * Complex.I)).im
    (∀ h : ℝ, {t ∈ Ioo a b | f t = h}.Finite) ∧
    Integrable (fun h : ℝ => (({t ∈ Ioo a b | f t = h}).ncard : ℝ)) ∧
    ∫ h : ℝ, (({t ∈ Ioo a b | f t = h}).ncard : ℝ) = ∫ t in Ioo a b, |f' t| := by
  intro f f'
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hderiv t ht).mul_const _)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t := fun t ht =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hderiv t ht).mul_const _)
  have hf'_cont : ContinuousOn f' (Icc a b) :=
    Complex.continuous_im.continuousOn.comp (hcont'.mul continuousOn_const) (mapsTo_univ _ _)
  have hfin_z : ({t ∈ Ioo a b | f' t = 0}).Finite := by
    by_contra hinf
    have hinf' : Set.Infinite {t ∈ Ioo a b | f' t = 0} := hinf
    obtain ⟨t₀, ht₀_icc, ht₀_acc⟩ :=
      hinf'.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ hr => Ioo_subset_Icc_self hr.1)
    rw [accPt_iff_frequently_nhdsNE] at ht₀_acc
    have hfreq : ∃ᶠ t in 𝓝[≠] t₀, f' t = 0 := ht₀_acc.mono fun _ hr => hr.2
    have hU_an : AnalyticOnNhd ℝ f' (Ioo (a - δ) (b + δ)) := by
      intro t ht
      have h1 : AnalyticAt ℝ (fun s => γ' s * Complex.exp (-(θ : ℂ) * Complex.I)) t :=
        (han' t ht).mul analyticAt_const
      exact (Complex.imCLM.analyticAt _).comp h1
    have ht₀_U : t₀ ∈ Ioo (a - δ) (b + δ) := ⟨by linarith [ht₀_icc.1], by linarith [ht₀_icc.2]⟩
    have heq0 := hU_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo ht₀_U hfreq
    have hconst_im : ∀ t ∈ Ioo a b, f t = f ((a + b) / 2) := by
      intro t ht
      have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
      have h0 : ∀ s ∈ Icc a b, deriv f s = 0 := by
        intro s hs
        rw [(hf_deriv s hs).deriv]
        exact heq0 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hf_deriv s hs).differentiableAt)
        (fun s hs => by rw [h0 s hs, norm_zero]) hmid (Ioo_subset_Icc_self ht)
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
      exact hnorm
    let h₀ := f ((a + b) / 2)
    let x_fn : ℝ → ℝ := fun t => (γ t * Complex.exp (-(θ : ℂ) * Complex.I)).re
    have hline_eq : ∀ t ∈ Ioo a b, linePt θ h₀ (x_fn t) = γ t := by
      intro t ht
      have hrot : (x_fn t : ℂ) + (h₀ : ℂ) * Complex.I = γ t * Complex.exp (-(θ : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp [x_fn]
        · have h_eq : h₀ = (γ t * Complex.exp (-(θ : ℂ) * Complex.I)).im := (hconst_im t ht).symm
          simpa [Complex.mul_im] using h_eq
      dsimp [linePt]
      rw [hrot, mul_left_comm, ← Complex.exp_add]
      simp
    have hmem_fin : ∀ t ∈ Ioo a b, x_fn t ∈ {x : ℝ | ‖P.eval (linePt θ h₀ x)‖ = 1} := by
      intro t ht
      rw [mem_setOf_eq, hline_eq t ht]
      exact hlem t ht
    have hx_inj : InjOn x_fn (Ioo a b) := by
      intro t₁ ht₁ t₂ ht₂ heq
      apply hinj ht₁ ht₂
      rw [← hline_eq t₁ ht₁, ← hline_eq t₂ ht₂, heq]
    have hfin_line := (lemniscate_line_finite_and_le hn hPm hPd θ h₀).1
    have hinf_img : (x_fn '' Ioo a b).Infinite := (Set.Ioo_infinite hab).image hx_inj
    exact hinf_img (hfin_line.subset (by rintro _ ⟨t, ht, rfl⟩; exact hmem_fin t ht))
  obtain ⟨hint, heq, hfin_f⟩ :=
    integral_ncard_finite_zeros_Ioo hab.le hf_cont (fun t ht => hf_deriv t (Ioo_subset_Icc_self ht))
      hf'_cont hfin_z
  exact ⟨hfin_f, hint, heq⟩

theorem lemniscateLength_toReal_eq_crofton {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    (Erdos114.lemniscateLength P).toReal =
      (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ,
        (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ) := by
  let a : Fin n → ℂ := fun j => P.coeff (j : ℕ)
  have hP_eq : P = Lemma4Core.monicPoly n a := Lemma4Core.eq_monicPoly_of_monic hPm hPd
  obtain ⟨hci_int, hlen_eq⟩ := Lemma4Core.lemniscateLength_eq_ofReal_integral hn hPm hPd
  have hci_nn : ∀ θ, 0 ≤ Lemma4Core.circleIntegrand P θ := fun θ => by
    unfold Lemma4Core.circleIntegrand
    exact Multiset.sum_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _)
  have hlen_real : (Erdos114.lemniscateLength P).toReal =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), Lemma4Core.circleIntegrand P θ := by
    rw [hlen_eq, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Ioo fun θ _ => hci_nn θ
  have hB_fin := Lemma4Core.badAngles_finite hn hPm hPd (le_refl 0) (le_refl (2 * Real.pi))
  let B : Finset ℝ := hB_fin.toFinset
  have hB_sub : ∀ x ∈ B, x ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun x hx => (hB_fin.mem_toFinset.mp hx).1
  obtain ⟨m, c, hm, hc0, hcm, hinc, hdisjB, hunion⟩ :=
    Lemma4Core.partition_Ioo_diff_finset B.card 0 (2 * Real.pi) B rfl Real.two_pi_pos hB_sub
  have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
    intro i j hij hjm
    induction hij with
    | refl => exact le_rfl
    | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
  have hIoo_sub : ∀ s : Fin m, Ioo (c s.1) (c (s.1 + 1)) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro s θ hθ
    have hlo : 0 ≤ c s.1 := hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)
    have hhi : c (s.1 + 1) ≤ 2 * Real.pi := hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl
    exact ⟨lt_of_le_of_lt hlo hθ.1, lt_of_lt_of_le hθ.2 hhi⟩
  have hdisj_Ioo : Pairwise fun s₁ s₂ : Fin m =>
      Disjoint (Ioo (c s₁.1) (c (s₁.1 + 1))) (Ioo (c s₂.1) (c (s₂.1 + 1))) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    have hne' : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := hmono_c (s₁.1 + 1) s₂.1 (by omega) (by omega); linarith [h1.2, h2.1]
    · have := hmono_c (s₂.1 + 1) s₁.1 (by omega) (by omega); linarith [h2.2, h1.1]
  have hreg_Ioo : ∀ s : Fin m, ∀ θ ∈ Ioo (c s.1) (c (s.1 + 1)),
      Complex.exp ((θ : ℂ) * Complex.I) ∉ Lemma4Core.critVals P := by
    intro s θ hθ hcrit
    have hmemB : θ ∈ B := hB_fin.mem_toFinset.mpr ⟨hIoo_sub s hθ, hcrit⟩
    exact Set.disjoint_left.mp (hdisjB s.1 s.isLt) hθ (Finset.mem_coe.mpr hmemB)
  let uk : ℕ → Fin m → ℝ := fun k s => c s.1 + (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3)
  let vk : ℕ → Fin m → ℝ := fun k s => c (s.1 + 1) - (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3)
  have huk_lt : ∀ k s, uk k s < vk k s := by
    intro k s
    have hcd := hinc s.1 s.isLt
    have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) ≤ (c (s.1 + 1) - c s.1) / 3 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hcd)) (by norm_num) hk3
    dsimp only [uk, vk]; linarith
  have hJ_sub : ∀ k s, Icc (uk k s) (vk k s) ⊆ Ioo (c s.1) (c (s.1 + 1)) := by
    intro k s θ hθ
    have hstep : 0 < (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) :=
      div_pos (sub_pos.mpr (hinc s.1 s.isLt)) (by positivity)
    exact ⟨lt_of_lt_of_le (by dsimp only [uk]; linarith) hθ.1,
      lt_of_le_of_lt hθ.2 (by dsimp only [vk]; linarith)⟩
  have hJ_mono : ∀ s, Monotone (fun k : ℕ => Icc (uk k s) (vk k s)) := by
    intro s i j hij θ hθ
    have hle : (c (s.1 + 1) - c s.1) / ((j : ℝ) + 3) ≤ (c (s.1 + 1) - c s.1) / ((i : ℝ) + 3) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt (hinc s.1 s.isLt))) (by positivity) (by gcongr)
    exact ⟨(by dsimp only [uk]; linarith : uk j s ≤ uk i s).trans hθ.1,
      hθ.2.trans (by dsimp only [vk]; linarith : vk i s ≤ vk j s)⟩
  have hJ_union : ∀ s, (⋃ k : ℕ, Icc (uk k s) (vk k s)) = Ioo (c s.1) (c (s.1 + 1)) := by
    intro s
    ext θ; simp only [mem_iUnion, mem_Icc, mem_Ioo]; constructor
    · rintro ⟨k, hk⟩; exact hJ_sub k s hk
    · rintro ⟨h1, h2⟩
      let δ := min (θ - c s.1) (c (s.1 + 1) - θ)
      have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
      obtain ⟨k, hk⟩ := exists_nat_gt ((c (s.1 + 1) - c s.1) / δ)
      have hstep : (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hδ).mp hk; nlinarith
      exact ⟨k, by dsimp only [uk]; linarith [min_le_left (θ - c s.1) (c (s.1 + 1) - θ)],
        by dsimp only [vk]; linarith [min_le_right (θ - c s.1) (c (s.1 + 1) - θ)]⟩
  have hbranch_ks : ∀ k : ℕ, ∀ s : Fin m,
      ∃ (Ms : ℕ) (γs : Fin Ms → Fin n → ℝ → ℂ) (γs' : Fin Ms → Fin n → ℝ → ℂ) (δs : Fin Ms → ℝ),
        0 < Ms ∧ (∀ i, 0 < δs i) ∧
        (∀ i j, ∀ t ∈ Icc (Lemma4Core.gridPt (uk k s) (vk k s) Ms i.1) (Lemma4Core.gridPt (uk k s) (vk k s) Ms (i.1 + 1)),
          HasDerivAt (γs i j) (γs' i j t) t ∧
          P.eval (γs i j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
          ‖γs' i j t‖ = ‖P.derivative.eval (γs i j t)‖⁻¹) ∧
        (∀ i j, ContinuousOn (γs' i j)
          (Icc (Lemma4Core.gridPt (uk k s) (vk k s) Ms i.1) (Lemma4Core.gridPt (uk k s) (vk k s) Ms (i.1 + 1)))) ∧
        (∀ i j, AnalyticOnNhd ℝ (γs' i j)
          (Ioo (Lemma4Core.gridPt (uk k s) (vk k s) Ms i.1 - δs i)
               (Lemma4Core.gridPt (uk k s) (vk k s) Ms (i.1 + 1) + δs i))) ∧
        (∀ i, ∀ t ∈ Icc (Lemma4Core.gridPt (uk k s) (vk k s) Ms i.1) (Lemma4Core.gridPt (uk k s) (vk k s) Ms (i.1 + 1)),
          Function.Injective (fun j => γs i j t)) ∧
        ∫ θ in (uk k s)..(vk k s), Lemma4Core.circleIntegrand P θ =
          ∑ i : Fin Ms, ∑ j : Fin n,
            ∫ t in (Lemma4Core.gridPt (uk k s) (vk k s) Ms i.1)..(Lemma4Core.gridPt (uk k s) (vk k s) Ms (i.1 + 1)),
              ‖γs' i j t‖ := by
    intro k s
    have hreg_ks : ∀ θ ∈ Icc (uk k s) (vk k s),
        Complex.exp ((θ : ℂ) * Complex.I) ∉ Lemma4Core.critVals (Lemma4Core.monicPoly n a) := by
      intro θ hθ; rw [← hP_eq]; exact hreg_Ioo s θ (hJ_sub k s hθ)
    obtain ⟨Ms, γs, γs', δs, hMs, hδs, hder, hcont, han, hinj, hsum⟩ :=
      regular_Icc_grid_branches_analytic hn a (huk_lt k s).le hreg_ks
    rw [← hP_eq] at hder hsum
    exact ⟨Ms, γs, γs', δs, hMs, hδs, hder, hcont, han, hinj, hsum⟩
  choose Ms γs γs' δs hMs_pos hδs_pos hγs_der hγs'_cont hγs'_an hγs_inj hγs_sum using hbranch_ks
  let ι : ℕ → Type := fun k => (s : Fin m) × (Fin (Ms k s) × Fin n)
  let lo : ∀ k, ι k → ℝ := fun k idx => Lemma4Core.gridPt (uk k idx.1) (vk k idx.1) (Ms k idx.1) idx.2.1.1
  let hi : ∀ k, ι k → ℝ := fun k idx => Lemma4Core.gridPt (uk k idx.1) (vk k idx.1) (Ms k idx.1) (idx.2.1.1 + 1)
  let Γ : ∀ k, ι k → ℝ → ℂ := fun k idx => γs k idx.1 idx.2.1 idx.2.2
  let Γ' : ∀ k, ι k → ℝ → ℂ := fun k idx => γs' k idx.1 idx.2.1 idx.2.2
  let δidx : ∀ k, ι k → ℝ := fun k idx => δs k idx.1 idx.2.1
  have hlo_lt_hi : ∀ k (idx : ι k), lo k idx < hi k idx := by
    intro k idx
    rw [← sub_pos, show hi k idx - lo k idx = (vk k idx.1 - uk k idx.1) / (Ms k idx.1 : ℝ) from
      Lemma4Core.gridPt_sub_succ _ _ _ _]
    exact div_pos (sub_pos.mpr (huk_lt k idx.1)) (Nat.cast_pos.mpr (hMs_pos k idx.1))
  have hΓ_inj : ∀ k (idx₁ idx₂ : ι k),
      ∀ t₁ ∈ Ioo (lo k idx₁) (hi k idx₁), ∀ t₂ ∈ Ioo (lo k idx₂) (hi k idx₂),
      Γ k idx₁ t₁ = Γ k idx₂ t₂ → idx₁ = idx₂ ∧ t₁ = t₂ := by
    intro k ⟨s₁, i₁, j₁⟩ ⟨s₂, i₂, j₂⟩ t₁ ht₁ t₂ ht₂ heq
    have h1 := (hγs_der k s₁ i₁ j₁ t₁ (Ioo_subset_Icc_self ht₁)).2.1
    have h2 := (hγs_der k s₂ i₂ j₂ t₂ (Ioo_subset_Icc_self ht₂)).2.1
    have ht1_u : t₁ ∈ Ioo (uk k s₁) (vk k s₁) :=
      Lemma4Core.gridPt_Ioo_subset (huk_lt k s₁).le (hMs_pos k s₁) i₁.isLt ht₁
    have ht2_u : t₂ ∈ Ioo (uk k s₂) (vk k s₂) :=
      Lemma4Core.gridPt_Ioo_subset (huk_lt k s₂).le (hMs_pos k s₂) i₂.isLt ht₂
    have ht1_c : t₁ ∈ Ioo (c s₁.1) (c (s₁.1 + 1)) := hJ_sub k s₁ (Ioo_subset_Icc_self ht1_u)
    have ht2_c : t₂ ∈ Ioo (c s₂.1) (c (s₂.1 + 1)) := hJ_sub k s₂ (Ioo_subset_Icc_self ht2_u)
    dsimp [Γ] at heq; rw [heq] at h1
    have ht_eq : t₁ = t₂ := Lemma4Core.exp_mul_I_injOn_Ioo (hIoo_sub s₁ ht1_c) (hIoo_sub s₂ ht2_c) (h1.symm.trans h2)
    subst ht_eq
    have hs_eq : s₁ = s₂ := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj_Ioo hne) ht1_c ht2_c
    subst hs_eq
    have hi_eq : i₁ = i₂ := by
      ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Lemma4Core.gridPt_mono (huk_lt k s₁).le (Ms k s₁) (show i₁.1 + 1 ≤ i₂.1 by omega)
        linarith [ht₁.2, ht₂.1]
      · have := Lemma4Core.gridPt_mono (huk_lt k s₁).le (Ms k s₁) (show i₂.1 + 1 ≤ i₁.1 by omega)
        linarith [ht₂.2, ht₁.1]
    subst hi_eq
    have hj_eq : j₁ = j₂ := hγs_inj k s₁ i₁ t₁ (Ioo_subset_Icc_self ht₁) heq
    subst hj_eq
    exact ⟨rfl, rfl⟩
  let S_k : ℕ → Set ℂ := fun k => ⋃ idx : ι k, Γ k idx '' Ioo (lo k idx) (hi k idx)
  let E_k : ℕ → Set ℂ := fun k => ⋃ idx : ι k, {Γ k idx (lo k idx), Γ k idx (hi k idx)}
  let A_k : ℕ → Set ℂ := fun k => Lemma4Core.arcSet P (⋃ s : Fin m, Icc (uk k s) (vk k s))
  have hS_sub_A : ∀ k, S_k k ⊆ A_k k := by
    intro k z hz
    rcases mem_iUnion.mp hz with ⟨idx, t, ht, rfl⟩
    have ht_u := Lemma4Core.gridPt_Icc_subset (huk_lt k idx.1).le (hMs_pos k idx.1) idx.2.1.isLt
      (Ioo_subset_Icc_self ht)
    exact ⟨t, mem_iUnion.mpr ⟨idx.1, ht_u⟩, (hγs_der k idx.1 idx.2.1 idx.2.2 t (Ioo_subset_Icc_self ht)).2.1⟩
  have hA_sub_SE : ∀ k, A_k k ⊆ S_k k ∪ E_k k := by
    intro k z ⟨t, ht, htz⟩
    rcases mem_iUnion.mp ht with ⟨s, hts⟩
    rw [Lemma4Core.Icc_eq_biUnion_grid (huk_lt k s).le (hMs_pos k s)] at hts
    rcases mem_iUnion₂.mp hts with ⟨i_nat, hi_mem, hti⟩
    rw [Finset.mem_range] at hi_mem
    let i : Fin (Ms k s) := ⟨i_nat, hi_mem⟩
    obtain ⟨j, hj⟩ := roots_of_monic_eq_image hn hPm hPd
      (hγs_inj k s i t hti) (fun j => (hγs_der k s i j t hti).2.1) htz
    let idx : ι k := ⟨s, i, j⟩
    have hz_eq : z = Γ k idx t := hj
    rcases eq_or_lt_of_le hti.1 with h_lo | h1
    · right; refine mem_iUnion.mpr ⟨idx, Or.inl ?_⟩; rw [hz_eq]; dsimp [Γ, lo]; rw [h_lo]
    · rcases eq_or_lt_of_le hti.2 with h_hi | h2
      · right; refine mem_iUnion.mpr ⟨idx, Or.inr ?_⟩; rw [hz_eq]; dsimp [Γ, hi]; rw [h_hi]; rfl
      · left; exact mem_iUnion.mpr ⟨idx, t, ⟨h1, h2⟩, hz_eq.symm⟩
  have hE_fin : ∀ k, (E_k k).Finite := fun k =>
    Set.finite_iUnion fun idx => (Set.finite_singleton _).insert _
  let E_all : Set ℂ := {z : ℂ | P.eval z = 1} ∪ Lemma4Core.arcSet P (B : Set ℝ) ∪ ⋃ k : ℕ, E_k k
  have hE_all_count : E_all.Countable := by
    have h1 : ({z : ℂ | P.eval z = 1}).Finite :=
      Lemma4Core.finite_preimage_eval hn hPm hPd (Set.finite_singleton 1)
    have h2 : (Lemma4Core.arcSet P (B : Set ℝ)).Finite := by
      have hsub : Lemma4Core.arcSet P (B : Set ℝ) ⊆
          {z | P.eval z ∈ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' (B : Set ℝ)} := by
        rintro z ⟨t, ht, htz⟩; exact ⟨t, ht, htz.symm⟩
      exact (Lemma4Core.finite_preimage_eval hn hPm hPd (B.finite_toSet.image _)).subset hsub
    exact (h1.countable.union h2.countable).union (Set.countable_iUnion fun k => (hE_fin k).countable)
  have hlem_sub_union : Erdos114.lemniscate P \ E_all ⊆ ⋃ k : ℕ, A_k k := by
    intro z ⟨hz_lem, hz_notE⟩
    have hz_ne1 : P.eval z ≠ 1 := fun h => hz_notE (Or.inl (Or.inl h))
    have harg := Complex.norm_mul_exp_arg_mul_I (P.eval z)
    change ‖P.eval z‖ = 1 at hz_lem
    rw [hz_lem, Complex.ofReal_one, one_mul] at harg
    have harg_ne0 : Complex.arg (P.eval z) ≠ 0 := by
      intro h0; rw [h0] at harg; simp at harg; exact hz_ne1 harg.symm
    obtain ⟨t, ht_Ioo, ht_ev⟩ : ∃ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
        P.eval z = Complex.exp ((t : ℂ) * Complex.I) := by
      by_cases hpos : 0 < Complex.arg (P.eval z)
      · exact ⟨Complex.arg (P.eval z), ⟨hpos, by linarith [Complex.arg_le_pi (P.eval z), Real.pi_pos]⟩, harg.symm⟩
      · have hneg : Complex.arg (P.eval z) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) harg_ne0
        refine ⟨Complex.arg (P.eval z) + 2 * Real.pi,
          ⟨by linarith [Complex.neg_pi_lt_arg (P.eval z), Real.pi_pos], by linarith⟩, ?_⟩
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one, harg]
    have ht_notB : t ∉ (B : Set ℝ) := fun htB => hz_notE (Or.inl (Or.inr ⟨t, htB, ht_ev⟩))
    have ht_diff : t ∈ Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ) := ⟨ht_Ioo, ht_notB⟩
    rw [hunion] at ht_diff
    rcases mem_iUnion₂.mp ht_diff with ⟨s_nat, hs_mem, hts⟩
    rw [Finset.mem_range] at hs_mem
    let s : Fin m := ⟨s_nat, hs_mem⟩
    rw [← hJ_union s] at hts
    rcases mem_iUnion.mp hts with ⟨k, htk⟩
    exact mem_iUnion.mpr ⟨k, t, mem_iUnion.mpr ⟨s, htk⟩, ht_ev⟩
  have hSk_eval : ∀ k : ℕ, ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      Integrable (fun h : ℝ => (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ) =
        ∑ idx : ι k, ∫ t in Ioo (lo k idx) (hi k idx),
          |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
    intro k θ hθ
    have hset_eq : ∀ h : ℝ, {x : ℝ | linePt θ h x ∈ S_k k} =
        ⋃ idx ∈ (Finset.univ : Finset (ι k)),
          ((fun t => (Γ k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
            {t ∈ Ioo (lo k idx) (hi k idx) | (Γ k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}) := by
      intro h; ext x
      simp only [mem_setOf_eq, Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and, mem_image, S_k]
      constructor
      · rintro ⟨idx, t, ht, htz⟩
        have hrot : Γ k idx t * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
          rw [htz]; dsimp [linePt]; rw [mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]; simp
        refine ⟨idx, t, ⟨ht, ?_⟩, ?_⟩ <;> rw [hrot] <;> simp
      · rintro ⟨idx, t, ⟨ht, him⟩, hre⟩
        have hrot : Γ k idx t * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
          apply Complex.ext
          · exact hre.trans (by simp)
          · exact him.trans (by simp)
        have hline : linePt θ h x = Γ k idx t := by
          dsimp [linePt]; rw [← hrot, mul_left_comm, ← Complex.exp_add]; simp
        exact ⟨idx, t, ht, hline.symm⟩
    have hdisj_arm : ∀ h : ℝ, Pairwise fun idx₁ idx₂ : ι k => Disjoint
        ((fun t => (Γ k idx₁ t * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
          {t ∈ Ioo (lo k idx₁) (hi k idx₁) | (Γ k idx₁ t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h})
        ((fun t => (Γ k idx₂ t * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
          {t ∈ Ioo (lo k idx₂) (hi k idx₂) | (Γ k idx₂ t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}) := by
      intro h idx₁ idx₂ hne
      rw [Set.disjoint_left]
      rintro x ⟨t₁, ⟨ht₁, him₁⟩, hre₁⟩ ⟨t₂, ⟨ht₂, him₂⟩, hre₂⟩
      have hrot1 : Γ k idx₁ t₁ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
        apply Complex.ext
        · exact hre₁.trans (by simp)
        · exact him₁.trans (by simp)
      have hrot2 : Γ k idx₂ t₂ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
        apply Complex.ext
        · exact hre₂.trans (by simp)
        · exact him₂.trans (by simp)
      have hΓeq : Γ k idx₁ t₁ = Γ k idx₂ t₂ :=
        mul_right_cancel₀ (Complex.exp_ne_zero _) (hrot1.trans hrot2.symm)
      exact hne (hΓ_inj k idx₁ idx₂ t₁ ht₁ t₂ ht₂ hΓeq).1
    have h_arc : ∀ idx : ι k,
        (∀ h : ℝ, {t ∈ Ioo (lo k idx) (hi k idx) |
          (Γ k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}.Finite) ∧
        Integrable (fun h : ℝ => (({t ∈ Ioo (lo k idx) (hi k idx) |
          (Γ k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ)) ∧
        ∫ h : ℝ, (({t ∈ Ioo (lo k idx) (hi k idx) |
          (Γ k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) =
          ∫ t in Ioo (lo k idx) (hi k idx), |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
      intro idx
      exact single_arc_crofton hn hPm hPd (hlo_lt_hi k idx) (hδs_pos k idx.1 idx.2.1)
        (fun t ht => (hγs_der k idx.1 idx.2.1 idx.2.2 t ht).1) (hγs'_cont k idx.1 idx.2.1 idx.2.2)
        (hγs'_an k idx.1 idx.2.1 idx.2.2)
        (fun t₁ ht₁ t₂ ht₂ heq => (hΓ_inj k idx idx t₁ ht₁ t₂ ht₂ heq).2)
        (fun t ht => by
          change ‖P.eval (Γ k idx t)‖ = 1
          rw [(hγs_der k idx.1 idx.2.1 idx.2.2 t (Ioo_subset_Icc_self ht)).2.1, Complex.norm_exp_ofReal_mul_I])
        θ
    have hncard_sum : (fun h : ℝ => (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ)) =
        fun h : ℝ => ∑ idx : ι k, (({t ∈ Ioo (lo k idx) (hi k idx) |
          (Γ k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
      ext h
      rw [hset_eq h, ElemIntHelpers.ncard_iUnion_finset _ _ (hdisj_arm h)
        (fun idx _ => ((h_arc idx).1 h).image _)]
      push_cast
      refine Finset.sum_congr rfl fun idx _ => ?_
      refine congrArg Nat.cast (Set.InjOn.ncard_image ?_)
      rintro t₁ ⟨ht₁, him₁⟩ t₂ ⟨ht₂, him₂⟩ hre
      have hrot : Γ k idx t₁ * Complex.exp (-(θ : ℂ) * Complex.I) =
          Γ k idx t₂ * Complex.exp (-(θ : ℂ) * Complex.I) := by
        apply Complex.ext
        · exact hre
        · exact him₁.trans him₂.symm
      exact (hΓ_inj k idx idx t₁ ht₁ t₂ ht₂ (mul_right_cancel₀ (Complex.exp_ne_zero _) hrot)).2
    rw [hncard_sum]
    refine ⟨integrable_finset_sum _ fun idx _ => (h_arc idx).2.1, ?_⟩
    rw [integral_finset_sum _ fun idx _ => (h_arc idx).2.1]
    exact Finset.sum_congr rfl fun idx _ => (h_arc idx).2.2
  have hSk_outer : ∀ k : ℕ,
      (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ) =
        ∑ s : Fin m, ∫ t in (uk k s)..(vk k s), Lemma4Core.circleIntegrand P t := by
    intro k
    have hcongr : ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ) =
        ∫ θ in Ioo (0 : ℝ) Real.pi, ∑ idx : ι k,
          ∫ t in Ioo (lo k idx) (hi k idx), |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im| :=
      setIntegral_congr_fun measurableSet_Ioo fun θ hθ => (hSk_eval k θ hθ).2
    have hcexp : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
    have hprod_int : ∀ idx : ι k,
        Integrable (Function.uncurry fun (θ t : ℝ) =>
          |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im|)
          ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (lo k idx) (hi k idx)))) := by
      intro idx
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hcont_p : ContinuousOn (fun p : ℝ × ℝ =>
          |(Γ' k idx p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).im|)
          (Icc 0 Real.pi ×ˢ Icc (lo k idx) (hi k idx)) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => Γ' k idx p.2)
            (Icc 0 Real.pi ×ˢ Icc (lo k idx) (hi k idx)) :=
          (hγs'_cont k idx.1 idx.2.1 idx.2.2).comp continuous_snd.continuousOn fun _ hp => hp.2
        have h2 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (-(p.1 : ℂ) * Complex.I))
            (Icc 0 Real.pi ×ˢ Icc (lo k idx) (hi k idx)) :=
          (hcexp.comp continuous_fst).continuousOn
        exact (Complex.continuous_im.continuousOn.comp (h1.mul h2) (mapsTo_univ _ _)).abs
      exact (hcont_p.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hterm_int : ∀ idx : ι k,
        IntegrableOn (fun θ : ℝ => ∫ t in Ioo (lo k idx) (hi k idx),
          |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im|) (Ioo (0 : ℝ) Real.pi) :=
      fun idx => (hprod_int idx).integral_prod_left
    have hswap : ∀ idx : ι k,
        (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ t in Ioo (lo k idx) (hi k idx),
          |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im|) =
          2 * ∫ t in (lo k idx)..(hi k idx), ‖Γ' k idx t‖ := by
      intro idx
      rw [MeasureTheory.integral_integral_swap (hprod_int idx)]
      have hinner : ∀ t ∈ Ioo (lo k idx) (hi k idx),
          (∫ θ in Ioo (0 : ℝ) Real.pi, |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im|) =
            2 * ‖Γ' k idx t‖ := fun t _ => ElemIntHelpers.integral_abs_rot_im_Ioo (Γ' k idx t)
      rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
        intervalIntegral.integral_of_le (hlo_lt_hi k idx).le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hcongr, integral_finset_sum _ fun idx _ => hterm_int idx]
    simp_rw [hswap, ← Finset.mul_sum, ← mul_assoc]
    norm_num
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    exact (hγs_sum k s).symm
  let R_P : ℝ := max 1 (∑ k ∈ Finset.range n, ‖P.coeff k‖ + 2)
  let g_dom : ℝ → ℝ := (Icc (-R_P) R_P).indicator (fun _ => (2 * n : ℝ))
  obtain ⟨hg_dom_int, hg_bd, hlem_slice, hlem_outer⟩ :=
    lemniscate_line_integrable hn hPm hPd
  have hSk_le_lem : ∀ k θ h,
      (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ) ≤
        (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ) := by
    intro k θ h
    have hsub : {x : ℝ | linePt θ h x ∈ S_k k} ⊆ {x : ℝ | ‖P.eval (linePt θ h x)‖ = 1} := by
      intro x hx
      have hA := hS_sub_A k hx
      rcases hA with ⟨t, _, htz⟩
      change ‖P.eval (linePt θ h x)‖ = 1
      rw [htz, Complex.norm_exp_ofReal_mul_I]
    exact_mod_cast Set.ncard_le_ncard hsub (lemniscate_line_finite_and_le hn hPm hPd θ h).1
  have hLHS_tend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) *
      ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi,
        ∫ h : ℝ, (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ))) := by
    refine tendsto_const_nhds.mul ?_
    have hinner_tend : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        Tendsto (fun k : ℕ => ∫ h : ℝ, (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ))
          atTop (𝓝 (∫ h : ℝ, (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ))) := by
      intro θ hθ
      let bad_h : Set ℝ := (fun z : ℂ => (z * Complex.exp (-(θ : ℂ) * Complex.I)).im) '' E_all
      have hbad_zero : volume bad_h = 0 := (hE_all_count.image _).measure_zero volume
      have hae_lim : ∀ᵐ h : ℝ, Tendsto (fun k : ℕ => (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ))
          atTop (𝓝 (({x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}).ncard : ℝ)) := by
        filter_upwards [compl_mem_ae_iff.mpr hbad_zero] with h hh_not
        let F_all : Set ℝ := {x : ℝ | ‖P.eval (linePt θ h x)‖ = 1}
        have hF_fin : F_all.Finite := (lemniscate_line_finite_and_le hn hPm hPd θ h).1
        have hline_miss : ∀ x : ℝ, linePt θ h x ∉ E_all := by
          intro x hxE
          apply hh_not
          refine ⟨linePt θ h x, hxE, ?_⟩
          dsimp [linePt]
          rw [mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]
          simp
        have hcov_x : ∀ x ∈ hF_fin.toFinset, ∃ k : ℕ, linePt θ h x ∈ A_k k := by
          intro x hx
          have hx_lem : linePt θ h x ∈ Erdos114.lemniscate P := (hF_fin.mem_toFinset.mp hx)
          exact mem_iUnion.mp (hlem_sub_union ⟨hx_lem, hline_miss x⟩)
        choose kx hkx using hcov_x
        let K : ℕ := hF_fin.toFinset.attach.sup (fun p => kx p.1 p.2)
        have hAk_mono : ∀ {i j : ℕ}, i ≤ j → A_k i ⊆ A_k j := by
          intro i j hij z ⟨t, ht, htz⟩
          rcases mem_iUnion.mp ht with ⟨s, hts⟩
          exact ⟨t, mem_iUnion.mpr ⟨s, hJ_mono s hij hts⟩, htz⟩
        have heq_ev : ∀ k ≥ K,
            (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ) = (F_all.ncard : ℝ) := by
          intro k hk
          have hset : {x : ℝ | linePt θ h x ∈ S_k k} = F_all := by
            ext x; constructor
            · intro hx
              rcases hS_sub_A k hx with ⟨t, _, htz⟩
              change ‖P.eval (linePt θ h x)‖ = 1
              rw [htz, Complex.norm_exp_ofReal_mul_I]
            · intro hx
              have hx_fin : x ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr hx
              have hle_K : kx x hx_fin ≤ K :=
                Finset.le_sup (f := fun p : {y // y ∈ hF_fin.toFinset} => kx p.1 p.2)
                  (Finset.mem_attach _ ⟨x, hx_fin⟩)
              have hxA : linePt θ h x ∈ A_k k := hAk_mono (le_trans hle_K hk) (hkx x hx_fin)
              rcases hA_sub_SE k hxA with hxS | hxE
              · exact hxS
              · exfalso; exact hline_miss x (Or.inr (mem_iUnion.mpr ⟨k, hxE⟩))
          rw [hset]
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk => (heq_ev k hk).symm⟩)
      refine MeasureTheory.tendsto_integral_of_dominated_convergence g_dom
        (fun k => (hSk_eval k θ hθ).1.aestronglyMeasurable) hg_dom_int ?_ hae_lim
      intro k
      refine Eventually.of_forall fun h => ?_
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (hSk_le_lem k θ h).trans (hg_bd θ hθ h)
    have houter_meas : ∀ k : ℕ,
        AEStronglyMeasurable (fun θ => ∫ h : ℝ, (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ))
          (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      intro k
      have hae : (fun θ => ∫ h : ℝ, (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
          fun θ => ∑ idx : ι k, ∫ t in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        exact (hSk_eval k θ hθ).2
      have hcont_sum : Continuous (fun θ : ℝ => ∑ idx : ι k,
          ∫ t in Ioo (lo k idx) (hi k idx), |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im|) := by
        refine continuous_finset_sum _ fun idx _ => ?_
        have hcexp : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)
        let clamp : ℝ → ℝ := fun t => max (lo k idx) (min (hi k idx) t)
        have hclamp_cont : Continuous clamp :=
          continuous_const.max (continuous_const.min continuous_id)
        have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (lo k idx) (hi k idx) := fun t =>
          ⟨le_max_left _ _, max_le (hlo_lt_hi k idx).le (min_le_left _ _)⟩
        have hγ_clamp_cont : Continuous (fun t : ℝ => Γ' k idx (clamp t)) :=
          (hγs'_cont k idx.1 idx.2.1 idx.2.2).comp_continuous hclamp_cont hclamp_mem
        have hcont_full : Continuous (fun p : ℝ × ℝ =>
            |(Γ' k idx (clamp p.2) * Complex.exp (-(p.1 : ℂ) * Complex.I)).im|) :=
          (Complex.continuous_im.comp
            ((hγ_clamp_cont.comp continuous_snd).mul (hcexp.comp continuous_fst))).abs
        have hcont_int : Continuous (fun θ : ℝ => ∫ t in (lo k idx)..(hi k idx),
            |(Γ' k idx (clamp t) * Complex.exp (-(θ : ℂ) * Complex.I)).im|) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            hcont_full (lo k idx) (hi k idx)
        have heq_f : (fun θ : ℝ => ∫ t in Ioo (lo k idx) (hi k idx),
              |(Γ' k idx t * Complex.exp (-(θ : ℂ) * Complex.I)).im|) =
            fun θ : ℝ => ∫ t in (lo k idx)..(hi k idx),
              |(Γ' k idx (clamp t) * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
          ext θ
          rw [intervalIntegral.integral_of_le (hlo_lt_hi k idx).le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hcl : clamp t = t := by
            dsimp [clamp]
            rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
          rw [hcl]
        rw [heq_f]
        exact hcont_int
      exact hcont_sum.aestronglyMeasurable.congr hae.symm
    let B_dom : ℝ := ∫ h : ℝ, g_dom h
    have hB_int : Integrable (fun _ : ℝ => B_dom) (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B_dom)
      houter_meas hB_int ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)]
      exact integral_mono (hSk_eval k θ hθ).1 hg_dom_int fun h => (hSk_le_lem k θ h).trans (hg_bd θ hθ h)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      exact hinner_tend θ hθ
  have hRHS_tend : Tendsto (fun k : ℕ => ∑ s : Fin m, ∫ t in (uk k s)..(vk k s), Lemma4Core.circleIntegrand P t)
      atTop (𝓝 (Erdos114.lemniscateLength P).toReal) := by
    have hs_tend : ∀ s : Fin m,
        Tendsto (fun k : ℕ => ∫ t in (uk k s)..(vk k s), Lemma4Core.circleIntegrand P t)
          atTop (𝓝 (∫ t in Ioo (c s.1) (c (s.1 + 1)), Lemma4Core.circleIntegrand P t)) := by
      intro s
      have hci_s : Integrable (Lemma4Core.circleIntegrand P) (volume.restrict (Ioo (c s.1) (c (s.1 + 1)))) :=
        hci_int.mono_set (hIoo_sub s)
      have heq_ind : ∀ k : ℕ,
          ∫ t in (uk k s)..(vk k s), Lemma4Core.circleIntegrand P t =
            ∫ t in Ioo (c s.1) (c (s.1 + 1)),
              (Icc (uk k s) (vk k s)).indicator (Lemma4Core.circleIntegrand P) t := by
        intro k
        rw [intervalIntegral.integral_of_le (huk_lt k s).le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_self_of_subset_right (hJ_sub k s)]
      simp_rw [heq_ind]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (Lemma4Core.circleIntegrand P)
        (fun k => (hci_s.1.indicator measurableSet_Icc)) hci_s ?_ ?_
      · intro k
        filter_upwards with t
        by_cases ht : t ∈ Icc (uk k s) (vk k s)
        · rw [indicator_of_mem ht, Real.norm_of_nonneg (hci_nn t)]
        · rw [indicator_of_notMem ht, norm_zero]; exact hci_nn t
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [← hJ_union s] at ht
        rcases mem_iUnion.mp ht with ⟨k₀, hk₀⟩
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk => by
          dsimp only; rw [indicator_of_mem (hJ_mono s hk hk₀)]⟩)
    have hsum_tend := tendsto_finset_sum Finset.univ fun s _ => hs_tend s
    have hsum_eq : ∑ s : Fin m, ∫ t in Ioo (c s.1) (c (s.1 + 1)), Lemma4Core.circleIntegrand P t =
        (Erdos114.lemniscateLength P).toReal := by
      have hbi := MeasureTheory.integral_biUnion_finset (Finset.univ : Finset (Fin m))
        (fun _ _ => measurableSet_Ioo) (fun s₁ _ s₂ _ hne => hdisj_Ioo hne)
        (fun s _ => hci_int.mono_set (hIoo_sub s))
      have hunion_fin : (⋃ s : Fin m, Ioo (c s.1) (c (s.1 + 1))) =
          Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ) := by
        rw [hunion]
        ext x; simp only [mem_iUnion, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨s, hx⟩ => ⟨s.1, s.isLt, hx⟩, fun ⟨s, hs, hx⟩ => ⟨⟨s, hs⟩, hx⟩⟩
      have hae_set : (Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ) : Set ℝ) =ᵐ[volume]
          Ioo (0 : ℝ) (2 * Real.pi) := by
        rw [MeasureTheory.ae_eq_set]
        exact ⟨by simp, measure_mono_null (fun x hx => by by_contra h; exact hx.2 ⟨hx.1, h⟩)
          (B.finite_toSet.measure_zero volume)⟩
      rw [← hbi, show (⋃ i ∈ (Finset.univ : Finset (Fin m)), Ioo (c i.1) (c (i.1 + 1))) =
        ⋃ s : Fin m, Ioo (c s.1) (c (s.1 + 1)) by simp,
        hunion_fin, MeasureTheory.setIntegral_congr_set hae_set, hlen_real]
    rwa [hsum_eq] at hsum_tend
  have heq_seq : (fun k : ℕ => (1 / 2 : ℝ) *
      ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (({x : ℝ | linePt θ h x ∈ S_k k}).ncard : ℝ)) =
      fun k : ℕ => ∑ s : Fin m, ∫ t in (uk k s)..(vk k s), Lemma4Core.circleIntegrand P t :=
    funext hSk_outer
  rw [heq_seq] at hLHS_tend
  exact (tendsto_nhds_unique hLHS_tend hRHS_tend).symm

end LemniscateCrofton

section ScalingAndMain

open Polynomial Complex MeasureTheory Set Filter Real

lemma norm_one_add_two_mul_I_mul_eq_one_iff {τ : ℝ} (hτ : 0 < τ) (w : ℂ) :
    ‖1 + 2 * Complex.I * (τ : ℂ) * w‖ = 1 ↔ w ∈ Mb τ '' Rset ∨ w = Complex.I / (τ : ℂ) := by
  have h1 : ‖1 + 2 * Complex.I * (τ : ℂ) * w‖ = 1 ↔
      w.im - τ * (w.re ^ 2 + w.im ^ 2) = 0 := by
    have hsq : ‖1 + 2 * Complex.I * (τ : ℂ) * w‖ ^ 2 =
        1 - 4 * τ * (w.im - τ * (w.re ^ 2 + w.im ^ 2)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im,
        Complex.mul_im, Complex.im_ofNat]
      ring
    constructor
    · intro hn
      rw [hn, one_pow] at hsq
      have hmul : 4 * τ * (w.im - τ * (w.re ^ 2 + w.im ^ 2)) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    · intro h0
      rw [h0, mul_zero, sub_zero] at hsq
      have hge0 : 0 ≤ ‖1 + 2 * Complex.I * (τ : ℂ) * w‖ := norm_nonneg _
      nlinarith
  rw [h1, mem_Mb_image_Rset_iff hτ w]
  constructor
  · intro heq
    by_cases hne : w = Complex.I / (τ : ℂ)
    · exact Or.inr hne
    · exact Or.inl ⟨hne, heq⟩
  · rintro (⟨_, heq⟩ | rfl)
    · exact heq
    · have hre : (Complex.I / (τ : ℂ)).re = 0 := by simp
      have him : (Complex.I / (τ : ℂ)).im = τ⁻¹ := by simp
      rw [hre, him, zero_pow two_ne_zero, zero_add, sq]
      field_simp [hτ.ne']
      ring

noncomputable def polyScaled (τ : ℝ) (σ : ℂ) (Q : ℂ[X]) : ℂ[X] :=
  1 + C (2 * Complex.I * (τ : ℂ)) * Q.comp (C σ⁻¹ * X)

lemma polyScaled_monic_natDegree {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {σ : ℂ} (hσ : σ ^ n = 2 * Complex.I * (τ : ℂ))
    {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n) :
    (polyScaled τ σ Q).Monic ∧ (polyScaled τ σ Q).natDegree = n := by
  have h2Iτ : 2 * Complex.I * (τ : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n ≠ 0)] at hσ
    exact h2Iτ hσ.symm
  have hL_deg : (C σ⁻¹ * X : ℂ[X]).natDegree = 1 := by
    rw [natDegree_C_mul (inv_ne_zero hσ0), natDegree_X]
  have hL_lc : (C σ⁻¹ * X : ℂ[X]).leadingCoeff = σ⁻¹ := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
  have hcomp_deg : (Q.comp (C σ⁻¹ * X)).natDegree = n := by
    rw [natDegree_comp, hQd, hL_deg, mul_one]
  have hcomp_lc : (Q.comp (C σ⁻¹ * X)).leadingCoeff = (2 * Complex.I * (τ : ℂ))⁻¹ := by
    rw [leadingCoeff_comp (hL_deg ▸ one_ne_zero), hQm.leadingCoeff, one_mul, hQd, hL_lc,
      inv_pow, hσ]
  let R : ℂ[X] := C (2 * Complex.I * (τ : ℂ)) * Q.comp (C σ⁻¹ * X)
  have hR_deg : R.natDegree = n := by
    rw [natDegree_C_mul h2Iτ, hcomp_deg]
  have hR_mon : R.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, mul_inv_cancel₀ h2Iτ]
  have h1_deg : (1 : ℂ[X]).degree < R.degree := by
    rw [degree_one, degree_eq_natDegree hR_mon.ne_zero, hR_deg]
    exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · change (1 + R).Monic
    rw [add_comm]
    exact hR_mon.add_of_left h1_deg
  · change (1 + R).natDegree = n
    rw [add_comm, natDegree_add_eq_left_of_degree_lt h1_deg, hR_deg]

lemma lemniscateLength_X_pow_sub_one_eq_polyScaled {n : ℕ} (hn : 1 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) {σ : ℂ} (hσ : σ ^ n = 2 * Complex.I * (τ : ℂ)) :
    Erdos114.lemniscateLength (X ^ n - 1) =
      Erdos114.lemniscateLength (polyScaled τ σ (X ^ n)) := by
  have h2Iτ : 2 * Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
  have hσ0 : σ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : n ≠ 0)] at hσ; exact h2Iτ hσ.symm
  have hpoly_eq : polyScaled τ σ (X ^ n) = 1 + X ^ n := by
    dsimp [polyScaled]
    rw [Polynomial.X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, inv_pow, hσ,
      mul_inv_cancel₀ h2Iτ, C_1, one_mul]
  let u : ℂ := Complex.exp (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu_pow : u ^ n = -1 := by
    dsimp [u]
    rw [← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [hn_ne]
    rw [harg, Complex.exp_pi_mul_I]
  have hcomp_eq : C (-1 : ℂ) * (X ^ n - 1 : ℂ[X]).comp (C u * X + C 0) = 1 + X ^ n := by
    simp only [C_0, add_zero, sub_comp, one_comp, Polynomial.X_pow_comp, mul_pow, ← C_pow,
      hu_pow, map_neg, map_one]
    ring
  rw [hpoly_eq, ← hcomp_eq]
  exact lemniscateLength_affine_eq (by norm_num) hu_norm

lemma N_Mb_Rset_DIntegrable {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n) :
    DIntegrable n (fun θ h => (({x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}).ncard : ℝ)) := by
  let M_Q : ℝ := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  let H_cut : ℝ := max 1 (M_Q + (1 / τ) + 1)
  have hH_nn : 0 ≤ H_cut := by positivity
  have hC_nn : (0 : ℝ) ≤ (2 * n : ℕ) := Nat.cast_nonneg _
  have hcont : Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ => Q.eval (linePt p.1 p.2 x)) :=
    Q.continuous.comp continuous_linePt
  have hsm := stronglyMeasurable_ncard_indicator_of_sigmaClosed (U_theta_measurableSet n)
    (M := 2 * n) hcont (sigmaClosed_Mb_Rset τ)
    (fun θ _ h => (N_Mb_Rset_finite_and_le hτ hn hQm hQd θ h).1)
    (fun θ _ h => (N_Mb_Rset_finite_and_le hτ hn hQm hQd θ h).2)
  refine dIntegrable_of_bound_support_meas (by omega : 0 < n) hC_nn hH_nn hsm ?_ ?_
  · intro θ _ h
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (N_Mb_Rset_finite_and_le hτ hn hQm hQd θ h).2
  · intro θ _ h hh
    have hsub : Mb τ '' Rset ⊆ Metric.closedBall (0 : ℂ) (1 / τ) := fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_Mb_image_Rset hτ hw
    exact_mod_cast N_eq_zero_of_subset_closedBall hn hQm hQd (by positivity) hsub hh.le

lemma scaled_crofton_eq {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {σ : ℂ} (hσ : σ ^ n = 2 * Complex.I * (τ : ℂ))
    {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n) :
    (2 * τ) ^ (-(1 / (n : ℝ))) *
      (Erdos114.lemniscateLength (polyScaled τ σ Q)).toReal =
      D_fn (fun θ h => (({x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}).ncard : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2Iτ : 2 * Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
  have hσ0 : σ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : n ≠ 0)] at hσ; exact h2Iτ hσ.symm
  let s : ℝ := ‖σ‖
  have hs_pos : 0 < s := norm_pos_iff.mpr hσ0
  have hs_pow : s ^ n = 2 * τ := by
    dsimp [s]
    rw [← norm_pow, hσ, norm_mul, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hs_eq : s = (2 * τ) ^ (1 / (n : ℝ)) := by
    calc s = (s ^ n) ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_natCast s n, ← Real.rpow_mul hs_pos.le,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ = (2 * τ) ^ (1 / (n : ℝ)) := by rw [hs_pow]
  have hs_inv : s⁻¹ = (2 * τ) ^ (-(1 / (n : ℝ))) := by
    rw [hs_eq, ← Real.rpow_neg (by positivity)]
  obtain ⟨hPm, hPd⟩ := polyScaled_monic_natDegree hn hτ hσ hQm hQd
  rw [lemniscateLength_toReal_eq_crofton hn hPm hPd]
  let α : ℝ := Complex.arg σ
  have hσ_polar : σ = (s : ℂ) * Complex.exp ((α : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I σ).symm
  have hσ_inv_mul : ∀ θ h x : ℝ,
      σ⁻¹ * linePt θ h x = linePt (θ - α) (s⁻¹ * h) (s⁻¹ * x) := by
    intro θ h x
    have hinv : σ⁻¹ = ((s⁻¹ : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Complex.I) := by
      rw [hσ_polar, mul_inv, Complex.ofReal_inv, ← Complex.exp_neg, neg_mul]
    dsimp [linePt]
    rw [hinv]
    have hexp : Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc ((s⁻¹ : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
        = (Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (((s⁻¹ : ℝ) : ℂ) * ((x : ℂ) + (h : ℂ) * Complex.I)) := by ring
      _ = Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) *
          (((s⁻¹ * x : ℝ) : ℂ) + ((s⁻¹ * h : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
  have heval_scaled : ∀ θ h x : ℝ,
      (polyScaled τ σ Q).eval (linePt θ h x) =
        1 + 2 * Complex.I * (τ : ℂ) * Q.eval (linePt (θ - α) (s⁻¹ * h) (s⁻¹ * x)) := by
    intro θ h x
    simp only [polyScaled, eval_add, eval_one, eval_mul, eval_C, eval_comp, eval_X,
      hσ_inv_mul θ h x]
  have hncard_scale : ∀ θ h : ℝ,
      (({x : ℝ | ‖(polyScaled τ σ Q).eval (linePt θ h x)‖ = 1}).ncard : ℝ) =
        (({y : ℝ | ‖1 + 2 * Complex.I * (τ : ℂ) * Q.eval (linePt (θ - α) (s⁻¹ * h) y)‖ = 1}).ncard : ℝ) := by
    intro θ h
    congr 1
    have himg : (fun x : ℝ => s⁻¹ * x) '' {x : ℝ | ‖(polyScaled τ σ Q).eval (linePt θ h x)‖ = 1} =
        {y : ℝ | ‖1 + 2 * Complex.I * (τ : ℂ) * Q.eval (linePt (θ - α) (s⁻¹ * h) y)‖ = 1} := by
      ext y; simp only [mem_image, mem_setOf_eq]; constructor
      · rintro ⟨x, hx, rfl⟩; rwa [← heval_scaled]
      · intro hy
        refine ⟨s * y, ?_, ?_⟩
        · rw [heval_scaled, show s⁻¹ * (s * y) = y by field_simp [hs_pos.ne']]; exact hy
        · field_simp [hs_pos.ne']
    rw [← himg]
    exact (Set.ncard_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hs_pos.ne'))).symm
  have hinner_eq : ∀ θ : ℝ,
      (∫ h : ℝ, (({x : ℝ | ‖(polyScaled τ σ Q).eval (linePt θ h x)‖ = 1}).ncard : ℝ)) =
        s * ∫ h' : ℝ, (({y : ℝ | Q.eval (linePt (θ - α) h' y) ∈ Mb τ '' Rset}).ncard : ℝ) := by
    intro θ
    simp_rw [hncard_scale θ]
    let f_sing : ℝ → ℝ := fun h' =>
      (({y : ℝ | ‖1 + 2 * Complex.I * (τ : ℂ) * Q.eval (linePt (θ - α) h' y)‖ = 1}).ncard : ℝ)
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left f_sing s⁻¹
    have habs : |(s⁻¹)⁻¹| = s := by rw [inv_inv, abs_of_pos hs_pos]
    rw [smul_eq_mul, habs] at hcomp
    rw [hcomp]
    congr 1
    let Z_sing : Set ℂ := {w : ℂ | Q.eval w = Complex.I / (τ : ℂ)}
    have hZ_fin : Z_sing.Finite :=
      Lemma4Core.finite_preimage_eval hn hQm hQd (Set.finite_singleton _)
    let bad_h : Set ℝ := (fun w : ℂ => (w * Complex.exp (-((θ - α : ℝ) : ℂ) * Complex.I)).im) '' Z_sing
    have hbad_zero : volume bad_h = 0 := (hZ_fin.image _).measure_zero volume
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hbad_zero] with h' hh'
    have hset : {y : ℝ | ‖1 + 2 * Complex.I * (τ : ℂ) * Q.eval (linePt (θ - α) h' y)‖ = 1} =
        {y : ℝ | Q.eval (linePt (θ - α) h' y) ∈ Mb τ '' Rset} := by
      ext y
      rw [mem_setOf_eq, mem_setOf_eq, norm_one_add_two_mul_I_mul_eq_one_iff hτ]
      constructor
      · rintro (hmem | heq)
        · exact hmem
        · exfalso
          apply hh'
          refine ⟨linePt (θ - α) h' y, heq, ?_⟩
          dsimp [linePt]
          rw [mul_comm (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add,
            show ((θ - α : ℝ) : ℂ) * Complex.I + (-((θ - α : ℝ) : ℂ) * Complex.I) = 0 by ring,
            Complex.exp_zero, mul_one]
          simp
      · exact Or.inl
    dsimp [f_sing]
    rw [hset]
  let Φ : ℝ → ℝ := fun θ' =>
    ∫ h' : ℝ, (({y : ℝ | Q.eval (linePt θ' h' y) ∈ Mb τ '' Rset}).ncard : ℝ)
  have hper : Function.Periodic Φ Real.pi := by
    intro θ'
    have hline_pi : ∀ h' y : ℝ, linePt (θ' + Real.pi) h' y = linePt θ' (-h') (-y) := by
      intro h' y
      dsimp [linePt]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      push_cast; ring
    have hnc_pi : ∀ h' : ℝ,
        (({y : ℝ | Q.eval (linePt (θ' + Real.pi) h' y) ∈ Mb τ '' Rset}).ncard : ℝ) =
          (({y : ℝ | Q.eval (linePt θ' (-h') y) ∈ Mb τ '' Rset}).ncard : ℝ) := by
      intro h'
      congr 1
      have himg : Neg.neg '' {y : ℝ | Q.eval (linePt θ' (-h') y) ∈ Mb τ '' Rset} =
          {y : ℝ | Q.eval (linePt (θ' + Real.pi) h' y) ∈ Mb τ '' Rset} := by
        ext y; simp only [mem_image, mem_setOf_eq]; constructor
        · rintro ⟨z, hz, rfl⟩; rwa [hline_pi, neg_neg]
        · intro hy; refine ⟨-y, ?_, neg_neg y⟩; rwa [← hline_pi]
      rw [← himg]
      exact Set.ncard_image_of_injective _ neg_injective
    dsimp [Φ]
    simp_rw [hnc_pi]
    exact MeasureTheory.integral_neg_eq_self (μ := volume)
      (fun h' : ℝ => (({y : ℝ | Q.eval (linePt θ' h' y) ∈ Mb τ '' Rset}).ncard : ℝ))
  have houter_eq : (∫ θ in Ioo (0 : ℝ) Real.pi, s * Φ (θ - α)) =
      s * ∫ θ in Ioo (0 : ℝ) Real.pi, Φ θ := by
    rw [integral_const_mul]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_sub_right Φ α,
      show Real.pi - α = -α + Real.pi by ring, show (0 : ℝ) - α = -α by ring,
      hper.intervalIntegral_add_eq (-α) 0, zero_add,
      intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr_outer : (∫ θ in Ioo (0 : ℝ) Real.pi,
      ∫ h : ℝ, (({x : ℝ | ‖(polyScaled τ σ Q).eval (linePt θ h x)‖ = 1}).ncard : ℝ)) =
      ∫ θ in Ioo (0 : ℝ) Real.pi, s * Φ (θ - α) :=
    setIntegral_congr_fun measurableSet_Ioo fun θ _ => hinner_eq θ
  rw [hcongr_outer, houter_eq, ← hs_inv]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  dsimp [D_fn, Φ]
  field_simp [hs_ne]

lemma prove_H1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro n hn τ G σ hτ hGm hGd hσ
  intro N₀ D₀ Rset₀ Mb₀
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hXm : (X ^ n : ℂ[X]).Monic := monic_X_pow n
  have hXd : (X ^ n : ℂ[X]).natDegree = n := natDegree_X_pow n
  have e_Xn := scaled_crofton_eq hn1 hτ hσ hXm hXd
  have e_G := scaled_crofton_eq hn1 hτ hσ hGm hGd
  have hlen_Xn : Erdos114.lemniscateLength (X ^ n - 1) =
      Erdos114.lemniscateLength (polyScaled τ σ (X ^ n)) :=
    lemniscateLength_X_pow_sub_one_eq_polyScaled hn1 hτ hσ
  have hDI_Xn : DIntegrable n (N₀ (X ^ n) (Mb₀ '' Rset₀)) :=
    N_Mb_Rset_DIntegrable hn1 hτ hXm hXd
  have hDI_G : DIntegrable n (N₀ G (Mb₀ '' Rset₀)) :=
    N_Mb_Rset_DIntegrable hn1 hτ hGm hGd
  have hsub := D_fn_sub hn0 hDI_Xn hDI_G
  change D₀ (fun θ h => N₀ (X ^ n) (Mb₀ '' Rset₀) θ h - N₀ G (Mb₀ '' Rset₀) θ h) =
      D₀ (N₀ (X ^ n) (Mb₀ '' Rset₀)) - D₀ (N₀ G (Mb₀ '' Rset₀)) at hsub
  rw [hsub]
  change (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
      (Erdos114.lemniscateLength (polyScaled τ σ G)).toReal) =
    D_fn (fun θ h => (({x : ℝ | (X ^ n : ℂ[X]).eval (linePt θ h x) ∈ Mb τ '' Rset}).ncard : ℝ)) -
    D_fn (fun θ h => (({x : ℝ | G.eval (linePt θ h x) ∈ Mb τ '' Rset}).ncard : ℝ))
  rw [← e_Xn, ← e_G, ← hlen_Xn]
  ring

end ScalingAndMain

end CurvH1H1Helpers

open Polynomial MeasureTheory

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  exact CurvH1H1Helpers.prove_H1
