import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2
(universal unit-circle inverse-speed length bound <= 2 n + 2 pi for n >= 28).

Split into two independent leaves:
- H1: every monic polynomial Q of degree n >= 28 is majorized in lemniscate length by a monic
  polynomial q of degree n whose critical values all lie on the unit circle.
- H2: every monic polynomial q of degree n >= 28 whose critical values all lie on the unit circle
  and are not all equal satisfies lemniscateLength q <= U_n.

In main, we prove:
1. ENNReal.ofReal (integral_0^(2 pi) S Q (e^(i theta)) d theta) <= lemniscateLength Q via C1
   branch parameterization on regular arcs of the unit circle and 1D Hausdorff arc-length.
2. The single-critical-value case via length_eq_of_one_unit_critical_value,
   model_lemniscateLength_le, and model_length_le_Un.
3. U_n <= 2 n + 2 pi via H_sq_le.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

section CircleIntegral

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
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

private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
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
  unfold gridPt
  push_cast
  ring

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
  let E : Set ℂ := γ '' ((Finset.range (M + 1)).image (gridPt a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    have hsub : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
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
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hsub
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

private lemma le_hausdorffMeasure_one_image_Icc {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact bot_le
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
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
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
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
      have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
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
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hdiff_le
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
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
          have hr := hriem j hj
          have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
            le_max_right _ _
          nlinarith
      _ = ∑ j ∈ Finset.range M,
            ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
      _ ≤ ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
  by_cases htop : (μH[1] : Measure ℂ) (γ '' Icc a b) = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := happrox _ hε
    rw [ENNReal.ofReal_le_iff_le_toReal htop] at hlb
    have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
    linarith

-- Section 2: Model petal parameterization for z^n - 1

private lemma hausdorffMeasure_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (finite_singleton _)]
    exact bot_le
  have happrox : ∀ ε > 0,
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
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hderiv_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv γ t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        rw [(hderiv t (hsub ht)).deriv]
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have hlip : LipschitzOnWith (Real.toNNReal (‖γ' t₀‖ + ε)) γ (Icc t₀ t₁) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal _ (by linarith [norm_nonneg (γ' t₀)])]
        exact (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv t (hsub ht)).differentiableAt) hderiv_bound hy hx
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, hlen] at h1
      have hcoe : ((Real.toNNReal (‖γ' t₀‖ + ε) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖γ' t₀‖ + ε) := rfl
      rw [hcoe, ← ENNReal.ofReal_mul (by linarith [norm_nonneg (γ' t₀)])] at h1
      exact h1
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
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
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
      have hdiff_ge : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1 hdiff_ge
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ ∑ j ∈ Finset.range M,
            ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
      _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
            (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (by linarith [norm_nonneg (γ' (gridPt a b M j))]) (le_of_lt hstep_pos)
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
          have hr := hriem j hj
          nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
  have hub := happrox _ hε
  rw [← ENNReal.ofReal_toReal hfin] at hub
  have hle := (ENNReal.ofReal_le_ofReal_iff (by
    have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
      intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
    nlinarith)).mp hub
  have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
    have hba : b - a ≠ 0 := by linarith
    field_simp [hba]
  linarith

private lemma hausdorffMeasure_one_image_Icc_eq {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal ‖γ' t‖ := by
  have heq : (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) :=
    le_antisymm (hausdorffMeasure_one_image_Icc_le hab hinj hderiv hcont')
      (le_hausdorffMeasure_one_image_Icc hab hinj hderiv hcont')
  rw [heq, intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => ‖γ' t‖) (Ioc a b) volume :=
    (hcont'.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => norm_nonneg _)]
  exact setLIntegral_congr Ioc_ae_eq_Icc

private lemma hausdorffMeasure_one_image_Ioo_eq {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Ioo a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Ioo a b)) :
    MeasurableSet (γ '' Ioo a b) ∧
    (μH[1] : Measure ℂ) (γ '' Ioo a b) = ∫⁻ t in Ioo a b, ENNReal.ofReal ‖γ' t‖ := by
  let c : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let d : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hsub : ∀ k, Icc (c k) (d k) ⊆ Ioo a b := by
    intro k t ht
    have hpos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    exact ⟨lt_of_lt_of_le (by linarith [ht.1]) ht.1, lt_of_le_of_lt ht.2 (by linarith [ht.2])⟩
  have hcd : ∀ k, c k ≤ d k := by
    intro k
    have h1 : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 := by
      gcongr; linarith
    dsimp only [c, d]; linarith
  have hmono : Monotone (fun k => Icc (c k) (d k)) := by
    intro j k hjk t ht
    have hle : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / ((j : ℝ) + 3) := by
      gcongr
    exact ⟨by dsimp only [c] at *; linarith [ht.1], by dsimp only [d] at *; linarith [ht.2]⟩
  have hunion : (⋃ k : ℕ, Icc (c k) (d k)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht => ?_
    rw [mem_iUnion]
    have hmin : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
    refine ⟨k, ?_, ?_⟩
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [c]
      linarith [min_le_left (t - a) (b - t)]
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [d]
      linarith [min_le_right (t - a) (b - t)]
  have himg_union : γ '' Ioo a b = ⋃ k : ℕ, γ '' Icc (c k) (d k) := by
    rw [← hunion, image_iUnion]
  have hmeas : MeasurableSet (γ '' Ioo a b) := by
    rw [himg_union]
    refine MeasurableSet.iUnion fun k => ?_
    have hcont_k : ContinuousOn γ (Icc (c k) (d k)) :=
      fun t ht => (hderiv t (hsub k ht)).continuousAt.continuousWithinAt
    exact (isCompact_Icc.image_of_continuousOn hcont_k).isClosed.measurableSet
  refine ⟨hmeas, ?_⟩
  have hmono_img : Monotone (fun k => γ '' Icc (c k) (d k)) :=
    fun j k hjk => image_mono (hmono hjk)
  rw [himg_union, hmono_img.measure_iUnion]
  have hstep : ∀ k, (μH[1] : Measure ℂ) (γ '' Icc (c k) (d k)) =
      ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ := fun k =>
    hausdorffMeasure_one_image_Icc_eq (hcd k) (hinj.mono (hsub k))
      (fun t ht => hderiv t (hsub k ht)) (hcont'.mono (hsub k))
  simp_rw [hstep]
  have hlint_eq : ∀ k, ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ =
      ∫⁻ t : ℝ, (Icc (c k) (d k)).indicator (fun s => ENNReal.ofReal ‖γ' s‖) t :=
    fun k => (lintegral_indicator measurableSet_Icc _).symm
  simp_rw [hlint_eq]
  rw [← lintegral_iSup']
  · rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      have ht' := hunion ▸ ht
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ht'
      refine le_antisymm ?_ (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
      refine iSup_le fun k => ?_
      by_cases hk : t ∈ Icc (c k) (d k)
      · rw [indicator_of_mem hk]
      · rw [indicator_of_notMem hk]; exact bot_le
    · rw [indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have hnot : t ∉ Icc (c k) (d k) := fun hk => ht (hsub k hk)
      rw [indicator_of_notMem hnot]
  · intro k
    have hcont_k : ContinuousOn (fun s => ENNReal.ofReal ‖γ' s‖) (Icc (c k) (d k)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hcont'.norm.mono (hsub k))
    exact (aemeasurable_indicator_iff measurableSet_Icc).mpr (hcont_k.aemeasurable measurableSet_Icc)
  · exact ae_of_all _ fun t j k hjk =>
      indicator_le_indicator_of_subset (hmono hjk) (fun _ => bot_le) t


-- Section 3a: Complex derivative helpers

private noncomputable def complexMulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

private lemma hasStrictFDerivAt_of_complex_hasStrictDerivAt {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasStrictDerivAt f f' z) (hne : f' ≠ 0) :
    HasStrictFDerivAt f (complexMulEquiv f' hne : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasStrictFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasStrictFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [complexMulEquiv, mul_comm]

private lemma poly_derivative_ne_zero {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) : Q.derivative ≠ 0 := by
  intro h0
  have hsub : n - 1 + 1 = n := by omega
  have hc : (derivative Q).coeff (n - 1) = (n : ℂ) := by
    have h1 : (derivative Q).coeff (n - 1) = Q.coeff n * (n : ℂ) := by
      rw [Polynomial.coeff_derivative, hsub]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
      rw [hcast]
    rw [h1, ← hQd, hQm.coeff_natDegree, one_mul]
  rw [h0, Polynomial.coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (by omega) hc.symm

private lemma poly_norm_bound_of_eval_le {Q : ℂ[X]} (hQm : Q.Monic) (hQd : 1 ≤ Q.natDegree)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ M → ‖z‖ ≤ R := by
  set n := Q.natDegree
  set K := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (M + K + 1), by positivity, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hzMK : M + K + 1 < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hQm.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ ≤ K * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
      (norm_nonneg _)
  have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [norm_pow, hpow] at hle
  nlinarith

private lemma poly_roots_sub_C_nodup {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    (Q - C w).roots.Nodup ∧ (Q - C w).roots.card = n := by
  have hdeg : (Q - C w).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hQd
    · rw [Polynomial.natDegree_C]; omega
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard : (Q - C w).roots.card = n := by
    rw [← hdeg]
    exact (IsAlgClosed.splits (Q - C w)).natDegree_eq_card_roots.symm
  refine ⟨?_, hcard⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra hgt
  push Not at hgt
  have hmul : 2 ≤ (Q - C w).rootMultiplicity z := hgt
  have hdvd : (X - C z) ^ 2 ∣ Q - C w :=
    (Polynomial.le_rootMultiplicity_iff hne).1 hmul
  obtain ⟨q, hq⟩ := hdvd
  have hqz : Q.eval z = w := by
    have h0 := congr_arg (Polynomial.eval z) hq
    simp at h0
    exact sub_eq_zero.mp h0
  have hd := congr_arg Polynomial.derivative hq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    mul_one] at hd
  have hdz := congr_arg (Polynomial.eval z) hd
  simp at hdz
  exact hreg z hqz hdz

private lemma poly_regular_roots_equiv {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ j, Q.eval (z j) = w) ∧
      (∀ u : ℂ, Q.eval u = w → ∃ j, z j = u) ∧
      ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
        ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := poly_roots_sub_C_nodup hn hQd hreg
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard
    omega
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Q - C w).roots
  have hl' : (l : Multiset ℂ) = (Q - C w).roots := hl
  have hlen : l.length = n := by
    have : (l : Multiset ℂ).card = n := by rw [hl', hcard]
    simpa using this
  have hlnodup : l.Nodup := by
    rw [← Multiset.coe_nodup, hl']
    exact hnodup
  let z : Fin n → ℂ := fun j => l[j.1]'(by omega)
  have hofFn : (List.ofFn z : Multiset ℂ) = (Q - C w).roots := by
    rw [← hl']
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [z]
  have hinj : Function.Injective z := by
    intro i j hij
    have h1 : (⟨i.1, by omega⟩ : Fin l.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hlnodup hij
    exact Fin.ext (by simpa using congr_arg Fin.val h1)
  have heval : ∀ j, Q.eval (z j) = w := by
    intro j
    have hmem : z j ∈ (Q - C w).roots := by
      rw [← hofFn]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hmem
    exact hmem
  have hsurj : ∀ u : ℂ, Q.eval u = w → ∃ j, z j = u := by
    intro u hu
    have hmem : u ∈ (Q - C w).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu, sub_self]
    rw [← hofFn] at hmem
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  have hsum : ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
      ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
    rw [← hofFn]
    simp [List.map_ofFn, List.sum_ofFn]
  exact ⟨z, hinj, heval, hsurj, hsum⟩

private lemma poly_hasStrictDerivAt (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => Q.eval w) (Q.derivative.eval z) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    have hfun : (fun w : ℂ => (p + q).eval w) = (fun w : ℂ => p.eval w + q.eval w) := by
      ext w; exact Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact h
  | monomial k a =>
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasStrictDerivAt_pow k z
    have hmul := hpow.const_mul a
    have hfun : (fun w : ℂ => (monomial k a).eval w) = (fun w : ℂ => a * w ^ k) := by
      ext w; exact Polynomial.eval_monomial
    have hder : (derivative (monomial k a)).eval z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hfun, hder]
    exact hmul


-- Section 3: Polynomial root branches on regular arcs of the unit circle

private def unitCirc (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

private def unitCirc' (t : ℝ) : ℂ :=
  Complex.I * Complex.exp ((t : ℂ) * Complex.I)

private lemma unitCirc_norm (t : ℝ) : ‖unitCirc t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma unitCirc_continuous : Continuous unitCirc :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma unitCirc'_continuous : Continuous unitCirc' :=
  continuous_const.mul unitCirc_continuous

private lemma unitCirc_hasStrictDerivAt (t : ℝ) :
    HasStrictDerivAt unitCirc (unitCirc' t) t := by
  have h1 : HasStrictDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasStrictDerivAt (x := t)).mul_const Complex.I
  have h2 := (Complex.hasStrictDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
  rw [mul_comm (Complex.exp _) Complex.I] at h2
  exact h2

private lemma unitCirc_norm_sub_le (s t : ℝ) : ‖unitCirc s - unitCirc t‖ ≤ |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun x _ => (unitCirc_hasStrictDerivAt x).hasDerivAt.differentiableAt)
    (fun x _ => by
      rw [(unitCirc_hasStrictDerivAt x).hasDerivAt.deriv]
      simp [unitCirc', Complex.norm_exp_ofReal_mul_I])
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using h

private lemma unitCirc_injOn_Ioo : InjOn unitCirc (Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro s hs t ht heq
  rw [unitCirc, unitCirc, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : ((s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hk
  have hzero : (s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi) = 0 :=
    (mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero
  have hreal : s - t - (k : ℝ) * (2 * Real.pi) = 0 := by
    have := congr_arg Complex.re hzero
    simpa using this
  have hlt1 : -(2 * Real.pi) < s - t := by linarith [hs.1, ht.2]
  have hlt2 : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
  have hk_lt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt2 : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lt1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt2
    omega
  subst hk0
  simp at hreal
  linarith

private lemma exists_unitCirc_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), unitCirc t = w := by
  have hexp : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    exact h
  by_cases harg : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi w) (by linarith [Real.pi_pos])⟩, hexp⟩
  · push Not at harg
    refine ⟨w.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
    rw [unitCirc, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact hexp

private lemma local_branches_at_reg_circ {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    (hreg : ∀ z : ℂ, Q.eval z = unitCirc r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = unitCirc r) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, ψ j r = z) := by
  obtain ⟨z, hinj, heval, hsurj, -⟩ := poly_regular_roots_equiv hn hQd hreg
  let hf : ∀ j : Fin n, HasStrictFDerivAt (fun w => Q.eval w)
      (complexMulEquiv (Q.derivative.eval (z j)) (hreg (z j) (heval j)) : ℂ →L[ℝ] ℂ) (z j) :=
    fun j => hasStrictFDerivAt_of_complex_hasStrictDerivAt
      (poly_hasStrictDerivAt Q (z j)) (hreg (z j) (heval j))
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun j =>
    (hf j).toOpenPartialHomeomorph (fun w => Q.eval w)
  have he_src : ∀ j, z j ∈ (e j).source := fun j =>
    (hf j).mem_toOpenPartialHomeomorph_source
  have he_coe : ∀ j w, e j w = Q.eval w := fun j w =>
    congr_fun (hf j).toOpenPartialHomeomorph_coe w
  have he_symm_apply : ∀ j w, w ∈ (e j).target → Q.eval ((e j).symm w) = w := fun j w hw => by
    rw [← he_coe j ((e j).symm w)]
    exact (e j).right_inv hw
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      (∀ j, Metric.ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (z i) ε) (Metric.ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, Metric.ball (z j) ε ⊆ (e j).source := fun j =>
      Metric.isOpen_iff.mp (e j).open_source (z j) (he_src j)
    choose ε1 hε1_pos hε1_sub using hε1
    have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → d ≤ dist (z i) (z j) / 2 := by
      intro i j
      by_cases h : i = j
      · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
      · refine ⟨dist (z i) (z j) / 2, by positivity [dist_pos.mpr (hinj.ne h)], fun _ => le_rfl⟩
    choose d hd_pos hd_le using hpair
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    let ε_src := (Finset.univ.image ε1).min' (hne_fin.image _)
    let ε_sep := ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => d p.1 p.2)).min'
      ((hne_fin.product hne_fin).image _)
    have hε_src_pos : 0 < ε_src := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hε1_pos j
    have hε_sep_pos : 0 < ε_sep := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hd_pos p.1 p.2
    refine ⟨min ε_src ε_sep, lt_min hε_src_pos hε_sep_pos, ?_, ?_⟩
    · intro j
      refine (Metric.ball_subset_ball ?_).trans (hε1_sub j)
      exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · intro i j hij
      rw [Set.disjoint_left]
      intro w hwi hwj
      have h1 : min ε_src ε_sep ≤ dist (z i) (z j) / 2 :=
        ((min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image_of_mem (fun p : Fin n × Fin n => d p.1 p.2)
            (Finset.mem_univ (i, j))))).trans (hd_le i j hij)
      have htri := dist_triangle (z i) w (z j)
      rw [dist_comm w (z j)] at htri
      simp only [Metric.mem_ball, dist_comm w] at hwi hwj
      linarith
  obtain ⟨ε, hε_pos, hε_sub, hε_disj⟩ := hε_exists
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, unitCirc r₀ ∈ Uj j := fun j => by
    have ht : unitCirc r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (unitCirc r₀) ∈ Metric.ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : unitCirc r₀ ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (unitCirc r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) 1 (by norm_num)
  let K : Set ℂ := Metric.closedBall 0 R \ ⋃ j : Fin n, Metric.ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - unitCirc r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - unitCirc r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - unitCirc r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  let δ := min (min (min (r₀ - a) (b - r₀)) δ₁) δ₂
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (unitCirc r)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), unitCirc r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    have h0 := unitCirc_norm_sub_le r r₀
    have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, ψ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : δ ≤ r₀ - a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro j
    have hmap : MapsTo unitCirc (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp unitCirc_continuous.continuousOn hmap
  · intro j r hr
    exact he_symm_apply j (unitCirc r) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ Metric.ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ Metric.ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - unitCirc r₀‖ < δ₂ := by
      rw [hw]
      have h0 := unitCirc_norm_sub_le r r₀
      have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : δ ≤ δ₂ := min_le_right _ _
      linarith
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_bound w (by rw [hw, unitCirc_norm])
    have hw_union : w ∈ ⋃ j : Fin n, Metric.ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw_union
    refine ⟨j, ?_⟩
    have hw_src : w ∈ (e j).source := hε_sub j hj
    dsimp [ψ]
    rw [← hw, ← he_coe j w, (e j).left_inv hw_src]

private lemma clopen_subset_eq_univ_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {A : Set S} (hA : IsClopen A) (hne : A.Nonempty) :
    A = Set.univ := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hA.eq_univ hne

private lemma unique_lift_on_uIcc_circ {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = unitCirc r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = unitCirc r)
    (heq₀ : u r₀ = v r₀) :
    ∀ r ∈ uIcc r₀ c, u r = v r := by
  let S : Set ℝ := uIcc r₀ c
  have hS_sub : S ⊆ Ioo a b := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
  have hA_closed : IsClosed {r : S | u r.1 = v r.1} := by
    have hcu : Continuous (fun r : S => u r.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun r : S => v r.1) := continuousOn_iff_continuous_domRestrict.mp hv
    exact isClosed_eq hcu hcv
  have hA_open : IsOpen {r : S | u r.1 = v r.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hrS⟩ heq
    have hne : Q.derivative.eval (u r) ≠ 0 := hreg r (hS_sub hrS) (u r) (hQu r hrS)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (u r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : u r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcu : Continuous (fun t : S => u t.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun t : S => v t.1) := continuousOn_iff_continuous_domRestrict.mp hv
    have hnbhd : {t : S | u t.1 ∈ e.source ∧ v t.1 ∈ e.source} ∈ 𝓝 (⟨r, hrS⟩ : S) := by
      refine Filter.inter_mem ?_ ?_
      · exact hcu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      · exact hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← heq]; exact hsrc))
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨t, htS⟩ ⟨htu, htv⟩
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    exact e.injOn htu htv (by rw [hcoe, hcoe, hQu t htS, hQv t htS])
  have huniv : {r : S | u r.1 = v r.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_uIcc ⟨hA_closed, hA_open⟩
      ⟨⟨r₀, left_mem_uIcc⟩, heq₀⟩
  intro r hr
  have : (⟨r, hr⟩ : S) ∈ ({t : S | u t.1 = v t.1} : Set S) := by rw [huniv]; trivial
  exact this

private lemma exists_branches_on_Ioo_circ {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Ioo a b)) ∧
      (∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z) := by
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = unitCirc r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = unitCirc r) ∧
        (∀ z : ℂ, Q.eval z = unitCirc c → ∃ k, ψ k c = z)) →
      Good c' := by
    intro c hc c' hc' ⟨γ, hγ0, hγc, hγQ⟩ ⟨ψ, hψc, hψQ, hψsurj⟩
    have hmatch : ∀ j : Fin n, ∃ k : Fin n, ψ k c = γ j c := fun j =>
      hψsurj (γ j c) (hγQ j c right_mem_uIcc)
    choose perm hperm using hmatch
    classical
    let γ' : Fin n → ℝ → ℂ := fun j r => if r ∈ uIcc r₀ c then γ j r else ψ (perm j) r
    have hsub : uIcc r₀ c' ⊆ uIcc r₀ c ∪ uIcc c c' := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      by_cases hrc : r ∈ uIcc r₀ c
      · exact Or.inl hrc
      · refine Or.inr ?_
        rw [Set.mem_uIcc] at hrc ⊢
        push Not at hrc
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hrc.1 h1).le, h2⟩
        · have hrc_lt : r < c := by
            by_contra hge; push Not at hge
            exact not_lt.mpr h2 (hrc.2 hge)
          exact Or.inr ⟨h1, hrc_lt.le⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · intro j
      simp [γ', left_mem_uIcc, hγ0 j]
    · intro j
      have hc1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
        (hγc j).congr fun r hr => by simp [γ', hr]
      have hc2 : ContinuousOn (γ' j) (uIcc c c') := by
        refine (hψc (perm j)).congr fun r hr => ?_
        by_cases hrc : r ∈ uIcc r₀ c
        · simp only [γ', hrc, ↓reduceIte]
          have hsub_both : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
            constructor
            · intro t ht
              rw [Set.mem_uIcc] at ht hrc ⊢
              rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
            · intro t ht
              rw [Set.mem_uIcc] at ht hr ⊢
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
          have hr_mem : r ∈ Ioo a b := by
            rw [Set.mem_uIcc] at hrc
            rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
            · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
          exact (unique_lift_on_uIcc_circ hc hr_mem hreg
            ((hγc j).mono hsub_both.1) ((hψc (perm j)).mono hsub_both.2)
            (fun t ht => hγQ j t (hsub_both.1 ht))
            (fun t ht => hψQ (perm j) t (hsub_both.2 ht))
            (hperm j).symm) r right_mem_uIcc
        · simp [γ', hrc]
      exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono hsub
    · intro j r hr
      by_cases hrc : r ∈ uIcc r₀ c
      · simp only [γ', hrc, ↓reduceIte]; exact hγQ j r hrc
      · simp only [γ', hrc, ↓reduceIte]
        have hr2 : r ∈ uIcc c c' := (hsub hr).resolve_left hrc
        exact hψQ (perm j) r hr2
  have hGood_open : IsOpen {x : Ioo a b | Good x.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc'
    have hsub_u : uIcc c c' ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c hc c' hc' hGc ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c ⟨by linarith, by linarith⟩⟩
  have hGood_closed : IsClosed {x : Ioo a b | Good x.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hnotGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc' hGc'
    apply hnotGc
    have hsub_u : uIcc c' c ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c' hc' c hc hGc' ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c' hcc'⟩
  have hGood_univ : {x : Ioo a b | Good x.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_Ioo ⟨hGood_closed, hGood_open⟩
      ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
  have hGood_all : ∀ c ∈ Ioo a b, Good c := fun c hc => by
    have : (⟨c, hc⟩ : Ioo a b) ∈ ({x : Ioo a b | Good x.1} : Set (Ioo a b)) := by
      rw [hGood_univ]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Ioo a b),
      ∀ (γc : Fin n → ℝ → ℂ), (∀ j, γc j r₀ = z₀ j) →
      (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = unitCirc r) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hcc hcQ j r hr
    have hr_mem : r ∈ Ioo a b := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    simp only [γ, hr_mem, ↓reduceDIte]
    have hspec := Classical.choose_spec (hGood_all r hr_mem)
    have hsub_r : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [Set.mem_uIcc] at ht hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    exact unique_lift_on_uIcc_circ hr₀ hr_mem hreg
      (hspec.2.1 j) ((hcc j).mono hsub_r)
      (hspec.2.2 j) (fun t ht => hcQ j t (hsub_r ht))
      (by rw [hspec.1 j, h0 j]) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc r := by
    intro j r hr
    simp only [γ, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨r, hr⟩
    obtain ⟨c, hc, hrc⟩ : ∃ c ∈ Ioo a b, r ∈ interior (uIcc r₀ c) ∨ r = r₀ := by
      by_cases h : r = r₀
      · exact ⟨r₀, hr₀, Or.inr h⟩
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_ge (by linarith [hr.1] : (a + r) / 2 ≤ r₀), interior_Icc]
          exact ⟨by linarith [hr.1], hlt⟩
        · refine ⟨(r + b) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_le (by linarith [hr.2] : r₀ ≤ (r + b) / 2), interior_Icc]
          exact ⟨hgt, by linarith [hr.2]⟩
    rcases hrc with hint | rfl
    · obtain ⟨γc, h0, hcc, hcQ⟩ := hGood_all c hc
      have heq_on : ∀ t ∈ uIcc r₀ c, γ j t = γc j t := hγ_eq_choose c hc γc h0 hcc hcQ j
      have hca : ContinuousAt (γ j) r := by
        have hca' : ContinuousAt (γc j) r := (hcc j).continuousAt (mem_interior_iff_mem_nhds.mp hint)
        refine hca'.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with t ht
        exact (heq_on t ht).symm
      exact hca.comp continuous_subtype_val.continuousAt
    · set cL := (a + r₀) / 2 with hcL_def
      set cR := (r₀ + b) / 2 with hcR_def
      have hcL : cL ∈ Ioo a b := ⟨by linarith [hr₀.1, hcL_def], by linarith [hr₀.2, hcL_def]⟩
      have hcR : cR ∈ Ioo a b := ⟨by linarith [hr₀.1, hcR_def], by linarith [hr₀.2, hcR_def]⟩
      obtain ⟨γL, h0L, hcL_cont, hQL⟩ := hGood_all cL hcL
      obtain ⟨γR, h0R, hcR_cont, hQR⟩ := hGood_all cR hcR
      have h1 : ContinuousOn (γ j) (Icc cL r₀) := by
        have : Icc cL r₀ = uIcc r₀ cL := (Set.uIcc_of_ge (by linarith [hr₀.1, hcL_def])).symm
        rw [this]
        exact (hcL_cont j).congr fun t ht => hγ_eq_choose cL hcL γL h0L hcL_cont hQL j t ht
      have h2 : ContinuousOn (γ j) (Icc r₀ cR) := by
        have : Icc r₀ cR = uIcc r₀ cR := (Set.uIcc_of_le (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact (hcR_cont j).congr fun t ht => hγ_eq_choose cR hcR γR h0R hcR_cont hQR j t ht
      have hU : ContinuousOn (γ j) (Icc cL cR) := by
        have : Icc cL cR = Icc cL r₀ ∪ Icc r₀ cR :=
          (Set.Icc_union_Icc_eq_Icc (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hca : ContinuousAt (γ j) r₀ :=
        hU.continuousAt (Icc_mem_nhds (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def]))
      exact ContinuousAt.comp (f := Subtype.val) (g := γ j) hca continuous_subtype_val.continuousAt
  have hγ_deriv : ∀ j, ∀ r ∈ Ioo a b,
      HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (unitCirc_hasStrictDerivAt r).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (unitCirc' r))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (unitCirc' r / Q.derivative.eval (γ j r)) := by
      ext
      simp [complexMulEquiv, div_eq_inv_mul, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (unitCirc t))
        (unitCirc' r / Q.derivative.eval (γ j r)) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (unitCirc t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = unitCirc t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ'_cont : ∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Ioo a b) := by
    intro j
    exact unitCirc'_continuous.continuousOn.div
      (Q.derivative.continuous.comp_continuousOn (hγ_cont j))
      (fun r hr => hreg r hr (γ j r) (hγQ j r hr))
  have hγ_inj : ∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_circ hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z := by
    intro r hr z hz
    obtain ⟨w, hwinj, hweval, hwsurj, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r hr)
    have himg_sub : Finset.univ.image (fun j : Fin n => γ j r) ⊆
        Finset.univ.image (fun j : Fin n => w j) := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k, hk⟩ := hwsurj (γ j r) (hγQ j r hr)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin n => γ j r)).card =
        (Finset.univ.image (fun j : Fin n => w j)).card := by
      rw [Finset.card_image_of_injective _ (hγ_inj r hr),
        Finset.card_image_of_injective _ hwinj]
    have heq_set := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    obtain ⟨k, hk⟩ := hwsurj z hz
    have hz_mem : z ∈ Finset.univ.image (fun j : Fin n => γ j r) := by
      rw [heq_set]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz_mem
    exact ⟨j, hj⟩
  exact ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩


private lemma circle_inverse_speed_integral_le_lemniscateLength {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      S P (Complex.exp (Complex.I * (θ : ℂ)))) ≤ Erdos114.lemniscateLength P := by
  intro S
  have hP'_ne : P.derivative ≠ 0 := poly_derivative_ne_zero hn hPm hPd
  -- Finite set of critical angles in (0, 2*pi)
  let CritAngles : Set ℝ :=
    {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | ∃ c ∈ P.derivative.roots.toFinset, P.eval c = unitCirc t}
  have hCrit_fin : CritAngles.Finite := by
    have himg_sub : unitCirc '' CritAngles ⊆ P.eval '' (P.derivative.roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, ⟨_, c, hc, hce⟩, rfl⟩
      exact ⟨c, Finset.mem_coe.mpr hc, hce⟩
    have himg_fin : (unitCirc '' CritAngles).Finite :=
      ((Finset.finite_toSet _).image P.eval).subset himg_sub
    exact himg_fin.of_finite_image (unitCirc_injOn_Ioo.mono fun _ ht => ht.1)
  classical
  let pts : Finset ℝ := insert (0 : ℝ) (insert (2 * Real.pi) hCrit_fin.toFinset)
  have h0_mem : (0 : ℝ) ∈ pts := Finset.mem_insert_self _ _
  have h2pi_mem : 2 * Real.pi ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpts_card : 2 ≤ pts.card := by
    have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ pts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_mem
      · exact h2pi_mem
    have hpair : ({0, 2 * Real.pi} : Finset ℝ).card = 2 :=
      Finset.card_pair (by linarith [Real.pi_pos])
    linarith [Finset.card_le_card hsub]
  let m : ℕ := pts.card - 1
  have hm_eq : pts.card = m + 1 := by omega
  let a : Fin (m + 1) ↪o ℝ := pts.orderEmbOfFin hm_eq
  have ha_mem : ∀ k : Fin (m + 1), a k ∈ pts := fun k => Finset.orderEmbOfFin_mem pts hm_eq k
  have ha_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 2 * Real.pi := by
    intro x hx
    simp only [pts, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · exact ⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩
  have ha_range : Set.range a = (pts : Set ℝ) := Finset.range_orderEmbOfFin pts hm_eq
  have ha_zero : a ⟨0, by omega⟩ = 0 := by
    have hge : 0 ≤ a ⟨0, by omega⟩ := (ha_bounds _ (ha_mem _)).1
    have hmem : (0 : ℝ) ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h0_mem
    obtain ⟨k, hk⟩ := hmem
    have hle : a ⟨0, by omega⟩ ≤ a k := a.monotone (Fin.zero_le k)
    linarith
  have ha_last : a ⟨m, by omega⟩ = 2 * Real.pi := by
    have hle : a ⟨m, by omega⟩ ≤ 2 * Real.pi := (ha_bounds _ (ha_mem _)).2
    have hmem : 2 * Real.pi ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h2pi_mem
    obtain ⟨k, hk⟩ := hmem
    have hge : a k ≤ a ⟨m, by omega⟩ := a.monotone (by exact Nat.le_of_lt_succ k.2)
    linarith
  let lo : Fin m → ℝ := fun i => a ⟨i.1, by omega⟩
  let hi : Fin m → ℝ := fun i => a ⟨i.1 + 1, by omega⟩
  have hlo_lt_hi : ∀ i : Fin m, lo i < hi i := fun i =>
    a.strictMono (show (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  have hIoo_sub : ∀ i : Fin m, Ioo (lo i) (hi i) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro i t ht
    have h1 : 0 ≤ lo i := by
      rw [← ha_zero]; exact a.monotone (Nat.zero_le i.1)
    have h2 : hi i ≤ 2 * Real.pi := by
      rw [← ha_last]; exact a.monotone (by exact i.2)
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  have hIoo_disj_pts : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i), t ∉ pts := by
    intro i t ht hmem
    have hmem' : t ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr hmem
    obtain ⟨k, rfl⟩ := hmem'
    have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)) < k := a.lt_iff_lt.mp ht.1
    have h2 : k < (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) := a.lt_iff_lt.mp ht.2
    have h1' : i.1 < k.1 := h1
    have h2' : k.1 < i.1 + 1 := h2
    omega
  have hIoo_reg : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i),
      ∀ z : ℂ, P.eval z = unitCirc t → P.derivative.eval z ≠ 0 := by
    intro i t ht z hz hdz
    have hz_root : z ∈ P.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP'_ne, Polynomial.IsRoot.def]
      exact hdz
    have ht_crit : t ∈ CritAngles := ⟨hIoo_sub i ht, z, hz_root, hz⟩
    have ht_pts : t ∈ pts :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hCrit_fin.mem_toFinset.mpr ht_crit))
    exact hIoo_disj_pts i t ht ht_pts
  have hIoo_pair_disj : Pairwise fun i₁ i₂ : Fin m =>
      Disjoint (Ioo (lo i₁) (hi i₁)) (Ioo (lo i₂) (hi i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : hi i₁ ≤ lo i₂ := a.monotone (show (i₁.1 + 1 : ℕ) ≤ i₂.1 by omega)
      linarith [ht₁.2, ht₂.1]
    · have hle : hi i₂ ≤ lo i₁ := a.monotone (show (i₂.1 + 1 : ℕ) ≤ i₁.1 by omega)
      linarith [ht₂.2, ht₁.1]
  have hcover_Ico : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), t ∉ pts →
      ∃ i : Fin m, t ∈ Ioo (lo i) (hi i) := by
    intro t ht hnot
    let S_lt : Finset (Fin (m + 1)) := Finset.univ.filter fun k => a k < t
    have h0_lt : (⟨0, by omega⟩ : Fin (m + 1)) ∈ S_lt := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ha_zero]
      exact lt_of_le_of_ne ht.1 (fun h => hnot (h ▸ h0_mem))
    let kmax := S_lt.max' ⟨⟨0, by omega⟩, h0_lt⟩
    have hkmax_mem : kmax ∈ S_lt := Finset.max'_mem S_lt _
    have hkmax_lt : a kmax < t := (Finset.mem_filter.mp hkmax_mem).2
    have hkmax_ne_m : kmax.1 < m := by
      have hkm : kmax.1 ≤ m := Nat.le_of_lt_succ kmax.2
      by_contra hge
      have heq : kmax = ⟨m, by omega⟩ := Fin.ext (show kmax.1 = m by omega)
      rw [heq, ha_last] at hkmax_lt
      linarith [ht.2]
    refine ⟨⟨kmax.1, hkmax_ne_m⟩, hkmax_lt, ?_⟩
    have hnext_not : (⟨kmax.1 + 1, by omega⟩ : Fin (m + 1)) ∉ S_lt := by
      intro hmem
      have hle := Finset.le_max' S_lt _ hmem
      have : kmax.1 + 1 ≤ kmax.1 := hle
      omega
    rw [Finset.mem_filter] at hnext_not
    have hge : t ≤ hi ⟨kmax.1, hkmax_ne_m⟩ := by
      by_contra hlt; push Not at hlt
      exact hnext_not ⟨Finset.mem_univ _, hlt⟩
    exact lt_of_le_of_ne hge (fun heq => hnot (heq ▸ ha_mem _))
  -- Construct branches on each interval I_i = Ioo (lo i) (hi i)
  have hbr : ∀ i : Fin m, ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i), P.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i),
        HasStrictDerivAt (γ j) (unitCirc' r / P.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / P.derivative.eval (γ j r)) (Ioo (lo i) (hi i))) ∧
      (∀ r ∈ Ioo (lo i) (hi i), Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo (lo i) (hi i), ∀ z : ℂ, P.eval z = unitCirc r → ∃ j, γ j r = z) :=
    fun i => exists_branches_on_Ioo_circ hn hPm hPd (hlo_lt_hi i) (hIoo_reg i)
  choose γ hγP hγ_deriv hγ'_cont hγ_inj hγ_surj using hbr
  let γ' : Fin m → Fin n → ℝ → ℂ := fun i j r => unitCirc' r / P.derivative.eval (γ i j r)
  -- Each branch is injective on its interval
  have hγ_injOn : ∀ (i : Fin m) (j : Fin n), InjOn (γ i j) (Ioo (lo i) (hi i)) := by
    intro i j r₁ hr₁ r₂ hr₂ heq
    have h1 : unitCirc r₁ = unitCirc r₂ := by
      rw [← hγP i j r₁ hr₁, ← hγP i j r₂ hr₂, heq]
    exact unitCirc_injOn_Ioo (hIoo_sub i hr₁) (hIoo_sub i hr₂) h1
  -- Branch images are pairwise disjoint across Fin m x Fin n
  let imgSet : Fin m × Fin n → Set ℂ := fun p => γ p.1 p.2 '' Ioo (lo p.1) (hi p.1)
  have himg_disj : Pairwise fun p₁ p₂ : Fin m × Fin n => Disjoint (imgSet p₁) (imgSet p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hu : unitCirc t₁ = unitCirc t₂ := by
      rw [← hγP p₁.1 p₁.2 t₁ ht₁, ← hγP p₂.1 p₂.2 t₂ ht₂, heq]
    have ht_eq : t₁ = t₂ := unitCirc_injOn_Ioo (hIoo_sub p₁.1 ht₁) (hIoo_sub p₂.1 ht₂) hu
    subst ht_eq
    have hi_eq : p₁.1 = p₂.1 := by
      by_contra hne_i
      exact Set.disjoint_left.mp (hIoo_pair_disj hne_i) ht₁ ht₂
    have hj_eq : p₁.2 = p₂.2 := by
      cases p₁; cases p₂; dsimp only at hi_eq heq ⊢
      subst hi_eq
      exact hγ_inj _ t₁ ht₁ heq.symm
    exact hne (Prod.ext hi_eq hj_eq)
  -- Bad set F_bad of points mapping to unitCirc '' pts is finite
  let Fbad : Set ℂ := {z : ℂ | ∃ t ∈ pts, P.eval z = unitCirc t}
  have hFbad_fin : Fbad.Finite := by
    have hP_ne : P ≠ 0 := hPm.ne_zero
    have heq : Fbad = ⋃ t ∈ pts, {z : ℂ | P.eval z = unitCirc t} := by
      ext z; simp [Fbad]
    rw [heq]
    refine Set.Finite.biUnion (Finset.finite_toSet pts) fun t _ => ?_
    have hsub : {z : ℂ | P.eval z = unitCirc t} ⊆ ((P - C (unitCirc t)).roots.toFinset : Set ℂ) := by
      intro z hz
      dsimp only [mem_ofPred_eq] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots, Polynomial.IsRoot.def]
      · simp [hz]
      · intro h0
        have hdeg : (P - C (unitCirc t)).natDegree = n := by
          rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact hPd
          · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, hPd]; omega
        rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    exact (Finset.finite_toSet _).subset hsub
  -- Lemniscate decomposition: lemniscate P = (⋃ p, imgSet p) ∪ Fbad
  have hlem_eq : Erdos114.lemniscate P = (⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, hteq⟩ := exists_unitCirc_of_norm_eq_one hz
      by_cases hmem : t ∈ pts
      · exact Or.inr ⟨t, hmem, hteq.symm⟩
      · obtain ⟨i, hi_t⟩ := hcover_Ico t ht hmem
        obtain ⟨j, hj⟩ := hγ_surj i t hi_t z hteq.symm
        exact Or.inl (mem_iUnion.mpr ⟨(i, j), t, hi_t, hj⟩)
    · rintro (hz | ⟨t, _, hteq⟩)
      · obtain ⟨⟨i, j⟩, t, ht, rfl⟩ := mem_iUnion.mp hz
        show ‖P.eval (γ i j t)‖ = 1
        rw [hγP i j t ht, unitCirc_norm]
      · show ‖P.eval z‖ = 1
        rw [hteq, unitCirc_norm]
  -- Hausdorff measure identity: μH[1] (lemniscate P) = ∑ p, ∫⁻ t in I_p, ofReal ‖γ' p t‖
  have hhaus_branch : ∀ p : Fin m × Fin n,
      MeasurableSet (imgSet p) ∧
      (μH[1] : Measure ℂ) (imgSet p) = ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ :=
    fun p => hausdorffMeasure_one_image_Ioo_eq (hlo_lt_hi p.1) (hγ_injOn p.1 p.2)
      (fun t ht => (hγ_deriv p.1 p.2 t ht).hasDerivAt) (hγ'_cont p.1 p.2)
  have hhaus_eq : Erdos114.lemniscateLength P =
      ∑ p : Fin m × Fin n, ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ := by
    rw [Erdos114.lemniscateLength, hlem_eq]
    have hdiff : (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad) =
        (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
      refine le_antisymm ?_ (measure_mono subset_union_left)
      calc (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad)
          ≤ (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) + (μH[1] : Measure ℂ) Fbad :=
            measure_union_le _ _
        _ = (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
            rw [hausdorffMeasure_one_finite_eq_zero hFbad_fin, add_zero]
    rw [hdiff, measure_iUnion himg_disj (fun p => (hhaus_branch p).1), tsum_fintype]
    exact Finset.sum_congr rfl fun p _ => (hhaus_branch p).2
  -- For each θ, relate the line intersection count to the sum of branch counts for a.e. h
  -- On each regular subinterval Ioo (lo i) (hi i), S P (exp (I * t)) = ∑ j, ‖γ' i j t‖
  have hS_eq : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i),
      S P (Complex.exp (Complex.I * (t : ℂ))) = ∑ j : Fin n, ‖γ' i j t‖ := by
    intro i t ht
    have hcirc : Complex.exp (Complex.I * (t : ℂ)) = unitCirc t := by
      simp [unitCirc, mul_comm]
    rw [hcirc]
    obtain ⟨z, hz_inj, hz_eval, _, hz_sum⟩ :=
      poly_regular_roots_equiv (by omega) hPd (hIoo_reg i t ht)
    dsimp only [S]
    rw [hz_sum]
    have hbij : ∃ σ : Fin n ≃ Fin n, ∀ j, γ i (σ j) t = z j := by
      let f : Fin n → Fin n := fun j => Classical.choose (hγ_surj i t ht (z j) (hz_eval j))
      have hf_spec : ∀ j, γ i (f j) t = z j :=
        fun j => Classical.choose_spec (hγ_surj i t ht (z j) (hz_eval j))
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        apply hz_inj
        rw [← hf_spec j₁, ← hf_spec j₂, heq]
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), hf_spec⟩
    obtain ⟨σ, hσ⟩ := hbij
    calc ∑ j : Fin n, (‖P.derivative.eval (z j)‖)⁻¹
        = ∑ j : Fin n, (‖P.derivative.eval (γ i (σ j) t)‖)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hσ j]
      _ = ∑ k : Fin n, (‖P.derivative.eval (γ i k t)‖)⁻¹ :=
          Fintype.sum_equiv σ _ _ (fun _ => rfl)
      _ = ∑ k : Fin n, ‖γ' i k t‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [γ']
          rw [norm_div]
          have hu' : ‖unitCirc' t‖ = 1 := by
            simp [unitCirc', Complex.norm_exp_ofReal_mul_I]
          rw [hu', one_div]
  have hlint_i : ∀ i : Fin m,
      ∫⁻ t in Ioo (lo i) (hi i), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
      ∑ j : Fin n, ∫⁻ t in Ioo (lo i) (hi i), ENNReal.ofReal ‖γ' i j t‖ := by
    intro i
    have hcongr : ∫⁻ t in Ioo (lo i) (hi i), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
        ∫⁻ t in Ioo (lo i) (hi i), ∑ j : Fin n, ENNReal.ofReal ‖γ' i j t‖ := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [hS_eq i t ht, ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
    rw [hcongr]
    refine lintegral_finsetSum' Finset.univ fun j _ => ?_
    have hcont : ContinuousOn (fun t => ENNReal.ofReal ‖γ' i j t‖) (Ioo (lo i) (hi i)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hγ'_cont i j).norm
    exact hcont.aemeasurable measurableSet_Ioo
  have hIoo_ae : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume] ⋃ i : Fin m, Ioo (lo i) (hi i) := by
    have hsub : (⋃ i : Fin m, Ioo (lo i) (hi i)) ⊆ Ioo (0 : ℝ) (2 * Real.pi) :=
      iUnion_subset hIoo_sub
    have hdiff_sub : Ioo (0 : ℝ) (2 * Real.pi) \ (⋃ i : Fin m, Ioo (lo i) (hi i)) ⊆ (pts : Set ℝ) := by
      intro t ⟨ht, hnot⟩
      by_contra hnot_pts
      obtain ⟨i, hi_t⟩ := hcover_Ico t ⟨le_of_lt ht.1, ht.2⟩ hnot_pts
      exact hnot (mem_iUnion.mpr ⟨i, hi_t⟩)
    have hdiff_zero : volume (Ioo (0 : ℝ) (2 * Real.pi) \ (⋃ i : Fin m, Ioo (lo i) (hi i))) = 0 :=
      measure_mono_null hdiff_sub ((Finset.finite_toSet pts).measure_zero volume)
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨by
      rw [sdiff_eq_empty.mpr hsub, measure_empty], hdiff_zero⟩)
  have hlint_total :
      ∫⁻ t in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S P (Complex.exp (Complex.I * (t : ℂ)))) =
      Erdos114.lemniscateLength P := by
    rw [setLIntegral_congr hIoo_ae, lintegral_iUnion (fun _ => measurableSet_Ioo) hIoo_pair_disj,
      tsum_fintype]
    simp_rw [hlint_i]
    rw [← Fintype.sum_prod_type', hhaus_eq]
  have hS_nonneg : ∀ t : ℝ, 0 ≤ S P (Complex.exp (Complex.I * (t : ℂ))) := fun t =>
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
      exact inv_nonneg.mpr (norm_nonneg _)
  by_cases hInt : IntegrableOn (fun θ : ℝ => S P (Complex.exp (Complex.I * (θ : ℂ))))
      (Ioo (0 : ℝ) (2 * Real.pi)) volume
  · rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hS_nonneg)] at hlint_total
    exact le_of_eq hlint_total
  · rw [integral_undef hInt, ENNReal.ofReal_zero]
    exact bot_le

end

end CircleIntegral

section ModelAndUn

open Polynomial MeasureTheory Set Filter Topology Real

private lemma real_beta_integrable {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) volume 0 1 := by
  have hc : IntervalIntegrable
      (fun t : ℝ => ((t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1))) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using hu) (by simpa using hv)
  have hr : IntervalIntegrable
      (fun t : ℝ => ((t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1)).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hc.1, Complex.reCLM.integrable_comp hc.2⟩
  refine hr.congr_ae ?_
  change ∀ᵐ t ∂volume.restrict (uIoc 0 1), _
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
  have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.ofReal_cpow ht1]
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma real_Gamma_mul_Gamma_eq_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.Gamma u * Real.Gamma v =
      Real.Gamma (u + v) * ∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (u : ℂ)) (t := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  have hb : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
    have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow ht1]
    rw [h1, h2, Complex.ofReal_mul]
  rw [hb, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

private lemma tendsto_integral_shrink {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun ε : ℝ => ∫ t in ε..(1 - ε), f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  have hcont : ContinuousOn (fun b : ℝ => ∫ t in (0 : ℝ)..b, f t) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hf (by simp)
  have h1 : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..(1 - ε), f t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
    have h1c := (hcont 1 (by simp)).tendsto
    refine h1c.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_sub (1 : ℝ)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have h0 : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] 0) (𝓝 0) := by
    have h0c := (hcont 0 (by simp)).tendsto
    rw [intervalIntegral.integral_same] at h0c
    refine h0c.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact ⟨hε.1.le, hε.2.le⟩
  have hsub := h1.sub h0
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hi1 : IntervalIntegrable f volume 0 ε :=
    hf.mono_set (Set.uIcc_subset_uIcc (by simp)
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hε.1, hε.2]))
  have hi2 : IntervalIntegrable f volume ε (1 - ε) :=
    hf.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hε.1, hε.2])
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hε.1, hε.2]))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith

private lemma hasDerivAt_F {x t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => s ^ (-x / 2) * ((1 - s) ^ (1 / 2 : ℝ) - 1))
      (-(x / 2) * (t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) -
        ((1 - x) / 2) * (t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ)))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hd1 : HasDerivAt (fun s : ℝ => s ^ (-x / 2)) ((-x / 2) * t ^ (-x / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hd2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (1 / 2 : ℝ) - 1)
      ((1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1) * (-1)) t := by
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun s : ℝ => (1 - s) ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl h1t.ne')).comp t hsub
    exact hpow.sub_const 1
  refine (hd1.mul hd2).congr_deriv ?_
  have hpow1 : (1 - t) ^ (1 / 2 : ℝ) = (1 - t) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => rw [show (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add h1t, Real.rpow_one]
  have hpow2 : t ^ (-x / 2) = t * t ^ (-x / 2 - 1) := by
    conv_lhs => rw [show -x / 2 = 1 + (-x / 2 - 1) by ring, Real.rpow_add ht0, Real.rpow_one]
  have hhalf : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hhalf, hpow1, hpow2]
  ring

private lemma hasDerivAt_G {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => -2 * Real.log (1 + Real.sqrt (1 - s)))
      (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsq : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
  have h1sq : 0 < 1 + Real.sqrt (1 - t) := by positivity
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s))
      ((1 / (2 * Real.sqrt (1 - t))) * (-1)) t :=
    ((Real.hasDerivAt_sqrt h1t.ne').comp t hsub).congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + Real.sqrt (1 - s)))
      (((1 / (2 * Real.sqrt (1 - t))) * (-1)) / (1 + Real.sqrt (1 - t))) t :=
    (hsqrt.const_add 1).log h1sq.ne'
  refine (hlog.const_mul (-2 : ℝ)).congr_deriv ?_
  have hrpow : (1 - t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t))⁻¹ := by
    rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hsq2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t.le
  field_simp [ht0.ne', hsq.ne', h1sq.ne']
  nlinarith

private lemma beta_sum_upper {x : ℝ} (hx0 : 0 < x) (hx28 : x ≤ 1 / 28) :
    2 ^ x * (∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) -
      2 ^ (-x) * ((1 - x) / x) * (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) ≤
    (2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) +
      (21 / 10 : ℝ) * (2 * Real.log 2) + x * Real.pi := by
  have hx1 : x < 1 := by linarith
  have hx2 : 0 < x / 2 := by linarith
  have h1x2 : 0 < 1 - x / 2 := by linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let f1 : ℝ → ℝ := fun t => t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))
  let f2 : ℝ → ℝ := fun t => t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))
  let f3 : ℝ → ℝ := fun t => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))
  let F : ℝ → ℝ := fun t => t ^ (-x / 2) * ((1 - t) ^ (1 / 2 : ℝ) - 1)
  let G : ℝ → ℝ := fun t => -2 * Real.log (1 + Real.sqrt (1 - t))
  let L : ℝ → ℝ := fun ε =>
    2 ^ x * (∫ t in ε..(1 - ε), f1 t) - 2 ^ (-x) * ((1 - x) / x) * (∫ t in ε..(1 - ε), f2 t)
  let U : ℝ → ℝ := fun ε =>
    (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) +
    (2 ^ (1 - x) / x) * (F (1 - ε) - F ε) +
    (21 / 10 : ℝ) * (G (1 - ε) - G ε) +
    x * (∫ t in ε..(1 - ε), f3 t)
  have hf1_int : IntervalIntegrable f1 volume 0 1 := by
    have h := real_beta_integrable hx2 hhalf
    rwa [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    have h := real_beta_integrable h1x2 hhalf
    rwa [show (1 - x / 2) - 1 = -x / 2 by ring,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
  have hf3_int : IntervalIntegrable f3 volume 0 1 := by
    have h := real_beta_integrable hhalf hhalf
    rwa [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
  have hf3_val : ∫ t in (0 : ℝ)..1, f3 t = Real.pi := by
    have hbg := real_Gamma_mul_Gamma_eq_beta hhalf hhalf
    rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one,
      one_mul, Real.mul_self_sqrt Real.pi_pos.le,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hbg
    exact hbg.symm
  have h2x_le : (2 : ℝ) ^ x ≤ 11 / 10 := by
    have h1 : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (1 / 28 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hx28
    have h2 : (2 : ℝ) ^ (1 / 28 : ℝ) ≤ 11 / 10 := by
      have hp : ((2 : ℝ) ^ (1 / 28 : ℝ)) ^ (28 : ℕ) ≤ (11 / 10 : ℝ) ^ (28 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hp
    exact h1.trans h2
  have h2mx_le : (2 : ℝ) ^ (-x) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -x ≤ 0)
    rwa [Real.rpow_zero] at h
  have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L ε ≤ U ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 - ε := by linarith [hε.2]
    have hsub_mem : ∀ t ∈ Set.uIcc ε (1 - ε), 0 < t ∧ t < 1 := by
      intro t ht
      rw [Set.uIcc_of_le hε1] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc_pow : ∀ a : ℝ, ContinuousOn (fun t : ℝ => t ^ a) (Set.uIcc ε (1 - ε)) := fun a =>
      continuousOn_id.rpow_const fun t ht => Or.inl (hsub_mem t ht).1.ne'
    have hc_1m : ∀ a : ℝ, ContinuousOn (fun t : ℝ => (1 - t) ^ a) (Set.uIcc ε (1 - ε)) := fun a =>
      (continuousOn_const.sub continuousOn_id).rpow_const fun t ht =>
        Or.inl (sub_pos.mpr (hsub_mem t ht).2).ne'
    have hc_k : ContinuousOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ)) - 1) (Set.uIcc ε (1 - ε)) :=
      (hc_1m _).sub continuousOn_const
    have hI1 : 2 ^ x * (∫ t in ε..(1 - ε), f1 t) =
        (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) +
        2 ^ x * ∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) := by
      have hi_a : IntervalIntegrable (fun t : ℝ => t ^ (x / 2 - 1)) volume ε (1 - ε) :=
        (hc_pow _).intervalIntegrable
      have hi_b : IntervalIntegrable
          (fun t : ℝ => t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) volume ε (1 - ε) :=
        ((hc_pow _).mul hc_k).intervalIntegrable
      have hsplit : ∫ t in ε..(1 - ε), f1 t =
          (∫ t in ε..(1 - ε), t ^ (x / 2 - 1)) +
          ∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) := by
        rw [← intervalIntegral.integral_add hi_a hi_b]
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp [f1]; ring
      have hp_int : ∫ t in ε..(1 - ε), t ^ (x / 2 - 1) =
          ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) / (x / 2) := by
        have h := integral_rpow (a := ε) (b := 1 - ε) (r := x / 2 - 1) (Or.inl (by linarith))
        simpa [show x / 2 - 1 + 1 = x / 2 by ring] using h
      rw [hsplit, hp_int, mul_add]
      congr 1
      rw [Real.rpow_add two_pos, Real.rpow_one]
      field_simp [hx0.ne']
    have hI2 : -(2 ^ (-x) * ((1 - x) / x)) * (∫ t in ε..(1 - ε), f2 t) =
        (2 ^ (1 - x) / x) * (F (1 - ε) - F ε) +
        2 ^ (-x) * ∫ t in ε..(1 - ε), t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) := by
      have hi_c : IntervalIntegrable
          (fun t : ℝ => t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) volume ε (1 - ε) :=
        ((hc_pow _).mul hc_k).intervalIntegrable
      have hi_d : IntervalIntegrable f2 volume ε (1 - ε) :=
        ((hc_pow _).mul (hc_1m _)).intervalIntegrable
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hasDerivAt_F (hsub_mem t ht).1 (hsub_mem t ht).2)
        ((hi_c.const_mul (-(x / 2))).sub (hi_d.const_mul ((1 - x) / 2)))
      rw [intervalIntegral.integral_sub (hi_c.const_mul _) (hi_d.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
      have h2m : (2 : ℝ) ^ (1 - x) = 2 * (2 : ℝ) ^ (-x) := by
        rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
      rw [h2m, ← hFTC]
      field_simp [hx0.ne']
      ring
    have hI3 : G (1 - ε) - G ε =
        ∫ t in ε..(1 - ε), ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t := by
      have hi_g : IntervalIntegrable
          (fun t : ℝ => ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) volume ε (1 - ε) :=
        (hc_k.div continuousOn_id fun t ht => (hsub_mem t ht).1.ne').intervalIntegrable
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hasDerivAt_G (hsub_mem t ht).1 (hsub_mem t ht).2) hi_g).symm
    have hL : L ε =
        (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) +
        (2 ^ (1 - x) / x) * (F (1 - ε) - F ε) +
        (2 ^ x * (∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
         2 ^ (-x) * (∫ t in ε..(1 - ε), t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) := by
      dsimp [L]
      linarith [hI1, hI2]
    rw [hL]
    dsimp [U]
    rw [hI3]
    have hmono :
        2 ^ x * (∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
        2 ^ (-x) * (∫ t in ε..(1 - ε), t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) ≤
        (21 / 10 : ℝ) * (∫ t in ε..(1 - ε), ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) +
        x * (∫ t in ε..(1 - ε), f3 t) := by
      have hi1 : IntervalIntegrable
          (fun t : ℝ => 2 ^ x * (t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) volume ε (1 - ε) :=
        (((hc_pow _).mul hc_k).intervalIntegrable).const_mul _
      have hi2 : IntervalIntegrable
          (fun t : ℝ => 2 ^ (-x) * (t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) volume ε (1 - ε) :=
        (((hc_pow _).mul hc_k).intervalIntegrable).const_mul _
      have hig : IntervalIntegrable
          (fun t : ℝ => (21 / 10 : ℝ) * (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t)) volume ε (1 - ε) :=
        ((hc_k.div continuousOn_id fun t ht => (hsub_mem t ht).1.ne').intervalIntegrable).const_mul _
      have hi3 : IntervalIntegrable (fun t : ℝ => x * f3 t) volume ε (1 - ε) :=
        (((hc_pow _).mul (hc_1m _)).intervalIntegrable).const_mul _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add hig hi3]
      refine intervalIntegral.integral_mono_on hε1 (hi1.add hi2) (hig.add hi3) fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : t < 1 := by linarith [ht.2]
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hk0 : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) - 1 := by
        have : (1 : ℝ) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
          have h := Real.rpow_le_rpow_of_exponent_ge h1t (by linarith) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rwa [Real.rpow_zero] at h
        linarith
      have hkt0 : 0 ≤ ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t := div_nonneg hk0 ht0.le
      have hp1 : t ^ (x / 2 - 1) = t ^ (x / 2) / t := by
        rw [Real.rpow_sub ht0, Real.rpow_one]
      have hp2 : t ^ (-x / 2 - 1) = t ^ (-x / 2) / t := by
        rw [Real.rpow_sub ht0, Real.rpow_one]
      have hrewrite :
          2 ^ x * (t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
          2 ^ (-x) * (t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) =
          ((2 : ℝ) ^ x * t ^ (x / 2) + (2 : ℝ) ^ (-x) * t ^ (-x / 2)) *
            (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) := by
        rw [hp1, hp2]; ring
      rw [hrewrite]
      have htx_le : t ^ (x / 2) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hx2.le
        rwa [Real.rpow_zero] at h
      have hterm1 : (2 : ℝ) ^ x * t ^ (x / 2) ≤ 11 / 10 := by
        calc (2 : ℝ) ^ x * t ^ (x / 2) ≤ (2 : ℝ) ^ x * 1 :=
              mul_le_mul_of_nonneg_left htx_le (Real.rpow_pos_of_pos two_pos _).le
          _ = (2 : ℝ) ^ x := mul_one _
          _ ≤ 11 / 10 := h2x_le
      have htm_le : t ^ (-x / 2) ≤ 1 + x * t ^ (-(1 / 2 : ℝ)) := by
        have hu0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos ht0 _).le
        have ham := Real.geom_mean_le_arith_mean2_weighted hx0.le (by linarith : 0 ≤ 1 - x)
          hu0 zero_le_one (by ring : x + (1 - x) = 1)
        have hpow_eq : (t ^ (-(1 / 2 : ℝ))) ^ x = t ^ (-x / 2) := by
          rw [← Real.rpow_mul ht0.le]
          congr 1; ring
        rw [hpow_eq, Real.one_rpow, mul_one, mul_one] at ham
        linarith
      have hterm2 : (2 : ℝ) ^ (-x) * t ^ (-x / 2) ≤ 1 + x * t ^ (-(1 / 2 : ℝ)) := by
        calc (2 : ℝ) ^ (-x) * t ^ (-x / 2) ≤ 1 * t ^ (-x / 2) :=
              mul_le_mul_of_nonneg_right h2mx_le (Real.rpow_pos_of_pos ht0 _).le
          _ = t ^ (-x / 2) := one_mul _
          _ ≤ 1 + x * t ^ (-(1 / 2 : ℝ)) := htm_le
      have hkt_le : ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
        have hsq : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
        have hsr : (1 - t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1t.le]
        rw [hsr, div_le_iff₀ ht0]
        have hsq2 : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t := Real.mul_self_sqrt h1t.le
        have h1ms : 1 - Real.sqrt (1 - t) ≤ t := by
          nlinarith [hsq, hsq2]
        have hmul_le : (Real.sqrt (1 - t))⁻¹ * (1 - Real.sqrt (1 - t)) ≤ (Real.sqrt (1 - t))⁻¹ * t :=
          mul_le_mul_of_nonneg_left h1ms (inv_nonneg.mpr hsq.le)
        have hident : (Real.sqrt (1 - t))⁻¹ - 1 = (Real.sqrt (1 - t))⁻¹ * (1 - Real.sqrt (1 - t)) := by
          field_simp [hsq.ne']
        linarith
      have hcomb : ((2 : ℝ) ^ x * t ^ (x / 2) + (2 : ℝ) ^ (-x) * t ^ (-x / 2)) *
            (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) ≤
          (21 / 10 + x * t ^ (-(1 / 2 : ℝ))) * (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hkt0
      have hsplit2 : x * t ^ (-(1 / 2 : ℝ)) * (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) ≤
          x * f3 t := by
        dsimp [f3]
        have hpos : 0 ≤ x * t ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg hx0.le (Real.rpow_pos_of_pos ht0 _).le
        have h := mul_le_mul_of_nonneg_left hkt_le hpos
        linarith
      linarith
    linarith
  have hL_tend : Tendsto L (𝓝[>] (0 : ℝ))
      (𝓝 (2 ^ x * (∫ t in (0 : ℝ)..1, f1 t) -
          2 ^ (-x) * ((1 - x) / x) * (∫ t in (0 : ℝ)..1, f2 t))) :=
    ((tendsto_integral_shrink hf1_int).const_mul _).sub
      ((tendsto_integral_shrink hf2_int).const_mul _)
  have hU_tend : Tendsto U (𝓝[>] (0 : ℝ))
      (𝓝 ((2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) +
          (21 / 10 : ℝ) * (2 * Real.log 2) + x * Real.pi)) := by
    have h1me : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_sub (1 : ℝ)
    have he0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hp1 : Tendsto (fun ε : ℝ => (1 - ε) ^ (x / 2) - ε ^ (x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have ha : Tendsto (fun ε : ℝ => (1 - ε) ^ (x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) ^ (x / 2))) :=
        (Real.continuousAt_rpow_const 1 (x / 2) (Or.inl one_ne_zero)).tendsto.comp h1me
      have hb' : Tendsto (fun ε : ℝ => ε ^ (x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (x / 2))) :=
        (Real.continuousAt_rpow_const 0 (x / 2) (Or.inr hx2.le)).tendsto.comp he0
      simpa [Real.one_rpow, Real.zero_rpow hx2.ne'] using ha.sub hb'
    have hF1 : Tendsto (fun ε : ℝ => F (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      have ha : Tendsto (fun ε : ℝ => (1 - ε) ^ (-x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) ^ (-x / 2))) :=
        (Real.continuousAt_rpow_const 1 (-x / 2) (Or.inl one_ne_zero)).tendsto.comp h1me
      have hb' : Tendsto (fun ε : ℝ => ε ^ (1 / 2 : ℝ) - 1) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ) - 1)) :=
        ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr hhalf.le)).tendsto.comp he0).sub tendsto_const_nhds
      have hprod := ha.mul hb'
      simp only [Real.one_rpow, Real.zero_rpow hhalf.ne', zero_sub, mul_neg, mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards with ε
      dsimp [F]
      rw [show 1 - (1 - ε) = ε by ring]
    have hF0 : Tendsto (fun ε : ℝ => F ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |F ε| ≤ ε ^ (1 - x / 2) := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
        have h1e : 0 < 1 - ε := by linarith [hε.2]
        have hsq : 0 ≤ (1 - ε) ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos h1e _).le
        have hle1 : (1 - ε) ^ (1 / 2 : ℝ) ≤ 1 := by
          have h := Real.rpow_le_rpow_of_exponent_ge h1e (by linarith [hε.1]) hhalf.le
          rwa [Real.rpow_zero] at h
        have hge : 1 - ε ≤ (1 - ε) ^ (1 / 2 : ℝ) := by
          have h := Real.rpow_le_rpow_of_exponent_ge h1e (by linarith [hε.1]) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at h
        have habs : |(1 - ε) ^ (1 / 2 : ℝ) - 1| ≤ ε := by
          rw [abs_of_nonpos (by linarith)]; linarith
        dsimp [F]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε.1 _)]
        calc ε ^ (-x / 2) * |(1 - ε) ^ (1 / 2 : ℝ) - 1|
            ≤ ε ^ (-x / 2) * ε := mul_le_mul_of_nonneg_left habs (Real.rpow_pos_of_pos hε.1 _).le
          _ = ε ^ (-x / 2) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ε ^ (1 - x / 2) := by rw [← Real.rpow_add hε.1]; congr 1; ring
      have hzero : Tendsto (fun ε : ℝ => ε ^ (1 - x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const 0 (1 - x / 2) (Or.inr h1x2.le)).tendsto.comp he0
        rwa [Real.zero_rpow h1x2.ne'] at h
      exact squeeze_zero_norm' hbound hzero
    have hG1 : Tendsto (fun ε : ℝ => G (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ha : Tendsto (fun ε : ℝ => 1 + Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 + Real.sqrt 0)) :=
        tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp he0)
      rw [Real.sqrt_zero, add_zero] at ha
      have hb' := ((Real.continuousAt_log one_ne_zero).tendsto.comp ha).const_mul (-2 : ℝ)
      simp only [Real.log_one, mul_zero] at hb'
      refine hb'.congr' ?_
      filter_upwards with ε
      dsimp [G]
      rw [show 1 - (1 - ε) = ε by ring]
    have hG0 : Tendsto (fun ε : ℝ => G ε) (𝓝[>] (0 : ℝ)) (𝓝 (-2 * Real.log 2)) := by
      have ha : Tendsto (fun ε : ℝ => 1 + Real.sqrt (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + Real.sqrt 1)) :=
        tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp h1me)
      rw [Real.sqrt_one, show (1 : ℝ) + 1 = 2 by norm_num] at ha
      exact ((Real.continuousAt_log two_ne_zero).tendsto.comp ha).const_mul (-2 : ℝ)
    have hGdiff : Tendsto (fun ε : ℝ => G (1 - ε) - G ε) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.log 2)) := by
      simpa using hG1.sub hG0
    have hFdiff : Tendsto (fun ε : ℝ => F (1 - ε) - F ε) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      simpa using hF1.sub hF0
    have hf3t : Tendsto (fun ε : ℝ => x * ∫ t in ε..(1 - ε), f3 t) (𝓝[>] (0 : ℝ)) (𝓝 (x * Real.pi)) := by
      simpa [hf3_val] using (tendsto_integral_shrink hf3_int).const_mul x
    exact (((hp1.const_mul _).add (hFdiff.const_mul _)).add (hGdiff.const_mul _)).add hf3t
  have hlim_le :
      2 ^ x * (∫ t in (0 : ℝ)..1, f1 t) -
        2 ^ (-x) * ((1 - x) / x) * (∫ t in (0 : ℝ)..1, f2 t) ≤
      (2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) +
        (21 / 10 : ℝ) * (2 * Real.log 2) + x * Real.pi :=
    le_of_tendsto_of_tendsto hL_tend hU_tend hle_ev
  exact hlim_le

private lemma model_length_le_Un (n : ℕ) (hn : 28 ≤ n) :
    2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2) ≤
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
      Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 := by
  set x : ℝ := 1 / (n : ℝ)
  have hnr : (28 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := one_div_pos.mpr (by linarith)
  have hx28 : x ≤ 1 / 28 := one_div_le_one_div_of_le (by norm_num) hnr
  have hx1 : x < 1 := by linarith
  have hx2 : 0 < x / 2 := by linarith
  have h1x2 : 0 < 1 - x / 2 := by linarith
  have hb : 0 < (1 - x) / 2 := by linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hxeq : 1 / (2 * (n : ℝ)) = x / 2 := by
    simp only [x]; ring
  rw [hxeq]
  suffices hsum :
      2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma ((1 + x) / 2) +
      2 * Real.pi * Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 ≤ 2 * Real.pi by
    linarith
  have hJx : 2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma ((1 + x) / 2) =
      2 ^ x * ∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    have hbg := real_Gamma_mul_Gamma_eq_beta hx2 hhalf
    rw [Real.Gamma_one_half_eq] at hbg
    have hadd : x / 2 + 1 / 2 = (1 + x) / 2 := by ring
    have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hadd, hsub] at hbg
    have hGpos : 0 < Real.Gamma ((1 + x) / 2) := Real.Gamma_pos_of_pos (by linarith)
    rw [div_eq_iff hGpos.ne']
    calc 2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2)
        = 2 ^ x * (Real.Gamma (x / 2) * Real.sqrt Real.pi) := by ring
      _ = 2 ^ x * (Real.Gamma ((1 + x) / 2) *
            ∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) := by rw [hbg]
      _ = (2 ^ x * ∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) *
            Real.Gamma ((1 + x) / 2) := by ring
  have hJmx : 2 * Real.pi * Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 =
      -(2 ^ (-x) * ((1 - x) / x)) *
        ∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    have hGneg : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
      have := Real.Gamma_add_one (show -x ≠ 0 by linarith)
      rwa [show -x + 1 = 1 - x by ring] at this
    have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hb
    have hs1 : (1 - x) / 2 + 1 / 2 = 1 - x / 2 := by ring
    have hs2 : 2 * ((1 - x) / 2) = 1 - x := by ring
    have hs3 : 1 - 2 * ((1 - x) / 2) = x := by ring
    rw [hs1, hs3, hs2] at hdup
    have hbg := real_Gamma_mul_Gamma_eq_beta h1x2 hhalf
    rw [Real.Gamma_one_half_eq] at hbg
    have hadd : 1 - x / 2 + 1 / 2 = (1 - x) / 2 + 1 := by ring
    have hsub1 : (1 - x / 2) - 1 = -x / 2 := by ring
    have hsub2 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hadd, hsub1, hsub2, Real.Gamma_add_one hb.ne'] at hbg
    have hGb : 0 < Real.Gamma ((1 - x) / 2) := Real.Gamma_pos_of_pos hb
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have h2pow : (2 : ℝ) ^ (-x) * (2 : ℝ) ^ x = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    rw [div_eq_iff (pow_ne_zero 2 hGb.ne')]
    have hmul : 2 * Real.pi * Real.Gamma (-x) * (x * (2 : ℝ) ^ x) =
        -(2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) * (Real.Gamma (1 - x) * (2 : ℝ) ^ x) := by
      rw [hsqpi, hGneg]; ring
    have hkey : Real.Gamma (1 - x) * (2 : ℝ) ^ x * Real.sqrt Real.pi =
        Real.Gamma ((1 - x) / 2) * Real.Gamma (1 - x / 2) := hdup.symm
    have hgoal_mul : (2 * Real.pi * Real.Gamma (-x)) * (x * (2 : ℝ) ^ x) =
        (-(2 ^ (-x) * ((1 - x) / x)) *
          (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) *
          Real.Gamma ((1 - x) / 2) ^ 2) * (x * (2 : ℝ) ^ x) := by
      calc (2 * Real.pi * Real.Gamma (-x)) * (x * (2 : ℝ) ^ x)
          = -2 * Real.sqrt Real.pi * (Real.Gamma (1 - x) * (2 : ℝ) ^ x * Real.sqrt Real.pi) := by
            rw [hmul]; ring
        _ = -2 * Real.sqrt Real.pi * (Real.Gamma ((1 - x) / 2) * Real.Gamma (1 - x / 2)) := by
            rw [hkey]
        _ = -2 * Real.Gamma ((1 - x) / 2) * (Real.Gamma (1 - x / 2) * Real.sqrt Real.pi) := by
            ring
        _ = -2 * Real.Gamma ((1 - x) / 2) *
              ((1 - x) / 2 * Real.Gamma ((1 - x) / 2) *
                ∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
            rw [hbg]
        _ = -(1 - x) * (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) *
              Real.Gamma ((1 - x) / 2) ^ 2 := by ring
        _ = (-(2 ^ (-x) * ((1 - x) / x)) *
              (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) *
              Real.Gamma ((1 - x) / 2) ^ 2) * (x * (2 : ℝ) ^ x) := by
            have hxne : x ≠ 0 := hx0.ne'
            field_simp [hxne]
            rw [mul_assoc _ ((2 : ℝ) ^ (-x)) ((2 : ℝ) ^ x), h2pow, mul_one]
    exact mul_right_cancel₀ (mul_ne_zero hx0.ne' (Real.rpow_pos_of_pos two_pos x).ne') hgoal_mul
  rw [hJx, hJmx]
  have hlim_le :
      2 ^ x * (∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) -
        2 ^ (-x) * ((1 - x) / x) * (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) ≤
      (2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) +
        (21 / 10 : ℝ) * (2 * Real.log 2) + x * Real.pi :=
    beta_sum_upper hx0 hx28
  have hbd_le : (2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) ≤ (160 / 39 : ℝ) * Real.log 2 := by
    set u : ℝ := x * Real.log 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hu0 : 0 < u := mul_pos hx0 hlog2_pos
    have hu40 : u ≤ 1 / 40 := by
      calc u = x * Real.log 2 := rfl
        _ ≤ (1 / 28) * (7 / 10) := mul_le_mul hx28 hlog2_lt.le hlog2_pos.le (by norm_num)
        _ = 1 / 40 := by norm_num
    have h1mu_pos : 0 < 1 - u := by linarith
    have hexp_neg : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u)
      linarith
    have hexp_pos : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [← inv_inv (Real.exp u), ← Real.exp_neg]
      exact inv_anti₀ h1mu_pos hexp_neg
    have hdiff : Real.exp u - Real.exp (-u) ≤ (80 / 39 : ℝ) * u := by
      have h1 : Real.exp u - Real.exp (-u) ≤ (1 - u)⁻¹ - (1 - u) := by linarith
      have h2 : (1 - u)⁻¹ - (1 - u) = (2 * u - u ^ 2) / (1 - u) := by
        field_simp [h1mu_pos.ne']; ring
      have h3 : (2 * u - u ^ 2) / (1 - u) ≤ (80 / 39 : ℝ) * u := by
        rw [div_le_iff₀ h1mu_pos]
        nlinarith [hu0, hu40]
      linarith
    have h2xp : (2 : ℝ) ^ (x + 1) = 2 * Real.exp u := by
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos]
      have : Real.log 2 * x = u := mul_comm _ _
      rw [this]; ring
    have h2xm : (2 : ℝ) ^ (1 - x) = 2 * Real.exp (-u) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos]
      have : Real.log 2 * -x = -u := by simp only [u]; ring
      rw [this]
    rw [h2xp, h2xm]
    have hrew : (2 * Real.exp u / x) * 1 + (2 * Real.exp (-u) / x) * (-1) =
        2 * (Real.exp u - Real.exp (-u)) / x := by ring
    rw [hrew, div_le_iff₀ hx0]
    have hmul : 2 * (Real.exp u - Real.exp (-u)) ≤ 2 * ((80 / 39 : ℝ) * u) :=
      mul_le_mul_of_nonneg_left hdiff (by norm_num)
    have hrhs : 2 * ((80 / 39 : ℝ) * u) = (160 / 39 : ℝ) * Real.log 2 * x := by
      simp only [u]; ring
    linarith
  have hlog2_lt : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hxpi : x * Real.pi ≤ (1 / 28 : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right hx28 Real.pi_pos.le
  linarith only [hlim_le, hbd_le, hlog2_lt, hpi_gt, hxpi]

private lemma hasDerivAt_petal (n : ℕ) (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 < Real.cos ((n : ℝ) * t)) :
    HasDerivAt (fun s : ℝ =>
        (((2 * Real.cos ((n : ℝ) * s)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((s : ℂ) * Complex.I))
      (((((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / Real.cos ((n : ℝ) * t) : ℝ) : ℂ) *
        ((-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I)) *
        Complex.exp ((t : ℂ) * Complex.I)) t := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2c : 0 < 2 * Real.cos ((n : ℝ) * t) := by linarith
  have hcos : HasDerivAt (fun s : ℝ => 2 * Real.cos ((n : ℝ) * s))
      (-2 * (n : ℝ) * Real.sin ((n : ℝ) * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    exact (((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t h1).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hr : HasDerivAt (fun s : ℝ => (2 * Real.cos ((n : ℝ) * s)) ^ (1 / (n : ℝ)))
      ((1 / (n : ℝ)) * (2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) *
        (-2 * (n : ℝ) * Real.sin ((n : ℝ) * t))) t :=
    (hcos.rpow_const (Or.inl h2c.ne')).congr_deriv (by ring)
  have hr_simp : (1 / (n : ℝ)) * (2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) *
      (-2 * (n : ℝ) * Real.sin ((n : ℝ) * t)) =
      -((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / Real.cos ((n : ℝ) * t)) *
        Real.sin ((n : ℝ) * t) := by
    rw [Real.rpow_sub h2c, Real.rpow_one]
    field_simp [hn_pos.ne', ht.ne']
  rw [hr_simp] at hr
  have hrC : HasDerivAt (fun s : ℝ => (((2 * Real.cos ((n : ℝ) * s)) ^ (1 / (n : ℝ)) : ℝ) : ℂ))
      (((-((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / Real.cos ((n : ℝ) * t)) *
        Real.sin ((n : ℝ) * t) : ℝ) : ℂ)) t :=
    hr.ofReal_comp
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  refine (hrC.mul hexp).congr_deriv ?_
  have hcne : Complex.cos ((n : ℂ) * (t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [hcne]

private lemma norm_petal_deriv (n : ℕ) {t : ℝ} (ht : 0 < Real.cos ((n : ℝ) * t)) :
    ‖((((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / Real.cos ((n : ℝ) * t) : ℝ) : ℂ) *
      ((-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I)) *
      Complex.exp ((t : ℂ) * Complex.I)‖ =
    2 ^ (1 / (n : ℝ)) * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
  have h2c : 0 < 2 * Real.cos ((n : ℝ) * t) := by linarith
  have hsc : ‖(-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I‖ = 1 := by
    have hsq : ‖(-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.neg_im,
        Complex.mul_im]
      nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)]
    nlinarith [norm_nonneg ((-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I), hsq]
  have hexp : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  rw [norm_mul, norm_mul, hsc, hexp, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos h2c _).le ht.le),
    Real.mul_rpow two_pos.le ht.le, mul_div_assoc, Real.rpow_sub ht, Real.rpow_one]

private lemma model_lemniscateLength_le (n : ℕ) (hn : 1 ≤ n) :
    Erdos114.lemniscateLength (X ^ n - 1) ≤
      ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let γ : ℝ → ℂ := fun t =>
    (((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let g : ℝ → ℝ := fun t =>
    2 ^ (1 / (n : ℝ)) * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1)
  let S : Set ℂ := γ '' Set.Ico 0 (Real.pi / (2 * (n : ℝ)))
  have hcover : Erdos114.lemniscate (X ^ n - 1) ⊆
      ({0} : Set ℂ) ∪
      (⋃ k ∈ Finset.range n,
        ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S ∪
         (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
           starRingEnd ℂ z) '' S)) := by
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inl (by simp [hz0])
    · right
      have hnorm : ‖z ^ n - 1‖ = 1 := by
        simpa [Erdos114.lemniscate] using hz
      have hzn0 : ‖z‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hz0)
      set θ : ℝ := Complex.arg z
      have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      have hzn_polar : z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [hz_polar]
        rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
        congr 2
        ring
      have hcos_eq : ‖z‖ ^ n = 2 * Real.cos ((n : ℝ) * θ) := by
        have hsq : ‖z ^ n - 1‖ ^ 2 = 1 := by rw [hnorm]; norm_num
        rw [← Complex.normSq_eq_norm_sq, hzn_polar, Complex.normSq_apply] at hsq
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, sub_zero, Complex.one_re,
          Complex.sub_im, Complex.mul_im, zero_mul, add_zero, Complex.one_im] at hsq
        have htrig := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
        have hfac : ‖z‖ ^ n * (‖z‖ ^ n - 2 * Real.cos ((n : ℝ) * θ)) = 0 := by
          linear_combination hsq - (‖z‖ ^ n) ^ 2 * htrig
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact absurd h0 hzn0
        · linarith
      have hcos_pos : 0 < Real.cos ((n : ℝ) * θ) := by
        have hpos : 0 < ‖z‖ ^ n := pow_pos (norm_pos_iff.mpr hz0) n
        linarith
      let m : ℤ := ⌊((n : ℝ) * θ + Real.pi) / (2 * Real.pi)⌋
      let u : ℝ := (n : ℝ) * θ - 2 * Real.pi * (m : ℝ)
      have hu_range : -Real.pi ≤ u ∧ u < Real.pi := by
        have hfl := Int.floor_le (((n : ℝ) * θ + Real.pi) / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (((n : ℝ) * θ + Real.pi) / (2 * Real.pi))
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        rw [le_div_iff₀ h2pi] at hfl
        rw [div_lt_iff₀ h2pi] at hlt
        exact ⟨by linarith, by linarith⟩
      have hcos_u : Real.cos u = Real.cos ((n : ℝ) * θ) := by
        have hper : (n : ℝ) * θ = u + (m : ℤ) * (2 * Real.pi) := by simp only [u]; ring
        rw [hper, Real.cos_add_int_mul_two_pi]
      have hu_half : -Real.pi / 2 < u ∧ u < Real.pi / 2 := by
        have hcu : 0 < Real.cos u := hcos_u.symm ▸ hcos_pos
        constructor
        · by_contra hle
          push Not at hle
          have hcos_le : Real.cos (-u) ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith : Real.pi / 2 ≤ -u) (by linarith [hu_range.1])
          rw [Real.cos_neg] at hcos_le
          linarith
        · by_contra hle
          push Not at hle
          have hcos_le : Real.cos u ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hu_range.2])
          linarith
      let k : ℕ := (m % (n : ℤ)).toNat
      have hk_lt : k < n := by
        have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
        have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
        omega
      have hk_int : (k : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
      have hq_eq : (m : ℤ) = (k : ℤ) + (n : ℤ) * (m / (n : ℤ)) := by
        rw [hk_int]; linarith [Int.emod_add_mul_ediv m (n : ℤ)]
      have hθ_eq : θ = 2 * Real.pi * (k : ℝ) / (n : ℝ) + u / (n : ℝ) +
          2 * Real.pi * ((m / (n : ℤ) : ℤ) : ℝ) := by
        have hm_real : (m : ℝ) = (k : ℝ) + (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hq_eq
        have hu_eq : (n : ℝ) * θ = u + 2 * Real.pi * (m : ℝ) := by simp only [u]; ring
        rw [hm_real] at hu_eq
        field_simp [hn_pos.ne']
        linarith
      have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
            Complex.exp (((u / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [hθ_eq]
        have hrew : (((2 * Real.pi * (k : ℝ) / (n : ℝ) + u / (n : ℝ) +
            2 * Real.pi * ((m / (n : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
            (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) +
              ((u / (n : ℝ) : ℝ) : ℂ) * Complex.I) +
            ((m / (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
      have hnorm_z : ‖z‖ = (2 * Real.cos u) ^ (1 / (n : ℝ)) := by
        have h1 : ‖z‖ ^ n = 2 * Real.cos u := hcos_u.symm ▸ hcos_eq
        have h2 : (‖z‖ ^ (n : ℝ)) ^ (1 / (n : ℝ)) = ‖z‖ := by
          rw [← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
        rw [← h2, Real.rpow_natCast, h1]
      refine Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
      by_cases hu0 : 0 ≤ u
      · left
        refine ⟨γ (u / (n : ℝ)), ⟨u / (n : ℝ), ⟨div_nonneg hu0 hn_pos.le, ?_⟩, rfl⟩, ?_⟩
        · rw [div_lt_div_iff₀ hn_pos (by positivity)]
          nlinarith [hu_half.2]
        · dsimp [γ]
          rw [mul_div_cancel₀ u hn_pos.ne']
          conv_rhs => rw [hz_polar, hexp_θ, hnorm_z]
          ring
      · right
        push Not at hu0
        refine ⟨γ (-u / (n : ℝ)), ⟨-u / (n : ℝ), ⟨div_nonneg (by linarith) hn_pos.le, ?_⟩, rfl⟩, ?_⟩
        · rw [div_lt_div_iff₀ hn_pos (by positivity)]
          nlinarith [hu_half.1]
        · dsimp [γ]
          rw [mul_div_cancel₀ (-u) hn_pos.ne', Real.cos_neg, map_mul, Complex.conj_ofReal,
            ← Complex.exp_conj]
          have hconj : starRingEnd ℂ (((-u / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
              ((u / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
            rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
            push_cast; ring
          rw [hconj]
          conv_rhs => rw [hz_polar, hexp_θ, hnorm_z]
          ring
  have hlen_le : Erdos114.lemniscateLength (X ^ n - 1) ≤ (2 * (n : ENNReal)) * μH[1] S := by
    rw [Erdos114.lemniscateLength]
    have h0 : μH[1] ({0} : Set ℂ) = 0 := by
      have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
      exact (Set.finite_singleton 0).measure_zero _
    have hrot : ∀ k : ℕ,
        μH[1] ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S) =
        μH[1] S := by
      intro k
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
      have hω : ‖ω‖ = 1 := by
        have hrew : 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
            (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        simp only [ω, hrew, Complex.norm_exp_ofReal_mul_I]
      have hne : ω ≠ 0 := by intro h; simp [h] at hω
      let e : ℂ ≃ᵢ ℂ :=
        { toFun := fun z => ω * z
          invFun := fun z => ω⁻¹ * z
          left_inv := fun z => by simp [hne]
          right_inv := fun z => by simp [hne]
          isometry_toFun := Isometry.of_dist_eq fun a b => by
            rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hω, one_mul] }
      exact e.hausdorffMeasure_image 1 S
    have hconj : ∀ k : ℕ,
        μH[1] ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
          starRingEnd ℂ z) '' S) = μH[1] S := by
      intro k
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
      have hω : ‖ω‖ = 1 := by
        have hrew : 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
            (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        simp only [ω, hrew, Complex.norm_exp_ofReal_mul_I]
      have hne : ω ≠ 0 := by intro h; simp [h] at hω
      let e : ℂ ≃ᵢ ℂ :=
        { toFun := fun z => ω * starRingEnd ℂ z
          invFun := fun z => starRingEnd ℂ (ω⁻¹ * z)
          left_inv := fun z => by simp [hne]
          right_inv := fun z => by simp [hne]
          isometry_toFun := Isometry.of_dist_eq fun a b => by
            rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hω, one_mul, ← map_sub,
              Complex.norm_conj] }
      exact e.hausdorffMeasure_image 1 S
    calc μH[1] (Erdos114.lemniscate (X ^ n - 1))
        ≤ μH[1] (({0} : Set ℂ) ∪
            (⋃ k ∈ Finset.range n,
              ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S ∪
               (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
                 starRingEnd ℂ z) '' S))) := measure_mono hcover
      _ ≤ μH[1] ({0} : Set ℂ) +
          μH[1] (⋃ k ∈ Finset.range n,
            ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S ∪
             (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
               starRingEnd ℂ z) '' S)) := measure_union_le _ _
      _ ≤ 0 + ∑ k ∈ Finset.range n,
            μH[1] ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S ∪
              (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
                starRingEnd ℂ z) '' S) := by
          rw [h0, zero_add, zero_add]
          exact measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (μH[1] S + μH[1] S) := by
          rw [zero_add]
          refine Finset.sum_le_sum fun k _ => ?_
          calc μH[1] _ ≤ μH[1] _ + μH[1] _ := measure_union_le _ _
            _ = μH[1] S + μH[1] S := by rw [hrot k, hconj k]
      _ = (2 * (n : ENNReal)) * μH[1] S := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hsub_le : ∀ a : ℝ, 0 < a → a < Real.pi / (2 * (n : ℝ)) →
      μH[1] (γ '' Set.Icc 0 a) ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..a, g t) := by
    intro a ha0 ha_lt
    have hcos_pos_on : ∀ t ∈ Set.Icc (0 : ℝ) a, 0 < Real.cos ((n : ℝ) * t) := by
      intro t ht
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · nlinarith [ht.1, Real.pi_pos]
      · have : (n : ℝ) * a < Real.pi / 2 := by
          rw [lt_div_iff₀ (by positivity)] at ha_lt; linarith
        nlinarith [ht.2]
    have hg_mono : MonotoneOn g (Set.Icc 0 a) := by
      intro t1 ht1 t2 ht2 h12
      dsimp [g]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
      have hcos_anti : Real.cos ((n : ℝ) * t2) ≤ Real.cos ((n : ℝ) * t1) := by
        refine Real.antitoneOn_cos ?_ ?_ (mul_le_mul_of_nonneg_left h12 hn_pos.le)
        · refine ⟨mul_nonneg hn_pos.le ht1.1, ?_⟩
          have : (n : ℝ) * a < Real.pi / 2 := by
            rw [lt_div_iff₀ (by positivity)] at ha_lt; linarith
          nlinarith [ht1.2, Real.pi_pos]
        · refine ⟨mul_nonneg hn_pos.le ht2.1, ?_⟩
          have : (n : ℝ) * a < Real.pi / 2 := by
            rw [lt_div_iff₀ (by positivity)] at ha_lt; linarith
          nlinarith [ht2.2, Real.pi_pos]
      have hexp_le : 1 / (n : ℝ) - 1 ≤ 0 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ this hn_pos.le
        linarith
      exact Real.rpow_le_rpow_of_nonpos (hcos_pos_on t2 ht2) hcos_anti hexp_le
    have hg_cont : ContinuousOn g (Set.Icc 0 a) := by
      refine continuousOn_const.mul ?_
      refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.rpow_const ?_
      intro t ht
      exact Or.inl (hcos_pos_on t ht).ne'
    have hg_int : IntervalIntegrable g volume 0 a :=
      (hg_cont.mono (by rw [Set.uIcc_of_le ha0.le])).intervalIntegrable
    have hforM : ∀ M : ℕ, 1 ≤ M →
        μH[1] (γ '' Set.Icc 0 a) ≤
          ENNReal.ofReal ((∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ))) := by
      intro M hM
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
      have hpart : Set.Icc 0 a ⊆
          ⋃ j ∈ Finset.range M, Set.Icc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) := by
        intro t ht
        by_cases hta : t = a
        · refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.sub_lt hM zero_lt_one)) ?_
          rw [hta, Nat.sub_add_cancel hM]
          refine ⟨?_, by rw [mul_div_cancel_left₀ a hM_pos.ne']⟩
          rw [div_le_iff₀ hM_pos]
          have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
          nlinarith [ha0]
        · let j : ℕ := Nat.floor (t * (M : ℝ) / a)
          have hj_lt : j < M := by
            rw [Nat.floor_lt (div_nonneg (mul_nonneg ht.1 hM_pos.le) ha0.le)]
            rw [div_lt_iff₀ ha0]
            have : t < a := lt_of_le_of_ne ht.2 hta
            nlinarith [hM_pos]
          refine Set.mem_biUnion (Finset.mem_range.mpr hj_lt) ?_
          constructor
          · have hfl := Nat.floor_le (div_nonneg (mul_nonneg ht.1 hM_pos.le) ha0.le)
            rw [le_div_iff₀ ha0] at hfl
            rw [div_le_iff₀ hM_pos]
            nlinarith
          · have hlt := Nat.lt_floor_add_one (t * (M : ℝ) / a)
            rw [div_lt_iff₀ ha0] at hlt
            rw [le_div_iff₀ hM_pos]
            push_cast
            nlinarith
      have hpiece : ∀ j ∈ Finset.range M,
          μH[1] (γ '' Set.Icc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))) ≤
            ENNReal.ofReal (g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ))) := by
        intro j hj
        have hj_lt : j < M := Finset.mem_range.mp hj
        set t0 : ℝ := (j : ℝ) * a / (M : ℝ)
        set t1 : ℝ := ((j + 1 : ℕ) : ℝ) * a / (M : ℝ)
        have ht01 : t0 ≤ t1 := by
          dsimp [t0, t1]
          rw [div_le_div_iff_of_pos_right hM_pos]
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          nlinarith [ha0]
        have hsubI : Set.Icc t0 t1 ⊆ Set.Icc 0 a := by
          intro t ht
          refine ⟨le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg j) ha0.le) hM_pos.le) ht.1, ?_⟩
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt
          have ht1_le : t1 ≤ a := by
            dsimp [t1]; rw [div_le_iff₀ hM_pos]; nlinarith [ha0]
          exact ht.2.trans ht1_le
        have hgt1_nn : 0 ≤ g t1 :=
          mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
            (Real.rpow_pos_of_pos (hcos_pos_on t1 (hsubI ⟨ht01, le_rfl⟩)) _).le
        let K : NNReal := ⟨g t1, hgt1_nn⟩
        have hlip : LipschitzOnWith K γ (Set.Icc t0 t1) := by
          refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc t0 t1)
            (fun t ht => (hasDerivAt_petal n hn (hcos_pos_on t (hsubI ht))).hasDerivWithinAt)
            (fun t ht => ?_)
          change ‖_‖ ≤ g t1
          rw [norm_petal_deriv n (hcos_pos_on t (hsubI ht))]
          exact hg_mono (hsubI ht) (hsubI ⟨ht01, le_rfl⟩) ht.2
        have himg := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
        rw [ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc] at himg
        have hdiff : t1 - t0 = a / (M : ℝ) := by
          dsimp [t0, t1]; push_cast; ring
        rw [hdiff] at himg
        have hK_eq : (K : ENNReal) = ENNReal.ofReal (g t1) :=
          (ENNReal.ofReal_eq_coe_nnreal hgt1_nn).symm
        rw [hK_eq, ← ENNReal.ofReal_mul hgt1_nn] at himg
        exact himg
      have hsum_le : ∑ j ∈ Finset.range M, g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ)) ≤
          (∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ)) := by
        have hsplit_sum :
            ∑ j ∈ Finset.range M, g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ)) =
            (∑ j ∈ Finset.range (M - 1), g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ))) +
            g a * (a / (M : ℝ)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hM, Finset.sum_range_succ]
          rw [Nat.sub_add_cancel hM, mul_div_cancel_left₀ a hM_pos.ne']
        rw [hsplit_sum]
        have h_int_ge :
            ∑ j ∈ Finset.range (M - 1), g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ)) ≤
            ∫ t in (0 : ℝ)..a, g t := by
          have hsum_int :
              ∑ j ∈ Finset.range M,
                ∫ t in ((j : ℝ) * a / (M : ℝ))..(((j + 1 : ℕ) : ℝ) * a / (M : ℝ)), g t =
              ∫ t in (0 : ℝ)..a, g t := by
            have h := intervalIntegral.sum_integral_adjacent_intervals
              (a := fun j : ℕ => (j : ℝ) * a / (M : ℝ)) (f := g) (μ := volume) (n := M)
              (fun j hj => by
                have hsubI : Set.uIcc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) ⊆
                    Set.uIcc 0 a := by
                  have hle : (j : ℝ) * a / (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * a / (M : ℝ) := by
                    rw [div_le_div_iff_of_pos_right hM_pos]
                    have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
                    nlinarith [ha0]
                  rw [Set.uIcc_of_le hle, Set.uIcc_of_le ha0.le]
                  intro t ht
                  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
                  exact ⟨le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg j) ha0.le) hM_pos.le) ht.1,
                    ht.2.trans (by rw [div_le_iff₀ hM_pos]; nlinarith [ha0])⟩
                exact hg_int.mono_set hsubI)
            simpa [mul_div_cancel_left₀ a hM_pos.ne'] using h
          rw [← hsum_int]
          have hfirst_nn : 0 ≤ ∫ t in (0 : ℝ)..(a / (M : ℝ)), g t := by
            refine intervalIntegral.integral_nonneg (div_nonneg ha0.le hM_pos.le) fun t ht => ?_
            have htI : t ∈ Set.Icc 0 a := ⟨ht.1, ht.2.trans (div_le_self ha0.le (by exact_mod_cast hM))⟩
            exact mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
              (Real.rpow_pos_of_pos (hcos_pos_on t htI) _).le
          have hshift :
              ∑ j ∈ Finset.range M,
                ∫ t in ((j : ℝ) * a / (M : ℝ))..(((j + 1 : ℕ) : ℝ) * a / (M : ℝ)), g t =
              (∫ t in (0 : ℝ)..(a / (M : ℝ)), g t) +
              ∑ j ∈ Finset.range (M - 1),
                ∫ t in (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))..(((j + 2 : ℕ) : ℝ) * a / (M : ℝ)), g t := by
            conv_lhs => rw [← Nat.sub_add_cancel hM, Finset.sum_range_succ']
            rw [Nat.sub_add_cancel hM]
            simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.cast_one, one_mul]
            rw [add_comm]
          rw [hshift]
          have hterm_le :
              ∑ j ∈ Finset.range (M - 1), g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ)) ≤
              ∑ j ∈ Finset.range (M - 1),
                ∫ t in (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))..(((j + 2 : ℕ) : ℝ) * a / (M : ℝ)), g t := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < M - 1 := Finset.mem_range.mp hj
            set s0 : ℝ := ((j + 1 : ℕ) : ℝ) * a / (M : ℝ)
            set s1 : ℝ := ((j + 2 : ℕ) : ℝ) * a / (M : ℝ)
            have hs01 : s0 ≤ s1 := by
              dsimp [s0, s1]
              rw [div_le_div_iff_of_pos_right hM_pos]
              have : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + 1)
              nlinarith [ha0]
            have hsubI : Set.Icc s0 s1 ⊆ Set.Icc 0 a := by
              intro t ht
              have hj2 : ((j + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j + 2 ≤ M by omega)
              exact ⟨le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) hM_pos.le) ht.1,
                ht.2.trans (by dsimp [s1]; rw [div_le_iff₀ hM_pos]; nlinarith [ha0])⟩
            have hdiff : s1 - s0 = a / (M : ℝ) := by
              dsimp [s0, s1]; push_cast; ring
            have hconst : ∫ _t in s0..s1, g s0 = g s0 * (a / (M : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, mul_comm]
            rw [← hconst]
            refine intervalIntegral.integral_mono_on hs01 intervalIntegrable_const
              (hg_int.mono_set (by rw [Set.uIcc_of_le hs01, Set.uIcc_of_le ha0.le]; exact hsubI))
              fun t ht => hg_mono (hsubI ⟨le_rfl, hs01⟩) (hsubI ht) ht.1
          linarith
        linarith
      calc μH[1] (γ '' Set.Icc 0 a)
          ≤ μH[1] (⋃ j ∈ Finset.range M,
              γ '' Set.Icc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))) := by
            refine measure_mono ?_
            rintro _ ⟨t, ht, rfl⟩
            obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp (hpart ht)
            exact Set.mem_iUnion₂.mpr ⟨j, hj, t, htj, rfl⟩
        _ ≤ ∑ j ∈ Finset.range M,
              μH[1] (γ '' Set.Icc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.range M,
              ENNReal.ofReal (g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ))) :=
            Finset.sum_le_sum hpiece
        _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
              g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j hj
            have hj_lt : j < M := Finset.mem_range.mp hj
            have ht1I : ((j + 1 : ℕ) : ℝ) * a / (M : ℝ) ∈ Set.Icc 0 a := by
              have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt
              exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) hM_pos.le,
                by rw [div_le_iff₀ hM_pos]; nlinarith [ha0]⟩
            exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
              (Real.rpow_pos_of_pos (hcos_pos_on _ ht1I) _).le) (div_nonneg ha0.le hM_pos.le)
        _ ≤ ENNReal.ofReal ((∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ))) :=
            ENNReal.ofReal_le_ofReal hsum_le
    have htend : Tendsto (fun M : ℕ =>
        ENNReal.ofReal ((∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ))))
        atTop (𝓝 (ENNReal.ofReal (∫ t in (0 : ℝ)..a, g t))) := by
      have h1 : Tendsto (fun M : ℕ => g a * (a / (M : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul (g a)
      have h2 : Tendsto (fun M : ℕ => (∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ)))
          atTop (𝓝 (∫ t in (0 : ℝ)..a, g t)) := by
        simpa using tendsto_const_nhds.add h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hforM⟩)
  have hint_le : ∀ a : ℝ, 0 < a → a < Real.pi / (2 * (n : ℝ)) →
      ∫ t in (0 : ℝ)..a, g t ≤
        (1 / (2 * (n : ℝ))) *
          (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
            Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by
    intro a ha0 ha_lt
    have hna_lt : (n : ℝ) * a < Real.pi / 2 := by
      rw [lt_div_iff₀ (by positivity)] at ha_lt; linarith
    have hbg := real_Gamma_mul_Gamma_eq_beta (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity)
    rw [Real.Gamma_one_half_eq] at hbg
    have hGpos : 0 < Real.Gamma ((1 + 1 / (n : ℝ)) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hbeta_eq :
        Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
          Real.Gamma ((1 + 1 / (n : ℝ)) / 2) =
        ∫ s in (0 : ℝ)..1, s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (1 / (2 * (n : ℝ)) - 1) := by
      rw [div_eq_iff hGpos.ne', show (1 + 1 / (n : ℝ)) / 2 = 1 / 2 + 1 / (2 * (n : ℝ)) by ring,
        show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num]
      linarith [hbg]
    have hbeta_int : IntervalIntegrable
        (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (1 / (2 * (n : ℝ)) - 1)) volume 0 1 := by
      have h := real_beta_integrable (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity)
      rwa [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
    have hcos_pos_on : ∀ t ∈ Set.Icc (0 : ℝ) a, 0 < Real.cos ((n : ℝ) * t) := by
      intro t ht
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, hna_lt]⟩
    have hg_cont : ContinuousOn g (Set.Icc 0 a) := by
      refine continuousOn_const.mul ?_
      refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.rpow_const ?_
      intro t ht; exact Or.inl (hcos_pos_on t ht).ne'
    have hδ_le : ∀ δ : ℝ, δ ∈ Set.Ioo 0 a →
        ∫ t in δ..a, g t ≤
          (1 / (2 * (n : ℝ))) * (2 ^ (1 / (n : ℝ)) *
            ∫ s in (0 : ℝ)..1, s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (1 / (2 * (n : ℝ)) - 1)) := by
      intro δ hδ
      let φ : ℝ → ℝ := fun t => (Real.sin ((n : ℝ) * t)) ^ 2
      let φ' : ℝ → ℝ := fun t => 2 * (n : ℝ) * Real.sin ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)
      let ψ : ℝ → ℝ := fun s => s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (1 / (2 * (n : ℝ)) - 1)
      have hφ_deriv : ∀ t ∈ Set.uIcc δ a, HasDerivAt φ (φ' t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (n : ℝ)
        have h2 := (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t h1
        exact (h2.pow 2).congr_deriv (by dsimp [φ']; ring)
      have hφ'_cont : ContinuousOn φ' (Set.uIcc δ a) := by
        exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
      have hsin_pos : ∀ t ∈ Set.uIcc δ a, 0 < Real.sin ((n : ℝ) * t) := by
        intro t ht
        rw [Set.uIcc_of_le hδ.2.le] at ht
        exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1, hδ.1]) (by nlinarith [ht.2, hna_lt, Real.pi_pos])
      have hcos_pos : ∀ t ∈ Set.uIcc δ a, 0 < Real.cos ((n : ℝ) * t) := by
        intro t ht
        rw [Set.uIcc_of_le hδ.2.le] at ht
        exact hcos_pos_on t ⟨le_trans hδ.1.le ht.1, ht.2⟩
      have hψ_cont : ContinuousOn ψ (φ '' Set.uIcc δ a) := by
        rintro s ⟨t, ht, rfl⟩
        have hs0 : 0 < φ t := pow_pos (hsin_pos t ht) 2
        have h1s : 0 < 1 - φ t := by
          have : 1 - φ t = (Real.cos ((n : ℝ) * t)) ^ 2 := by
            dsimp [φ]; linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)]
          rw [this]; exact pow_pos (hcos_pos t ht) 2
        exact ((continuousAt_id.rpow_const (Or.inl hs0.ne')).mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1s.ne'))).continuousWithinAt
      have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hψ_cont
      have hpt : ∀ t ∈ Set.uIcc δ a, ψ (φ t) * φ' t =
          2 * (n : ℝ) * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
        intro t ht
        have hs : 0 < Real.sin ((n : ℝ) * t) := hsin_pos t ht
        have hc : 0 < Real.cos ((n : ℝ) * t) := hcos_pos t ht
        have h1m : 1 - φ t = (Real.cos ((n : ℝ) * t)) ^ 2 := by
          dsimp [φ]; linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)]
        dsimp [ψ, φ']
        rw [h1m]
        have h1 : (Real.sin ((n : ℝ) * t) ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sin ((n : ℝ) * t))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
            show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        have h2 : (Real.cos ((n : ℝ) * t) ^ 2) ^ (1 / (2 * (n : ℝ)) - 1) =
            (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
          congr 1; push_cast; field_simp [hn_pos.ne']
        rw [h1, h2]
        have h3 : (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 2) * Real.cos ((n : ℝ) * t) =
            (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one (Real.cos ((n : ℝ) * t))]
          rw [← Real.rpow_add hc]; congr 1; ring
        have hmul : (Real.sin ((n : ℝ) * t))⁻¹ * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 2) *
            (2 * (n : ℝ) * Real.sin ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)) =
            2 * (n : ℝ) * ((Real.sin ((n : ℝ) * t))⁻¹ * Real.sin ((n : ℝ) * t)) *
              ((Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 2) * Real.cos ((n : ℝ) * t)) := by ring
        rw [hmul, inv_mul_cancel₀ hs.ne', mul_one, h3]
      have hcomp_eq : 2 * (n : ℝ) * ∫ t in δ..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) =
          ∫ s in φ δ..φ a, ψ s := by
        rw [← intervalIntegral.integral_const_mul, ← hsub]
        exact intervalIntegral.integral_congr fun t ht => (hpt t ht).symm
      have hφ_le : φ δ ≤ φ a := by
        dsimp [φ]
        have hsin_le : Real.sin ((n : ℝ) * δ) ≤ Real.sin ((n : ℝ) * a) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by nlinarith [hδ.1, Real.pi_pos]) hna_lt.le (mul_le_mul_of_nonneg_left hδ.2.le hn_pos.le)
        exact pow_le_pow_left₀ (hsin_pos δ (Set.left_mem_uIcc)).le hsin_le 2
      have hφδ0 : 0 ≤ φ δ := sq_nonneg _
      have hφa1 : φ a ≤ 1 := Real.sin_sq_le_one _
      have hsub_int : ∫ s in φ δ..φ a, ψ s ≤ ∫ s in (0 : ℝ)..1, ψ s := by
        have hi0 : IntervalIntegrable ψ volume 0 (φ δ) :=
          hbeta_int.mono_set (by rw [Set.uIcc_of_le hφδ0, Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨hs.1, hs.2.trans (hφ_le.trans hφa1)⟩)
        have hi1 : IntervalIntegrable ψ volume (φ δ) (φ a) :=
          hbeta_int.mono_set (by rw [Set.uIcc_of_le hφ_le, Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨hφδ0.trans hs.1, hs.2.trans hφa1⟩)
        have hi2 : IntervalIntegrable ψ volume (φ a) 1 :=
          hbeta_int.mono_set (by rw [Set.uIcc_of_le hφa1, Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨(hφδ0.trans hφ_le).trans hs.1, hs.2⟩)
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi0 hi1
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hi0.trans hi1) hi2
        have hnn0 : 0 ≤ ∫ s in (0 : ℝ)..φ δ, ψ s :=
          intervalIntegral.integral_nonneg hφδ0 fun s hs =>
            mul_nonneg (Real.rpow_nonneg hs.1 _) (Real.rpow_nonneg (by linarith [hs.2, hφ_le, hφa1]) _)
        have hnn2 : 0 ≤ ∫ s in φ a..1, ψ s :=
          intervalIntegral.integral_nonneg hφa1 fun s hs =>
            mul_nonneg (Real.rpow_nonneg ((hφδ0.trans hφ_le).trans hs.1) _)
              (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        linarith
      have hgd : ∫ t in δ..a, g t =
          2 ^ (1 / (n : ℝ)) * ∫ t in δ..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
        dsimp [g]; exact intervalIntegral.integral_const_mul _ _
      rw [hgd]
      have hdiv : ∫ t in δ..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) ≤
          (1 / (2 * (n : ℝ))) * ∫ s in (0 : ℝ)..1, ψ s := by
        have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h2n_pos]
        linarith [hcomp_eq, hsub_int]
      have hmul := mul_le_mul_of_nonneg_left hdiv (Real.rpow_pos_of_pos two_pos (1 / (n : ℝ))).le
      linarith
    have hg_int : IntervalIntegrable g volume 0 a :=
      (hg_cont.mono (by rw [Set.uIcc_of_le ha0.le])).intervalIntegrable
    have htend : Tendsto (fun δ : ℝ => ∫ t in δ..a, g t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in (0 : ℝ)..a, g t)) := by
      have hcont : ContinuousOn (fun x : ℝ => ∫ t in (0 : ℝ)..x, g t) (Set.Icc 0 a) := by
        simpa [Set.uIcc_of_le ha0.le] using
          intervalIntegral.continuousOn_primitive_interval' hg_int (by simp [ha0.le])
      have h0 : Tendsto (fun δ : ℝ => ∫ t in (0 : ℝ)..δ, g t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc0 := (hcont 0 ⟨le_rfl, ha0.le⟩).tendsto
        rw [intervalIntegral.integral_same] at hc0
        refine hc0.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT ha0] with δ hδ
        exact ⟨hδ.1.le, hδ.2.le⟩
      have hsub := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..a, g t)).sub h0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ha0] with δ hδ
      have hi1 : IntervalIntegrable g volume 0 δ :=
        hg_int.mono_set (by rw [Set.uIcc_of_le hδ.1.le, Set.uIcc_of_le ha0.le]; intro t ht; exact ⟨ht.1, ht.2.trans hδ.2.le⟩)
      have hi2 : IntervalIntegrable g volume δ a :=
        hg_int.mono_set (by rw [Set.uIcc_of_le hδ.2.le, Set.uIcc_of_le ha0.le]; intro t ht; exact ⟨hδ.1.le.trans ht.1, ht.2⟩)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hlim := le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT ha0] with δ hδ
      exact hδ_le δ hδ)
    have hrew : 2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) =
        2 ^ (1 / (n : ℝ)) * (Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
          Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by ring
    rw [hrew, hbeta_eq]
    exact hlim
  let A : ℕ → ℝ := fun m => (1 - 1 / ((m + 2 : ℕ) : ℝ)) * (Real.pi / (2 * (n : ℝ)))
  have hA_mono : Monotone A := by
    intro i j hij
    dsimp [A]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ 1 / ((i + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
    linarith
  have hS_eq : S = ⋃ m : ℕ, γ '' Set.Icc 0 (A m) := by
    ext z
    simp only [S, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hpos : 0 < Real.pi / (2 * (n : ℝ)) - t := sub_pos.mpr ht1
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hpos (show 0 < Real.pi / (2 * (n : ℝ)) by positivity))
      refine ⟨m, t, ⟨ht0, ?_⟩, rfl⟩
      dsimp [A]
      have hle : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (m + 1))
      rw [lt_div_iff₀ (show 0 < Real.pi / (2 * (n : ℝ)) by positivity)] at hm
      have h1 : 1 / ((m + 2 : ℕ) : ℝ) * (Real.pi / (2 * (n : ℝ))) ≤
          1 / ((m + 1 : ℕ) : ℝ) * (Real.pi / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      have h2 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2] at hm
      linarith
    · rintro ⟨m, t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨t, ⟨ht0, lt_of_le_of_lt ht1 ?_⟩, rfl⟩
      dsimp [A]
      have h1 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
        linarith
      have hpi2n : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
      nlinarith [h1, hpi2n]
  have hS_le : μH[1] S ≤
      ENNReal.ofReal ((1 / (2 * (n : ℝ))) *
        (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
          Real.Gamma ((1 + 1 / (n : ℝ)) / 2))) := by
    rw [hS_eq]
    have hmon : Monotone (fun m : ℕ => γ '' Set.Icc 0 (A m)) :=
      fun i j hij => Set.image_mono (Set.Icc_subset_Icc_right (hA_mono hij))
    rw [hmon.measure_iUnion]
    refine iSup_le fun m => ?_
    have hAm0 : 0 < A m := by
      dsimp [A]
      have h1 : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (show 1 < m + 2 by omega)
      exact mul_pos (by linarith) (by positivity)
    have hAm_lt : A m < Real.pi / (2 * (n : ℝ)) := by
      dsimp [A]
      have h1 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
        linarith
      have hpi2n : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
      nlinarith [h1, hpi2n]
    exact (hsub_le (A m) hAm0 hAm_lt).trans (ENNReal.ofReal_le_ofReal (hint_le (A m) hAm0 hAm_lt))
  calc Erdos114.lemniscateLength (X ^ n - 1)
      ≤ (2 * (n : ENNReal)) * μH[1] S := hlen_le
    _ ≤ (2 * (n : ENNReal)) * ENNReal.ofReal ((1 / (2 * (n : ℝ))) *
          (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
            Real.Gamma ((1 + 1 / (n : ℝ)) / 2))) :=
        mul_le_mul_right hS_le _
    _ = ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
          Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by
        have h2n : (2 * (n : ENNReal)) = ENNReal.ofReal (2 * (n : ℝ)) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
        rw [h2n, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hn_pos.ne']


private lemma H_sq_le {n : ℕ} (hn : 2 ≤ n) :
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ n / Real.pi := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set x : ℝ := 1 / (n : ℝ)
  have hx0 : 0 < x := by positivity
  have h1x : 0 < 1 - x := by
    have : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  have hb : 0 < (1 - x) / 2 := by linarith
  have hb_le : (1 - x) / 2 ≤ 1 / 2 := by linarith
  have hGneg : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
    have := Real.Gamma_add_one (show -x ≠ 0 by linarith)
    rwa [show -x + 1 = 1 - x by ring] at this
  have hbg_b := real_Gamma_mul_Gamma_eq_beta hb hb
  have hbg_half := real_Gamma_mul_Gamma_eq_beta (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hadd_b : (1 - x) / 2 + (1 - x) / 2 = 1 - x := by ring
  rw [hadd_b, ← sq] at hbg_b
  have hhalf_val : ∫ t in (0 : ℝ)..1,
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) = Real.pi := by
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, one_mul,
      Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le] at hbg_half
    exact hbg_half.symm
  have hmono : ∫ t in (0 : ℝ)..1,
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤
      ∫ t in (0 : ℝ)..1,
      t ^ ((1 - x) / 2 - 1) * (1 - t) ^ ((1 - x) / 2 - 1) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (real_beta_integrable (by norm_num) (by norm_num))
      (real_beta_integrable hb hb) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [Real.zero_rpow (show (1 / 2 : ℝ) - 1 ≠ 0 by norm_num),
        Real.zero_rpow (show (1 - x) / 2 - 1 ≠ 0 by linarith)]
      simp
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp only [sub_self]
        rw [Real.zero_rpow (show (1 / 2 : ℝ) - 1 ≠ 0 by norm_num),
          Real.zero_rpow (show (1 - x) / 2 - 1 ≠ 0 by linarith)]
        simp
      · have h1t0 : 0 < 1 - t := sub_pos.mpr ht1
        have h1 : t ^ ((1 / 2 : ℝ) - 1) ≤ t ^ ((1 - x) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)
        have h2 : (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤ (1 - t) ^ ((1 - x) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge h1t0 (by linarith) (by linarith)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [hhalf_val] at hmono
  have hG1x : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos h1x
  have hGb : 0 < Real.Gamma ((1 - x) / 2) := Real.Gamma_pos_of_pos hb
  have hpi_le : Real.Gamma (1 - x) * Real.pi ≤ Real.Gamma ((1 - x) / 2) ^ 2 := by
    rw [hbg_b]
    exact mul_le_mul_of_nonneg_left hmono hG1x.le
  have hrew : -(Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2) =
      (n : ℝ) * Real.Gamma (1 - x) / Real.Gamma ((1 - x) / 2) ^ 2 := by
    have : -Real.Gamma (-x) = (n : ℝ) * Real.Gamma (1 - x) := by
      have : x * (n : ℝ) = 1 := one_div_mul_cancel hn_pos.ne'
      nlinarith [hGneg]
    rw [← neg_div, this]
  rw [hrew, div_le_div_iff₀ (pow_pos hGb 2) Real.pi_pos]
  nlinarith [hpi_le, hn_pos]


private lemma Un_le_two_n_add_two_pi {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
      Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 ≤ 2 * (n : ℝ) + 2 * Real.pi := by
  have h := H_sq_le hn
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmul : 2 * Real.pi *
      (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)) ≤
      2 * Real.pi * ((n : ℝ) / Real.pi) :=
    mul_le_mul_of_nonneg_left h h2pi.le
  have hrhs : 2 * Real.pi * ((n : ℝ) / Real.pi) = 2 * (n : ℝ) := by
    field_simp [Real.pi_pos.ne']
  have hlhs : 2 * Real.pi *
      (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)) =
      -(2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) := by
    ring
  linarith

end ModelAndUn

open Polynomial

/-- Unit-critical-value majorant (Eremenko-Hayman, lem:extremizers) for monic degree-n
polynomials. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧
      Erdos114.lemniscateLength Q ≤ Erdos114.lemniscateLength q ∧
      ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1

/-- Universal length bound (prop:new-mass) for monic degree-n polynomials with all critical
values on the unit circle and at least two distinct critical values. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hn Q hQ hdQ S
  have h_le_len :
      ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        S Q (Complex.exp (Complex.I * (θ : ℂ)))) ≤ Erdos114.lemniscateLength Q :=
    circle_inverse_speed_integral_le_lemniscateLength (by omega) hQ hdQ
  obtain ⟨q, hq, hdq, hlen, hunit⟩ := h1 n hn Q hQ hdQ
  have hq_le_Un :
      Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
        Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) := by
    by_cases hm : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y
    · exact h2 n hn q hq hdq hunit hm
    · have hv : ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ x : ℂ, q.derivative.IsRoot x → q.eval x = v := by
        by_cases he : ∃ y : ℂ, q.derivative.IsRoot y
        · obtain ⟨y, hy⟩ := he
          exact ⟨q.eval y, hunit y hy, fun x hx => by
            by_contra hne
            exact hm ⟨x, y, hx, hy, hne⟩⟩
        · exact ⟨1, norm_one, fun x hx => (he ⟨x, hx⟩).elim⟩
      obtain ⟨v, huv, hv⟩ := hv
      have hq_eq : Erdos114.lemniscateLength q = Erdos114.lemniscateLength (X ^ n - 1) := by
        simpa [hdq] using OMA.R_Erdos114_erdos_114_R1.length_eq_of_one_unit_critical_value
          q hq (hdq ▸ (by omega : 0 < n)) v huv hv
      rw [hq_eq]
      exact (model_lemniscateLength_le n (by omega)).trans
        (ENNReal.ofReal_le_ofReal (model_length_le_Un n hn))
  have h_le_bound :
      ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        S Q (Complex.exp (Complex.I * (θ : ℂ)))) ≤
      ENNReal.ofReal (2 * (n : ℝ) + 2 * Real.pi) :=
    h_le_len.trans (hlen.trans (hq_le_Un.trans
      (ENNReal.ofReal_le_ofReal (Un_le_two_n_add_two_pi (by omega)))))
  have hbound_nonneg : 0 ≤ 2 * (n : ℝ) + 2 * Real.pi := by positivity
  exact (ENNReal.ofReal_le_ofReal_iff hbound_nonneg).mp h_le_bound

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
