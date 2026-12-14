import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace Erdos114NewCrofton

open Polynomial MeasureTheory Set Metric Topology Real Filter
open scoped ENNReal NNReal

-- Section 1: 1D Hausdorff measure equals arc length for injective C1 curves in C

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


/-! Section 2: 1D Area Formula and 1D Crofton Formula -/

private lemma integral_abs_sin_sub (α : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α]
  simp only [sub_zero]
  have hper : Function.Periodic (fun u : ℝ => |Real.sin u|) Real.pi := by
    intro u
    simp [Real.sin_add_pi]
  have hshift := hper.intervalIntegral_add_eq (α - Real.pi) 0
  have h1 : α - Real.pi + Real.pi = α := by ring
  have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi, |Real.sin u| = Real.sin u := by
    intro u hu
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  rw [intervalIntegral.integral_congr hcongr, integral_sin]
  simp
  norm_num

private lemma im_exp_neg_mul (θ : ℝ) (w : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = ‖w‖ * Real.sin (Complex.arg w - θ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp ((Complex.arg w - θ : ℝ) * Complex.I) by
    push_cast
    rw [sub_mul, Complex.exp_sub, neg_mul, Complex.exp_neg]
    ring]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma lintegral_abs_im_exp_neg_mul (w : ℂ) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ENNReal.ofReal (2 * ‖w‖) := by
  have hpt : ∀ θ : ℝ, |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ‖w‖ * |Real.sin (Complex.arg w - θ)| := by
    intro θ
    rw [im_exp_neg_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
  simp_rw [hpt]
  have hcont : Continuous (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs
  have hint : IntegrableOn (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) (Set.Ioo 0 Real.pi) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun θ => by positivity)]
  rw [MeasureTheory.integral_const_mul, integral_abs_sin_sub, mul_comm]

private lemma det_smulRight_real (a : ℝ) :
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a).det = a := by
  rw [ContinuousLinearMap.det]
  have hlm : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) : ℝ →ₗ[ℝ] ℝ) =
      a • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [hlm, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]

private lemma area_formula_real {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, f' x ≠ 0 → HasStrictDerivAt f (f' x) x) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, ENNReal.ofReal |f' x| := by
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)
  have hLdet : ∀ x, (L x).det = f' x := fun x => det_smulRight_real (f' x)
  have hfd : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x := fun x hx => (hd x hx).hasFDerivWithinAt
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hbne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact empty_ne_univ this
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℝ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, f' x ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hne
    rw [iUnion_disjointed]
    have hdet : (L x).det ≠ 0 := by rw [hLdet]; exact hne
    let Llin := LinearMap.equivOfDetNeZero (L x : ℝ →ₗ[ℝ] ℝ) hdet
    let Lc : ℝ ≃L[ℝ] ℝ := Llin.toContinuousLinearEquiv
    have hL : (Lc : ℝ →L[ℝ] ℝ) = L x := by
      ext
      rfl
    have hst' : HasStrictFDerivAt f (Lc : ℝ →L[ℝ] ℝ) x := hL ▸ (hst x hx hne).hasStrictFDerivAt
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source
      (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (L x).det = 0 := by
    intro x hx
    rw [hLdet]
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hfd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)
  refine ⟨fun y => ∑' n, (f '' (s ∩ D n)).indicator 1 y, ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => measurable_one.indicator (himm n)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hpiece : ∀ n, ((f ⁻¹' {y} ∩ (s ∩ D n)).encard : ℝ≥0∞) =
        (f '' (s ∩ D n)).indicator 1 y := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hyn
        have : f ⁻¹' {f x} ∩ (s ∩ D n) = {x} := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨hz, hzs⟩
            exact inj n hzs hx hz
          · rintro rfl
            exact ⟨rfl, hx⟩
        rw [this, indicator_of_mem (mem_image_of_mem f hx)]
        simp
      · have : f ⁻¹' {y} ∩ (s ∩ D n) = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hz hzs hzD
          exact hyn ⟨z, ⟨hzs, hzD⟩, hz⟩
        rw [this, indicator_of_notMem hyn]
        simp
    have hfin : ∀ n, (f ⁻¹' {y} ∩ (s ∩ D n)).Finite := by
      intro n
      refine Set.Subsingleton.finite ?_
      intro a ha c hc
      exact inj n ha.2 hc.2 (ha.1.trans hc.1.symm)
    have hU : f ⁻¹' {y} ∩ s = ⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ⟨hxy, hxs⟩
        by_cases hx : x ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ⟨n, hxy, hxs, hn⟩
        · exact absurd ⟨x, ⟨hxs, hx⟩, hxy⟩ hy
      · rintro ⟨n, hxy, hxs, -⟩
        exact ⟨hxy, hxs⟩
    have hUm : MeasurableSet (⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n))) :=
      MeasurableSet.iUnion fun n => (hfin n).measurableSet
    rw [hU, ← Measure.count_apply hUm, measure_iUnion _ fun n => (hfin n).measurableSet]
    · refine tsum_congr fun n => ?_
      rw [Measure.count_apply (hfin n).measurableSet, hpiece]
    · intro i j hij
      exact (hDd hij).mono (fun z hz => hz.2.2) (fun z hz => hz.2.2)
  · rw [lintegral_tsum fun n => (measurable_one.indicator (himm n)).aemeasurable]
    simp_rw [lintegral_indicator_one (himm _)]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, ENNReal.ofReal |f' x| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by have := hs0 x hx; rw [hLdet] at this; simp [this])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      have hdet_eq : ∫⁻ x in s ∩ D n, ENNReal.ofReal |f' x| =
          ∫⁻ x in s ∩ D n, ENNReal.ofReal |(L x).det| :=
        setLIntegral_congr_fun (hs.inter (hDm n)) (fun x _ => by rw [hLdet])
      rw [hdet_eq, lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right

private lemma lintegral_encard_curve_proj {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (θ : ℝ) :
    AEMeasurable (fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞)) volume ∧
    ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      ∫⁻ r in s, ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im| := by
  let f : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im
  let f' : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im
  have hst : ∀ r ∈ s, HasStrictDerivAt f (f' r) r := by
    intro r hr
    have h1 : HasStrictDerivAt (fun t : ℝ => Complex.exp (-(θ : ℂ) * Complex.I) * γ t)
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r) r :=
      (hγ r hr).const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
    exact Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt r h1
  obtain ⟨g, hgm, hgae, hge⟩ := area_formula_real hs
    (fun r hr => (hst r hr).hasDerivAt.hasDerivWithinAt)
    (fun r hr _ => hst r hr)
  have hgae' : g =ᵐ[volume] fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) := by
    filter_upwards [hgae] with h hh
    rw [hh]
    congr 2
    ext r
    simp [f, and_comm]
  refine ⟨hgm.aemeasurable.congr hgae', ?_⟩
  rw [← hge]
  exact lintegral_congr_ae hgae'.symm

private lemma crofton_1d_curve {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (hγ'_cont : ContinuousOn γ' s) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      2 * ∫⁻ r in s, ENNReal.ofReal ‖γ' r‖ := by
  simp_rw [fun θ => (lintegral_encard_curve_proj hs hγ θ).2]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ (hγ'_cont.comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod_meas : MeasurableSet ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) :=
      measurableSet_Ioo.prod hs
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hrest]
    exact hcont.aemeasurable hprod_meas
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [lintegral_abs_im_exp_neg_mul]
  have h2 : ∀ r : ℝ, ENNReal.ofReal (2 * ‖γ' r‖) = 2 * ENNReal.ofReal ‖γ' r‖ := fun r => by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp_rw [h2]
  rw [lintegral_const_mul' 2 _ (by simp)]

/-! Section 3: Polynomial root branches on regular real open intervals -/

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

private lemma local_branches_at_reg {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    (hreg : ∀ z : ℂ, Q.eval z = (r₀ : ℂ) → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = (r : ℂ)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = (r : ℂ) → ∃ j, ψ j r = z) := by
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
      (∀ j, ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (ball (z i) ε) (ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, ball (z j) ε ⊆ (e j).source := fun j =>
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
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, (r₀ : ℂ) ∈ Uj j := fun j => by
    have ht : (r₀ : ℂ) ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (r₀ : ℂ) ∈ ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : (r₀ : ℂ) ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (r₀ : ℂ) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) (|r₀| + 1) (by positivity)
  let K : Set ℂ := closedBall 0 R \ ⋃ j : Fin n, ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - (r₀ : ℂ)‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - (r₀ : ℂ)‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - (r₀ : ℂ)‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  let δ := min (min (min (r₀ - a) (b - r₀)) δ₁) (min δ₂ 1)
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (r : ℂ)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), (r : ℂ) ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, ψ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : δ ≤ r₀ - a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro j
    have hmap : MapsTo (fun r : ℝ => (r : ℂ)) (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp Complex.continuous_ofReal.continuousOn hmap
  · intro j r hr
    exact he_symm_apply j (r : ℂ) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - (r₀ : ℂ)‖ < min δ₂ 1 := by
      rw [hw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : δ ≤ min δ₂ 1 := min_le_right _ _
      linarith
    have hwR : w ∈ closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      apply hR_bound
      rw [hw, Complex.norm_real, Real.norm_eq_abs]
      have hlt1 : |r - r₀| < 1 := by
        have := lt_of_lt_of_le hdist (min_le_right _ _)
        rwa [hw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
      have := abs_sub_abs_le_abs_sub r r₀
      linarith
    have hw_union : w ∈ ⋃ j : Fin n, ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith [lt_of_lt_of_le hdist (min_le_left _ _)]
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

private lemma unique_lift_on_uIcc {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = (r : ℂ) → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = (r : ℂ))
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = (r : ℂ))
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

private lemma exists_branches_on_Ioo {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = (r : ℂ) → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = (r : ℂ)) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) ((Q.derivative.eval (γ j r))⁻¹) r) ∧
      (∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = (r : ℂ) → ∃ j, γ j r = z) := by
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = (r : ℂ))
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = (r : ℂ)) ∧
        (∀ z : ℂ, Q.eval z = (c : ℂ) → ∃ k, ψ k c = z)) →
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
      have hcont_u : ContinuousOn (γ' j) (uIcc r₀ c ∪ uIcc c c') := by
        have h1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
          (hγc j).congr fun r hr => by simp [γ', hr]
        have h2 : ContinuousOn (γ' j) (uIcc c c') := by
          refine (hψc (perm j)).congr fun r hr => ?_
          dsimp [γ']
          split_ifs with hrc
          · have hsub_inter : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
              constructor
              · intro t ht
                rw [Set.mem_uIcc] at ht hrc ⊢
                rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hrc with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨by linarith, by linarith⟩
                  · exact Or.inr ⟨by linarith, by linarith⟩
                · rcases hrc with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨by linarith, by linarith⟩
                  · exact Or.inr ⟨by linarith, by linarith⟩
              · intro t ht
                rw [Set.mem_uIcc] at ht hr ⊢
                rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨by linarith, by linarith⟩
                  · exact Or.inr ⟨by linarith, by linarith⟩
                · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨by linarith, by linarith⟩
                  · exact Or.inr ⟨by linarith, by linarith⟩
            have hr_Ioo : r ∈ Ioo a b := by
              rw [Set.mem_uIcc] at hr
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hc'.2⟩
              · exact ⟨lt_of_lt_of_le hc'.1 h1, lt_of_le_of_lt h2 hc.2⟩
            exact (unique_lift_on_uIcc hc hr_Ioo hreg
              ((hγc j).mono hsub_inter.1) ((hψc (perm j)).mono hsub_inter.2)
              (fun t ht => hγQ j t (hsub_inter.1 ht))
              (fun t ht => hψQ (perm j) t (hsub_inter.2 ht))
              (hperm j).symm) r right_mem_uIcc
          · rfl
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      exact hcont_u.mono hsub
    · intro j r hr
      dsimp [γ']
      split_ifs with hrc
      · exact hγQ j r hrc
      · exact hψQ (perm j) r ((hsub hr).resolve_left hrc)
  have hGood_clopen : IsClopen {c : Ioo a b | Good c.1} := by
    have hnbhd_equiv : ∀ s : Ioo a b, ∃ δ > 0,
        Ioo (s.1 - δ) (s.1 + δ) ⊆ Ioo a b ∧
        (∀ c ∈ Ioo (s.1 - δ) (s.1 + δ), ∀ c' ∈ Ioo (s.1 - δ) (s.1 + δ), Good c → Good c') := by
      intro s
      obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
        local_branches_at_reg (by omega) hQm hQd s.2 (hreg s.1 s.2)
      refine ⟨δ, hδ_pos, hδ_sub, fun c hc c' hc' hGc => ?_⟩
      have hu_sub : uIcc c c' ⊆ Ioo (s.1 - δ) (s.1 + δ) := by
        intro r hr
        rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hc'.2⟩
        · exact ⟨lt_of_lt_of_le hc'.1 h1, lt_of_le_of_lt h2 hc.2⟩
      exact hstep c (hδ_sub hc) c' (hδ_sub hc') hGc
        ⟨ψ, fun j => (hψc j).mono hu_sub, fun j r hr => hψQ j r (hu_sub hr), hψsurj c hc⟩
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s hs
      obtain ⟨δ, hδ_pos, -, htrans⟩ := hnbhd_equiv s
      have hmem : {t : Ioo a b | t.1 ∈ Ioo (s.1 - δ) (s.1 + δ)} ∈ 𝓝 s :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      refine Filter.mem_of_superset hmem ?_
      intro t ht hGt
      exact hs (htrans t.1 ht s.1 ⟨by linarith, by linarith⟩ hGt)
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      obtain ⟨δ, hδ_pos, -, htrans⟩ := hnbhd_equiv s
      have hmem : {t : Ioo a b | t.1 ∈ Ioo (s.1 - δ) (s.1 + δ)} ∈ 𝓝 s :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      refine Filter.mem_of_superset hmem ?_
      intro t ht
      exact htrans s.1 ⟨by linarith, by linarith⟩ t.1 ht hs
  have hGood_all : ∀ c ∈ Ioo a b, Good c := by
    have huniv : {c : Ioo a b | Good c.1} = Set.univ :=
      clopen_subset_eq_univ_of_isPreconnected isPreconnected_Ioo hGood_clopen ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
    intro c hc
    have : (⟨c, hc⟩ : Ioo a b) ∈ ({t : Ioo a b | Good t.1} : Set (Ioo a b)) := by
      rw [huniv]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Ioo a b) (γc : Fin n → ℝ → ℂ),
      (∀ j, γc j r₀ = z₀ j) → (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = (r : ℂ)) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hc_cont hc_Q j r hr
    have hr_Ioo : r ∈ Ioo a b := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    have hsub : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [Set.mem_uIcc] at ht hr ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨h1, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, h2⟩
    have hspec := Classical.choose_spec (hGood_all r hr_Ioo)
    simp only [γ, dif_pos hr_Ioo]
    exact unique_lift_on_uIcc hr₀ hr_Ioo hreg
      (hspec.2.1 j) ((hc_cont j).mono hsub)
      (hspec.2.2 j) (fun t ht => hc_Q j t (hsub ht))
      ((hspec.1 j).trans (h0 j).symm) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = (r : ℂ) := by
    intro j r hr
    simp only [γ, dif_pos hr]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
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
      HasStrictDerivAt (γ j) ((Q.derivative.eval (γ j r))⁻¹) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r Complex.ofRealCLM.hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        Complex.ofRealCLM) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Q.derivative.eval (γ j r))⁻¹ := by
      ext
      simp [complexMulEquiv]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (t : ℂ)) (Q.derivative.eval (γ j r))⁻¹ r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (t : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = (t : ℂ) := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ_inj : ∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = (r : ℂ) → ∃ j, γ j r = z := by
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
  exact ⟨γ, hγQ, hγ_deriv, hγ_inj, hγ_surj⟩

/-! Section 4: Bounded Crofton on real intervals and J_M -/

noncomputable def invSpeed (Q : ℂ[X]) (r : ℝ) : ℝ :=
  ((Q - C (r : ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum

private lemma encard_biUnion_finset {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (f i) (f j)) :
    ((⋃ i ∈ t, f i).encard : ℝ≥0∞) = ∑ i ∈ t, ((f i).encard : ℝ≥0∞) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hbi : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hbi, Finset.sum_insert ha, Set.encard_union_eq
      (Set.disjoint_iUnion₂_right.mpr fun i hi =>
        hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))),
      ENat.toENNReal_add, ih (fun i hi j hj hij =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma line_inter_eq_biUnion_branches {n : ℕ} {Q : ℂ[X]} {s : Set ℝ}
    {γ : Fin n → ℝ → ℂ}
    (hγQ : ∀ j, ∀ r ∈ s, Q.eval (γ j r) = (r : ℂ))
    (hγinj : ∀ r ∈ s, Function.Injective (fun j => γ j r))
    (hγsurj : ∀ r ∈ s, ∀ z : ℂ, Q.eval z = (r : ℂ) → ∃ j, γ j r = z)
    (θ h : ℝ) :
    (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
      ((↑) : ℝ → ℂ) '' s}).encard : ℝ≥0∞) =
      ∑ j : Fin n, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).im = h}).encard : ℝ≥0∞) := by
  let A : Set ℝ := {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
    ((↑) : ℝ → ℂ) '' s}
  let B : Fin n → Set ℝ := fun j => {r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).im = h}
  let φ : Fin n → ℝ → ℝ := fun j r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).re
  have hA_eq : A = ⋃ j ∈ (Finset.univ : Finset (Fin n)), φ j '' B j := by
    ext x
    simp only [A, B, φ, Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Finset.mem_univ]
    constructor
    · rintro ⟨r, hrs, hrQ⟩
      obtain ⟨j, hj⟩ := hγsurj r hrs _ hrQ.symm
      have hrot : Complex.exp (-(θ : ℂ) * Complex.I) * γ j r = (x : ℂ) + (h : ℂ) * Complex.I := by
        rw [hj, ← mul_assoc, ← Complex.exp_add]
        have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
      refine ⟨j, trivial, r, ⟨hrs, ?_⟩, ?_⟩
      · rw [hrot]; simp
      · rw [hrot]; simp
    · rintro ⟨j, -, r, ⟨hrs, him⟩, rfl⟩
      refine ⟨r, hrs, ?_⟩
      have hcomb : ((((Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).re : ℂ)) +
          ((h : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) * γ j r := by
        rw [← him, Complex.re_add_im]
      rw [hcomb, ← mul_assoc, ← Complex.exp_add]
      have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul, hγQ j r hrs]
  have hdisj : Pairwise (fun i j => Disjoint (φ i '' B i) (φ j '' B j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨r1, ⟨hr1s, hr1h⟩, hx1⟩ ⟨r2, ⟨hr2s, hr2h⟩, hx2⟩
    have heq1 : Complex.exp (-(θ : ℂ) * Complex.I) * γ i r1 = (x : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hx1, ← hr1h]; exact (Complex.re_add_im _).symm
    have heq2 : Complex.exp (-(θ : ℂ) * Complex.I) * γ j r2 = (x : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hx2, ← hr2h]; exact (Complex.re_add_im _).symm
    have hγeq : γ i r1 = γ j r2 := mul_left_cancel₀ (Complex.exp_ne_zero _) (heq1.trans heq2.symm)
    have hr12 : r1 = r2 := by
      have := congr_arg Q.eval hγeq
      rw [hγQ i r1 hr1s, hγQ j r2 hr2s] at this
      exact Complex.ofReal_injective this
    subst hr12
    exact hij (hγinj r1 hr1s hγeq)
  have hinj : ∀ j, InjOn (φ j) (B j) := by
    intro j r1 hr1 r2 hr2 hEq
    have heq1 : Complex.exp (-(θ : ℂ) * Complex.I) * γ j r1 =
        (φ j r1 : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hr1.2]; exact (Complex.re_add_im _).symm
    have heq2 : Complex.exp (-(θ : ℂ) * Complex.I) * γ j r2 =
        (φ j r2 : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hr2.2]; exact (Complex.re_add_im _).symm
    rw [hEq] at heq1
    have hγeq : γ j r1 = γ j r2 := mul_left_cancel₀ (Complex.exp_ne_zero _) (heq1.trans heq2.symm)
    have := congr_arg Q.eval hγeq
    rw [hγQ j r1 hr1.1, hγQ j r2 hr2.1] at this
    exact Complex.ofReal_injective this
  change (A.encard : ℝ≥0∞) = ∑ j : Fin n, ((B j).encard : ℝ≥0∞)
  rw [hA_eq, encard_biUnion_finset _ _ (fun i _ j _ hij => hdisj hij)]
  exact Finset.sum_congr rfl fun j _ => by rw [(hinj j).encard_image]

private lemma encard_singleton_ae_zero {Q : ℂ[X]} (hQd : 1 ≤ Q.natDegree)
    (w : ℂ) (θ : ℝ) :
    (fun h : ℝ => (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) = w}).encard : ℝ≥0∞)) =ᵐ[volume] (fun _ => 0) := by
  have hne : Q - C w ≠ 0 := by
    intro h0
    have hdeg : (Q - C w).natDegree = Q.natDegree := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)]
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  let Z : Finset ℂ := (Q - C w).roots.toFinset
  let H : Finset ℝ := Z.image (fun z => (Complex.exp (-(θ : ℂ) * Complex.I) * z).im)
  filter_upwards [compl_mem_ae_iff.mpr (H.finite_toSet.measure_zero volume)] with h hh
  have hemp : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) = w} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    set z := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hzZ : z ∈ Z := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_C, hx, sub_self]
    have hrot : (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h := by
      dsimp [z]
      rw [← mul_assoc, ← Complex.exp_add]
      have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
      simp
    exact hh (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hzZ, hrot⟩))
  simp [hemp]

noncomputable def Ncount (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) : ℝ :=
  (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)

private lemma slice_im_roots_finite_le {n : ℕ} {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (θ h : ℝ) (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    let S := {x : ℝ | (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
    S.Finite ∧ S.ncard ≤ n := by
  intro S
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let L : ℂ[X] := C u * (X + C ((h : ℂ) * Complex.I))
  let P : ℂ[X] := Q.comp L
  let p : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (P.coeff k).im
  have hL_deg : L.natDegree = 1 := by
    have hu : u ≠ 0 := Complex.exp_ne_zero _
    dsimp [L]
    rw [Polynomial.natDegree_C_mul hu]
    exact Polynomial.natDegree_X_add_C _
  have hL_lead : L.leadingCoeff = u := by
    dsimp [L]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_add_C, mul_one]
  have hP_deg : P.natDegree = n := by
    dsimp [P]
    rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hP_lead : P.coeff n = u ^ n := by
    calc P.coeff n = P.leadingCoeff := by rw [← hP_deg, Polynomial.leadingCoeff]
      _ = u ^ n := by
        dsimp [P]
        rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hQm.leadingCoeff, one_mul, hL_lead, hQd]
  have hp_coeff_n : p.coeff n = Real.sin ((n : ℝ) * θ) := by
    dsimp [p]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_same, hP_lead]
      dsimp [u]
      rw [← Complex.exp_nat_mul]
      have : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    · intro k _ hkn
      rw [Polynomial.coeff_monomial, if_neg hkn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hp_coeff_n
    exact hsin hp_coeff_n.symm
  have hp_deg_le : p.natDegree ≤ n := by
    dsimp [p]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k hk => ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hp_eval : ∀ x : ℝ, p.eval x =
      (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
    intro x
    have hP_eval : P.eval (x : ℂ) =
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      dsimp [P, L, u]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [← hP_eval, Polynomial.eval_eq_sum_range' (by omega : P.natDegree < n + 1)]
    dsimp [p]
    rw [Polynomial.eval_finsetSum, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_monomial]
    have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, mul_comm]
  have hS_sub : S ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
      hp_eval x]
    exact hx
  have hfin : S.Finite := p.roots.toFinset.finite_toSet.subset hS_sub
  refine ⟨hfin, ?_⟩
  calc S.ncard ≤ (p.roots.toFinset : Set ℝ).ncard := Set.ncard_le_ncard hS_sub p.roots.toFinset.finite_toSet
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ n := hp_deg_le

private lemma sin_mul_ne_zero_ae {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), Real.sin ((n : ℝ) * θ) ≠ 0 := by
  have hcnt : ({θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}).Countable := by
    have hsub : {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0} ⊆
        Set.range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ)) := by
      intro θ hθ
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
      refine ⟨k, ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      linarith
    exact (Set.countable_range _).mono hsub
  have hzero : volume {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0} = 0 := hcnt.measure_zero volume
  have hzero_rest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))
      {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hzero.le) bot_le
  exact compl_mem_ae_iff.mpr hzero_rest


/-! Section 6: Exterior Banach Fixed Point Branches on (M₀, ∞) -/

private noncomputable def omegaRoot (n : ℕ) (k : Fin (2 * n)) : ℂ :=
  Complex.exp (((k.1 : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I)

private lemma omegaRoot_norm (n : ℕ) (k : Fin (2 * n)) : ‖omegaRoot n k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma omegaRoot_pow {n : ℕ} (hn : 1 ≤ n) (k : Fin (2 * n)) :
    (omegaRoot n k) ^ n = (-1 : ℂ) ^ k.1 := by
  dsimp [omegaRoot]
  rw [← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (n : ℂ) * ((((k.1 : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k.1 : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hn0]
  rw [h1, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma omegaRoot_inj {n : ℕ} (hn : 1 ≤ n) : Function.Injective (omegaRoot n) := by
  intro i j hij
  dsimp [omegaRoot] at hij
  rw [Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨m, hm⟩ := hij
  have him := congr_arg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul,
    Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdiv : (i.1 : ℝ) / (n : ℝ) - (j.1 : ℝ) / (n : ℝ) = 2 * (m : ℝ) := by
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    have hmul : ((i.1 : ℝ) / (n : ℝ) - (j.1 : ℝ) / (n : ℝ)) * Real.pi = (2 * (m : ℝ)) * Real.pi := by
      have : (i.1 : ℝ) * Real.pi / (n : ℝ) = (i.1 : ℝ) / (n : ℝ) * Real.pi := by ring
      have : (j.1 : ℝ) * Real.pi / (n : ℝ) = (j.1 : ℝ) / (n : ℝ) * Real.pi := by ring
      linarith
    exact mul_right_cancel₀ hpi_ne hmul
  have hi_lt : (i.1 : ℝ) / (n : ℝ) < 2 := by
    rw [div_lt_iff₀ hn_pos]; exact_mod_cast i.2
  have hj_lt : (j.1 : ℝ) / (n : ℝ) < 2 := by
    rw [div_lt_iff₀ hn_pos]; exact_mod_cast j.2
  have hi_nn : 0 ≤ (i.1 : ℝ) / (n : ℝ) := by positivity
  have hj_nn : 0 ≤ (j.1 : ℝ) / (n : ℝ) := by positivity
  have hm0 : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h2 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
    omega
  rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hdiv
  have hij_real : (i.1 : ℝ) = (j.1 : ℝ) := (div_left_inj' hn_pos.ne').mp hdiv
  exact Fin.ext (by exact_mod_cast hij_real)

private lemma omegaRoot_sep {n : ℕ} (hn : 1 ≤ n) :
    ∃ d : ℝ, 0 < d ∧ ∀ i j : Fin (2 * n), i ≠ j → d ≤ ‖omegaRoot n i - omegaRoot n j‖ := by
  have hpair : ∀ i j : Fin (2 * n), ∃ c > 0, i ≠ j → c ≤ ‖omegaRoot n i - omegaRoot n j‖ := by
    intro i j
    by_cases h : i = j
    · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
    · refine ⟨‖omegaRoot n i - omegaRoot n j‖,
        norm_pos_iff.mpr (sub_ne_zero.mpr ((omegaRoot_inj hn).ne h)), fun _ => le_rfl⟩
  choose c hc_pos hc_le using hpair
  have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty := by
    have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty
  let S := (Finset.univ ×ˢ Finset.univ).image (fun p : Fin (2 * n) × Fin (2 * n) => c p.1 p.2)
  refine ⟨S.min' ((hne.product hne).image _), ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
    exact hc_pos p.1 p.2
  · intro i j hij
    exact (Finset.min'_le S _ (Finset.mem_image_of_mem (fun p : Fin (2 * n) × Fin (2 * n) => c p.1 p.2)
      (Finset.mem_univ (i, j)))).trans (hc_le i j hij)

private noncomputable def Rpoly (Q : ℂ[X]) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n - 1), Polynomial.monomial k (Q.coeff k)

private lemma poly_eq_X_pow_add_Rpoly {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0) :
    Q = X ^ n + Rpoly Q n := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  dsimp [Rpoly]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < n - 1
  · rw [if_neg (by omega), zero_add, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [Polynomial.coeff_monomial, if_neg hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · have hsum0 : ∑ j ∈ Finset.range (n - 1), (Polynomial.monomial j (Q.coeff j)).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_monomial, if_neg (by have := Finset.mem_range.mp hj; omega)]
    rw [hsum0, add_zero]
    by_cases hkn : k = n
    · rw [if_pos hkn, hkn, ← hQd, hQm.coeff_natDegree]
    · rw [if_neg hkn]
      by_cases hk1 : k = n - 1
      · rw [hk1, hQc]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma Rpoly_eval_le {n : ℕ} (hn : 2 ≤ n) (Q : ℂ[X]) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(Rpoly Q n).eval z‖ ≤ (1 + ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * ‖z‖ ^ (n - 2) := by
  dsimp [Rpoly]
  rw [Polynomial.eval_finsetSum]
  calc ‖∑ k ∈ Finset.range (n - 1), (Polynomial.monomial k (Q.coeff k)).eval z‖
      ≤ ∑ k ∈ Finset.range (n - 1), ‖(Polynomial.monomial k (Q.coeff k)).eval z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖ * ‖z‖ ^ (n - 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Polynomial.eval_monomial, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (by have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
    _ = (∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * ‖z‖ ^ (n - 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * ‖z‖ ^ (n - 2) := by
        have : 0 ≤ ‖z‖ ^ (n - 2) := by positivity
        nlinarith

private lemma Rpoly_deriv_eval_le {n : ℕ} (hn : 2 ≤ n) (Q : ℂ[X]) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(Rpoly Q n).derivative.eval z‖ ≤
      (n : ℝ) * (1 + ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * ‖z‖ ^ (n - 2) / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  dsimp [Rpoly]
  rw [map_sum, Polynomial.eval_finsetSum]
  have h1 : ‖∑ k ∈ Finset.range (n - 1), (derivative (Polynomial.monomial k (Q.coeff k))).eval z‖ ≤
      ∑ k ∈ Finset.range (n - 1), (n : ℝ) * ‖Q.coeff k‖ * (‖z‖ ^ (n - 2) / ‖z‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, norm_mul, norm_mul,
      Complex.norm_natCast, norm_pow]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp; positivity
    · have hkn : k ≤ n - 2 := by have := Finset.mem_range.mp hk; omega
      have hpow : ‖z‖ ^ (k - 1) ≤ ‖z‖ ^ (n - 2) / ‖z‖ := by
        rw [le_div_iff₀ hz_pos, ← pow_succ, show k - 1 + 1 = k by omega]
        exact pow_le_pow_right₀ hz hkn
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
      calc ‖Q.coeff k‖ * (k : ℝ) * ‖z‖ ^ (k - 1)
          ≤ ‖Q.coeff k‖ * (n : ℝ) * (‖z‖ ^ (n - 2) / ‖z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk_le (norm_nonneg _)) hpow (by positivity) (by positivity)
        _ = (n : ℝ) * ‖Q.coeff k‖ * (‖z‖ ^ (n - 2) / ‖z‖) := by ring
  have hsum_eq : ∑ k ∈ Finset.range (n - 1), (n : ℝ) * ‖Q.coeff k‖ * (‖z‖ ^ (n - 2) / ‖z‖) =
      (n : ℝ) * (∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * ‖z‖ ^ (n - 2) / ‖z‖ := by
    have : ∀ k, (n : ℝ) * ‖Q.coeff k‖ * (‖z‖ ^ (n - 2) / ‖z‖) =
        ‖Q.coeff k‖ * ((n : ℝ) * (‖z‖ ^ (n - 2) / ‖z‖)) := fun k => by ring
    simp_rw [this, ← Finset.sum_mul]
    ring
  refine h1.trans ?_
  rw [hsum_eq]
  have : 0 ≤ (n : ℝ) * ‖z‖ ^ (n - 2) / ‖z‖ := by positivity
  have hsub : (n : ℝ) * (1 + ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * ‖z‖ ^ (n - 2) / ‖z‖ -
      (n : ℝ) * (∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * ‖z‖ ^ (n - 2) / ‖z‖ =
      (n : ℝ) * ‖z‖ ^ (n - 2) / ‖z‖ := by ring
  linarith

private lemma pow_sub_pow_le (z₀ w : ℂ) (hw : ‖w‖ ≤ ‖z₀‖) :
    ∀ m : ℕ, ‖(z₀ + w) ^ m - z₀ ^ m‖ ≤ (m : ℝ) * (2 * ‖z₀‖) ^ (m - 1) * ‖w‖ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hdecomp : (z₀ + w) ^ (m + 1) - z₀ ^ (m + 1) =
        (z₀ + w) ^ m * w + ((z₀ + w) ^ m - z₀ ^ m) * z₀ := by ring
    rw [hdecomp]
    have hzw : ‖z₀ + w‖ ≤ 2 * ‖z₀‖ := by
      calc ‖z₀ + w‖ ≤ ‖z₀‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 2 * ‖z₀‖ := by linarith
    have h1 : ‖(z₀ + w) ^ m * w‖ ≤ (2 * ‖z₀‖) ^ m * ‖w‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzw m) (norm_nonneg _)
    have h2 : ‖((z₀ + w) ^ m - z₀ ^ m) * z₀‖ ≤ (m : ℝ) * (2 * ‖z₀‖) ^ m * ‖w‖ := by
      rw [norm_mul]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hstep := mul_le_mul_of_nonneg_right ih (norm_nonneg z₀)
        have hpow : (2 * ‖z₀‖) ^ (m - 1) * ‖z₀‖ ≤ (2 * ‖z₀‖) ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z₀]) (by positivity)
        calc ‖(z₀ + w) ^ m - z₀ ^ m‖ * ‖z₀‖
            ≤ (m : ℝ) * (2 * ‖z₀‖) ^ (m - 1) * ‖w‖ * ‖z₀‖ := hstep
          _ = (m : ℝ) * ((2 * ‖z₀‖) ^ (m - 1) * ‖z₀‖) * ‖w‖ := by ring
          _ ≤ (m : ℝ) * (2 * ‖z₀‖) ^ m * ‖w‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg m)) (norm_nonneg w)
    calc ‖(z₀ + w) ^ m * w + ((z₀ + w) ^ m - z₀ ^ m) * z₀‖
        ≤ ‖(z₀ + w) ^ m * w‖ + ‖((z₀ + w) ^ m - z₀ ^ m) * z₀‖ := norm_add_le _ _
      _ ≤ (2 * ‖z₀‖) ^ m * ‖w‖ + (m : ℝ) * (2 * ‖z₀‖) ^ m * ‖w‖ := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * (2 * ‖z₀‖) ^ (m + 1 - 1) * ‖w‖ := by
          rw [Nat.add_sub_cancel]; push_cast; ring

private lemma exterior_branches_core {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0) :
    ∃ (ρ₀ B Lc dω : ℝ) (z : Fin (2 * n) → ℝ → ℂ),
      4 ≤ ρ₀ ∧ 0 < B ∧ 0 < Lc ∧ 0 < dω ∧
      4 * B / dω + 4 * B ≤ ρ₀ ∧ 2 * Lc + 4 ≤ ρ₀ ∧
      (∀ i j : Fin (2 * n), i ≠ j → dω ≤ ‖omegaRoot n i - omegaRoot n j‖) ∧
      (∀ (k : Fin (2 * n)) (r : ℝ), ρ₀ ^ n < r →
        Q.eval (z k r) = ((-1 : ℂ) ^ k.1) * (r : ℂ) ∧
        ‖z k r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ ≤ (B / 2) / r ^ (1 / (n : ℝ)) ∧
        (∀ w : ℂ, w ∈ closedBall (0 : ℂ) (B / r ^ (1 / (n : ℝ))) →
          Q.eval (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k + w) = ((-1 : ℂ) ^ k.1) * (r : ℂ) →
          ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k + w = z k r) ∧
        ‖(n : ℂ) * (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k) ^ (n - 1) -
            Q.derivative.eval (z k r)‖ ≤
          (n : ℝ) * Lc * (r ^ (1 / (n : ℝ))) ^ (n - 2) / r ^ (1 / (n : ℝ)) ∧
        (n : ℝ) / 2 * (r ^ (1 / (n : ℝ))) ^ (n - 1) ≤ ‖Q.derivative.eval (z k r)‖) := by
  have hQ_eq := poly_eq_X_pow_add_Rpoly hn hQm hQd hQc
  have hQ'_eq : Q.derivative = C (n : ℂ) * X ^ (n - 1) + (Rpoly Q n).derivative := by
    conv_lhs => rw [hQ_eq]
    rw [Polynomial.derivative_add, Polynomial.derivative_X_pow]
  obtain ⟨dω, hdω_pos, hdω_le⟩ := omegaRoot_sep (by omega : 1 ≤ n)
  set K : ℝ := 1 + ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖ with hK_def
  have hK_ge1 : 1 ≤ K := by
    rw [hK_def]; linarith [Finset.sum_nonneg (s := Finset.range (n - 1)) fun k _ => norm_nonneg (Q.coeff k)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set B : ℝ := 4 * K / (n : ℝ) + 1 with hB_def
  have hB_pos : 0 < B := by positivity
  set Lc : ℝ := 2 * K * (2 : ℝ) ^ (n - 2) + (n : ℝ) * (2 : ℝ) ^ (n - 2) * B with hLc_def
  have hLc_pos : 0 < Lc := by positivity
  set ρ₀ : ℝ := max (max 4 (4 * B / dω + 4 * B)) (2 * Lc + 4) with hρ₀_def
  have hρ₀_ge4 : 4 ≤ ρ₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hρ₀_pos : 0 < ρ₀ := by linarith
  have hρ₀_sep : 4 * B / dω + 4 * B ≤ ρ₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hρ₀_lip : 2 * Lc + 4 ≤ ρ₀ := le_max_right _ _
  let T : ℂ → ℂ → ℂ := fun z₀ w =>
    - ((Rpoly Q n).eval (z₀ + w) + ((z₀ + w) ^ n - z₀ ^ n - (n : ℂ) * z₀ ^ (n - 1) * w)) /
      ((n : ℂ) * z₀ ^ (n - 1))
  have hT_fix : ∀ {z₀ w : ℂ}, z₀ ≠ 0 → (T z₀ w = w ↔ Q.eval (z₀ + w) = z₀ ^ n) := by
    intro z₀ w hz₀
    have hden : (n : ℂ) * z₀ ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz₀)
    dsimp [T]
    rw [div_eq_iff hden]
    conv_rhs => rw [hQ_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    constructor <;> intro h <;> linear_combination -h
  have hT_deriv : ∀ z₀ w : ℂ,
      HasDerivAt (T z₀)
        (- ((Rpoly Q n).derivative.eval (z₀ + w) +
          (n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))) / ((n : ℂ) * z₀ ^ (n - 1))) w := by
    intro z₀ w
    have hadd : HasDerivAt (fun u : ℂ => z₀ + u) 1 w := (hasDerivAt_id w).const_add z₀
    have h1 : HasDerivAt (fun u : ℂ => (Rpoly Q n).eval (z₀ + u))
        ((Rpoly Q n).derivative.eval (z₀ + w)) w := by
      have h := (poly_hasStrictDerivAt (Rpoly Q n) (z₀ + w)).hasDerivAt.comp w hadd
      rw [mul_one] at h; exact h
    have h2 : HasDerivAt (fun u : ℂ => (z₀ + u) ^ n) ((n : ℂ) * (z₀ + w) ^ (n - 1)) w := by
      have h := (hasDerivAt_pow n (z₀ + w)).comp w hadd
      rw [mul_one] at h; exact h
    have h3 : HasDerivAt (fun u : ℂ => (n : ℂ) * z₀ ^ (n - 1) * u) ((n : ℂ) * z₀ ^ (n - 1)) w := by
      have h := (hasDerivAt_id w).const_mul ((n : ℂ) * z₀ ^ (n - 1))
      rw [mul_one] at h; exact h
    have hnum := (h1.add ((h2.sub_const (z₀ ^ n)).sub h3)).neg.div_const ((n : ℂ) * z₀ ^ (n - 1))
    have hder_eq : -((Rpoly Q n).derivative.eval (z₀ + w) + ((n : ℂ) * (z₀ + w) ^ (n - 1) - (n : ℂ) * z₀ ^ (n - 1))) /
        ((n : ℂ) * z₀ ^ (n - 1)) =
        - ((Rpoly Q n).derivative.eval (z₀ + w) +
          (n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))) / ((n : ℂ) * z₀ ^ (n - 1)) := by ring
    rw [hder_eq] at hnum; exact hnum
  have hT_props : ∀ {z₀ : ℂ} {ρ : ℝ}, ρ₀ ≤ ρ → ‖z₀‖ = ρ →
      (∀ w ∈ closedBall (0 : ℂ) (B / ρ),
        ‖- ((Rpoly Q n).derivative.eval (z₀ + w) +
          (n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))) / ((n : ℂ) * z₀ ^ (n - 1))‖ ≤ 1 / 2) ∧
      (∀ w ∈ closedBall (0 : ℂ) (B / ρ),
        ‖(n : ℂ) * z₀ ^ (n - 1) - Q.derivative.eval (z₀ + w)‖ ≤
          (n : ℝ) * Lc * ρ ^ (n - 2) / ρ) ∧
      (∀ w ∈ closedBall (0 : ℂ) (B / ρ),
        (n : ℝ) / 2 * ρ ^ (n - 1) ≤ ‖Q.derivative.eval (z₀ + w)‖) ∧
      (‖T z₀ 0‖ ≤ (B / 4) / ρ) := by
    intro z₀ ρ hρ hnorm
    have hρ_pos : 0 < ρ := by linarith
    have hB_le : B / ρ ≤ ρ / 4 := by
      rw [div_le_div_iff₀ hρ_pos (by norm_num : (0 : ℝ) < 4)]
      have : 4 * B ≤ ρ := by linarith [show 0 < 4 * B / dω by positivity]
      nlinarith
    have hder_num : ∀ w ∈ closedBall (0 : ℂ) (B / ρ),
        ‖(Rpoly Q n).derivative.eval (z₀ + w) + (n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))‖ ≤
          (n : ℝ) * Lc * ρ ^ (n - 2) / ρ := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hw_le_ρ : ‖w‖ ≤ ρ := hw.trans (hB_le.trans (by linarith))
      have hzw_lo : ρ / 2 ≤ ‖z₀ + w‖ := by
        have := norm_sub_norm_le z₀ (-w)
        rw [sub_neg_eq_add, norm_neg, hnorm] at this; linarith
      have hzw_ge1 : 1 ≤ ‖z₀ + w‖ := by linarith
      have hzw_hi : ‖z₀ + w‖ ≤ 2 * ρ := (norm_add_le _ _).trans (by rw [hnorm]; linarith)
      have h1 : ‖(Rpoly Q n).derivative.eval (z₀ + w)‖ ≤
          (n : ℝ) * (2 * K * (2 : ℝ) ^ (n - 2)) * ρ ^ (n - 2) / ρ := by
        have hR := Rpoly_deriv_eval_le hn Q hzw_ge1
        have hdiv : ‖z₀ + w‖ ^ (n - 2) / ‖z₀ + w‖ ≤ (2 * ρ) ^ (n - 2) / (ρ / 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hzw_hi (n - 2))
            (by positivity) hzw_lo
        calc ‖(Rpoly Q n).derivative.eval (z₀ + w)‖
            ≤ (n : ℝ) * K * (‖z₀ + w‖ ^ (n - 2) / ‖z₀ + w‖) := by rw [← mul_div_assoc]; exact hR
          _ ≤ (n : ℝ) * K * ((2 * ρ) ^ (n - 2) / (ρ / 2)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (n : ℝ) * (2 * K * (2 : ℝ) ^ (n - 2)) * ρ ^ (n - 2) / ρ := by
              rw [mul_pow]; field_simp [hρ_pos.ne']
      have h2 : ‖(n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))‖ ≤
          (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (n - 2) * B) * ρ ^ (n - 2) / ρ := by
        rw [norm_mul, Complex.norm_natCast]
        have hp := pow_sub_pow_le z₀ w (by rw [hnorm]; exact hw_le_ρ) (n - 1)
        rw [hnorm, show n - 1 - 1 = n - 2 by omega] at hp
        have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        calc (n : ℝ) * ‖(z₀ + w) ^ (n - 1) - z₀ ^ (n - 1)‖
            ≤ (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 * ρ) ^ (n - 2) * ‖w‖) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ ≤ (n : ℝ) * ((n : ℝ) * (2 * ρ) ^ (n - 2) * (B / ρ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_right hn1_le (by positivity)) hw (norm_nonneg _) (by positivity))
                (by positivity)
          _ = (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (n - 2) * B) * ρ ^ (n - 2) / ρ := by
              rw [mul_pow]; ring
      calc ‖(Rpoly Q n).derivative.eval (z₀ + w) + (n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))‖
          ≤ ‖(Rpoly Q n).derivative.eval (z₀ + w)‖ + ‖(n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))‖ :=
            norm_add_le _ _
        _ ≤ (n : ℝ) * (2 * K * (2 : ℝ) ^ (n - 2)) * ρ ^ (n - 2) / ρ +
            (n : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (n - 2) * B) * ρ ^ (n - 2) / ρ := add_le_add h1 h2
        _ = (n : ℝ) * Lc * ρ ^ (n - 2) / ρ := by rw [hLc_def]; ring
    have hlip : ∀ w ∈ closedBall (0 : ℂ) (B / ρ),
        ‖- ((Rpoly Q n).derivative.eval (z₀ + w) +
          (n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))) / ((n : ℂ) * z₀ ^ (n - 1))‖ ≤ 1 / 2 := by
      intro w hw
      rw [norm_div, norm_neg, norm_mul, Complex.norm_natCast, norm_pow, hnorm]
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) * ρ ^ (n - 1))]
      have hpow_eq : ρ ^ (n - 1) = ρ ^ (n - 2) * ρ := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      have h2 : (n : ℝ) * Lc * ρ ^ (n - 2) / ρ ≤ 1 / 2 * ((n : ℝ) * ρ ^ (n - 1)) := by
        rw [hpow_eq, div_le_iff₀ hρ_pos]
        have hLc_le : Lc ≤ ρ * ρ / 2 := by nlinarith
        have hfac : 0 ≤ (n : ℝ) * ρ ^ (n - 2) := by positivity
        nlinarith
      exact (hder_num w hw).trans h2
    have hQ'_diff : ∀ w ∈ closedBall (0 : ℂ) (B / ρ),
        ‖(n : ℂ) * z₀ ^ (n - 1) - Q.derivative.eval (z₀ + w)‖ ≤ (n : ℝ) * Lc * ρ ^ (n - 2) / ρ := by
      intro w hw
      have heq : (n : ℂ) * z₀ ^ (n - 1) - Q.derivative.eval (z₀ + w) =
          - ((Rpoly Q n).derivative.eval (z₀ + w) + (n : ℂ) * ((z₀ + w) ^ (n - 1) - z₀ ^ (n - 1))) := by
        rw [hQ'_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]; ring
      rw [heq, norm_neg]; exact hder_num w hw
    have hQ'_lo : ∀ w ∈ closedBall (0 : ℂ) (B / ρ),
        (n : ℝ) / 2 * ρ ^ (n - 1) ≤ ‖Q.derivative.eval (z₀ + w)‖ := by
      intro w hw
      have h1 := hQ'_diff w hw
      have h2 : (n : ℝ) * Lc * ρ ^ (n - 2) / ρ ≤ (n : ℝ) / 2 * ρ ^ (n - 1) := by
        have hpow_eq : ρ ^ (n - 1) = ρ ^ (n - 2) * ρ := by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
        rw [hpow_eq, div_le_iff₀ hρ_pos]
        have : Lc ≤ ρ * ρ / 2 := by nlinarith
        have : 0 ≤ (n : ℝ) * ρ ^ (n - 2) := by positivity
        nlinarith
      have htri := norm_sub_norm_le ((n : ℂ) * z₀ ^ (n - 1)) (Q.derivative.eval (z₀ + w))
      rw [norm_mul, Complex.norm_natCast, norm_pow, hnorm] at htri
      linarith
    have hT0 : ‖T z₀ 0‖ ≤ (B / 4) / ρ := by
      dsimp [T]
      simp only [add_zero, sub_self, mul_zero, norm_div, norm_neg, norm_mul,
        Complex.norm_natCast, norm_pow, hnorm]
      have hR := Rpoly_eval_le hn Q (by rw [hnorm]; linarith : 1 ≤ ‖z₀‖)
      rw [hnorm] at hR
      have hpow_eq : ρ ^ (n - 1) = ρ ^ (n - 2) * ρ := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      rw [hpow_eq, div_le_div_iff₀ (by positivity) hρ_pos]
      have hK_le : K ≤ (n : ℝ) * (B / 4) := by
        rw [hB_def]; field_simp [hn_pos.ne']; linarith
      have : 0 ≤ ρ ^ (n - 2) * ρ := by positivity
      nlinarith
    exact ⟨hlip, hQ'_diff, hQ'_lo, hT0⟩
  have hex : ∀ (k : Fin (2 * n)) (r : ℝ), ρ₀ ^ n < r →
      ∃ z_kr : ℂ,
        Q.eval z_kr = ((-1 : ℂ) ^ k.1) * (r : ℂ) ∧
        ‖z_kr - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ ≤ (B / 2) / r ^ (1 / (n : ℝ)) ∧
        (∀ w : ℂ, w ∈ closedBall (0 : ℂ) (B / r ^ (1 / (n : ℝ))) →
          Q.eval (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k + w) = ((-1 : ℂ) ^ k.1) * (r : ℂ) →
          ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k + w = z_kr) ∧
        ‖(n : ℂ) * (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k) ^ (n - 1) -
            Q.derivative.eval z_kr‖ ≤
          (n : ℝ) * Lc * (r ^ (1 / (n : ℝ))) ^ (n - 2) / r ^ (1 / (n : ℝ)) ∧
        (n : ℝ) / 2 * (r ^ (1 / (n : ℝ))) ^ (n - 1) ≤ ‖Q.derivative.eval z_kr‖ := by
    intro k r hr
    have hr_pos : 0 < r := lt_trans (pow_pos hρ₀_pos n) hr
    set ρ : ℝ := r ^ (1 / (n : ℝ)) with hρ_def
    have hρ_gt : ρ₀ < ρ := by
      have h1 : (ρ₀ ^ (n : ℝ)) ^ (1 / (n : ℝ)) < r ^ (1 / (n : ℝ)) :=
        Real.rpow_lt_rpow (by positivity) (by rw [Real.rpow_natCast]; exact hr) (by positivity)
      rw [← Real.rpow_mul hρ₀_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
      exact h1
    have hρ_pos : 0 < ρ := by linarith
    set z₀ : ℂ := (ρ : ℂ) * omegaRoot n k with hz₀_def
    have hz₀_norm : ‖z₀‖ = ρ := by
      rw [hz₀_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, omegaRoot_norm, mul_one]
    have hz₀_ne : z₀ ≠ 0 := by rw [← norm_pos_iff, hz₀_norm]; exact hρ_pos
    have hz₀_pow : z₀ ^ n = ((-1 : ℂ) ^ k.1) * (r : ℂ) := by
      rw [hz₀_def, mul_pow, omegaRoot_pow (by omega), mul_comm]
      congr 1
      rw [← Complex.ofReal_pow, hρ_def, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    obtain ⟨hlip_der, hQ'_diff, hQ'_lo, hT0⟩ := hT_props hρ_gt.le hz₀_norm
    have hlip : LipschitzOnWith (1 / 2 : NNReal) (T z₀) (closedBall (0 : ℂ) (B / ρ)) := by
      apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun w _ => (hT_deriv z₀ w).differentiableAt)
        (fun w hw => ?_) (convex_closedBall (0 : ℂ) (B / ρ))
      rw [(hT_deriv z₀ w).deriv]
      exact_mod_cast hlip_der w hw
    have hmaps : MapsTo (T z₀) (closedBall (0 : ℂ) (B / ρ)) (closedBall (0 : ℂ) (B / ρ)) := by
      intro w hw_mem
      have hw : ‖w‖ ≤ B / ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_mem
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdist := hlip.dist_le_mul w hw_mem 0 (Metric.mem_closedBall_self (by positivity))
      rw [dist_zero_right, Complex.dist_eq] at hdist
      have htri := norm_sub_norm_le (T z₀ w) (T z₀ 0)
      have hhalf : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      have hq : B / 4 / ρ = 1 / 4 * (B / ρ) := by ring
      have hBρ : 0 < B / ρ := by positivity
      rw [hhalf] at hdist
      linarith
    let S : Set ℂ := closedBall (0 : ℂ) (B / ρ)
    have : CompleteSpace S := isClosed_closedBall.completeSpace_coe
    have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
    let fS : S → S := hmaps.restrict (T z₀) S S
    have hcontr : ContractingWith (1 / 2 : NNReal) fS := ⟨by norm_num, fun x y => hlip x.2 y.2⟩
    have hfix := hcontr.fixedPoint_isFixedPt
    let w₀ : ℂ := (hcontr.fixedPoint fS).1
    have hw₀_mem : w₀ ∈ S := (hcontr.fixedPoint fS).2
    have hw₀_eq : T z₀ w₀ = w₀ := congr_arg Subtype.val hfix
    have hw₀_strict : ‖w₀‖ ≤ (B / 2) / ρ := by
      have hdist := hlip.dist_le_mul w₀ hw₀_mem 0 (Metric.mem_closedBall_self (by positivity))
      rw [hw₀_eq, dist_zero_right, Complex.dist_eq] at hdist
      have hhalf : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf] at hdist
      have htri := norm_sub_norm_le w₀ (T z₀ 0)
      have hq1 : B / 4 / ρ = 1 / 4 * (B / ρ) := by ring
      have hq2 : B / 2 / ρ = 1 / 2 * (B / ρ) := by ring
      linarith
    refine ⟨z₀ + w₀, (hT_fix hz₀_ne).mp hw₀_eq |>.trans hz₀_pow, ?_, ?_,
      hQ'_diff w₀ hw₀_mem, hQ'_lo w₀ hw₀_mem⟩
    · simpa [add_sub_cancel_left] using hw₀_strict
    · intro w hw_mem hw_eval
      have hw_fix : fS ⟨w, hw_mem⟩ = ⟨w, hw_mem⟩ :=
        Subtype.ext ((hT_fix hz₀_ne).mpr (hw_eval.trans hz₀_pow.symm))
      have heq : w = w₀ := congr_arg Subtype.val (hcontr.fixedPoint_unique hw_fix)
      rw [heq]
  classical
  let z : Fin (2 * n) → ℝ → ℂ := fun k r => if hr : ρ₀ ^ n < r then (hex k r hr).choose else 0
  refine ⟨ρ₀, B, Lc, dω, z, hρ₀_ge4, hB_pos, hLc_pos, hdω_pos, hρ₀_sep, hρ₀_lip, hdω_le, ?_⟩
  intro k r hr
  have hz_eq : z k r = (hex k r hr).choose := dif_pos hr
  rw [hz_eq]
  exact (hex k r hr).choose_spec

private lemma exterior_branches {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0) :
    ∃ (M₀ B C' : ℝ) (z : Fin (2 * n) → ℝ → ℂ), 3 < M₀ ∧ 0 < B ∧ 0 < C' ∧
      (∀ k, ∀ r ∈ Ioi M₀, Q.eval (z k r) = ((-1 : ℂ) ^ k.1) * (r : ℂ)) ∧
      (∀ k, ∀ r ∈ Ioi M₀,
        ‖z k r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ ≤ B * r ^ (-(1 / (n : ℝ)))) ∧
      (∀ k, ∀ r ∈ Ioi M₀, Q.derivative.eval (z k r) ≠ 0) ∧
      (∀ k, ∀ r ∈ Ioi M₀,
        HasStrictDerivAt (z k) (((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹) r) ∧
      (∀ k, ∀ r ∈ Ioi M₀,
        ‖((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹ -
          (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
          C' * r ^ (-1 - 1 / (n : ℝ))) ∧
      (∀ r ∈ Ioi M₀, Function.Injective (fun k => z k r)) ∧
      (∀ r ∈ Ioi M₀, ∀ w : ℂ, (Q.eval w = (r : ℂ) ∨ Q.eval w = -(r : ℂ)) →
        ∃ k : Fin (2 * n), z k r = w) ∧
      (∀ r ∈ Ioi M₀,
        |invSpeed Q r - r ^ (1 / (n : ℝ) - 1)| ≤ (n : ℝ) * C' * r ^ (-1 - 1 / (n : ℝ)) ∧
        |invSpeed Q (-r) - r ^ (1 / (n : ℝ) - 1)| ≤ (n : ℝ) * C' * r ^ (-1 - 1 / (n : ℝ))) := by
  obtain ⟨ρ₀, B, Lc, dω, z, hρ₀_ge4, hB_pos, hLc_pos, hdω_pos, hρ₀_sep, hρ₀_lip, hdω_le, hcore⟩ :=
    exterior_branches_core hn hQm hQd hQc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hρ₀_pos : 0 < ρ₀ := by linarith
  set M₀ : ℝ := ρ₀ ^ n with hM₀_def
  have hM₀_gt3 : 3 < M₀ := by
    rw [hM₀_def]
    have h4 : (4 : ℝ) ^ 2 ≤ ρ₀ ^ n :=
      (pow_le_pow_left₀ (by norm_num) hρ₀_ge4 2).trans (pow_le_pow_right₀ (by linarith) hn)
    linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
  set C' : ℝ := 2 * Lc / (n : ℝ) with hC'_def
  have hC'_pos : 0 < C' := by positivity
  have hz_eval : ∀ k, ∀ r ∈ Ioi M₀, Q.eval (z k r) = ((-1 : ℂ) ^ k.1) * (r : ℂ) :=
    fun k r hr => (hcore k r hr).1
  have hz_bound : ∀ k, ∀ r ∈ Ioi M₀,
      ‖z k r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ ≤ B * r ^ (-(1 / (n : ℝ))) := by
    intro k r hr
    have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have h1 := (hcore k r hr).2.1
    rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
    have hpos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
    have hhalf : B / 2 / r ^ (1 / (n : ℝ)) ≤ B / r ^ (1 / (n : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    exact h1.trans hhalf
  have hz_deriv_ne : ∀ k, ∀ r ∈ Ioi M₀, Q.derivative.eval (z k r) ≠ 0 := by
    intro k r hr
    have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have hlo := (hcore k r hr).2.2.2.2
    have hpos : 0 < ‖Q.derivative.eval (z k r)‖ :=
      lt_of_lt_of_le (by positivity [Real.rpow_pos_of_pos hr_pos (1 / (n : ℝ))]) hlo
    exact norm_pos_iff.mp hpos
  have hz_strict_deriv : ∀ k, ∀ r ∈ Ioi M₀,
      HasStrictDerivAt (z k) (((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹) r := by
    intro k r hr
    have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have hne : Q.derivative.eval (z k r) ≠ 0 := hz_deriv_ne k r hr
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (z k r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : z k r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hinv_f := hf.to_localInverse
    rw [hz_eval k r hr] at hinv_f
    let φ : ℝ → ℂ := fun t => ((-1 : ℂ) ^ k.1) * (t : ℂ)
    have hφ_f : HasStrictFDerivAt φ
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((-1 : ℂ) ^ k.1)) r :=
      (by simpa [φ] using (Complex.ofRealCLM.hasStrictDerivAt (x := r)).const_mul ((-1 : ℂ) ^ k.1) :
        HasStrictDerivAt φ ((-1 : ℂ) ^ k.1) r)
    have hcomp_f := hinv_f.comp r hφ_f
    have hlin : (((complexMulEquiv (Q.derivative.eval (z k r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((-1 : ℂ) ^ k.1))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹) := by
      ext; simp [complexMulEquiv]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (φ t))
        (((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹) r := by
      rw [hlin] at hcomp_f; exact hcomp_f
    have hval_r : e.symm (φ r) = z k r := by
      have hli := e.left_inv hsrc
      rw [hcoe, hz_eval k r hr] at hli; exact hli
    have hcont_diff : ContinuousAt (fun t : ℝ =>
        ‖e.symm (φ t) - ((t ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ - B / t ^ (1 / (n : ℝ))) r := by
      have hc1 : ContinuousAt (fun t : ℝ => e.symm (φ t)) r := hcomp.hasDerivAt.continuousAt
      have hc2 : ContinuousAt (fun t : ℝ => t ^ (1 / (n : ℝ))) r :=
        Real.continuousAt_rpow_const r (1 / (n : ℝ)) (Or.inl hr_pos.ne')
      have hc3 : ContinuousAt (fun t : ℝ => ((t ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k) r :=
        (Complex.continuous_ofReal.continuousAt.comp hc2).mul continuousAt_const
      have hc4 : ContinuousAt (fun t : ℝ => B / t ^ (1 / (n : ℝ))) r :=
        continuousAt_const.div hc2 (Real.rpow_pos_of_pos hr_pos _).ne'
      exact (hc1.sub hc3).norm.sub hc4
    have hneg_at_r :
        ‖e.symm (φ r) - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ - B / r ^ (1 / (n : ℝ)) < 0 := by
      rw [hval_r]
      have hle := (hcore k r hr).2.1
      have hpos : 0 < B / r ^ (1 / (n : ℝ)) := by positivity [Real.rpow_pos_of_pos hr_pos (1 / (n : ℝ))]
      have hq : B / 2 / r ^ (1 / (n : ℝ)) = 1 / 2 * (B / r ^ (1 / (n : ℝ))) := by ring
      linarith
    have hφ_tgt : φ r ∈ e.target := by
      rw [show φ r = e (z k r) by rw [hcoe, hz_eval k r hr]]
      exact e.map_source hsrc
    have hmem : ∀ᶠ t in 𝓝 r, e.symm (φ t) = z k t := by
      filter_upwards [isOpen_Ioi.mem_nhds hr,
        hcont_diff.eventually (gt_mem_nhds hneg_at_r),
        hφ_f.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hφ_tgt)] with t ht hlt htgt
      set w_t : ℂ := e.symm (φ t) - ((t ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k
      have hw_ball : w_t ∈ closedBall (0 : ℂ) (B / t ^ (1 / (n : ℝ))) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hw_eval : Q.eval (((t ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k + w_t) =
          ((-1 : ℂ) ^ k.1) * (t : ℂ) := by
        rw [add_sub_cancel, ← hcoe (e.symm (φ t)), e.right_inv htgt]
      have huniq := (hcore k t ht).2.2.1 w_t hw_ball hw_eval
      simpa [w_t] using huniq
    exact hcomp.congr_of_eventuallyEq hmem
  have hz_deriv_err : ∀ k, ∀ r ∈ Ioi M₀,
      ‖((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹ -
        (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
        C' * r ^ (-1 - 1 / (n : ℝ)) := by
    intro k r hr
    have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    set ρ : ℝ := r ^ (1 / (n : ℝ)) with hρ_def
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hr_pos _
    set z₀ : ℂ := (ρ : ℂ) * omegaRoot n k with hz₀_def
    have hz₀_norm : ‖z₀‖ = ρ := by
      rw [hz₀_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, omegaRoot_norm, mul_one]
    have hz₀_ne : z₀ ≠ 0 := by rw [← norm_pos_iff, hz₀_norm]; exact hρ_pos
    have hρ_pow_n : ρ ^ n = r := by
      rw [hρ_def, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have hmain_eq : (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k =
        ((-1 : ℂ) ^ k.1) * ((n : ℂ) * z₀ ^ (n - 1))⁻¹ := by
      have hden_ne : (n : ℂ) * z₀ ^ (n - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz₀_ne)
      rw [← div_eq_mul_inv, eq_div_iff hden_ne]
      have h1 : omegaRoot n k * z₀ ^ (n - 1) = (ρ ^ (n - 1) : ℂ) * ((-1 : ℂ) ^ k.1) := by
        rw [hz₀_def, mul_pow, mul_left_comm, ← pow_succ', show n - 1 + 1 = n by omega,
          omegaRoot_pow (by omega), mul_comm]
      have hrpow_mul : r ^ (1 / (n : ℝ) - 1) * ρ ^ (n - 1) = 1 := by
        rw [Real.rpow_sub hr_pos, Real.rpow_one, ← hρ_def, div_mul_eq_mul_div,
          ← pow_succ', show n - 1 + 1 = n by omega, hρ_pow_n, div_self hr_pos.ne']
      calc (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k *
            ((n : ℂ) * z₀ ^ (n - 1))
          = ((1 / (n : ℝ) : ℂ) * (n : ℂ)) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) *
            (omegaRoot n k * z₀ ^ (n - 1)) := by ring
        _ = 1 * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * ((ρ ^ (n - 1) : ℂ) * ((-1 : ℂ) ^ k.1)) := by
            have hn_cancel : (1 / (n : ℝ) : ℂ) * (n : ℂ) = 1 := by
              push_cast; exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
            rw [hn_cancel, h1]
        _ = (((r ^ (1 / (n : ℝ) - 1) * ρ ^ (n - 1) : ℝ) : ℂ)) * ((-1 : ℂ) ^ k.1) := by
            push_cast; ring
        _ = (-1 : ℂ) ^ k.1 := by rw [hrpow_mul, Complex.ofReal_one, one_mul]
    rw [hmain_eq, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hQ'_ne : Q.derivative.eval (z k r) ≠ 0 := hz_deriv_ne k r hr
    have hden_ne : (n : ℂ) * z₀ ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz₀_ne)
    rw [inv_sub_inv hQ'_ne hden_ne, norm_div, norm_mul]
    have hnum_le := (hcore k r hr).2.2.2.1
    have hlo := (hcore k r hr).2.2.2.2
    have hden_lo : ((n : ℝ) / 2 * ρ ^ (n - 1)) * ((n : ℝ) * ρ ^ (n - 1)) ≤
        ‖Q.derivative.eval (z k r)‖ * ‖(n : ℂ) * z₀ ^ (n - 1)‖ := by
      rw [norm_mul, Complex.norm_natCast, norm_pow, hz₀_norm]
      exact mul_le_mul_of_nonneg_right hlo (by positivity)
    have hrpow_id : ρ ^ (n - 2) / ρ / (ρ ^ (n - 1) * ρ ^ (n - 1)) = r ^ (-1 - 1 / (n : ℝ)) := by
      have h1 : r ^ (-1 - 1 / (n : ℝ)) = (r * ρ)⁻¹ := by
        rw [show (-1 - 1 / (n : ℝ) : ℝ) = -(1 + 1 / (n : ℝ)) by ring, Real.rpow_neg hr_pos.le,
          Real.rpow_add hr_pos, Real.rpow_one, ← hρ_def]
      rw [h1, ← hρ_pow_n]
      have h2 : ρ ^ (n - 1) = ρ ^ (n - 2) * ρ := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      have h3 : ρ ^ n = ρ ^ (n - 1) * ρ := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [h3, h2]
      field_simp [hρ_pos.ne']
    calc ‖(n : ℂ) * z₀ ^ (n - 1) - Q.derivative.eval (z k r)‖ /
          (‖Q.derivative.eval (z k r)‖ * ‖(n : ℂ) * z₀ ^ (n - 1)‖)
        ≤ ((n : ℝ) * Lc * ρ ^ (n - 2) / ρ) /
          (((n : ℝ) / 2 * ρ ^ (n - 1)) * ((n : ℝ) * ρ ^ (n - 1))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_lo
      _ = C' * (ρ ^ (n - 2) / ρ / (ρ ^ (n - 1) * ρ ^ (n - 1))) := by
          rw [hC'_def]; field_simp [hn_pos.ne', hρ_pos.ne']
      _ = C' * r ^ (-1 - 1 / (n : ℝ)) := by rw [hrpow_id]
  have hz_inj : ∀ r ∈ Ioi M₀, Function.Injective (fun k => z k r) := by
    intro r hr i j hij
    by_contra hne
    have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    set ρ : ℝ := r ^ (1 / (n : ℝ))
    have hρ_gt : ρ₀ < ρ := by
      have h1 : (ρ₀ ^ (n : ℝ)) ^ (1 / (n : ℝ)) < r ^ (1 / (n : ℝ)) :=
        Real.rpow_lt_rpow (by positivity) (by rw [Real.rpow_natCast]; exact hr) (by positivity)
      rw [← Real.rpow_mul hρ₀_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
      exact h1
    have hρ_pos : 0 < ρ := by linarith
    have hi := (hcore i r hr).2.1
    have hj := (hcore j r hr).2.1
    have hdiff : ((ρ : ℂ) * (omegaRoot n i - omegaRoot n j)) =
        (z j r - (ρ : ℂ) * omegaRoot n j) - (z i r - (ρ : ℂ) * omegaRoot n i) := by
      dsimp only at hij; linear_combination hij
    have hlo : ρ * dω ≤ ‖(ρ : ℂ) * (omegaRoot n i - omegaRoot n j)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact mul_le_mul_of_nonneg_left (hdω_le i j hne) hρ_pos.le
    have hhi : ‖(z j r - (ρ : ℂ) * omegaRoot n j) - (z i r - (ρ : ℂ) * omegaRoot n i)‖ ≤ B / ρ := by
      have h1 := norm_sub_le (z j r - (ρ : ℂ) * omegaRoot n j) (z i r - (ρ : ℂ) * omegaRoot n i)
      have hq : B / 2 / ρ + B / 2 / ρ = B / ρ := by ring
      linarith
    rw [hdiff] at hlo
    have hcontra : B / ρ < ρ * dω := by
      rw [div_lt_iff₀ hρ_pos]
      have h1 : 4 * B / dω ≤ ρ := by linarith
      have h2 : 4 * B ≤ ρ * dω := (div_le_iff₀ hdω_pos).mp h1
      nlinarith
    linarith
  have hz_surj_and_S : ∀ r ∈ Ioi M₀,
      (∀ w : ℂ, (Q.eval w = (r : ℂ) ∨ Q.eval w = -(r : ℂ)) → ∃ k : Fin (2 * n), z k r = w) ∧
      |invSpeed Q r - r ^ (1 / (n : ℝ) - 1)| ≤ (n : ℝ) * C' * r ^ (-1 - 1 / (n : ℝ)) ∧
      |invSpeed Q (-r) - r ^ (1 / (n : ℝ) - 1)| ≤ (n : ℝ) * C' * r ^ (-1 - 1 / (n : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    let evenK : Fin n → Fin (2 * n) := fun j => ⟨2 * j.1, by omega⟩
    let oddK : Fin n → Fin (2 * n) := fun j => ⟨2 * j.1 + 1, by omega⟩
    have heven_inj : Function.Injective (fun j : Fin n => z (evenK j) r) := fun i j hij =>
      Fin.ext (by have := congr_arg Fin.val (hz_inj r hr hij); dsimp [evenK] at this; omega)
    have hodd_inj : Function.Injective (fun j : Fin n => z (oddK j) r) := fun i j hij =>
      Fin.ext (by have := congr_arg Fin.val (hz_inj r hr hij); dsimp [oddK] at this; omega)
    have heven_eval : ∀ j : Fin n, Q.eval (z (evenK j) r) = (r : ℂ) := by
      intro j; rw [hz_eval (evenK j) r hr]; simp [evenK, pow_mul]
    have hodd_eval : ∀ j : Fin n, Q.eval (z (oddK j) r) = -(r : ℂ) := by
      intro j; rw [hz_eval (oddK j) r hr]; simp [oddK, pow_succ, pow_mul]
    have hroots_eq : ∀ (c : ℂ) (f : Fin n → ℂ), Function.Injective f →
        (∀ j, Q.eval (f j) = c) → (∀ j, Q.derivative.eval (f j) ≠ 0) →
        (∀ w : ℂ, Q.eval w = c → ∃ j, f j = w) ∧
        (Q - C c).roots = (List.ofFn f : Multiset ℂ) := by
      intro c f hfinj hfeval hfdne
      have hdeg : (Q - C c).natDegree = n := by
        rw [sub_eq_add_neg, ← Polynomial.C_neg,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)]
        exact hQd
      have hne : Q - C c ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
      have hcard : (Q - C c).roots.card = n := by
        rw [← hdeg]; exact (IsAlgClosed.splits (Q - C c)).natDegree_eq_card_roots.symm
      have hle_finset : Finset.univ.image f ⊆ (Q - C c).roots.toFinset := by
        intro u hu
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_C, hfeval j, sub_self]
      have hcard_ge : n ≤ (Q - C c).roots.toFinset.card := by
        calc n = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
          _ ≤ (Q - C c).roots.toFinset.card := Finset.card_le_card hle_finset
      have hcard_eq : (Q - C c).roots.toFinset.card = n :=
        le_antisymm ((Multiset.toFinset_card_le _).trans hcard.le) hcard_ge
      have heq_finset : Finset.univ.image f = (Q - C c).roots.toFinset :=
        Finset.eq_of_subset_of_card_le hle_finset
          (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin, hcard_eq])
      have hsurj : ∀ w : ℂ, Q.eval w = c → ∃ j, f j = w := by
        intro w hw
        have hmem : w ∈ Finset.univ.image f := by
          rw [heq_finset, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
            Polynomial.eval_sub, Polynomial.eval_C, hw, sub_self]
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hmem
        exact ⟨j, rfl⟩
      have hnodup : (Q - C c).roots.Nodup :=
        (poly_roots_sub_C_nodup (by omega) hQd (fun w hw => by
          obtain ⟨j, rfl⟩ := hsurj w hw; exact hfdne j)).1
      have hms : (Q - C c).roots = (List.ofFn f : Multiset ℂ) := by
        have hnodup2 : (List.ofFn f : Multiset ℂ).Nodup := by
          rw [Multiset.coe_nodup, List.nodup_ofFn]; exact hfinj
        have hiff : ∀ w : ℂ, w ∈ (Q - C c).roots ↔ w ∈ (List.ofFn f : Multiset ℂ) := by
          intro w
          rw [Multiset.mem_coe, List.mem_ofFn, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
            Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
          exact ⟨hsurj w, fun ⟨j, hj⟩ => by rw [← hj, hfeval j]⟩
        ext w
        by_cases hw : w ∈ (Q - C c).roots
        · rw [Multiset.nodup_iff_count_eq_one.mp hnodup w hw,
            Multiset.nodup_iff_count_eq_one.mp hnodup2 w ((hiff w).mp hw)]
        · rw [Multiset.count_eq_zero.mpr hw,
            Multiset.count_eq_zero.mpr (mt (hiff w).mpr hw)]
      exact ⟨hsurj, hms⟩
    obtain ⟨hsurj_pos, hms_pos⟩ := hroots_eq (r : ℂ) (fun j => z (evenK j) r) heven_inj heven_eval
      (fun j => hz_deriv_ne (evenK j) r hr)
    obtain ⟨hsurj_neg, hms_neg⟩ := hroots_eq (-(r : ℂ)) (fun j => z (oddK j) r) hodd_inj hodd_eval
      (fun j => hz_deriv_ne (oddK j) r hr)
    have hterm_err : ∀ k : Fin (2 * n),
        |(‖Q.derivative.eval (z k r)‖)⁻¹ - (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1)| ≤
          C' * r ^ (-1 - 1 / (n : ℝ)) := by
      intro k
      have h1 := hz_deriv_err k r hr
      have hnorm1 : ‖((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹‖ = (‖Q.derivative.eval (z k r)‖)⁻¹ := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv]
      have hnorm2 : ‖(1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ =
          (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) := by
        rw [norm_mul, norm_mul, omegaRoot_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
        have : ‖(1 / (n : ℝ) : ℂ)‖ = 1 / (n : ℝ) := by
          rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, ← one_div]
        rw [this]
      calc |(‖Q.derivative.eval (z k r)‖)⁻¹ - (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1)|
          = |‖((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹‖ -
              ‖(1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖| := by
            rw [hnorm1, hnorm2]
        _ ≤ ‖((-1 : ℂ) ^ k.1) * (Q.derivative.eval (z k r))⁻¹ -
              (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ :=
            abs_norm_sub_norm_le _ _
        _ ≤ C' * r ^ (-1 - 1 / (n : ℝ)) := h1
    refine ⟨fun w hw => ?_, ?_, ?_⟩
    · rcases hw with hp | hm
      · obtain ⟨j, hj⟩ := hsurj_pos w hp; exact ⟨evenK j, hj⟩
      · obtain ⟨j, hj⟩ := hsurj_neg w hm; exact ⟨oddK j, hj⟩
    · have hS_pos : invSpeed Q r = ∑ j : Fin n, (‖Q.derivative.eval (z (evenK j) r)‖)⁻¹ := by
        dsimp [invSpeed]; rw [hms_pos]; simp [List.map_ofFn, List.sum_ofFn]
      have hsum_const : r ^ (1 / (n : ℝ) - 1) = ∑ _j : Fin n, (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [hS_pos, hsum_const, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin n, ((‖Q.derivative.eval (z (evenK j) r)‖)⁻¹ - (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1))|
          ≤ ∑ j : Fin n, |(‖Q.derivative.eval (z (evenK j) r)‖)⁻¹ - (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, C' * r ^ (-1 - 1 / (n : ℝ)) := Finset.sum_le_sum fun j _ => hterm_err (evenK j)
        _ = (n : ℝ) * C' * r ^ (-1 - 1 / (n : ℝ)) := by simp [mul_assoc]
    · have hS_neg : invSpeed Q (-r) = ∑ j : Fin n, (‖Q.derivative.eval (z (oddK j) r)‖)⁻¹ := by
        dsimp [invSpeed]; rw [Complex.ofReal_neg, hms_neg]; simp [List.map_ofFn, List.sum_ofFn]
      have hsum_const : r ^ (1 / (n : ℝ) - 1) = ∑ _j : Fin n, (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [hS_neg, hsum_const, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin n, ((‖Q.derivative.eval (z (oddK j) r)‖)⁻¹ - (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1))|
          ≤ ∑ j : Fin n, |(‖Q.derivative.eval (z (oddK j) r)‖)⁻¹ - (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, C' * r ^ (-1 - 1 / (n : ℝ)) := Finset.sum_le_sum fun j _ => hterm_err (oddK j)
        _ = (n : ℝ) * C' * r ^ (-1 - 1 / (n : ℝ)) := by simp [mul_assoc]
  exact ⟨M₀, B, C', z, hM₀_gt3, hB_pos, hC'_pos, hz_eval, hz_bound, hz_deriv_ne,
    hz_strict_deriv, hz_deriv_err, hz_inj,
    fun r hr => (hz_surj_and_S r hr).1,
    fun r hr => (hz_surj_and_S r hr).2⟩

/-! Section 7: Uniform Tail Vanishing and Main Theorem -/

private lemma integral_sub_ray_Ioi (a b : ℝ) :
    Integrable (fun h : ℝ => (Ioi a).indicator (fun _ => (1 : ℝ)) h - (Ioi b).indicator (fun _ => (1 : ℝ)) h) ∧
    ∫ h : ℝ, ((Ioi a).indicator (fun _ => (1 : ℝ)) h - (Ioi b).indicator (fun _ => (1 : ℝ)) h) = b - a := by
  rcases le_total a b with hab | hba
  · have hpt : (fun h : ℝ => (Ioi a).indicator (fun _ => (1 : ℝ)) h - (Ioi b).indicator (fun _ => (1 : ℝ)) h) =
        (Ioc a b).indicator (fun _ => (1 : ℝ)) := by
      ext h
      by_cases h1 : a < h <;> by_cases h2 : b < h
      · simp [Set.indicator, h1, h2, not_le.mpr h2]
      · simp [Set.indicator, h1, h2, le_of_not_gt h2]
      · exact absurd (lt_of_le_of_lt hab h2) h1
      · simp [Set.indicator, h1, h2]
    rw [hpt]
    refine ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc, ?_⟩
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le hab]
  · have hpt : (fun h : ℝ => (Ioi a).indicator (fun _ => (1 : ℝ)) h - (Ioi b).indicator (fun _ => (1 : ℝ)) h) =
        fun h => -((Ioc b a).indicator (fun _ => (1 : ℝ)) h) := by
      ext h
      by_cases h1 : a < h <;> by_cases h2 : b < h
      · simp [Set.indicator, h1, h2, not_le.mpr h1]
      · exact absurd (lt_of_le_of_lt hba h1) h2
      · simp [Set.indicator, h1, h2, le_of_not_gt h1]
      · simp [Set.indicator, h1, h2]
    rw [hpt]
    refine ⟨((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).neg, ?_⟩
    rw [integral_neg, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le hba]
    ring

private lemma integral_sub_ray_Iio (a b : ℝ) :
    Integrable (fun h : ℝ => (Iio a).indicator (fun _ => (1 : ℝ)) h - (Iio b).indicator (fun _ => (1 : ℝ)) h) ∧
    ∫ h : ℝ, ((Iio a).indicator (fun _ => (1 : ℝ)) h - (Iio b).indicator (fun _ => (1 : ℝ)) h) = a - b := by
  rcases le_total a b with hab | hba
  · have hpt : (fun h : ℝ => (Iio a).indicator (fun _ => (1 : ℝ)) h - (Iio b).indicator (fun _ => (1 : ℝ)) h) =
        fun h => -((Ico a b).indicator (fun _ => (1 : ℝ)) h) := by
      ext h
      by_cases h1 : h < a <;> by_cases h2 : h < b
      · simp [Set.indicator, h1, h2, not_le.mpr h1]
      · exact absurd (lt_of_lt_of_le h1 hab) h2
      · simp [Set.indicator, h1, h2, le_of_not_gt h1]
      · simp [Set.indicator, h1, h2]
    rw [hpt]
    refine ⟨((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico).neg, ?_⟩
    rw [integral_neg, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ico_of_le hab]
    ring
  · have hpt : (fun h : ℝ => (Iio a).indicator (fun _ => (1 : ℝ)) h - (Iio b).indicator (fun _ => (1 : ℝ)) h) =
        (Ico b a).indicator (fun _ => (1 : ℝ)) := by
      ext h
      by_cases h1 : h < a <;> by_cases h2 : h < b
      · simp [Set.indicator, h1, h2, not_le.mpr h2]
      · simp [Set.indicator, h1, h2, le_of_not_gt h2]
      · exact absurd (lt_of_lt_of_le h2 hba) h1
      · simp [Set.indicator, h1, h2]
    rw [hpt]
    refine ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico, ?_⟩
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ico_of_le hba]

private lemma sin_angle_ne_zero_of_sin_mul_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (2 * n)) {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    Real.sin ((k.1 : ℝ) * Real.pi / (n : ℝ) - θ) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * θ = ((k.1 : ℤ) - (n : ℤ) * m : ℤ) * Real.pi := by
    push_cast
    have : (k.1 : ℝ) * Real.pi - (n : ℝ) * θ = (n : ℝ) * ((m : ℝ) * Real.pi) := by
      have := congr_arg (fun x => (n : ℝ) * x) hm
      field_simp [hn0] at this
      linarith
    linarith
  exact hsin (Real.sin_eq_zero_iff.mpr ⟨(k.1 : ℤ) - (n : ℤ) * m, hmul.symm⟩)

private lemma single_branch_tail_integral {n : ℕ} (hn : 2 ≤ n)
    {M₀ M B C' : ℝ} (hM₀ : 3 < M₀) (hM : M₀ < M) (hB : 0 < B) (hC' : 0 < C')
    {k : Fin (2 * n)} {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0)
    {zG zF zG' zF' : ℝ → ℂ}
    (hzG_bd : ∀ r ∈ Ioi M₀, ‖zG r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ ≤ B * r ^ (-(1 / (n : ℝ))))
    (hzF_bd : ∀ r ∈ Ioi M₀, ‖zF r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ ≤ B * r ^ (-(1 / (n : ℝ))))
    (hzG_der : ∀ r ∈ Ioi M₀, HasStrictDerivAt zG (zG' r) r)
    (hzF_der : ∀ r ∈ Ioi M₀, HasStrictDerivAt zF (zF' r) r)
    (hzG_err : ∀ r ∈ Ioi M₀,
      ‖zG' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
        C' * r ^ (-1 - 1 / (n : ℝ)))
    (hzF_err : ∀ r ∈ Ioi M₀,
      ‖zF' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
        C' * r ^ (-1 - 1 / (n : ℝ)))
    (hzG'_cont : ContinuousOn zG' (Ioi M₀))
    (hzF'_cont : ContinuousOn zF' (Ioi M₀)) :
    let hG : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * zG r).im
    let hF : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * zF r).im
    let hG' : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * zG' r).im
    let hF' : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * zF' r).im
    let σ : ℝ := if 0 < Real.sin ((k.1 : ℝ) * Real.pi / (n : ℝ) - θ) then 1 else -1
    let cG : ℝ → ℝ := fun h => (({r ∈ Ioi M | hG r = h}).ncard : ℝ)
    let cF : ℝ → ℝ := fun h => (({r ∈ Ioi M | hF r = h}).ncard : ℝ)
    Integrable (fun h : ℝ => cG h - cF h) ∧
    ∫ h : ℝ, (cG h - cF h) =
      σ * (hF M - hG M) +
      (∫ r in Ioi M, (|hG' r| - σ * hG' r)) -
      (∫ r in Ioi M, (|hF' r| - σ * hF' r)) ∧
    |∫ h : ℝ, (cG h - cF h)| ≤ (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))) := by
  intro hG hF hG' hF' σ cG cF
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : 0 < M := by linarith
  set α : ℝ := (k.1 : ℝ) * Real.pi / (n : ℝ) - θ with hα_def
  have hsin_α : Real.sin α ≠ 0 := sin_angle_ne_zero_of_sin_mul_ne_zero (by omega) k hsin
  have hσ_def : σ = if 0 < Real.sin α then 1 else -1 := rfl
  have hσ_sin_pos : 0 < σ * Real.sin α := by
    rw [hσ_def]
    split_ifs with h
    · simpa using h
    · have hlt : Real.sin α < 0 := lt_of_le_of_ne (not_lt.mp h) hsin_α
      linarith
  have hσ_abs : |σ| = 1 := by rw [hσ_def]; split_ifs <;> norm_num
  have hσ_sq : σ * σ = 1 := by rw [hσ_def]; split_ifs <;> norm_num
  have hrot_omega : (Complex.exp (-(θ : ℂ) * Complex.I) * omegaRoot n k).im = Real.sin α := by
    dsimp [omegaRoot, α]
    rw [← Complex.exp_add]
    have : -(θ : ℂ) * Complex.I + (((k.1 : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I =
        (((k.1 : ℝ) * Real.pi / (n : ℝ) - θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
  have hh'_err : ∀ (z' : ℝ → ℂ)
      (hz_err : ∀ r ∈ Ioi M₀, ‖z' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
        C' * r ^ (-1 - 1 / (n : ℝ))),
      ∀ r ∈ Ioi M₀,
        |(Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im -
          (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * Real.sin α| ≤ C' * r ^ (-1 - 1 / (n : ℝ)) := by
    intro z' hz_err r hr
    have h1 : (Complex.exp (-(θ : ℂ) * Complex.I) *
        ((1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k)).im =
        (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * Real.sin α := by
      have : Complex.exp (-(θ : ℂ) * Complex.I) *
          ((1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k) =
          (((1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) *
            (Complex.exp (-(θ : ℂ) * Complex.I) * omegaRoot n k) := by push_cast; ring
      rw [this, Complex.im_ofReal_mul, hrot_omega]
    rw [← h1, ← Complex.sub_im, ← mul_sub]
    calc |(Complex.exp (-(θ : ℂ) * Complex.I) *
            (z' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k)).im|
        ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) *
            (z' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k)‖ :=
          Complex.abs_im_le_norm _
      _ = ‖z' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ := by
          rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ C' * r ^ (-1 - 1 / (n : ℝ)) := hz_err r hr
  have hdiff_le : ∀ (z' : ℝ → ℂ)
      (hz_err : ∀ r ∈ Ioi M₀, ‖z' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
        C' * r ^ (-1 - 1 / (n : ℝ))),
      ∀ r ∈ Ioi M₀,
        0 ≤ |(Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im| -
            σ * (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im ∧
        |(Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im| -
            σ * (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im ≤
          2 * C' * r ^ (-1 - 1 / (n : ℝ)) := by
    intro z' hz_err r hr
    have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    set v := (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im
    set a := (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * Real.sin α
    have hσa : 0 ≤ σ * a := by
      dsimp only [a]
      rw [show σ * (1 / (n : ℝ) * r ^ (1 / (n : ℝ) - 1) * Real.sin α) =
          (1 / (n : ℝ) * r ^ (1 / (n : ℝ) - 1)) * (σ * Real.sin α) by ring]
      exact mul_nonneg (by positivity) hσ_sin_pos.le
    have herr : |v - a| ≤ C' * r ^ (-1 - 1 / (n : ℝ)) := hh'_err z' hz_err r hr
    have habs_v : |v| = |σ * v| := by rw [abs_mul, hσ_abs, one_mul]
    have hnn : 0 ≤ |v| - σ * v := by rw [habs_v]; exact sub_nonneg.mpr (le_abs_self _)
    refine ⟨hnn, ?_⟩
    rcases le_or_gt 0 (σ * v) with hpos | hneg
    · rw [habs_v, abs_of_nonneg hpos, sub_self]; positivity
    · rw [habs_v, abs_of_neg hneg]
      have h1 : -(σ * v) ≤ |σ * (v - a)| := by
        have : σ * (v - a) = σ * v - σ * a := by ring
        have hle : -(σ * v) ≤ -(σ * v - σ * a) := by linarith
        exact hle.trans (by rw [← this]; exact neg_le_abs _)
      rw [abs_mul, hσ_abs, one_mul] at h1
      linarith
  set c_r : ℝ := 2 * (n : ℝ) * C' / (σ * Real.sin α) with hc_r_def
  set R : ℝ := max (M + 1) ((max 1 c_r) ^ n + 1) with hR_def
  have hR_gt_M : M < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  have hR_ge_pow : (max 1 c_r) ^ n + 1 ≤ R := le_max_right _ _
  have hmono_der : ∀ (z' : ℝ → ℂ)
      (hz_err : ∀ r ∈ Ioi M₀, ‖z' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
        C' * r ^ (-1 - 1 / (n : ℝ))),
      ∀ r ≥ R, 0 < σ * (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im := by
    intro z' hz_err r hr
    have hr_M₀ : r ∈ Ioi M₀ := by show M₀ < r; linarith
    have hr_pos : 0 < r := by linarith
    have herr := hh'_err z' hz_err r hr_M₀
    have h1 : |σ * (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im -
        (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * (σ * Real.sin α)| ≤ C' * r ^ (-1 - 1 / (n : ℝ)) := by
      have : σ * (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im -
          (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * (σ * Real.sin α) =
          σ * ((Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im -
            (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * Real.sin α) := by ring
      rw [this, abs_mul, hσ_abs, one_mul]; exact herr
    have h2 : C' * r ^ (-1 - 1 / (n : ℝ)) < (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * (σ * Real.sin α) := by
      have hr_ge : (max 1 c_r) ^ n < r := by linarith
      have hρ_gt : max 1 c_r < r ^ (1 / (n : ℝ)) := by
        have hlt := Real.rpow_lt_rpow (x := (max 1 c_r) ^ (n : ℝ)) (y := r)
          (by positivity) (by rw [Real.rpow_natCast]; exact hr_ge) (by positivity : (0 : ℝ) < 1 / (n : ℝ))
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hlt
        exact hlt
      have hρ_gt2 : c_r < r ^ (2 / (n : ℝ)) := by
        have hge1 : 1 ≤ r ^ (1 / (n : ℝ)) := (le_max_left _ _).trans hρ_gt.le
        have hc_lt : c_r < r ^ (1 / (n : ℝ)) := lt_of_le_of_lt (le_max_right _ _) hρ_gt
        have hsq : r ^ (1 / (n : ℝ)) ≤ r ^ (2 / (n : ℝ)) := by
          rw [show (2 / (n : ℝ) : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring, Real.rpow_add hr_pos]
          nlinarith
        linarith
      have hmul : C' < (1 / (n : ℝ)) * r ^ (2 / (n : ℝ)) * (σ * Real.sin α) := by
        rw [hc_r_def, div_lt_iff₀ hσ_sin_pos] at hρ_gt2
        have : (1 / (n : ℝ)) * r ^ (2 / (n : ℝ)) * (σ * Real.sin α) =
            (r ^ (2 / (n : ℝ)) * (σ * Real.sin α)) / (n : ℝ) := by ring
        rw [this, lt_div_iff₀ hn_pos]
        have hpos_rhs : 0 < (n : ℝ) * C' := by positivity
        linarith
      have hrpow_pos : 0 < r ^ (-1 - 1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
      have hrpow_add : r ^ (2 / (n : ℝ)) * r ^ (-1 - 1 / (n : ℝ)) = r ^ (1 / (n : ℝ) - 1) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hmul2 := mul_lt_mul_of_pos_right hmul hrpow_pos
      calc C' * r ^ (-1 - 1 / (n : ℝ))
          < (1 / (n : ℝ)) * r ^ (2 / (n : ℝ)) * (σ * Real.sin α) * r ^ (-1 - 1 / (n : ℝ)) := hmul2
        _ = (1 / (n : ℝ)) * (r ^ (2 / (n : ℝ)) * r ^ (-1 - 1 / (n : ℝ))) * (σ * Real.sin α) := by ring
        _ = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * (σ * Real.sin α) := by rw [hrpow_add]
    linarith [(abs_sub_le_iff.mp h1).2]
  have hbranch_split : ∀ (z z' : ℝ → ℂ)
      (hz_bd : ∀ r ∈ Ioi M₀, ‖z r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ ≤ B * r ^ (-(1 / (n : ℝ))))
      (hz_der : ∀ r ∈ Ioi M₀, HasStrictDerivAt z (z' r) r)
      (hz_err : ∀ r ∈ Ioi M₀, ‖z' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
        C' * r ^ (-1 - 1 / (n : ℝ)))
      (hz'_cont : ContinuousOn z' (Ioi M₀)),
      let hf : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * z r).im
      let hf' : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im
      (∀ h : ℝ, (({r ∈ Ioi R | hf r = h}).ncard : ℝ) =
        if 0 < Real.sin α then (Ioi (hf R)).indicator (fun _ => (1 : ℝ)) h
        else (Iio (hf R)).indicator (fun _ => (1 : ℝ)) h) ∧
      (Integrable (fun h : ℝ => (({r ∈ Ioc M R | hf r = h}).ncard : ℝ)) ∧
        ∫ h : ℝ, (({r ∈ Ioc M R | hf r = h}).ncard : ℝ) = ∫ r in Ioc M R, |hf' r|) ∧
      (∀ᵐ h : ℝ, (({r ∈ Ioi M | hf r = h}).ncard : ℝ) =
        (({r ∈ Ioc M R | hf r = h}).ncard : ℝ) + (({r ∈ Ioi R | hf r = h}).ncard : ℝ)) ∧
      (hf R - hf M = ∫ r in Ioc M R, hf' r) ∧
      (∫ r in Ioc M R, (|hf' r| - σ * hf' r) = ∫ r in Ioi M, (|hf' r| - σ * hf' r)) := by
    intro z z' hz_bd hz_der hz_err hz'_cont hf hf'
    have hhf_der : ∀ r ∈ Ioi M₀, HasStrictDerivAt hf (hf' r) r := fun r hr =>
      Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt r
        ((hz_der r hr).const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
    have hhf'_cont : ContinuousOn hf' (Ioi M₀) :=
      Complex.continuous_im.comp_continuousOn (continuousOn_const.mul hz'_cont)
    have hσhf_mono : StrictMonoOn (fun r => σ * hf r) (Ici R) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici R)
      · exact continuousOn_const.mul fun r hr =>
          (hhf_der r (by show M₀ < r; linarith [Set.mem_Ici.mp hr])).hasDerivAt.continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Ici] at hr
        have hd : HasDerivAt (fun t => σ * hf t) (σ * hf' r) r :=
          (hhf_der r (by show M₀ < r; linarith [Set.mem_Ioi.mp hr])).hasDerivAt.const_mul σ
        rw [hd.deriv]
        exact hmono_der z' hz_err r hr.le
    have hσhf_tendsto : Tendsto (fun r => σ * hf r) atTop atTop := by
      have hge : ∀ᶠ r in atTop, r ^ (1 / (n : ℝ)) * (σ * Real.sin α) - B ≤ σ * hf r := by
        filter_upwards [eventually_gt_atTop (max M₀ 1)] with r hr
        have hr_M₀ : r ∈ Ioi M₀ := lt_of_le_of_lt (le_max_left _ _) hr
        have hr_gt1 : 1 < r := lt_of_le_of_lt (le_max_right _ _) hr
        have h1 : |hf r - r ^ (1 / (n : ℝ)) * Real.sin α| ≤ B * r ^ (-(1 / (n : ℝ))) := by
          have hrot : (Complex.exp (-(θ : ℂ) * Complex.I) *
              (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k)).im = r ^ (1 / (n : ℝ)) * Real.sin α := by
            have : Complex.exp (-(θ : ℂ) * Complex.I) *
                (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k) =
                ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * omegaRoot n k) := by ring
            rw [this, Complex.im_ofReal_mul, hrot_omega]
          rw [← hrot]
          dsimp only [hf]
          rw [← Complex.sub_im, ← mul_sub]
          calc |(Complex.exp (-(θ : ℂ) * Complex.I) *
                  (z r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k)).im|
              ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) *
                  (z r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k)‖ := Complex.abs_im_le_norm _
            _ = ‖z r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ := by
                rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul]
            _ ≤ B * r ^ (-(1 / (n : ℝ))) := hz_bd r hr_M₀
        have h2 : |σ * hf r - r ^ (1 / (n : ℝ)) * (σ * Real.sin α)| ≤ B := by
          have : σ * hf r - r ^ (1 / (n : ℝ)) * (σ * Real.sin α) =
              σ * (hf r - r ^ (1 / (n : ℝ)) * Real.sin α) := by ring
          rw [this, abs_mul, hσ_abs, one_mul]
          refine h1.trans ?_
          have hle1 : r ^ (-(1 / (n : ℝ))) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hr_gt1.le (neg_nonpos.mpr (by positivity))
          nlinarith
        linarith [(abs_sub_le_iff.mp h2).2]
      have htend : Tendsto (fun r : ℝ => r ^ (1 / (n : ℝ)) * (σ * Real.sin α) - B) atTop atTop :=
        ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (n : ℝ))).atTop_mul_const hσ_sin_pos).atTop_add tendsto_const_nhds
      exact tendsto_atTop_mono' atTop hge htend
    have hray : ∀ h : ℝ, (({r ∈ Ioi R | hf r = h}).ncard : ℝ) =
        if 0 < Real.sin α then (Ioi (hf R)).indicator (fun _ => (1 : ℝ)) h
        else (Iio (hf R)).indicator (fun _ => (1 : ℝ)) h := by
      intro h
      have hset_eq : {r ∈ Ioi R | hf r = h} = {r ∈ Ioi R | σ * hf r = σ * h} := by
        ext r; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hr, heq⟩; exact ⟨hr, by rw [heq]⟩
        · rintro ⟨hr, heq⟩
          refine ⟨hr, ?_⟩
          have := congr_arg (fun x => σ * x) heq
          rw [← mul_assoc, ← mul_assoc, hσ_sq, one_mul, one_mul] at this
          exact this
      rw [hset_eq]
      have hcard_eq : (({r ∈ Ioi R | σ * hf r = σ * h}).ncard : ℝ) =
          (Ioi (σ * hf R)).indicator (fun _ => (1 : ℝ)) (σ * h) := by
        by_cases hgt : σ * h ∈ Ioi (σ * hf R)
        · rw [Set.indicator_of_mem hgt]
          have hgt : σ * hf R < σ * h := hgt
          obtain ⟨R', hR'_gt, hR'_val⟩ : ∃ R' > R, σ * h < σ * hf R' := by
            have hev := (tendsto_atTop.mp hσhf_tendsto (σ * h + 1)).and (eventually_gt_atTop R)
            obtain ⟨R', h1, h2⟩ := hev.exists
            exact ⟨R', h2, by linarith⟩
          have hcont_RR' : ContinuousOn (fun r => σ * hf r) (Icc R R') :=
            continuousOn_const.mul fun r hr =>
              (hhf_der r (by show M₀ < r; linarith [hr.1])).hasDerivAt.continuousAt.continuousWithinAt
          obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hR'_gt.le hcont_RR' ⟨hgt.le, hR'_val.le⟩
          have hr₁_gt : R < r₁ := lt_of_le_of_ne hr₁_mem.1 (fun heq => by
            dsimp only at hr₁_eq; rw [heq, hr₁_eq] at hgt; exact lt_irrefl _ hgt)
          have hsing : {r ∈ Ioi R | σ * hf r = σ * h} = {r₁} := by
            ext r
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hr, heq⟩
              exact hσhf_mono.injOn (Set.Ioi_subset_Ici_self hr) (Set.mem_Ici.mpr hr₁_gt.le) (heq.trans hr₁_eq.symm)
            · rintro rfl; exact ⟨hr₁_gt, hr₁_eq⟩
          rw [hsing, Set.ncard_singleton, Nat.cast_one]
        · rw [Set.indicator_of_notMem hgt]
          have hgt : ¬(σ * hf R < σ * h) := hgt
          have hemp : {r ∈ Ioi R | σ * hf r = σ * h} = ∅ := by
            ext r
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hr, heq⟩
            have := hσhf_mono (Set.mem_Ici.mpr (le_refl R)) (Set.Ioi_subset_Ici_self hr) hr
            dsimp only at this
            rw [heq] at this
            exact hgt this
          rw [hemp, Set.ncard_empty, Nat.cast_zero]
      rw [hcard_eq, hσ_def]
      split_ifs with hpos
      · simp [Set.indicator]
      · simp only [neg_mul, one_mul, Set.indicator, Set.mem_Ioi, Set.mem_Iio, neg_lt_neg_iff]
    have harea := lintegral_encard_curve_proj (γ := z) (γ' := z') (s := Ioc M R) measurableSet_Ioc
      (fun r hr => hz_der r (by show M₀ < r; linarith [hr.1])) θ
    have hhf'_int : IntegrableOn (fun r => |hf' r|) (Ioc M R) :=
      (hhf'_cont.mono (fun r hr => by show M₀ < r; linarith [hr.1] : Icc M R ⊆ Ioi M₀)).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hlint_lt_top : ∫⁻ h : ℝ, (({r ∈ Ioc M R | hf r = h}).encard : ℝ≥0∞) < ⊤ := by
      rw [harea.2, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hhf'_int (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ h : ℝ, ({r ∈ Ioc M R | hf r = h}).Finite := by
      filter_upwards [ae_lt_top' harea.1 hlint_lt_top.ne] with h hh
      rw [← Set.encard_lt_top_iff]
      exact ENat.toENNReal_lt.mp (by rwa [ENat.toENNReal_top])
    have hIoc_fin_int : Integrable (fun h : ℝ => (({r ∈ Ioc M R | hf r = h}).ncard : ℝ)) ∧
        ∫ h : ℝ, (({r ∈ Ioc M R | hf r = h}).ncard : ℝ) = ∫ r in Ioc M R, |hf' r| := by
      have hae_enc : (fun h : ℝ => (({r ∈ Ioc M R | hf r = h}).encard : ℝ≥0∞)) =ᵐ[volume]
          (fun h : ℝ => ENNReal.ofReal (({r ∈ Ioc M R | hf r = h}).ncard : ℝ)) := by
        filter_upwards [hae_fin] with h hh
        rw [← hh.cast_ncard_eq, ENNReal.ofReal_natCast]; simp
      have hmeas_nc : AEStronglyMeasurable (fun h : ℝ => (({r ∈ Ioc M R | hf r = h}).ncard : ℝ)) volume := by
        refine (ENNReal.measurable_toReal.comp_aemeasurable harea.1).aestronglyMeasurable.congr ?_
        filter_upwards [hae_enc] with h hh
        dsimp only [Function.comp_apply]
        rw [hh, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
      have hint_nc : Integrable (fun h : ℝ => (({r ∈ Ioc M R | hf r = h}).ncard : ℝ)) := by
        refine ⟨hmeas_nc, ?_⟩
        rw [HasFiniteIntegral]
        have heq : (∫⁻ h : ℝ, ‖(({r ∈ Ioc M R | hf r = h}).ncard : ℝ)‖ₑ) =
            ∫⁻ h : ℝ, (({r ∈ Ioc M R | hf r = h}).encard : ℝ≥0∞) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_enc] with h hh
          rw [Real.enorm_eq_ofReal (Nat.cast_nonneg _), hh]
        rw [heq]; exact hlint_lt_top
      have hint_eq : ∫ h : ℝ, (({r ∈ Ioc M R | hf r = h}).ncard : ℝ) = ∫ r in Ioc M R, |hf' r| := by
        have h1 : ENNReal.ofReal (∫ h : ℝ, (({r ∈ Ioc M R | hf r = h}).ncard : ℝ)) =
            ENNReal.ofReal (∫ r in Ioc M R, |hf' r|) := by
          rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_nc (ae_of_all _ fun _ => Nat.cast_nonneg _),
            ← lintegral_congr_ae hae_enc, harea.2,
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal hhf'_int (ae_of_all _ fun _ => abs_nonneg _)]
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => Nat.cast_nonneg _)
          (integral_nonneg fun _ => abs_nonneg _)).mp h1
      exact ⟨hint_nc, hint_eq⟩
    have hadd_nc : ∀ᵐ h : ℝ, (({r ∈ Ioi M | hf r = h}).ncard : ℝ) =
        (({r ∈ Ioc M R | hf r = h}).ncard : ℝ) + (({r ∈ Ioi R | hf r = h}).ncard : ℝ) := by
      filter_upwards [hae_fin] with h hfin_Ioc
      have hset : {r ∈ Ioi M | hf r = h} = {r ∈ Ioc M R | hf r = h} ∪ {r ∈ Ioi R | hf r = h} := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Ioc]
        constructor
        · rintro ⟨hr, heq⟩
          rcases le_or_gt r R with hle | hgt
          · exact Or.inl ⟨⟨hr, hle⟩, heq⟩
          · exact Or.inr ⟨hgt, heq⟩
        · rintro (⟨⟨hr, _⟩, heq⟩ | ⟨hr, heq⟩)
          · exact ⟨hr, heq⟩
          · exact ⟨hR_gt_M.trans hr, heq⟩
      have hdisj : Disjoint {r ∈ Ioc M R | hf r = h} {r ∈ Ioi R | hf r = h} := by
        rw [Set.disjoint_left]; intro r h1 h2; exact not_lt_of_ge h1.1.2 h2.1
      have hfin_ray : ({r ∈ Ioi R | hf r = h}).Finite := by
        refine Set.Subsingleton.finite fun r1 hr1 r2 hr2 => ?_
        have heq : σ * hf r1 = σ * hf r2 := by rw [hr1.2, hr2.2]
        exact hσhf_mono.injOn (Set.Ioi_subset_Ici_self hr1.1) (Set.Ioi_subset_Ici_self hr2.1) heq
      rw [hset, Set.ncard_union_eq hdisj hfin_Ioc hfin_ray, Nat.cast_add]
    have hftc : hf R - hf M = ∫ r in Ioc M R, hf' r := by
      rw [← intervalIntegral.integral_of_le hR_gt_M.le]
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => (hhf_der r (by rw [Set.uIcc_of_le hR_gt_M.le] at hr; show M₀ < r; linarith [hr.1])).hasDerivAt)
        ((hhf'_cont.mono (fun r hr => by show M₀ < r; linarith [hr.1] : Icc M R ⊆ Ioi M₀)).intervalIntegrable_of_Icc hR_gt_M.le)
    have hzero_tail : ∀ r ∈ Ioi R, |hf' r| - σ * hf' r = 0 := by
      intro r hr
      have hpos := hmono_der z' hz_err r (le_of_lt hr)
      have habs : |hf' r| = |σ * hf' r| := by rw [abs_mul, hσ_abs, one_mul]
      rw [habs, abs_of_pos hpos, sub_self]
    have hext_Ioi : ∫ r in Ioc M R, (|hf' r| - σ * hf' r) = ∫ r in Ioi M, (|hf' r| - σ * hf' r) := by
      have hunion : Ioi M = Ioc M R ∪ Ioi R := by
        ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hr => (le_or_gt r R).imp (fun h => ⟨hr, h⟩) id,
          fun h => h.elim (fun h1 => h1.1) (fun h2 => hR_gt_M.trans h2)⟩
      have hdisj : Disjoint (Ioc M R) (Ioi R) := by
        rw [Set.disjoint_left]; intro r h1 h2; exact not_lt_of_ge h1.2 h2
      have hint1 : IntegrableOn (fun r => |hf' r| - σ * hf' r) (Ioc M R) :=
        ((hhf'_cont.mono (fun r hr => by show M₀ < r; linarith [hr.1] : Icc M R ⊆ Ioi M₀)).abs.sub
          (continuousOn_const.mul (hhf'_cont.mono (fun r hr => by show M₀ < r; linarith [hr.1])))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint2 : IntegrableOn (fun r => |hf' r| - σ * hf' r) (Ioi R) :=
        (integrableOn_zero).congr_fun (fun r hr => (hzero_tail r hr).symm) measurableSet_Ioi
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
        setIntegral_congr_fun measurableSet_Ioi hzero_tail, integral_zero, add_zero]
    exact ⟨hray, hIoc_fin_int, hadd_nc, hftc, hext_Ioi⟩
  obtain ⟨hrayG, ⟨hintG_Ioc, heqG_Ioc⟩, haddG, hftcG, hextG⟩ :=
    hbranch_split zG zG' hzG_bd hzG_der hzG_err hzG'_cont
  obtain ⟨hrayF, ⟨hintF_Ioc, heqF_Ioc⟩, haddF, hftcF, hextF⟩ :=
    hbranch_split zF zF' hzF_bd hzF_der hzF_err hzF'_cont
  have hray_sub : Integrable (fun h : ℝ =>
      (({r ∈ Ioi R | hG r = h}).ncard : ℝ) - (({r ∈ Ioi R | hF r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, ((({r ∈ Ioi R | hG r = h}).ncard : ℝ) - (({r ∈ Ioi R | hF r = h}).ncard : ℝ)) =
        σ * (hF R - hG R) := by
    have hfn : (fun h : ℝ =>
        (({r ∈ Ioi R | hG r = h}).ncard : ℝ) - (({r ∈ Ioi R | hF r = h}).ncard : ℝ)) =
        fun h : ℝ =>
          (if 0 < Real.sin α then (Ioi (hG R)).indicator (fun _ => (1 : ℝ)) h
           else (Iio (hG R)).indicator (fun _ => (1 : ℝ)) h) -
          (if 0 < Real.sin α then (Ioi (hF R)).indicator (fun _ => (1 : ℝ)) h
           else (Iio (hF R)).indicator (fun _ => (1 : ℝ)) h) := by
      ext h
      exact congrArg₂ (· - ·) (hrayG h) (hrayF h)
    rw [hfn, hσ_def]
    split_ifs with hpos
    · have h := integral_sub_ray_Ioi (hG R) (hF R)
      exact ⟨h.1, by rw [h.2, one_mul]⟩
    · have h := integral_sub_ray_Iio (hG R) (hF R)
      exact ⟨h.1, by rw [h.2]; ring⟩
  have hdiff_ae : (fun h : ℝ => cG h - cF h) =ᵐ[volume] fun h : ℝ =>
      ((({r ∈ Ioc M R | hG r = h}).ncard : ℝ) - (({r ∈ Ioc M R | hF r = h}).ncard : ℝ)) +
      ((({r ∈ Ioi R | hG r = h}).ncard : ℝ) - (({r ∈ Ioi R | hF r = h}).ncard : ℝ)) := by
    filter_upwards [haddG, haddF] with h hG' hF'
    dsimp only [cG, cF]; rw [hG', hF']; ring
  have hint_diff : Integrable (fun h : ℝ => cG h - cF h) :=
    ((hintG_Ioc.sub hintF_Ioc).add hray_sub.1).congr hdiff_ae.symm
  have hval_diff : ∫ h : ℝ, (cG h - cF h) =
      σ * (hF M - hG M) +
      (∫ r in Ioi M, (|hG' r| - σ * hG' r)) -
      (∫ r in Ioi M, (|hF' r| - σ * hF' r)) := by
    have hint_sub : Integrable (fun h : ℝ =>
        (({r ∈ Ioc M R | hG r = h}).ncard : ℝ) - (({r ∈ Ioc M R | hF r = h}).ncard : ℝ)) :=
      hintG_Ioc.sub hintF_Ioc
    rw [integral_congr_ae hdiff_ae, integral_add hint_sub hray_sub.1,
      integral_sub hintG_Ioc hintF_Ioc, heqG_Ioc, heqF_Ioc, hray_sub.2, ← hextG, ← hextF]
    have hcontG : IntegrableOn hG' (Ioc M R) :=
      (Complex.continuous_im.comp_continuousOn (continuousOn_const.mul
        (hzG'_cont.mono (fun r hr => by show M₀ < r; linarith [hr.1] : Icc M R ⊆ Ioi M₀)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hcontF : IntegrableOn hF' (Ioc M R) :=
      (Complex.continuous_im.comp_continuousOn (continuousOn_const.mul
        (hzF'_cont.mono (fun r hr => by show M₀ < r; linarith [hr.1] : Icc M R ⊆ Ioi M₀)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [integral_sub hcontG.abs (hcontG.const_mul σ), integral_sub hcontF.abs (hcontF.const_mul σ),
      integral_const_mul, integral_const_mul, ← hftcG, ← hftcF]
    ring
  have hbd : |∫ h : ℝ, (cG h - cF h)| ≤ (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))) := by
    rw [hval_diff]
    have hM_mem : M ∈ Ioi M₀ := hM
    have h1 : |σ * (hF M - hG M)| ≤ 2 * B * M ^ (-(1 / (n : ℝ))) := by
      rw [abs_mul, hσ_abs, one_mul]
      dsimp only [hF, hG]
      rw [← Complex.sub_im, ← mul_sub]
      calc |(Complex.exp (-(θ : ℂ) * Complex.I) * (zF M - zG M)).im|
          ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * (zF M - zG M)‖ := Complex.abs_im_le_norm _
        _ = ‖zF M - zG M‖ := by
            rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        _ = ‖(zF M - ((M ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k) -
              (zG M - ((M ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k)‖ := by ring_nf
        _ ≤ ‖zF M - ((M ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ +
              ‖zG M - ((M ^ (1 / (n : ℝ)) : ℝ) : ℂ) * omegaRoot n k‖ := norm_sub_le _ _
        _ ≤ B * M ^ (-(1 / (n : ℝ))) + B * M ^ (-(1 / (n : ℝ))) :=
            add_le_add (hzF_bd M hM_mem) (hzG_bd M hM_mem)
        _ = 2 * B * M ^ (-(1 / (n : ℝ))) := by ring
    have hexp_lt : (-1 - 1 / (n : ℝ) : ℝ) < -1 := by
      linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hrpow_int : IntegrableOn (fun r : ℝ => 2 * C' * r ^ (-1 - 1 / (n : ℝ))) (Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt hM_pos).const_mul (2 * C')
    have hrpow_val : ∫ r in Ioi M, (2 * C' * r ^ (-1 - 1 / (n : ℝ))) =
        2 * (n : ℝ) * C' * M ^ (-(1 / (n : ℝ))) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt hM_pos]
      have h1' : -1 - 1 / (n : ℝ) + 1 = -(1 / (n : ℝ)) := by ring
      rw [h1']
      field_simp [hn_pos.ne']
    have htail_bd : ∀ (z' : ℝ → ℂ)
        (hz_err : ∀ r ∈ Ioi M₀, ‖z' r - (1 / (n : ℝ) : ℂ) * ((r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) * omegaRoot n k‖ ≤
          C' * r ^ (-1 - 1 / (n : ℝ)))
        (hz'_cont : ContinuousOn z' (Ioi M₀)),
        |∫ r in Ioi M, (|(Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im| -
            σ * (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im)| ≤
          2 * (n : ℝ) * C' * M ^ (-(1 / (n : ℝ))) := by
      intro z' hz_err hz'_cont
      set f : ℝ → ℝ := fun r => |(Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im| -
          σ * (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im
      have hf_cont : ContinuousOn f (Ioi M) := by
        have hc : ContinuousOn (fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im) (Ioi M) :=
          Complex.continuous_im.comp_continuousOn
            (continuousOn_const.mul (hz'_cont.mono (Ioi_subset_Ioi hM.le)))
        exact hc.abs.sub (continuousOn_const.mul hc)
      have hf_int : IntegrableOn f (Ioi M) := by
        refine hrpow_int.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hd := hdiff_le z' hz_err r (hM.trans hr)
        rw [Real.norm_of_nonneg hd.1]
        exact hd.2
      have hnn : 0 ≤ ∫ r in Ioi M, f r :=
        setIntegral_nonneg measurableSet_Ioi fun r hr => (hdiff_le z' hz_err r (hM.trans hr)).1
      rw [abs_of_nonneg hnn, ← hrpow_val]
      exact setIntegral_mono_on hf_int hrpow_int measurableSet_Ioi fun r hr =>
        (hdiff_le z' hz_err r (hM.trans hr)).2
    have h2 := htail_bd zG' hzG_err hzG'_cont
    have h3 := htail_bd zF' hzF_err hzF'_cont
    have htri := abs_sub (σ * (hF M - hG M) + ∫ r in Ioi M, (|hG' r| - σ * hG' r))
      (∫ r in Ioi M, (|hF' r| - σ * hF' r))
    have htri2 := abs_add_le (σ * (hF M - hG M)) (∫ r in Ioi M, (|hG' r| - σ * hG' r))
    linarith
  exact ⟨hint_diff, hval_diff, hbd⟩

def Jgt (M : ℝ) : Set ℂ := {w : ℂ | w.im = 0 ∧ M < |w.re|}

private lemma Ncount_Jgt_eq_sum {n : ℕ} {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {M₀ M : ℝ} (hM₀ : 3 < M₀) (hM : M₀ < M)
    {z : Fin (2 * n) → ℝ → ℂ}
    (hz_eval : ∀ k, ∀ r ∈ Ioi M₀, Q.eval (z k r) = ((-1 : ℂ) ^ k.1) * (r : ℂ))
    (hz_inj : ∀ r ∈ Ioi M₀, Function.Injective (fun k => z k r))
    (hz_surj : ∀ r ∈ Ioi M₀, ∀ w : ℂ, (Q.eval w = (r : ℂ) ∨ Q.eval w = -(r : ℂ)) →
      ∃ k : Fin (2 * n), z k r = w)
    {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    Ncount Q (Jgt M) θ h =
      ∑ k : Fin (2 * n), (({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * z k r).im = h}).ncard : ℝ) := by
  let A : Set ℝ := {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jgt M}
  let B : Fin (2 * n) → Set ℝ := fun k => {r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * z k r).im = h}
  let φ : Fin (2 * n) → ℝ → ℝ := fun k r => (Complex.exp (-(θ : ℂ) * Complex.I) * z k r).re
  have hA_fin : A.Finite :=
    (slice_im_roots_finite_le hQm hQd θ h hsin).1.subset fun x hx => hx.1
  have hA_eq : A = ⋃ k ∈ (Finset.univ : Finset (Fin (2 * n))), φ k '' B k := by
    ext x
    simp only [A, B, φ, Jgt, Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Finset.mem_univ]
    constructor
    · rintro ⟨hwim, hwM⟩
      set w := Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
      have hw_real : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hwim])
      set r : ℝ := |w.re|
      have hr_M : r ∈ Ioi M := hwM
      have hr_M₀ : r ∈ Ioi M₀ := hM.trans hr_M
      have hw_pm : w = (r : ℂ) ∨ w = -(r : ℂ) := by
        rcases le_or_gt 0 w.re with hge | hlt
        · left; rw [← hw_real]; congr 1; exact (abs_of_nonneg hge).symm
        · right; rw [← hw_real]; rw [show r = -w.re from abs_of_neg hlt]; push_cast; ring
      obtain ⟨k, hk⟩ := hz_surj r hr_M₀ _ hw_pm
      have hrot : Complex.exp (-(θ : ℂ) * Complex.I) * z k r = (x : ℂ) + (h : ℂ) * Complex.I := by
        rw [hk, ← mul_assoc, ← Complex.exp_add]
        have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
      refine ⟨k, trivial, r, ⟨hr_M, ?_⟩, ?_⟩
      · rw [hrot]; simp
      · rw [hrot]; simp
    · rintro ⟨k, -, r, ⟨hr_M, him⟩, rfl⟩
      have hcomb : ((((Complex.exp (-(θ : ℂ) * Complex.I) * z k r).re : ℂ)) +
          ((h : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) * z k r := by
        rw [← him, Complex.re_add_im]
      rw [hcomb, ← mul_assoc, ← Complex.exp_add]
      have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul, hz_eval k r (hM.trans hr_M)]
      have hpm : ((-1 : ℂ) ^ k.1) = 1 ∨ ((-1 : ℂ) ^ k.1) = -1 := by
        rcases Nat.even_or_odd k.1 with ⟨m, hm⟩ | ⟨m, hm⟩
        · left; rw [hm, ← two_mul, pow_mul]; norm_num
        · right; rw [hm, pow_succ, pow_mul]; norm_num
      have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr_M]
      rcases hpm with h1 | h1
      · rw [h1, one_mul]; simp [abs_of_pos hr_pos, Set.mem_Ioi.mp hr_M]
      · rw [h1, neg_one_mul]; simp [abs_of_pos hr_pos, Set.mem_Ioi.mp hr_M]
  have hdisj : Pairwise (fun i j => Disjoint (φ i '' B i) (φ j '' B j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨r1, ⟨hr1M, hr1h⟩, hx1⟩ ⟨r2, ⟨hr2M, hr2h⟩, hx2⟩
    have heq1 : Complex.exp (-(θ : ℂ) * Complex.I) * z i r1 = (x : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hx1, ← hr1h]; exact (Complex.re_add_im _).symm
    have heq2 : Complex.exp (-(θ : ℂ) * Complex.I) * z j r2 = (x : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hx2, ← hr2h]; exact (Complex.re_add_im _).symm
    have hzeq : z i r1 = z j r2 := mul_left_cancel₀ (Complex.exp_ne_zero _) (heq1.trans heq2.symm)
    have hr12 : r1 = r2 := by
      have h1 := congr_arg (fun u => ‖Q.eval u‖) hzeq
      rw [hz_eval i r1 (hM.trans hr1M), hz_eval j r2 (hM.trans hr2M)] at h1
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [Set.mem_Ioi.mp hr1M] : 0 ≤ r1),
        Real.norm_of_nonneg (by linarith [Set.mem_Ioi.mp hr2M] : 0 ≤ r2)] at h1
      exact h1
    subst hr12
    exact hij (hz_inj r1 (hM.trans hr1M) hzeq)
  have hinj : ∀ k, InjOn (φ k) (B k) := by
    intro k r1 hr1 r2 hr2 hEq
    have heq1 : Complex.exp (-(θ : ℂ) * Complex.I) * z k r1 =
        (φ k r1 : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hr1.2]; exact (Complex.re_add_im _).symm
    have heq2 : Complex.exp (-(θ : ℂ) * Complex.I) * z k r2 =
        (φ k r2 : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hr2.2]; exact (Complex.re_add_im _).symm
    rw [hEq] at heq1
    have hzeq : z k r1 = z k r2 := mul_left_cancel₀ (Complex.exp_ne_zero _) (heq1.trans heq2.symm)
    have h1 := congr_arg (fun u => ‖Q.eval u‖) hzeq
    rw [hz_eval k r1 (hM.trans hr1.1), hz_eval k r2 (hM.trans hr2.1)] at h1
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [Set.mem_Ioi.mp hr1.1] : 0 ≤ r1),
      Real.norm_of_nonneg (by linarith [Set.mem_Ioi.mp hr2.1] : 0 ≤ r2)] at h1
    exact h1
  have hB_fin : ∀ k, (B k).Finite := fun k => by
    have himg_fin : (φ k '' B k).Finite :=
      hA_fin.subset (by rw [hA_eq]; exact fun x hx => Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hx⟩)
    exact himg_fin.of_finite_image (hinj k)
  have henc : (A.encard : ℝ≥0∞) = ∑ k : Fin (2 * n), ((B k).encard : ℝ≥0∞) := by
    rw [hA_eq, encard_biUnion_finset _ _ (fun i _ j _ hij => hdisj hij)]
    exact Finset.sum_congr rfl fun k _ => by rw [(hinj k).encard_image]
  have hnc_nat : A.ncard = ∑ k : Fin (2 * n), (B k).ncard := by
    have h1 : (A.ncard : ℝ≥0∞) = ((∑ k : Fin (2 * n), (B k).ncard : ℕ) : ℝ≥0∞) := by
      have hL : (A.ncard : ℝ≥0∞) = (A.encard : ℝ≥0∞) := by
        rw [← hA_fin.cast_ncard_eq]; simp
      have hR : ((∑ k : Fin (2 * n), (B k).ncard : ℕ) : ℝ≥0∞) =
          ∑ k : Fin (2 * n), ((B k).encard : ℝ≥0∞) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← (hB_fin k).cast_ncard_eq]; simp
      rw [hL, hR, henc]
    exact Nat.cast_injective h1
  dsimp [Ncount]
  change (A.ncard : ℝ) = ∑ k : Fin (2 * n), ((B k).ncard : ℝ)
  rw [hnc_nat, Nat.cast_sum]



/-! Section 7: Finite-segment Crofton identity on KR R = [-R, R] -/

def KR (R : ℝ) : Set ℂ := {w : ℂ | w.im = 0 ∧ |w.re| ≤ R}

def Jall : Set ℂ := {w : ℂ | w.im = 0}

private lemma crofton_hausdorff_on_Ioo_regular {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = (r : ℂ) → Q.derivative.eval z ≠ 0) :
    (∀ θ : ℝ, AEMeasurable (fun h : ℝ =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Ioo a b}).encard : ℝ≥0∞)) volume) ∧
    AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Ioo a b}).encard : ℝ≥0∞)) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
    MeasurableSet {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo a b} ∧
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Ioo a b}).encard : ℝ≥0∞) =
      2 * (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo a b} := by
  obtain ⟨γ, hγQ, hγderiv, hγinj, hγsurj⟩ := exists_branches_on_Ioo hn hQm hQd hab hreg
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := fun j r hr =>
    (hγderiv j r hr).hasDerivAt.continuousAt.continuousWithinAt
  have hγ'_cont : ∀ j, ContinuousOn (fun r => (Q.derivative.eval (γ j r))⁻¹) (Ioo a b) := by
    intro j
    refine ContinuousOn.inv₀ (Q.derivative.continuous.comp_continuousOn (hγ_cont j)) ?_
    intro r hr
    exact hreg r hr (γ j r) (hγQ j r hr)
  have hγ_injOn : ∀ j : Fin n, InjOn (γ j) (Ioo a b) := by
    intro j r₁ hr₁ r₂ hr₂ heq
    have h1 := hγQ j r₁ hr₁
    have h2 := hγQ j r₂ hr₂
    rw [heq] at h1
    exact Complex.ofReal_injective (h1.symm.trans h2)
  have hH_branch : ∀ j : Fin n,
      MeasurableSet (γ j '' Ioo a b) ∧
      (μH[1] : Measure ℂ) (γ j '' Ioo a b) =
        ∫⁻ r in Ioo a b, ENNReal.ofReal ‖(Q.derivative.eval (γ j r))⁻¹‖ := fun j =>
    hausdorffMeasure_one_image_Ioo_eq hab (hγ_injOn j)
      (fun r hr => (hγderiv j r hr).hasDerivAt) (hγ'_cont j)
  have hset_eq : {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo a b} =
      ⋃ j ∈ (Finset.univ : Finset (Fin n)), γ j '' Ioo a b := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and]
    constructor
    · rintro ⟨r, hr, hzr⟩
      obtain ⟨j, hj⟩ := hγsurj r hr z hzr.symm
      exact ⟨j, r, hr, hj⟩
    · rintro ⟨j, r, hr, rfl⟩
      exact ⟨r, hr, (hγQ j r hr).symm⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) (fun j => γ j '' Ioo a b) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, heq⟩
    have hr_eq : r₁ = r₂ := by
      have h1 := hγQ i r₁ hr₁
      have h2 := hγQ j r₂ hr₂
      rw [heq] at h2
      exact Complex.ofReal_injective (h1.symm.trans h2)
    subst hr_eq
    exact hij (hγinj r₁ hr₁ heq.symm)
  have hmeas_set : MeasurableSet {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo a b} := by
    rw [hset_eq]
    exact Finset.measurableSet_biUnion _ fun j _ => (hH_branch j).1
  have hH_total : (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo a b} =
      ∑ j : Fin n, ∫⁻ r in Ioo a b, ENNReal.ofReal ‖(Q.derivative.eval (γ j r))⁻¹‖ := by
    rw [hset_eq, measure_biUnion_finset hdisj (fun j _ => (hH_branch j).1)]
    exact Finset.sum_congr rfl fun j _ => (hH_branch j).2
  have hcount : ∀ (θ h : ℝ), (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ ((↑) : ℝ → ℂ) '' Ioo a b}).encard : ℝ≥0∞) =
      ∑ j : Fin n, (({r ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).im = h}).encard : ℝ≥0∞) :=
    line_inter_eq_biUnion_branches hγQ hγinj hγsurj
  have hmeas_h : ∀ θ : ℝ, AEMeasurable (fun h : ℝ =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Ioo a b}).encard : ℝ≥0∞)) volume := by
    intro θ
    simp_rw [hcount θ]
    exact Finset.aemeasurable_fun_sum _ fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγderiv j) θ).1
  have hinner : ∀ θ : ℝ, ∫⁻ h : ℝ,
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Ioo a b}).encard : ℝ≥0∞) =
      ∑ j : Fin n, ∫⁻ r in Ioo a b,
        ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * (Q.derivative.eval (γ j r))⁻¹).im| := by
    intro θ
    simp_rw [hcount θ]
    rw [lintegral_finsetSum' _ fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγderiv j) θ).1]
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγderiv j) θ).2
  have hmeas_j : ∀ j : Fin n, AEMeasurable (fun θ : ℝ => ∫⁻ r in Ioo a b,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * (Q.derivative.eval (γ j r))⁻¹).im|)
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    intro j
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * (Q.derivative.eval (γ j p.2))⁻¹).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioo a b) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ ((hγ'_cont j).comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo a b)) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioo a b) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    exact ((hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).mono_measure
      (by rw [hrest])).lintegral_prod_right'
  have hmeas_θ : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Ioo a b}).encard : ℝ≥0∞)) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    simp_rw [hinner]
    exact Finset.aemeasurable_fun_sum _ fun j _ => hmeas_j j
  refine ⟨hmeas_h, hmeas_θ, hmeas_set, ?_⟩
  simp_rw [hinner]
  rw [lintegral_finsetSum' _ fun j _ => hmeas_j j, hH_total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := crofton_1d_curve measurableSet_Ioo (hγderiv j) (hγ'_cont j)
  simp_rw [(lintegral_encard_curve_proj measurableSet_Ioo (hγderiv j) _).2] at hc
  exact hc

private lemma finite_decomp_Icc {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {R : ℝ} (hR : 0 < R) :
    ∃ (m : ℕ) (a b : Fin m → ℝ) (S : Finset ℝ),
      (∀ j, a j < b j) ∧
      Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      (∀ j, Disjoint (Ioo (a j) (b j)) (S : Set ℝ)) ∧
      Icc (-R) R = (⋃ j : Fin m, Ioo (a j) (b j)) ∪ (S : Set ℝ) ∧
      (∀ j, ∀ r ∈ Ioo (a j) (b j), ∀ z : ℂ, Q.eval z = (r : ℂ) → Q.derivative.eval z ≠ 0) := by
  let critRe : Finset ℝ :=
    (Q.derivative.roots.toFinset.image (fun z => (Q.eval z).re)).filter (fun r => -R < r ∧ r < R)
  let S : Finset ℝ := insert (-R) (insert R critRe)
  let l : List ℝ := S.sort (· ≤ ·)
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ S := fun x => S.mem_sort (· ≤ ·)
  have hlen : l.length = S.card := S.length_sort (· ≤ ·)
  have hS_sub : ∀ x ∈ S, x ∈ Icc (-R) R := by
    intro x hx
    simp only [S, Finset.mem_insert, critRe, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  have hnegR_S : -R ∈ S := Finset.mem_insert_self _ _
  have hR_S : R ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard_ge2 : 2 ≤ S.card := by
    have hsub : ({-R, R} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hnegR_S
      · exact hR_S
    have h2 : ({-R, R} : Finset ℝ).card = 2 := Finset.card_pair (by linarith)
    exact h2 ▸ Finset.card_le_card hsub
  have hlen_ge2 : 2 ≤ l.length := by omega
  have hget_le : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i] ≤ l[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) _ _ hi hj hlt
  have hget_lt : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
    fun hi hj hij => lt_of_le_of_ne (hget_le hi hj hij.le)
      (List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·)) _ _ hi hj hij)
  have hl0 : l[0]'(by omega) = -R := by
    have h1 : -R ≤ l[0]'(by omega) := (hS_sub _ ((hmem_l _).mp (List.getElem_mem _))).1
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l (-R)).mpr hnegR_S)
    have h2 : l[0]'(by omega) ≤ l[k] := hget_le (by omega) hk (Nat.zero_le k)
    linarith
  have hllast : l[l.length - 1]'(by omega) = R := by
    have h1 : l[l.length - 1]'(by omega) ≤ R := (hS_sub _ ((hmem_l _).mp (List.getElem_mem _))).2
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l R).mpr hR_S)
    have h2 : l[k] ≤ l[l.length - 1]'(by omega) := hget_le hk (by omega) (by omega)
    linarith
  let m : ℕ := l.length - 1
  let a : Fin m → ℝ := fun j => l[j.1]'(by omega)
  let b : Fin m → ℝ := fun j => l[j.1 + 1]'(by omega)
  refine ⟨m, a, b, S, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact hget_lt (by omega) (by omega) (Nat.lt_succ_self j.1)
  · intro i j hij
    rw [Set.disjoint_left]
    intro r hri hrj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : b i ≤ a j := hget_le (by omega) (by omega) (by omega)
      linarith [hri.2, hrj.1]
    · have : b j ≤ a i := hget_le (by omega) (by omega) (by omega)
      linarith [hrj.2, hri.1]
  · intro j
    rw [Set.disjoint_left]
    intro r hrj hrS
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l r).mpr hrS)
    have h1 : j.1 < k := by
      by_contra hle; push_neg at hle
      have := hget_le hk (by omega) hle
      linarith [hrj.1]
    have h2 : k < j.1 + 1 := by
      by_contra hle; push_neg at hle
      have := hget_le (by omega) hk hle
      linarith [hrj.2]
    omega
  · ext r
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe]
    constructor
    · intro hr
      by_cases hrS : r ∈ S
      · exact Or.inr hrS
      · left
        have hlt0 : l[0]'(by omega) < r := by
          rw [hl0]; exact lt_of_le_of_ne hr.1 (fun h => hrS (h ▸ hnegR_S))
        have hltlast : r < l[l.length - 1]'(by omega) := by
          rw [hllast]; exact lt_of_le_of_ne hr.2 (fun h => hrS (h.symm ▸ hR_S))
        have hex : ∃ k : ℕ, ∃ hk : k < l.length, r < l[k] := ⟨l.length - 1, by omega, hltlast⟩
        classical
        let k := Nat.find hex
        obtain ⟨hk, hrk⟩ := Nat.find_spec hex
        have hk0 : 0 < k := by
          by_contra h0
          have hk_eq : k = 0 := by omega
          have h0_lt : r < l[0]'(by omega) := by convert hrk using 2; exact hk_eq.symm
          linarith
        have hprev_not : ¬ (r < l[k - 1]'(by omega)) := by
          intro hlt
          exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hlt⟩
        have hprev_ne : l[k - 1]'(by omega) ≠ r := fun heq =>
          hrS ((hmem_l r).mp (heq ▸ List.getElem_mem _))
        refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
        · dsimp [a]; exact lt_of_le_of_ne (not_lt.mp hprev_not) hprev_ne
        · dsimp [b]
          have hk1 : k - 1 + 1 = k := by omega
          simpa only [hk1] using hrk
    · rintro (⟨j, hrj⟩ | hrS)
      · have ha : -R ≤ a j := by rw [← hl0]; exact hget_le (by omega) (by omega) (Nat.zero_le _)
        have hb : b j ≤ R := by rw [← hllast]; exact hget_le (by omega) (by omega) (by omega)
        exact ⟨by linarith [hrj.1], by linarith [hrj.2]⟩
      · exact hS_sub r hrS
  · intro j r hr z hQz hdz
    have hQ'_ne : Q.derivative ≠ 0 := by
      intro h0
      have hc : Q.derivative.coeff (n - 1) = (n : ℂ) := by
        rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
          show Q.coeff n = 1 by rw [← hQd]; exact hQm.leadingCoeff, one_mul]
        exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [h0, Polynomial.coeff_zero] at hc
      exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hc.symm
    have hz_root : z ∈ Q.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ'_ne, Polynomial.IsRoot.def]
      exact hdz
    have ha : -R ≤ a j := by rw [← hl0]; exact hget_le (by omega) (by omega) (Nat.zero_le _)
    have hb : b j ≤ R := by rw [← hllast]; exact hget_le (by omega) (by omega) (by omega)
    have hr_S : r ∈ S := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨z, hz_root, by rw [hQz]; simp⟩, by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l r).mpr hr_S)
    have h1 : j.1 < k := by
      by_contra hle; push_neg at hle
      have := hget_le hk (by omega) hle
      linarith [hr.1]
    have h2 : k < j.1 + 1 := by
      by_contra hle; push_neg at hle
      have := hget_le (by omega) hk hle
      linarith [hr.2]
    omega

private lemma crofton_KR_eq_hausdorff {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {R : ℝ} (hR : 0 < R) :
    (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ KR R} < ⊤ ∧
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => Ncount Q (KR R) θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, Ncount Q (KR R) θ h) (Set.Ioo (0 : ℝ) Real.pi) ∧
    ((μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ KR R}).toReal =
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (KR R) θ h := by
  obtain ⟨m, a, b, S, hab, hdisj_Ioo, hdisj_S, hIcc_eq, hreg⟩ :=
    finite_decomp_Icc hn hQm hQd hR
  have hQ_sub_ne : ∀ c : ℂ, Q - C c ≠ 0 := by
    intro c h0
    have h1 := congr_arg Polynomial.natDegree h0
    have hdeg : (Q - C c).natDegree = n := by
      rw [Polynomial.natDegree_sub_C, hQd]
    rw [hdeg, Polynomial.natDegree_zero] at h1
    omega
  have hS_fin : ({z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' (S : Set ℝ)}).Finite := by
    have hsub : {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' (S : Set ℝ)} =
        ⋃ s ∈ S, {z : ℂ | Q.eval z = (s : ℂ)} := by
      ext z; simp [eq_comm]
    rw [hsub]
    refine S.finite_toSet.biUnion fun s _ => ?_
    have hsub' : {z : ℂ | Q.eval z = (s : ℂ)} ⊆ ((Q - C (s : ℂ)).roots.toFinset : Set ℂ) := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hQ_sub_ne _),
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, hz, sub_self]
    exact (Q - C (s : ℂ)).roots.toFinset.finite_toSet.subset hsub'
  have hKR_eq : KR R = (⋃ j : Fin m, ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)) ∪
      (((↑) : ℝ → ℂ) '' (S : Set ℝ)) := by
    have h1 : KR R = ((↑) : ℝ → ℂ) '' Icc (-R) R := by
      ext w
      simp only [KR, Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨him, hre⟩
        exact ⟨w.re, abs_le.mp hre, Complex.ext rfl (by simp [him])⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨by simp, abs_le.mpr hr⟩
    rw [h1, hIcc_eq, Set.image_union, Set.image_iUnion]
  have hpre_eq : {z : ℂ | Q.eval z ∈ KR R} =
      (⋃ j ∈ (Finset.univ : Finset (Fin m)), {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}) ∪
      {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' (S : Set ℝ)} := by
    ext z; rw [hKR_eq]; simp
  have hpre_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j => {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩
    have hr_eq : r₁ = r₂ := Complex.ofReal_injective (h1.trans h2.symm)
    subst hr_eq
    exact Set.disjoint_left.mp (hdisj_Ioo hij) hr₁ hr₂
  have hstep : ∀ j : Fin m,
      (∀ θ : ℝ, AEMeasurable (fun h : ℝ =>
        (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}).encard : ℝ≥0∞)) volume) ∧
      AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
        (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}).encard : ℝ≥0∞)) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
      MeasurableSet {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)} ∧
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}).encard : ℝ≥0∞) =
        2 * (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)} :=
    fun j => crofton_hausdorff_on_Ioo_regular hn hQm hQd (hab j) (hreg j)
  have hH_eq : (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ KR R} =
      ∑ j : Fin m, (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)} := by
    rw [hpre_eq]
    have h0 : (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' (S : Set ℝ)} = 0 :=
      hausdorffMeasure_one_finite_eq_zero hS_fin
    have hle1 : (μH[1] : Measure ℂ)
        ((⋃ j ∈ (Finset.univ : Finset (Fin m)), {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}) ∪
          {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' (S : Set ℝ)}) ≤
        (μH[1] : Measure ℂ) (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}) := by
      calc _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ (Finset.univ : Finset (Fin m)),
              {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}) +
            (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' (S : Set ℝ)} := measure_union_le _ _
        _ = _ := by rw [h0, add_zero]
    have hle2 : (μH[1] : Measure ℂ) (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}) ≤
        (μH[1] : Measure ℂ) ((⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}) ∪
          {z : ℂ | Q.eval z ∈ ((↑) : ℝ → ℂ) '' (S : Set ℝ)}) := measure_mono subset_union_left
    rw [le_antisymm hle1 hle2, measure_biUnion_finset hpre_disj (fun j _ => (hstep j).2.2.1)]
  have hS_ae_zero : ∀ θ : ℝ, ∀ᵐ h : ℝ,
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' (S : Set ℝ)}).encard : ℝ≥0∞) = 0 := by
    intro θ
    have hall : ∀ᵐ h : ℝ, ∀ s ∈ (S : Set ℝ),
        (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) =
          (s : ℂ)}).encard : ℝ≥0∞) = 0 := by
      rw [ae_ball_iff S.countable_toSet]
      intro s _
      exact encard_singleton_ae_zero (by omega : 1 ≤ Q.natDegree) (s : ℂ) θ
    filter_upwards [hall] with h hh
    have hemp : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' (S : Set ℝ)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs hEq
      have h0 : ({y : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((y : ℂ) + (h : ℂ) * Complex.I)) = (s : ℂ)}).encard = 0 :=
        ENat.toENNReal_eq_zero.mp (hh s hs)
      have hmem : x ∈ {y : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((y : ℂ) + (h : ℂ) * Complex.I)) = (s : ℂ)} := hEq.symm
      rw [Set.encard_eq_zero] at h0
      rw [h0] at hmem
      exact hmem
    rw [hemp]; simp
  have hslice_ae : ∀ θ : ℝ, ∀ᵐ h : ℝ,
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ KR R}).encard : ℝ≥0∞) =
      ∑ j : Fin m, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}).encard : ℝ≥0∞) := by
    intro θ
    filter_upwards [hS_ae_zero θ] with h hS0
    have hS_emp : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' (S : Set ℝ)} = ∅ := Set.encard_eq_zero.mp (ENat.toENNReal_eq_zero.mp hS0)
    have hunion : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ KR R} =
        ⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
            ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)} := by
      ext x
      constructor
      · intro hx
        rw [Set.mem_setOf_eq, hKR_eq] at hx
        rcases hx with hx1 | hx2
        · simpa using hx1
        · exfalso; exact Set.notMem_empty x (hS_emp ▸ hx2)
      · intro hx
        rw [Set.mem_setOf_eq, hKR_eq]
        left; simpa using hx
    have hdisj_x : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin m)), i ≠ j →
        Disjoint {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          ((↑) : ℝ → ℂ) '' Ioo (a i) (b i)}
          {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)} := by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      rintro x ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩
      have hr_eq : r₁ = r₂ := Complex.ofReal_injective (h1.trans h2.symm)
      subst hr_eq
      exact Set.disjoint_left.mp (hdisj_Ioo hij) hr₁ hr₂
    rw [hunion, encard_biUnion_finset _ _ hdisj_x]
  have hmeas_KR_h : ∀ θ : ℝ, AEMeasurable (fun h : ℝ =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        KR R}).encard : ℝ≥0∞)) volume := by
    intro θ
    exact (Finset.aemeasurable_fun_sum _ fun j _ => (hstep j).1 θ).congr (Filter.EventuallyEq.symm (hslice_ae θ))
  have hinner_eq : ∀ θ : ℝ,
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        KR R}).encard : ℝ≥0∞) =
      ∑ j : Fin m, ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Ioo (a j) (b j)}).encard : ℝ≥0∞) := by
    intro θ
    rw [lintegral_congr_ae (hslice_ae θ),
      lintegral_finsetSum' _ fun j _ => (hstep j).1 θ]
  have hlint_eq : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        KR R}).encard : ℝ≥0∞) =
      2 * (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ KR R} := by
    simp_rw [hinner_eq]
    rw [lintegral_finsetSum' _ fun j _ => (hstep j).2.1, hH_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (hstep j).2.2.2
  obtain ⟨B_R, hB_pos, hB_bd⟩ := poly_norm_bound_of_eval_le hQm (by omega : 1 ≤ Q.natDegree) R hR.le
  have hKR_empty_of_abs_gt : ∀ θ h : ℝ, B_R < |h| →
      {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ KR R} = ∅ := by
    intro θ h hh
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hnorm : ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ≤ R := by
      rw [Complex.norm_def, Complex.normSq_apply, hx.1, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
      exact hx.2
    have hle := hB_bd _ hnorm
    have hge : |h| ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have him : ((x : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
      simpa [him] using Complex.abs_im_le_norm ((x : ℂ) + (h : ℂ) * Complex.I)
    linarith
  have hKR_le_n : ∀ θ : ℝ, Real.sin ((n : ℝ) * θ) ≠ 0 → ∀ h : ℝ,
      Ncount Q (KR R) θ h ≤ (Set.Icc (-B_R) B_R).indicator (fun _ => (n : ℝ)) h ∧
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        KR R}).encard : ℝ≥0∞) = ENNReal.ofReal (Ncount Q (KR R) θ h) := by
    intro θ hsin h
    have hfin_all := slice_im_roots_finite_le hQm hQd θ h hsin
    have hsub : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ KR R} ⊆
        {x : ℝ | (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} :=
      fun x hx => hx.1
    have hfin : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ KR R}).Finite :=
      hfin_all.1.subset hsub
    refine ⟨?_, ?_⟩
    · by_cases hh : |h| ≤ B_R
      · rw [Set.indicator_of_mem (show h ∈ Set.Icc (-B_R) B_R from abs_le.mp hh)]
        dsimp [Ncount]
        exact_mod_cast (Set.ncard_le_ncard hsub hfin_all.1).trans hfin_all.2
      · rw [Set.indicator_of_notMem (show h ∉ Set.Icc (-B_R) B_R from fun hm => hh (abs_le.mpr hm))]
        dsimp [Ncount]
        rw [hKR_empty_of_abs_gt θ h (not_le.mp hh), Set.ncard_empty, Nat.cast_zero]
    · dsimp [Ncount]
      rw [ENNReal.ofReal_natCast, ← hfin.cast_ncard_eq]
      simp
  have hInt_h : ∀ θ : ℝ, Real.sin ((n : ℝ) * θ) ≠ 0 →
      Integrable (fun h : ℝ => Ncount Q (KR R) θ h) ∧
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        KR R}).encard : ℝ≥0∞) = ENNReal.ofReal (∫ h : ℝ, Ncount Q (KR R) θ h) ∧
      ∫ h : ℝ, Ncount Q (KR R) θ h ≤ 2 * B_R * (n : ℝ) := by
    intro θ hsin
    have hnn_pt : ∀ h : ℝ, 0 ≤ Ncount Q (KR R) θ h := fun _ => Nat.cast_nonneg _
    have hmeas_real : AEStronglyMeasurable (fun h : ℝ => Ncount Q (KR R) θ h) volume := by
      have h1 := (hmeas_KR_h θ).ennreal_toReal
      refine h1.aestronglyMeasurable.congr (ae_of_all _ fun h => ?_)
      dsimp only
      rw [(hKR_le_n θ hsin h).2, ENNReal.toReal_ofReal (hnn_pt h)]
    have hdom : Integrable ((Set.Icc (-B_R) B_R).indicator (fun _ : ℝ => (n : ℝ))) volume :=
      (integrableOn_const (C := (n : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hint : Integrable (fun h : ℝ => Ncount Q (KR R) θ h) := by
      refine hdom.mono' hmeas_real (ae_of_all _ fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn_pt h)]
      exact (hKR_le_n θ hsin h).1
    have hlint_h : ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        KR R}).encard : ℝ≥0∞) = ENNReal.ofReal (∫ h : ℝ, Ncount Q (KR R) θ h) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun h => hnn_pt h)]
      exact lintegral_congr fun h => (hKR_le_n θ hsin h).2
    have hbd_h : ∫ h : ℝ, Ncount Q (KR R) θ h ≤ 2 * B_R * (n : ℝ) := by
      calc ∫ h : ℝ, Ncount Q (KR R) θ h
          ≤ ∫ h : ℝ, (Set.Icc (-B_R) B_R).indicator (fun _ : ℝ => (n : ℝ)) h :=
            integral_mono hint hdom fun h => (hKR_le_n θ hsin h).1
        _ = (volume (Set.Icc (-B_R) B_R)).toReal * (n : ℝ) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real]
        _ = 2 * B_R * (n : ℝ) := by
            rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    exact ⟨hint, hlint_h, hbd_h⟩
  have hae_Int_h : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => Ncount Q (KR R) θ h) := by
    filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hsin
    exact (hInt_h θ hsin).1
  have hnn_h : ∀ θ : ℝ, 0 ≤ ∫ h : ℝ, Ncount Q (KR R) θ h := fun θ =>
    integral_nonneg fun _ => Nat.cast_nonneg _
  have hmeas_outer : AEStronglyMeasurable (fun θ : ℝ => ∫ h : ℝ, Ncount Q (KR R) θ h)
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    have h1 : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
        (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          KR R}).encard : ℝ≥0∞)) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
      simp_rw [hinner_eq]
      exact Finset.aemeasurable_fun_sum _ fun j _ => (hstep j).2.1
    refine h1.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hsin
    rw [(hInt_h θ hsin).2.1, ENNReal.toReal_ofReal (hnn_h θ)]
  have hInt_outer : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, Ncount Q (KR R) θ h) (Set.Ioo (0 : ℝ) Real.pi) := by
    refine (integrableOn_const (C := 2 * B_R * (n : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hmeas_outer ?_
    filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hsin
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn_h θ)]
    exact (hInt_h θ hsin).2.2
  have hlint_outer : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        KR R}).encard : ℝ≥0∞) =
      ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (KR R) θ h) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt_outer (ae_of_all _ fun θ => hnn_h θ)]
    refine lintegral_congr_ae ?_
    filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hsin
    exact (hInt_h θ hsin).2.1
  have hH_lt_top : (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ KR R} < ⊤ := by
    have h2 : 2 * (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ KR R} < ⊤ := by
      rw [← hlint_eq, hlint_outer]; exact ENNReal.ofReal_lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at h2
    exact lt_irrefl ⊤ h2
  have htoReal : ((μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ KR R}).toReal =
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (KR R) θ h := by
    have h2eq : (2 : ℝ≥0∞) * (μH[1] : Measure ℂ) {z : ℂ | Q.eval z ∈ KR R} =
        ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (KR R) θ h) :=
      hlint_eq.symm.trans hlint_outer
    have h2real := congr_arg ENNReal.toReal h2eq
    have hnn_int : 0 ≤ ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (KR R) θ h :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => integral_nonneg fun _ => Nat.cast_nonneg _
    rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      ENNReal.toReal_ofReal hnn_int] at h2real
    linarith
  exact ⟨hH_lt_top, hae_Int_h, hInt_outer, htoReal⟩

/-! Section 8: Model polynomial G = X ^ n -/

private lemma exists_omegaRoot_of_norm_one_im_pow_zero {n : ℕ} (hn : 1 ≤ n)
    {w : ℂ} (hw1 : ‖w‖ = 1) (hwim : (w ^ n).im = 0) :
    ∃ k : Fin (2 * n), w = omegaRoot n k := by
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; norm_num at hw1
  have hpolar : w = Complex.exp ((w.arg : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw1, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hpow : w ^ n = Complex.exp ((((n : ℝ) * w.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpolar]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hsin : Real.sin ((n : ℝ) * w.arg) = 0 := by
    rw [hpow, Complex.exp_ofReal_mul_I_im] at hwim
    exact hwim
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  let k_nat : ℕ := Int.toNat (m % (2 * (n : ℤ)))
  have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
  have hmod_nn : 0 ≤ m % (2 * (n : ℤ)) := Int.emod_nonneg m h2n_pos.ne'
  have hmod_lt : m % (2 * (n : ℤ)) < 2 * (n : ℤ) := Int.emod_lt_of_pos m h2n_pos
  have hk_lt : k_nat < 2 * n := by
    have : (k_nat : ℤ) = m % (2 * (n : ℤ)) := Int.toNat_of_nonneg hmod_nn
    omega
  refine ⟨⟨k_nat, hk_lt⟩, ?_⟩
  rw [hpolar]
  dsimp [omegaRoot]
  have harg : w.arg = (m : ℝ) * Real.pi / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]; linarith
  rw [harg]
  have hk_int : (k_nat : ℤ) = m % (2 * (n : ℤ)) := Int.toNat_of_nonneg hmod_nn
  set q : ℤ := m / (2 * (n : ℤ))
  have hm_eq : m = (k_nat : ℤ) + q * (2 * (n : ℤ)) := by
    have hdiv := Int.emod_add_mul_ediv m (2 * (n : ℤ))
    dsimp [q] at *; linarith
  have hdiff : (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I =
      (((k_nat : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hm_real : (m : ℝ) = (k_nat : ℝ) + (q : ℝ) * (2 * (n : ℝ)) := by exact_mod_cast hm_eq
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hm_real]
    push_cast
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn0]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma X_pow_KR_hausdorff {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ((μH[1] : Measure ℂ) {z : ℂ | ((X : ℂ[X]) ^ n).eval z ∈ KR R}).toReal =
      2 * (n : ℝ) * R ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set ρ : ℝ := R ^ (1 / (n : ℝ)) with hρ_def
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hR _
  have hρ_pow : ρ ^ n = R := by
    rw [hρ_def, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    have : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel hn_pos.ne'
    rw [this, Real.rpow_one]
  let ray : Fin (2 * n) → ℝ → ℂ := fun k t => (t : ℂ) * omegaRoot n k
  let finPts : Set ℂ := {0} ∪ (Finset.univ.image (fun k : Fin (2 * n) => (ρ : ℂ) * omegaRoot n k) : Set ℂ)
  have hfinPts : finPts.Finite := (Set.finite_singleton 0).union (Finset.finite_toSet _)
  have hset_eq : {z : ℂ | ((X : ℂ[X]) ^ n).eval z ∈ KR R} =
      (⋃ k ∈ (Finset.univ : Finset (Fin (2 * n))), ray k '' Ioo 0 ρ) ∪ finPts := by
    ext z
    simp only [Polynomial.eval_pow, Polynomial.eval_X, KR, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_image, Set.mem_Ioo, finPts,
      Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨him, hre⟩
      by_cases hz0 : z = 0
      · exact Or.inr (Or.inl hz0)
      · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hzn_norm : ‖z ^ n‖ = |(z ^ n).re| := by
          rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
        have hnorm_le : ‖z‖ ≤ ρ := by
          have hpow_le : ‖z‖ ^ n ≤ ρ ^ n := by rw [← norm_pow, hzn_norm, hρ_pow]; exact hre
          by_contra hgt
          push_neg at hgt
          have : ρ ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt hρ_pos.le (by omega)
          linarith
        let w : ℂ := z / (‖z‖ : ℂ)
        have hw1 : ‖w‖ = 1 := by
          dsimp [w]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self hnorm_pos.ne']
        have hwim : (w ^ n).im = 0 := by
          dsimp [w]
          rw [div_pow, show ((‖z‖ : ℂ) ^ n) = ((‖z‖ ^ n : ℝ) : ℂ) by push_cast; rfl,
            div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, zero_add, him, zero_mul]
        obtain ⟨k, hk⟩ := exists_omegaRoot_of_norm_one_im_pow_zero (by omega) hw1 hwim
        have hz_eq : z = (‖z‖ : ℂ) * omegaRoot n k := by
          rw [← hk]; dsimp [w]
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
        rcases eq_or_lt_of_le hnorm_le with heq | hlt
        · exact Or.inr (Or.inr ⟨k, by rw [← heq, ← hz_eq]⟩)
        · exact Or.inl ⟨k, ‖z‖, ⟨hnorm_pos, hlt⟩, hz_eq.symm⟩
    · rintro (⟨k, t, ⟨ht0, htρ⟩, rfl⟩ | rfl | ⟨k, rfl⟩)
      · dsimp [ray]
        have hcast : ((t : ℂ) ^ n) * (-1 : ℂ) ^ k.1 = (((t ^ n * (-1 : ℝ) ^ k.1 : ℝ)) : ℂ) := by
          push_cast; rfl
        rw [mul_pow, omegaRoot_pow (by omega) k, hcast, Complex.ofReal_im, Complex.ofReal_re]
        refine ⟨rfl, ?_⟩
        rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos ht0]
        exact (pow_le_pow_left₀ ht0.le htρ.le n).trans hρ_pow.le
      · rw [zero_pow (by omega)]; exact ⟨by simp, by simpa using hR.le⟩
      · have hcast : ((ρ : ℂ) ^ n) * (-1 : ℂ) ^ k.1 = (((ρ ^ n * (-1 : ℝ) ^ k.1 : ℝ)) : ℂ) := by
          push_cast; rfl
        rw [mul_pow, omegaRoot_pow (by omega) k, hcast, Complex.ofReal_im, Complex.ofReal_re]
        refine ⟨rfl, ?_⟩
        rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hρ_pos, hρ_pow]
  have hray_meas : ∀ k : Fin (2 * n),
      MeasurableSet (ray k '' Ioo 0 ρ) ∧
      (μH[1] : Measure ℂ) (ray k '' Ioo 0 ρ) = ENNReal.ofReal ρ := by
    intro k
    have hinj : InjOn (ray k) (Ioo 0 ρ) := by
      intro t₁ _ t₂ _ heq
      dsimp [ray] at heq
      have hne : omegaRoot n k ≠ 0 := Complex.exp_ne_zero _
      exact Complex.ofReal_injective (mul_right_cancel₀ hne heq)
    have hderiv : ∀ t ∈ Ioo 0 ρ, HasDerivAt (ray k) (omegaRoot n k) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa [ray] using h1.mul_const (omegaRoot n k)
    obtain ⟨hm, hμ⟩ := hausdorffMeasure_one_image_Ioo_eq hρ_pos hinj hderiv continuousOn_const
    refine ⟨hm, ?_⟩
    rw [hμ]
    simp_rw [omegaRoot_norm, ENNReal.ofReal_one]
    rw [setLIntegral_one, Real.volume_Ioo, sub_zero]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (2 * n))) : Set (Fin (2 * n))) (fun k => ray k '' Ioo 0 ρ) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have ht_eq : t₁ = t₂ := by
      have hn1 := congr_arg norm heq
      dsimp [ray] at hn1
      rw [norm_mul, norm_mul, omegaRoot_norm, omegaRoot_norm, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht₁.1.le,
        Real.norm_of_nonneg ht₂.1.le] at hn1
      exact hn1.symm
    subst ht_eq
    dsimp [ray] at heq
    have hne : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁.1.ne'
    exact hij (omegaRoot_inj (by omega) (mul_left_cancel₀ hne heq.symm))
  have hH_eq : (μH[1] : Measure ℂ) {z : ℂ | ((X : ℂ[X]) ^ n).eval z ∈ KR R} =
      (2 * n : ℕ) * ENNReal.ofReal ρ := by
    rw [hset_eq]
    have h0 : (μH[1] : Measure ℂ) finPts = 0 := hausdorffMeasure_one_finite_eq_zero hfinPts
    have hle1 : (μH[1] : Measure ℂ) ((⋃ k ∈ (Finset.univ : Finset (Fin (2 * n))), ray k '' Ioo 0 ρ) ∪ finPts) ≤
        (μH[1] : Measure ℂ) (⋃ k ∈ (Finset.univ : Finset (Fin (2 * n))), ray k '' Ioo 0 ρ) := by
      calc _ ≤ (μH[1] : Measure ℂ) (⋃ k ∈ (Finset.univ : Finset (Fin (2 * n))), ray k '' Ioo 0 ρ) +
            (μH[1] : Measure ℂ) finPts := measure_union_le _ _
        _ = _ := by rw [h0, add_zero]
    rw [le_antisymm hle1 (measure_mono subset_union_left),
      measure_biUnion_finset hdisj (fun k _ => (hray_meas k).1)]
    simp_rw [fun k => (hray_meas k).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hH_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hρ_pos.le]
  push_cast; ring

private lemma X_pow_Jall_Ncount {n : ℕ} (hn : 1 ≤ n) {θ h : ℝ}
    (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (hh : h ≠ 0) :
    Ncount ((X : ℂ[X]) ^ n) Jall θ h = (n : ℝ) := by
  have hGm : ((X : ℂ[X]) ^ n).Monic := Polynomial.monic_X_pow n
  have hGd : ((X : ℂ[X]) ^ n).natDegree = n := Polynomial.natDegree_X_pow n
  let S : Set ℝ := {x : ℝ | (((X : ℂ[X]) ^ n).eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
  have hfin_le := slice_im_roots_finite_le hGm hGd θ h hsin
  have hsin_k : ∀ k : Fin n, Real.sin (θ - (k.1 : ℝ) * Real.pi / (n : ℝ)) ≠ 0 := by
    intro k h0
    have h1 := sin_angle_ne_zero_of_sin_mul_ne_zero hn ⟨k.1, by omega⟩ hsin
    apply h1
    have : (k.1 : ℝ) * Real.pi / (n : ℝ) - θ = -(θ - (k.1 : ℝ) * Real.pi / (n : ℝ)) := by ring
    rw [this, Real.sin_neg, h0, neg_zero]
  let xf : Fin n → ℝ := fun k =>
    -h * Real.cos (θ - (k.1 : ℝ) * Real.pi / (n : ℝ)) / Real.sin (θ - (k.1 : ℝ) * Real.pi / (n : ℝ))
  have hxf_mem : ∀ k : Fin n, xf k ∈ S := by
    intro k
    dsimp [S]
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    set α : ℝ := θ - (k.1 : ℝ) * Real.pi / (n : ℝ) with hα_def
    have hsin_α : Real.sin α ≠ 0 := hsin_k k
    set z : ℂ := Complex.exp ((α : ℂ) * Complex.I) * ((xf k : ℂ) + (h : ℂ) * Complex.I)
    have hzim : z.im = 0 := by
      dsimp [z]
      rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      dsimp [xf]
      rw [← hα_def]
      field_simp [hsin_α]
      ring
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have hrot : Complex.exp ((θ : ℂ) * Complex.I) * ((xf k : ℂ) + (h : ℂ) * Complex.I) =
        Complex.exp ((((k.1 : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) * z := by
      dsimp [z]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [hα_def]; push_cast; ring
    have hω := omegaRoot_pow hn ⟨k.1, by omega⟩
    dsimp [omegaRoot] at hω
    have h1 : (-1 : ℂ) ^ k.1 * (z.re : ℂ) ^ n = ((((-1 : ℝ) ^ k.1 * z.re ^ n : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hrot, mul_pow, hz_real, hω, h1, Complex.ofReal_im]
  have hxf_inj : Function.Injective xf := by
    intro j k heq
    set αj : ℝ := θ - (j.1 : ℝ) * Real.pi / (n : ℝ)
    set αk : ℝ := θ - (k.1 : ℝ) * Real.pi / (n : ℝ)
    have hsj : Real.sin αj ≠ 0 := hsin_k j
    have hsk : Real.sin αk ≠ 0 := hsin_k k
    dsimp [xf] at heq
    have hcross : Real.cos αj * Real.sin αk = Real.cos αk * Real.sin αj := by
      have h1 : (-h * Real.cos αj) * Real.sin αk = (-h * Real.cos αk) * Real.sin αj := by
        exact (div_eq_div_iff hsj hsk).mp heq
      have hneg : -h ≠ 0 := neg_ne_zero.mpr hh
      exact mul_left_cancel₀ hneg (by linarith)
    have hsin_diff : Real.sin (αk - αj) = 0 := by
      rw [Real.sin_sub]; linarith
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_diff
    have hdiff : αk - αj = ((j.1 : ℝ) - (k.1 : ℝ)) * Real.pi / (n : ℝ) := by
      dsimp [αj, αk]; ring
    rw [hdiff] at hm
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_eq : (j.1 : ℝ) - (k.1 : ℝ) = (m : ℝ) * (n : ℝ) := by
      have h1 : ((j.1 : ℝ) - (k.1 : ℝ)) * Real.pi = (m : ℝ) * Real.pi * (n : ℝ) := by
        exact (div_eq_iff hn0).mp hm.symm
      exact mul_right_cancel₀ hpi (by linarith)
    have hm_int : (j.1 : ℤ) - (k.1 : ℤ) = m * (n : ℤ) := by exact_mod_cast hm_eq
    have hj_lt : (j.1 : ℤ) < (n : ℤ) := by exact_mod_cast j.2
    have hk_lt : (k.1 : ℤ) < (n : ℤ) := by exact_mod_cast k.2
    have hm0 : m = 0 := by
      have hj0 : (0 : ℤ) ≤ (j.1 : ℤ) := Nat.cast_nonneg _
      have hk0 : (0 : ℤ) ≤ (k.1 : ℤ) := Nat.cast_nonneg _
      nlinarith
    rw [hm0, zero_mul] at hm_int
    have hjk : j.1 = k.1 := by omega
    exact Fin.ext hjk
  have hge : n ≤ S.ncard := by
    have himg_sub : Set.range xf ⊆ S := by rintro _ ⟨k, rfl⟩; exact hxf_mem k
    calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ = (Finset.univ.image xf).card := (Finset.card_image_of_injective _ hxf_inj).symm
      _ = ((Finset.univ.image xf : Finset ℝ) : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
      _ = (Set.range xf).ncard := by congr 1; ext x; simp
      _ ≤ S.ncard := Set.ncard_le_ncard himg_sub hfin_le.1
  have heq_ncard : S.ncard = n := le_antisymm hfin_le.2 hge
  dsimp [Ncount, Jall]
  exact_mod_cast heq_ncard

/-! Section 9: Centered Crofton limit and reduction to H2 -/

private lemma centered_crofton_limit {n : ℕ} (hn : 2 ≤ n) {F : ℂ[X]}
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0) :
    Tendsto (fun R : ℝ =>
        2 * (n : ℝ) * R ^ (1 / (n : ℝ)) -
          ((μH[1] : Measure ℂ) {z : ℂ | (F.eval z).im = 0 ∧ |(F.eval z).re| ≤ R}).toReal)
      atTop
      (nhds ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        Ncount F Jall θ h))) := by
  let G : ℂ[X] := (X : ℂ[X]) ^ n
  have hGm : G.Monic := Polynomial.monic_X_pow n
  have hGd : G.natDegree = n := Polynomial.natDegree_X_pow n
  have hGc : G.coeff (n - 1) = 0 := by
    dsimp [G]; rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨MG, BG, CG', zG, hMG3, hBG_pos, hCG_pos, hzG_eval, hzG_bd, hzG_dne, hzG_der,
    hzG_err, hzG_inj, hzG_surj, _⟩ := exterior_branches hn hGm hGd hGc
  obtain ⟨MF, BF, CF', zF, hMF3, hBF_pos, hCF_pos, hzF_eval, hzF_bd, hzF_dne, hzF_der,
    hzF_err, hzF_inj, hzF_surj, _⟩ := exterior_branches hn hFm hFd hFc
  set M₀ : ℝ := max MG MF with hM₀_def
  set B : ℝ := max BG BF with hB_def
  set C' : ℝ := max CG' CF' with hC'_def
  have hM₀3 : 3 < M₀ := lt_of_lt_of_le hMG3 (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le hBG_pos (le_max_left _ _)
  have hC'_pos : 0 < C' := lt_of_lt_of_le hCG_pos (le_max_left _ _)
  have hMG_le : MG ≤ M₀ := le_max_left _ _
  have hMF_le : MF ≤ M₀ := le_max_right _ _
  have hBG_le : BG ≤ B := le_max_left _ _
  have hBF_le : BF ≤ B := le_max_right _ _
  have hCG_le : CG' ≤ C' := le_max_left _ _
  have hCF_le : CF' ≤ C' := le_max_right _ _
  let zG' : Fin (2 * n) → ℝ → ℂ := fun k r => ((-1 : ℂ) ^ k.1) * (G.derivative.eval (zG k r))⁻¹
  let zF' : Fin (2 * n) → ℝ → ℂ := fun k r => ((-1 : ℂ) ^ k.1) * (F.derivative.eval (zF k r))⁻¹
  have hzG'_cont : ∀ k, ContinuousOn (zG' k) (Ioi M₀) := fun k =>
    continuousOn_const.mul
      (ContinuousOn.inv₀
        (G.derivative.continuous.comp_continuousOn fun r hr =>
          (hzG_der k r (lt_of_le_of_lt hMG_le hr)).hasDerivAt.continuousAt.continuousWithinAt)
        fun r hr => hzG_dne k r (lt_of_le_of_lt hMG_le hr))
  have hzF'_cont : ∀ k, ContinuousOn (zF' k) (Ioi M₀) := fun k =>
    continuousOn_const.mul
      (ContinuousOn.inv₀
        (F.derivative.continuous.comp_continuousOn fun r hr =>
          (hzF_der k r (lt_of_le_of_lt hMF_le hr)).hasDerivAt.continuousAt.continuousWithinAt)
        fun r hr => hzF_dne k r (lt_of_le_of_lt hMF_le hr))
  have hM_approx : ∀ M : ℝ, M₀ < M →
      |((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) - Ncount F Jall θ h)) -
        (2 * (n : ℝ) * M ^ (1 / (n : ℝ)) -
          ((μH[1] : Measure ℂ) {z : ℂ | (F.eval z).im = 0 ∧ |(F.eval z).re| ≤ M}).toReal)| ≤
        (Real.pi / 2) * (2 * (n : ℝ)) * (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))) := by
    intro M hM
    have hM_pos : 0 < M := by linarith
    obtain ⟨_, hG_ae, hG_out, hG_eq⟩ := crofton_KR_eq_hausdorff hn hGm hGd hM_pos
    obtain ⟨_, hF_ae, hF_out, hF_eq⟩ := crofton_KR_eq_hausdorff hn hFm hFd hM_pos
    have hG_len : ((μH[1] : Measure ℂ) {z : ℂ | G.eval z ∈ KR M}).toReal =
        2 * (n : ℝ) * M ^ (1 / (n : ℝ)) := X_pow_KR_hausdorff hn hM_pos
    let σk : Fin (2 * n) → ℝ → ℝ := fun k θ =>
      if 0 < Real.sin ((k.1 : ℝ) * Real.pi / (n : ℝ) - θ) then 1 else -1
    let Ek : Fin (2 * n) → ℝ → ℝ := fun k θ =>
      σk k θ * ((Complex.exp (-(θ : ℂ) * Complex.I) * zF k M).im -
        (Complex.exp (-(θ : ℂ) * Complex.I) * zG k M).im) +
      (∫ r in Ioi M, (|(Complex.exp (-(θ : ℂ) * Complex.I) * zG' k r).im| -
        σk k θ * (Complex.exp (-(θ : ℂ) * Complex.I) * zG' k r).im)) -
      (∫ r in Ioi M, (|(Complex.exp (-(θ : ℂ) * Complex.I) * zF' k r).im| -
        σk k θ * (Complex.exp (-(θ : ℂ) * Complex.I) * zF' k r).im))
    have hEk_meas : ∀ k : Fin (2 * n), AEStronglyMeasurable (Ek k)
        (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
      intro k
      have hσ_meas : Measurable (σk k) :=
        Measurable.ite (measurableSet_lt measurable_const
          (Real.continuous_sin.measurable.comp (measurable_const.sub measurable_id)))
          measurable_const measurable_const
      have h1_meas : AEStronglyMeasurable (fun θ : ℝ =>
          σk k θ * ((Complex.exp (-(θ : ℂ) * Complex.I) * zF k M).im -
            (Complex.exp (-(θ : ℂ) * Complex.I) * zG k M).im))
          (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
        refine hσ_meas.aestronglyMeasurable.mul ?_
        have hcont : Continuous (fun θ : ℝ =>
            (Complex.exp (-(θ : ℂ) * Complex.I) * zF k M).im -
              (Complex.exp (-(θ : ℂ) * Complex.I) * zG k M).im) := by
          refine Continuous.sub ?_ ?_
          · exact Complex.continuous_im.comp
              ((Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.neg).mul continuous_const)).mul continuous_const)
          · exact Complex.continuous_im.comp
              ((Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.neg).mul continuous_const)).mul continuous_const)
        exact hcont.aestronglyMeasurable
      have hint_meas : ∀ (z' : ℝ → ℂ), ContinuousOn z' (Ioi M₀) →
          AEStronglyMeasurable (fun θ : ℝ => ∫ r in Ioi M,
            (|(Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im| -
              σk k θ * (Complex.exp (-(θ : ℂ) * Complex.I) * z' r).im))
            (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
        intro z' hz'_cont
        have hjoint : AEStronglyMeasurable
            (fun p : ℝ × ℝ =>
              |(Complex.exp (-(p.1 : ℂ) * Complex.I) * z' p.2).im| -
                σk k p.1 * (Complex.exp (-(p.1 : ℂ) * Complex.I) * z' p.2).im)
            ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioi M))) := by
          have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioi M)) =
              volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioi M) := by
            rw [Measure.volume_eq_prod, Measure.prod_restrict]
          rw [hrest]
          have hc_im : ContinuousOn (fun p : ℝ × ℝ => (Complex.exp (-(p.1 : ℂ) * Complex.I) * z' p.2).im)
              ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioi M) :=
            Complex.continuous_im.comp_continuousOn
              ((Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn.mul
                ((hz'_cont.mono (Ioi_subset_Ioi hM.le)).comp continuousOn_snd fun p hp => hp.2))
          have hm_im : AEStronglyMeasurable (fun p : ℝ × ℝ => (Complex.exp (-(p.1 : ℂ) * Complex.I) * z' p.2).im)
              (volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioi M)) :=
            hc_im.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)
          have hm_σ : AEStronglyMeasurable (fun p : ℝ × ℝ => σk k p.1)
              (volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioi M)) :=
            (hσ_meas.comp measurable_fst).aestronglyMeasurable
          exact (continuous_abs.comp_aestronglyMeasurable hm_im).sub (hm_σ.mul hm_im)
        exact hjoint.integral_prod_right'
      exact (h1_meas.add (hint_meas (zG' k) (hzG'_cont k))).sub (hint_meas (zF' k) (hzF'_cont k))
    have htail_good : ∀ θ : ℝ, Real.sin ((n : ℝ) * θ) ≠ 0 →
        Integrable (fun h : ℝ => Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h) ∧
        ∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h) = ∑ k : Fin (2 * n), Ek k θ ∧
        |∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h)| ≤
          (2 * (n : ℝ)) * (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))) := by
      intro θ hsin
      have hpt : (fun h : ℝ => Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h) =
          fun h : ℝ => ∑ k : Fin (2 * n),
            ((({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * zG k r).im = h}).ncard : ℝ) -
              (({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * zF k r).im = h}).ncard : ℝ)) := by
        ext h
        rw [Ncount_Jgt_eq_sum hGm hGd hM₀3 hM
            (fun k r hr => hzG_eval k r (lt_of_le_of_lt hMG_le hr))
            (fun r hr => hzG_inj r (lt_of_le_of_lt hMG_le hr))
            (fun r hr => hzG_surj r (lt_of_le_of_lt hMG_le hr)) hsin h,
          Ncount_Jgt_eq_sum hFm hFd hM₀3 hM
            (fun k r hr => hzF_eval k r (lt_of_le_of_lt hMF_le hr))
            (fun r hr => hzF_inj r (lt_of_le_of_lt hMF_le hr))
            (fun r hr => hzF_surj r (lt_of_le_of_lt hMF_le hr)) hsin h,
          ← Finset.sum_sub_distrib]
      have hk_spec : ∀ k : Fin (2 * n),
          Integrable (fun h : ℝ =>
            (({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * zG k r).im = h}).ncard : ℝ) -
            (({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * zF k r).im = h}).ncard : ℝ)) ∧
          ∫ h : ℝ, ((({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * zG k r).im = h}).ncard : ℝ) -
            (({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * zF k r).im = h}).ncard : ℝ)) = Ek k θ ∧
          |∫ h : ℝ, ((({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * zG k r).im = h}).ncard : ℝ) -
            (({r ∈ Ioi M | (Complex.exp (-(θ : ℂ) * Complex.I) * zF k r).im = h}).ncard : ℝ))| ≤
            (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))) := fun k =>
        single_branch_tail_integral hn hM₀3 hM hB_pos hC'_pos hsin
          (fun r hr => (hzG_bd k r (lt_of_le_of_lt hMG_le hr)).trans
            (mul_le_mul_of_nonneg_right hBG_le (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hr]) _)))
          (fun r hr => (hzF_bd k r (lt_of_le_of_lt hMF_le hr)).trans
            (mul_le_mul_of_nonneg_right hBF_le (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hr]) _)))
          (fun r hr => hzG_der k r (lt_of_le_of_lt hMG_le hr))
          (fun r hr => hzF_der k r (lt_of_le_of_lt hMF_le hr))
          (fun r hr => (hzG_err k r (lt_of_le_of_lt hMG_le hr)).trans
            (mul_le_mul_of_nonneg_right hCG_le (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hr]) _)))
          (fun r hr => (hzF_err k r (lt_of_le_of_lt hMF_le hr)).trans
            (mul_le_mul_of_nonneg_right hCF_le (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hr]) _)))
          (hzG'_cont k) (hzF'_cont k)
      rw [hpt]
      refine ⟨integrable_finsetSum _ fun k _ => (hk_spec k).1, ?_, ?_⟩
      · rw [integral_finsetSum _ fun k _ => (hk_spec k).1]
        exact Finset.sum_congr rfl fun k _ => (hk_spec k).2.1
      · rw [integral_finsetSum _ fun k _ => (hk_spec k).1]
        calc |∑ k : Fin (2 * n), _|
            ≤ ∑ k : Fin (2 * n), |∫ h : ℝ, _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin (2 * n), (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))) :=
              Finset.sum_le_sum fun k _ => (hk_spec k).2.2
          _ = (2 * (n : ℝ)) * (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    have htail_out_meas : AEStronglyMeasurable
        (fun θ : ℝ => ∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h))
        (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
      refine (Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin (2 * n))) fun k _ => hEk_meas k).congr ?_
      filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hsin
      rw [Finset.sum_apply]
      exact (htail_good θ hsin).2.1.symm
    have htail_out_int : IntegrableOn
        (fun θ : ℝ => ∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h))
        (Set.Ioo (0 : ℝ) Real.pi) := by
      refine (integrableOn_const (C := (2 * (n : ℝ)) * (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))))
        (hs := measure_Ioo_lt_top.ne)).mono' htail_out_meas ?_
      filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hsin
      rw [Real.norm_eq_abs]
      exact (htail_good θ hsin).2.2
    have hJall_split : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
        ∀ θ : ℝ, Real.sin ((n : ℝ) * θ) ≠ 0 → ∀ h : ℝ,
          Ncount Q Jall θ h = Ncount Q (KR M) θ h + Ncount Q (Jgt M) θ h := by
      intro Q hQm hQd θ hsin h
      have hset : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jall} =
          {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ KR M} ∪
          {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jgt M} := by
        ext x; simp only [Jall, KR, Jgt, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · intro h1
          rcases le_or_gt |(Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re| M with hle | hgt
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨h1, hgt⟩
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      have hdisj : Disjoint
          {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ KR M}
          {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jgt M} := by
        rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.2]
      have hfin := (slice_im_roots_finite_le hQm hQd θ h hsin).1
      have hfin1 := hfin.subset (fun x (hx : _ ∈ KR M) => hx.1)
      have hfin2 := hfin.subset (fun x (hx : _ ∈ Jgt M) => hx.1)
      dsimp [Ncount]
      rw [hset, Set.ncard_union_eq hdisj hfin1 hfin2, Nat.cast_add]
    have hinner_split : (fun θ : ℝ => ∫ h : ℝ, ((n : ℝ) - Ncount F Jall θ h)) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
        (fun θ : ℝ => ((∫ h : ℝ, Ncount G (KR M) θ h) - (∫ h : ℝ, Ncount F (KR M) θ h)) +
          (∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h))) := by
      filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n), hG_ae, hF_ae] with θ hsin hGi hFi
      have hne0_ae : ∀ᵐ h : ℝ, h ≠ 0 := by
        rw [ae_iff]
        have : {h : ℝ | ¬ h ≠ 0} = {0} := by ext h; simp
        rw [this, Real.volume_singleton]
      have hpt_ae : (fun h : ℝ => (n : ℝ) - Ncount F Jall θ h) =ᵐ[volume]
          fun h : ℝ => (Ncount G (KR M) θ h - Ncount F (KR M) θ h) +
            (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h) := by
        filter_upwards [hne0_ae] with h hh
        rw [← X_pow_Jall_Ncount (by omega : 1 ≤ n) hsin hh,
          hJall_split G hGm hGd θ hsin h, hJall_split F hFm hFd θ hsin h]
        ring
      have hsub_i : Integrable (fun h : ℝ => Ncount G (KR M) θ h - Ncount F (KR M) θ h) := hGi.sub hFi
      rw [integral_congr_ae hpt_ae, integral_add hsub_i (htail_good θ hsin).1, integral_sub hGi hFi]
    have houter_eq : ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) - Ncount F Jall θ h)) -
        (2 * (n : ℝ) * M ^ (1 / (n : ℝ)) -
          ((μH[1] : Measure ℂ) {z : ℂ | (F.eval z).im = 0 ∧ |(F.eval z).re| ≤ M}).toReal) =
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h) := by
      have hsub_o : IntegrableOn (fun θ : ℝ => (∫ h : ℝ, Ncount G (KR M) θ h) - (∫ h : ℝ, Ncount F (KR M) θ h))
          (Set.Ioo (0 : ℝ) Real.pi) := hG_out.sub hF_out
      rw [integral_congr_ae hinner_split, integral_add hsub_o htail_out_int, integral_sub hG_out hF_out]
      have hF_set_eq : {z : ℂ | (F.eval z).im = 0 ∧ |(F.eval z).re| ≤ M} = {z : ℂ | F.eval z ∈ KR M} := rfl
      rw [hF_set_eq, ← hG_len, hG_eq, hF_eq]
      ring
    rw [houter_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hbd_outer : |∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h)| ≤
        Real.pi * ((2 * (n : ℝ)) * (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ)))) := by
      calc |∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h)|
          ≤ ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |∫ h : ℝ, (Ncount G (Jgt M) θ h - Ncount F (Jgt M) θ h)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _θ in Set.Ioo (0 : ℝ) Real.pi, (2 * (n : ℝ)) * (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ))) := by
            refine setIntegral_mono_ae_restrict htail_out_int.abs
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
            filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hsin
            exact (htail_good θ hsin).2.2
        _ = Real.pi * ((2 * (n : ℝ)) * (2 * B + 4 * (n : ℝ) * C') * M ^ (-(1 / (n : ℝ)))) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal Real.pi_pos.le]
    nlinarith
  set C_tot : ℝ := (Real.pi / 2) * (2 * (n : ℝ)) * (2 * B + 4 * (n : ℝ) * C')
  have hC_pos : 0 < C_tot := by positivity
  have htend0 : Tendsto (fun M : ℝ => C_tot * M ^ (-(1 / (n : ℝ)))) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (div_pos one_pos hn_pos)).const_mul C_tot
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend0) ε hε
  refine ⟨max (M₀ + 1) M₁, fun M hM => ?_⟩
  have hM_M₀ : M₀ < M := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hM)
  have hM_M₁ : M₁ ≤ M := le_trans (le_max_right _ _) hM
  have h1 := hM_approx M hM_M₀
  have h2 := hM₁ M hM_M₁
  have hnn : 0 ≤ C_tot * M ^ (-(1 / (n : ℝ))) :=
    mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt h1 h2

private lemma Ncount_periodic_integral {F : ℂ[X]} :
    Function.Periodic (fun θ : ℝ => ∫ h : ℝ, ((F.natDegree : ℝ) - Ncount F Jall θ h)) Real.pi := by
  intro θ
  have hpt : (fun h : ℝ => (F.natDegree : ℝ) - Ncount F Jall (θ + Real.pi) h) =
      fun h : ℝ => (F.natDegree : ℝ) - Ncount F Jall θ (-h) := by
    ext h
    congr 1
    dsimp [Ncount, Jall]
    have hset : {x : ℝ | (F.eval (Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
        Neg.neg '' {x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I))).im = 0} := by
      have hexp : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hx
        refine ⟨-x, ?_, neg_neg x⟩
        have harg : Complex.exp ((θ : ℂ) * Complex.I) * (((-x : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
        rwa [harg]
      · rintro ⟨y, hy, rfl⟩
        have harg : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) * ((y : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
        rwa [harg]
    rw [hset, Set.ncard_image_of_injective _ neg_injective]
  dsimp only; rw [hpt, MeasureTheory.integral_neg_eq_self (fun h : ℝ => (F.natDegree : ℝ) - Ncount F Jall θ h)]

theorem main_H2 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n hn t F_t hFm hFd
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let φ : ℝ := -(t + Real.pi / 2) / (n : ℝ)
  let u : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hI_exp : Complex.I * Complex.exp ((t : ℂ) * Complex.I) * u ^ n = 1 := by
    have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
    have h0 : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I +
        (n : ℂ) * ((φ : ℂ) * Complex.I) = 0 := by
      dsimp [φ]; push_cast
      field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn_pos.ne']
      ring
    calc Complex.I * Complex.exp ((t : ℂ) * Complex.I) * u ^ n
        = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) *
            Complex.exp ((n : ℂ) * ((φ : ℂ) * Complex.I)) := by
          dsimp [u]; rw [← Complex.exp_nat_mul]; congr 2
      _ = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (t : ℂ) * Complex.I +
            (n : ℂ) * ((φ : ℂ) * Complex.I)) := by rw [← Complex.exp_add, ← Complex.exp_add]
      _ = 1 := by rw [h0, Complex.exp_zero]
  let P₁ : ℂ[X] := C (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) * F_t.comp (C u * X) + C (Complex.I / 2)
  have hP₁_comp_deg : (F_t.comp (C u * X)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hFd, Polynomial.natDegree_C_mul hu_ne, Polynomial.natDegree_X, mul_one]
  have hP₁_comp_lead : (F_t.comp (C u * X)).leadingCoeff = u ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_C_mul hu_ne, Polynomial.natDegree_X]; omega),
      hFm.leadingCoeff, one_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_X, mul_one, hFd]
  have hP₁_mul_deg : (C (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) * F_t.comp (C u * X)).natDegree = n := by
    have hne : Complex.I * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    rw [Polynomial.natDegree_C_mul hne, hP₁_comp_deg]
  have hP₁_mul_lead : (C (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) * F_t.comp (C u * X)).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hP₁_comp_lead, hI_exp]
  have hP₁_deg : P₁.natDegree = n := by
    dsimp [P₁]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hP₁_mul_deg
    · rw [Polynomial.natDegree_C, hP₁_mul_deg]; omega
  have hP₁_monic : P₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP₁_deg]
    dsimp [P₁]
    rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega : n ≠ 0), add_zero,
      ← hP₁_mul_deg, ← Polynomial.leadingCoeff, hP₁_mul_lead]
  let c : ℂ := -(P₁.coeff (n - 1)) / (n : ℂ)
  let F : ℂ[X] := P₁.comp (X + C c)
  have hF_deg : F.natDegree = n := by
    dsimp [F]; rw [Polynomial.natDegree_comp, hP₁_deg, Polynomial.natDegree_X_add_C, mul_one]
  have hF_monic : F.Monic := by
    dsimp [F]; exact hP₁_monic.comp (Polynomial.monic_X_add_C c) (by rw [Polynomial.natDegree_X_add_C]; omega)
  have hF_centered : F.coeff (n - 1) = 0 := by
    dsimp [F]
    have hsum : P₁ = ∑ k ∈ Finset.range (n + 1), C (P₁.coeff k) * X ^ k :=
      Polynomial.as_sum_range_C_mul_X_pow' P₁ (by omega : P₁.natDegree < n + 1)
    conv_lhs => rw [hsum]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    have hbin : ((X + C c) ^ n).coeff (n - 1) = (n : ℂ) * c := by
      rw [add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - 1)]
      · rw [show n - (n - 1) = 1 by omega, pow_one, ← Polynomial.C_eq_natCast,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self, one_mul,
          Nat.choose_symm_of_eq_add (by omega : n = n - 1 + 1), Nat.choose_one_right]
        ring
      · intro j hj hne
        rw [← C_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
          Polynomial.coeff_X_pow, if_neg (Ne.symm hne), zero_mul, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    let fterm : ℕ → ℂ := fun k => ((C (P₁.coeff k) * X ^ k).comp (X + C c)).coeff (n - 1)
    have hsum_split : ∑ k ∈ Finset.range (n + 1), fterm k =
        fterm n + fterm (n - 1) + ∑ k ∈ Finset.range (n - 1), fterm k := by
      rw [Finset.sum_range_succ]
      conv_lhs => arg 1; rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
      ring
    change ∑ k ∈ Finset.range (n + 1), fterm k = 0
    rw [hsum_split]
    dsimp only [fterm]
    have h0 : ∑ k ∈ Finset.range (n - 1), ((C (P₁.coeff k) * X ^ k).comp (X + C c)).coeff (n - 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul]
      have hlt : ((X + C c) ^ k).natDegree < n - 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        exact Finset.mem_range.mp hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    rw [h0, add_zero]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coeff_C_mul]
    have hPn : P₁.coeff n = 1 := by rw [← hP₁_deg]; exact hP₁_monic.leadingCoeff
    have hlead : ((X + C c) ^ (n - 1)).coeff (n - 1) = 1 := by
      have hm : ((X + C c) ^ (n - 1)).Monic := (Polynomial.monic_X_add_C c).pow _
      have hd : ((X + C c) ^ (n - 1)).natDegree = n - 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
    rw [hPn, one_mul, hbin, hlead, mul_one]
    dsimp [c]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
    ring
  have hF_eval : ∀ z : ℂ, F.eval z = Complex.I * (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval (u * (z + c)) + 1 / 2) := by
    intro z
    dsimp [F, P₁]
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  let T : ℂ → ℂ := fun z => u * (z + c)
  have hT_iso : Isometry T := by
    rw [isometry_iff_dist_eq]
    intro z₁ z₂
    dsimp [T]
    rw [dist_eq_norm, dist_eq_norm, show u * (z₁ + c) - u * (z₂ + c) = u * (z₁ - z₂) by ring,
      norm_mul, hu_norm, one_mul]
  have hT_surj : Function.Surjective T := fun w => ⟨u⁻¹ * w - c, by dsimp [T]; rw [sub_add_cancel, mul_inv_cancel_left₀ hu_ne]⟩
  have hI_re_im : ∀ w : ℂ, (Complex.I * (w + 1 / 2)).im = w.re + 1 / 2 ∧
      (Complex.I * (w + 1 / 2)).re = -w.im := fun w => by
    simp [Complex.mul_im, Complex.mul_re]
  have hH_eq : ∀ R : ℝ,
      (μH[1] : Measure ℂ) {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re = -1 / 2 ∧
        |(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im| ≤ R} =
      (μH[1] : Measure ℂ) {z : ℂ | (F.eval z).im = 0 ∧ |(F.eval z).re| ≤ R} := by
    intro R
    have hset : {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re = -1 / 2 ∧
        |(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im| ≤ R} =
        T '' {z : ℂ | (F.eval z).im = 0 ∧ |(F.eval z).re| ≤ R} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hw
        obtain ⟨z, rfl⟩ := hT_surj w
        refine ⟨z, ?_, rfl⟩
        rw [hF_eval z, (hI_re_im _).1, (hI_re_im _).2]
        refine ⟨by linarith [hw.1], by rw [abs_neg]; exact hw.2⟩
      · rintro ⟨z, hz, rfl⟩
        rw [hF_eval z, (hI_re_im _).1, (hI_re_im _).2] at hz
        exact ⟨by linarith [hz.1], by rw [← abs_neg]; exact hz.2⟩
    rw [hset, hT_iso.hausdorffMeasure_image (Or.inl zero_le_one)]
  have hRHS_eq : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ)) =
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) - Ncount F Jall θ h) := by
    have hinner : ∀ θ : ℝ,
        ∫ h : ℝ, ((n : ℝ) - (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) *
          F_t.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ)) =
        ∫ h : ℝ, ((n : ℝ) - Ncount F Jall (θ - φ) h) := by
      intro θ
      let x₀ : ℝ := (Complex.exp (-((θ - φ : ℝ) : ℂ) * Complex.I) * c).re
      let h₀ : ℝ := (Complex.exp (-((θ - φ : ℝ) : ℂ) * Complex.I) * c).im
      have hc_eq : c = Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) * ((x₀ : ℂ) + (h₀ : ℂ) * Complex.I) := by
        have h1 : ((x₀ : ℂ) + (h₀ : ℂ) * Complex.I) = Complex.exp (-((θ - φ : ℝ) : ℂ) * Complex.I) * c :=
          Complex.re_add_im _
        rw [h1, ← mul_assoc, ← Complex.exp_add, show ((θ - φ : ℝ) : ℂ) * Complex.I + -((θ - φ : ℝ) : ℂ) * Complex.I = 0 by ring,
          Complex.exp_zero, one_mul]
      have hpt : (fun h : ℝ => (n : ℝ) - (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) *
          F_t.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ)) =
          fun h : ℝ => (n : ℝ) - Ncount F Jall (θ - φ) (h - h₀) := by
        ext h
        congr 1
        dsimp [Ncount, Jall]
        have hset : {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) *
            F_t.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2} =
            (fun y : ℝ => y + x₀) '' {y : ℝ | (F.eval (Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) *
              ((y : ℂ) + ((h - h₀ : ℝ) : ℂ) * Complex.I))).im = 0} := by
          have harg : ∀ y : ℝ,
              u * (Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) * ((y : ℂ) + ((h - h₀ : ℝ) : ℂ) * Complex.I) + c) =
              Complex.exp ((θ : ℂ) * Complex.I) * (((y + x₀ : ℝ) : ℂ) + (h : ℂ) * Complex.I) := by
            intro y
            rw [hc_eq, ← mul_add]
            dsimp [u]
            rw [← mul_assoc, ← Complex.exp_add]
            have hexp : (φ : ℂ) * Complex.I + ((θ - φ : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
              push_cast; ring
            rw [hexp]
            congr 1; push_cast; ring
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_image]
          constructor
          · intro hx
            refine ⟨x - x₀, ?_, sub_add_cancel x x₀⟩
            rw [hF_eval, harg (x - x₀), sub_add_cancel, (hI_re_im _).1]
            linarith
          · rintro ⟨y, hy, rfl⟩
            rw [hF_eval, harg y, (hI_re_im _).1] at hy
            linarith
        rw [hset, Set.ncard_image_of_injective _ (add_left_injective x₀)]
      rw [hpt, MeasureTheory.integral_sub_right_eq_self (fun h : ℝ => (n : ℝ) - Ncount F Jall (θ - φ) h) h₀]
    simp_rw [hinner]
    let g : ℝ → ℝ := fun θ => ∫ h : ℝ, ((n : ℝ) - Ncount F Jall θ h)
    have hper : Function.Periodic g Real.pi := by
      simpa [g, hF_deg] using (Ncount_periodic_integral (F := F))
    change ∫ θ in Set.Ioo (0 : ℝ) Real.pi, g (θ - φ) = ∫ θ in Set.Ioo (0 : ℝ) Real.pi, g θ
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_sub_right g φ, zero_sub, show Real.pi - φ = -φ + Real.pi by ring,
      hper.intervalIntegral_add_eq (-φ) 0, zero_add,
      intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hmain := centered_crofton_limit hn2 hF_monic hF_deg hF_centered
  simpa only [hH_eq, hRHS_eq] using hmain

end Erdos114NewCrofton

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  Erdos114NewCrofton.main_H2
