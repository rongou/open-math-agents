import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace Erdos114NearPart

open Polynomial MeasureTheory Set Metric Topology Real Filter Complex
open scoped ENNReal NNReal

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


private lemma local_branches_at_reg_curve {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    {α : ℝ → ℂ} (hα_cont : ContinuousOn α (Ioo a b))
    (hreg : ∀ z : ℂ, Q.eval z = α r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = α r) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = α r → ∃ j, ψ j r = z) := by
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
  have hUj_mem : ∀ j, α r₀ ∈ Uj j := fun j => by
    have ht : α r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (α r₀) ∈ Metric.ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : α r₀ ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (α r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) (‖α r₀‖ + 1) (by positivity)
  let K : Set ℂ := Metric.closedBall 0 R \ ⋃ j : Fin n, Metric.ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - α r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - α r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - α r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  have hα_at : ContinuousAt α r₀ := hα_cont.continuousAt (Ioo_mem_nhds hr₀.1 hr₀.2)
  obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp hα_at (min (min δ₁ δ₂) 1) (by positivity)
  let δ := min (min (r₀ - a) (b - r₀)) δ_c
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  have hδ_sub : Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b := by
    intro r hr
    have h1 : δ ≤ r₀ - a := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hα_close : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ‖α r - α r₀‖ < min (min δ₁ δ₂) 1 := by
    intro r hr
    have h1 : dist r r₀ < δ_c := by
      rw [Real.dist_eq]
      have : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      exact lt_of_lt_of_le this (min_le_right _ _)
    simpa [Complex.dist_eq] using hδ_c h1
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (α r)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), α r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    exact lt_of_lt_of_le (hα_close r hr) ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨δ, ψ, hδ_pos, hδ_sub, ?_, ?_, ?_, ?_⟩
  · intro j
    have hmap : MapsTo α (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp (hα_cont.mono hδ_sub) hmap
  · intro j r hr
    exact he_symm_apply j (α r) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ Metric.ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ Metric.ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - α r₀‖ < δ₂ := by
      rw [hw]
      exact lt_of_lt_of_le (hα_close r hr) ((min_le_left _ _).trans (min_le_right _ _))
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      apply hR_bound w
      rw [hw]
      have h1 : ‖α r - α r₀‖ < 1 := lt_of_lt_of_le (hα_close r hr) (min_le_right _ _)
      have h2 : ‖α r‖ ≤ ‖α r - α r₀‖ + ‖α r₀‖ := by
        simpa using norm_add_le (α r - α r₀) (α r₀)
      linarith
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

private lemma unique_lift_on_uIcc_curve {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b) {α : ℝ → ℂ}
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = α r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = α r)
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

private lemma exists_branches_on_Ioo_curve {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    {α α' : ℝ → ℂ}
    (hα_deriv : ∀ r ∈ Ioo a b, HasStrictDerivAt α (α' r) r)
    (hα'_cont : ContinuousOn α' (Ioo a b))
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = α r) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) (α' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => α' r / Q.derivative.eval (γ j r)) (Ioo a b)) ∧
      (∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → ∃ j, γ j r = z) := by
  have hα_cont : ContinuousOn α (Ioo a b) :=
    fun r hr => (hα_deriv r hr).hasDerivAt.continuousAt.continuousWithinAt
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = α r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = α r) ∧
        (∀ z : ℂ, Q.eval z = α c → ∃ k, ψ k c = z)) →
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
          exact (unique_lift_on_uIcc_curve hc hr_mem hreg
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
      local_branches_at_reg_curve (by omega) hQm hQd hc hα_cont (hreg c hc)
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
      local_branches_at_reg_curve (by omega) hQm hQd hc hα_cont (hreg c hc)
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
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = α r) →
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
    exact unique_lift_on_uIcc_curve hr₀ hr_mem hreg
      (hspec.2.1 j) ((hcc j).mono hsub_r)
      (hspec.2.2 j) (fun t ht => hcQ j t (hsub_r ht))
      (by rw [hspec.1 j, h0 j]) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = α r := by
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
      HasStrictDerivAt (γ j) (α' r / Q.derivative.eval (γ j r)) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (hα_deriv r hr).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (α' r))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (α' r / Q.derivative.eval (γ j r)) := by
      ext
      simp [complexMulEquiv, div_eq_inv_mul, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (α t))
        (α' r / Q.derivative.eval (γ j r)) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (α t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = α t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ'_cont : ∀ j, ContinuousOn (fun r => α' r / Q.derivative.eval (γ j r)) (Ioo a b) := by
    intro j
    exact hα'_cont.div
      (Q.derivative.continuous.comp_continuousOn (hγ_cont j))
      (fun r hr => hreg r hr (γ j r) (hγQ j r hr))
  have hγ_inj : ∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_curve hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → ∃ j, γ j r = z := by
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

-- Section 4: Crofton identity for lemniscates of monic polynomials



-- ============================================================================
-- Section 3: Circle/line parameterization, branch length, and Crofton ball bound
-- ============================================================================

private noncomputable def arcX (τ y : ℝ) : ℝ :=
  τ⁻¹ - Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)

private noncomputable def arcγ (τ y : ℝ) : ℂ :=
  (arcX τ y : ℂ) + (y : ℂ) * I

private noncomputable def arcγ' (τ y : ℝ) : ℂ :=
  ((y / Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) : ℝ) : ℂ) + I

private noncomputable def arcR (τ R : ℝ) : ℝ :=
  R * Real.sqrt (1 - τ ^ 2 * R ^ 2 / 4)

private lemma arcγ_re (τ y : ℝ) : (arcγ τ y).re = arcX τ y := by
  simp [arcγ]

private lemma arcγ_im (τ y : ℝ) : (arcγ τ y).im = y := by
  simp [arcγ]

private lemma arcγ_injective (τ : ℝ) : Function.Injective (arcγ τ) := by
  intro y₁ y₂ h
  have := congr_arg Complex.im h
  simpa [arcγ_im] using this

private lemma arcR_pos_le {τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hτR : τ * R < 1) :
    0 < arcR τ R ∧ arcR τ R ≤ R := by
  have h1 : τ ^ 2 * R ^ 2 < 1 := by nlinarith [mul_pos hτ hR]
  have hrad_pos : 0 < 1 - τ ^ 2 * R ^ 2 / 4 := by linarith
  have hrad_le : 1 - τ ^ 2 * R ^ 2 / 4 ≤ 1 := by nlinarith [sq_nonneg (τ * R)]
  refine ⟨mul_pos hR (Real.sqrt_pos.mpr hrad_pos), ?_⟩
  calc arcR τ R = R * Real.sqrt (1 - τ ^ 2 * R ^ 2 / 4) := rfl
    _ ≤ R * Real.sqrt 1 := by gcongr
    _ = R := by simp

private lemma arc_rad_pos {τ R y : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) (hy : |y| ≤ R) :
    0 < τ⁻¹ ^ 2 - y ^ 2 := by
  have hR_nn : 0 ≤ R := le_trans (abs_nonneg y) hy
  have hyR : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hR_nn] using hy)
  have h1 : R < τ⁻¹ := by
    have hmul : τ⁻¹ * (τ * R) < τ⁻¹ * 1 := mul_lt_mul_of_pos_left hτR (inv_pos.mpr hτ)
    rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul, mul_one] at hmul
    exact hmul
  nlinarith [sq_nonneg y, sq_nonneg R]

private lemma arcX_bounds {τ R y : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) (hy : |y| ≤ R) :
    0 ≤ arcX τ y ∧ arcX τ y ≤ τ * y ^ 2 := by
  have hrad := arc_rad_pos hτ hτR hy
  have hsq : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ≤ τ⁻¹ := by
    rw [Real.sqrt_le_left (inv_nonneg.mpr hτ.le)]
    nlinarith [sq_nonneg y]
  have hnn : 0 ≤ arcX τ y := sub_nonneg.mpr hsq
  have hsum_ge : τ⁻¹ ≤ τ⁻¹ + Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) := by
    linarith [Real.sqrt_nonneg (τ⁻¹ ^ 2 - y ^ 2)]
  have hprod : arcX τ y * (τ⁻¹ + Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)) = y ^ 2 := by
    dsimp [arcX]
    have hsq2 : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ^ 2 = τ⁻¹ ^ 2 - y ^ 2 := Real.sq_sqrt hrad.le
    nlinarith
  have hle : arcX τ y ≤ τ * y ^ 2 := by
    have hmul : arcX τ y * τ⁻¹ ≤ arcX τ y * (τ⁻¹ + Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_ge hnn
    rw [hprod] at hmul
    have := mul_le_mul_of_nonneg_left hmul hτ.le
    have hcancel : τ * (arcX τ y * τ⁻¹) = arcX τ y := by field_simp [hτ.ne']
    linarith
  exact ⟨hnn, hle⟩

private lemma hasStrictDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasStrictDerivAt f f' x) :
    HasStrictDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x :=
  Complex.ofRealCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf

private lemma hasStrictDerivAt_ofReal_mul_I (y : ℝ) :
    HasStrictDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
  have hid : HasStrictDerivAt (fun t : ℝ => (t : ℂ)) 1 y :=
    hasStrictDerivAt_ofReal_comp (hasStrictDerivAt_id y)
  simpa using hid.mul_const I

private lemma arcγ_hasStrictDerivAt {τ R y : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) (hy : |y| ≤ R) :
    HasStrictDerivAt (arcγ τ) (arcγ' τ y) y := by
  have hrad : 0 < τ⁻¹ ^ 2 - y ^ 2 := arc_rad_pos hτ hτR hy
  have h1 : HasStrictDerivAt (fun t : ℝ => τ⁻¹ ^ 2 - t ^ 2) (0 - (2 : ℕ) * y ^ (2 - 1)) y :=
    (hasStrictDerivAt_const y (τ⁻¹ ^ 2)).sub (hasStrictDerivAt_pow 2 y)
  have h2 := (Real.hasStrictDerivAt_sqrt hrad.ne').comp y h1
  have h3_raw := (hasStrictDerivAt_const y τ⁻¹).sub h2
  have h3_eq : (0 - 1 / (2 * Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)) * (0 - (2 : ℕ) * y ^ (2 - 1))) =
      y / Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) := by
    have hne : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hne]
    ring
  have h3 : HasStrictDerivAt (arcX τ) (y / Real.sqrt (τ⁻¹ ^ 2 - y ^ 2)) y := by
    rw [h3_eq] at h3_raw
    exact h3_raw
  exact (hasStrictDerivAt_ofReal_comp h3).add (hasStrictDerivAt_ofReal_mul_I y)

private lemma arcγ'_continuousOn {τ R : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) :
    ContinuousOn (arcγ' τ) (Icc (-R) R) := by
  intro y hy
  have habs : |y| ≤ R := abs_le.mpr hy
  have hrad : 0 < τ⁻¹ ^ 2 - y ^ 2 := arc_rad_pos hτ hτR habs
  have hne : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hc1 : ContinuousAt (fun t : ℝ => t / Real.sqrt (τ⁻¹ ^ 2 - t ^ 2)) y := by
    refine continuousAt_id.div ?_ hne
    exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 2))
  exact ((Complex.continuous_ofReal.continuousAt.comp hc1).add continuousAt_const).continuousWithinAt

private lemma arcγ'_norm {τ R y : ℝ} (hτ : 0 < τ) (hτR : τ * R < 1) (hy : |y| ≤ R) :
    ‖arcγ' τ y‖ = (Real.sqrt (1 - τ ^ 2 * y ^ 2))⁻¹ := by
  have hrad : 0 < τ⁻¹ ^ 2 - y ^ 2 := arc_rad_pos hτ hτR hy
  have h1 : 0 < 1 - τ ^ 2 * y ^ 2 := by
    have : τ ^ 2 * (τ⁻¹ ^ 2 - y ^ 2) = 1 - τ ^ 2 * y ^ 2 := by field_simp [hτ.ne']
    nlinarith [sq_pos_of_pos hτ]
  have hsq : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ^ 2 = τ⁻¹ ^ 2 - y ^ 2 := Real.sq_sqrt hrad.le
  have hne : τ⁻¹ ^ 2 - y ^ 2 ≠ 0 := hrad.ne'
  have hnorm_sq : ‖arcγ' τ y‖ ^ 2 = (1 - τ ^ 2 * y ^ 2)⁻¹ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [arcγ', Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
    rw [← sq, div_pow, hsq]
    have h1' : 1 - τ ^ 2 * y ^ 2 ≠ 0 := h1.ne'
    have h1'' : 1 - y ^ 2 * τ ^ 2 ≠ 0 := by linarith
    field_simp [hne, hτ.ne', h1', h1'']
    ring
  have hrhs_nn : 0 ≤ (Real.sqrt (1 - τ ^ 2 * y ^ 2))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrhs_sq : ((Real.sqrt (1 - τ ^ 2 * y ^ 2))⁻¹) ^ 2 = (1 - τ ^ 2 * y ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h1.le]
  nlinarith [norm_nonneg (arcγ' τ y), hrhs_nn, sq_nonneg (‖arcγ' τ y‖ - (Real.sqrt (1 - τ ^ 2 * y ^ 2))⁻¹)]

private lemma mem_clipped_circle_iff {τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hτR : τ * R < 1)
    (u : ℂ) :
    (‖u - ((τ⁻¹ : ℝ) : ℂ)‖ = τ⁻¹ ∧ ‖u‖ ≤ R) ↔ u ∈ arcγ τ '' Icc (-arcR τ R) (arcR τ R) := by
  have hT_pos : 0 < τ⁻¹ := inv_pos.mpr hτ
  have h1 : τ ^ 2 * R ^ 2 < 1 := by nlinarith [mul_pos hτ hR]
  have hrad_pos : 0 < 1 - τ ^ 2 * R ^ 2 / 4 := by linarith
  have hR_sq : arcR τ R ^ 2 = R ^ 2 * (1 - τ ^ 2 * R ^ 2 / 4) := by
    dsimp [arcR]
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
  have hsub_pos : 0 < τ⁻¹ - τ * R ^ 2 / 2 := by
    have : τ * (τ⁻¹ - τ * R ^ 2 / 2) = 1 - τ ^ 2 * R ^ 2 / 2 := by field_simp [hτ.ne']
    nlinarith
  have hT_id : τ⁻¹ ^ 2 - (τ⁻¹ - τ * R ^ 2 / 2) ^ 2 = arcR τ R ^ 2 := by
    rw [hR_sq]
    field_simp [hτ.ne']
    ring
  constructor
  · rintro ⟨hcirc, hleR⟩
    have hcirc_sq : (u.re - τ⁻¹) ^ 2 + u.im ^ 2 = τ⁻¹ ^ 2 := by
      have hsq : ‖u - ((τ⁻¹ : ℝ) : ℂ)‖ ^ 2 = τ⁻¹ ^ 2 := by rw [hcirc]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hsq
      linarith [sq (u.re - τ⁻¹), sq u.im]
    have hnorm_sq : u.re ^ 2 + u.im ^ 2 = 2 * τ⁻¹ * u.re := by linarith only [hcirc_sq]
    have hu_sq : u.re ^ 2 + u.im ^ 2 ≤ R ^ 2 := by
      have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith only [hleR, norm_nonneg u]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linarith [sq u.re, sq u.im]
    have hre_le : u.re ≤ τ * R ^ 2 / 2 := by
      have : 2 * τ⁻¹ * u.re ≤ R ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left this hτ.le
      have : τ * (2 * τ⁻¹ * u.re) = 2 * u.re := by field_simp [hτ.ne']
      linarith
    have hT_sub_re : 0 ≤ τ⁻¹ - u.re := by linarith
    have hsqrt_eq : Real.sqrt (τ⁻¹ ^ 2 - u.im ^ 2) = τ⁻¹ - u.re := by
      have : τ⁻¹ ^ 2 - u.im ^ 2 = (τ⁻¹ - u.re) ^ 2 := by linarith
      rw [this, Real.sqrt_sq hT_sub_re]
    have hre_eq : u.re = arcX τ u.im := by
      dsimp [arcX]; linarith
    have him_sq : u.im ^ 2 ≤ arcR τ R ^ 2 := by
      have hge : τ⁻¹ - τ * R ^ 2 / 2 ≤ τ⁻¹ - u.re := by linarith
      have hsq_ge : (τ⁻¹ - τ * R ^ 2 / 2) ^ 2 ≤ (τ⁻¹ - u.re) ^ 2 := by nlinarith
      linarith
    have hR_pos : 0 < arcR τ R := (arcR_pos_le hτ hR hτR).1
    have him_mem : u.im ∈ Icc (-arcR τ R) (arcR τ R) := by
      have habs : |u.im| ≤ arcR τ R := by
        rw [← abs_of_pos hR_pos]
        exact sq_le_sq.mp him_sq
      exact abs_le.mp habs
    refine ⟨u.im, him_mem, ?_⟩
    apply Complex.ext
    · rw [arcγ_re, ← hre_eq]
    · rw [arcγ_im]
  · rintro ⟨y, hy, rfl⟩
    have hR_le : arcR τ R ≤ R := (arcR_pos_le hτ hR hτR).2
    have habs : |y| ≤ R := le_trans (abs_le.mpr hy) hR_le
    have hrad : 0 < τ⁻¹ ^ 2 - y ^ 2 := arc_rad_pos hτ hτR habs
    have hsq : Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) ^ 2 = τ⁻¹ ^ 2 - y ^ 2 := Real.sq_sqrt hrad.le
    have hcirc_sq : ‖arcγ τ y - ((τ⁻¹ : ℝ) : ℂ)‖ ^ 2 = τ⁻¹ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, arcγ_re, Complex.ofReal_re, Complex.sub_im, arcγ_im,
        Complex.ofReal_im, sub_zero, arcX]
      nlinarith only [hsq]
    have hcirc : ‖arcγ τ y - ((τ⁻¹ : ℝ) : ℂ)‖ = τ⁻¹ := by
      nlinarith only [hcirc_sq, norm_nonneg (arcγ τ y - ((τ⁻¹ : ℝ) : ℂ)), hT_pos]
    have hy_sq : y ^ 2 ≤ arcR τ R ^ 2 := by
      have hR_pos : 0 < arcR τ R := (arcR_pos_le hτ hR hτR).1
      exact sq_le_sq.mpr (by simpa [abs_of_pos hR_pos] using abs_le.mpr hy)
    have hsqrt_ge : τ⁻¹ - τ * R ^ 2 / 2 ≤ Real.sqrt (τ⁻¹ ^ 2 - y ^ 2) := by
      rw [Real.le_sqrt hsub_pos.le hrad.le]
      linarith only [hy_sq, hT_id]
    have hre_le : arcX τ y ≤ τ * R ^ 2 / 2 := by dsimp [arcX]; linarith only [hsqrt_ge]
    have hnorm_sq : ‖arcγ τ y‖ ^ 2 ≤ R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [arcγ_re, arcγ_im]
      have h2 : arcX τ y ^ 2 + y ^ 2 = 2 * τ⁻¹ * arcX τ y := by
        dsimp [arcX]; nlinarith only [hsq]
      have h3 : 2 * τ⁻¹ * arcX τ y ≤ R ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hre_le (by positivity : 0 ≤ 2 * τ⁻¹)
        have hcancel : 2 * τ⁻¹ * (τ * R ^ 2 / 2) = R ^ 2 := by field_simp [hτ.ne']
        linarith only [hmul, hcancel]
      linarith only [h2, h3, sq (arcX τ y), sq y]
    have hnorm_le : ‖arcγ τ y‖ ≤ R := by
      nlinarith only [hnorm_sq, norm_nonneg (arcγ τ y), hR]
    exact ⟨hcirc, hnorm_le⟩

private lemma mem_clipped_line_iff {R : ℝ} (u : ℂ) :
    (u.re = 0 ∧ |u.im| ≤ R) ↔ u ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R := by
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨u.im, abs_le.mp him, ?_⟩
    apply Complex.ext <;> simp [hre]
  · rintro ⟨y, hy, rfl⟩
    simp [abs_le.mpr hy]

private noncomputable def S_sum (Q : ℂ[X]) (u : ℂ) : ℝ :=
  ∑ w ∈ (Q - C u).roots.toFinset, ‖Q.derivative.eval w‖⁻¹

private lemma S_sum_eq_sum_branches {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQd : Q.natDegree = n)
    {u : ℂ} (z : Fin n → ℂ) (hz_inj : Function.Injective z)
    (hz_eval : ∀ j, Q.eval (z j) = u) (hz_surj : ∀ w, Q.eval w = u → ∃ j, z j = w) :
    S_sum Q u = ∑ j : Fin n, ‖Q.derivative.eval (z j)‖⁻¹ := by
  have hQne : Q - C u ≠ 0 := by
    intro h0
    have hdeg : (Q - C u).natDegree = n := by
      rw [sub_eq_add_neg, ← C_neg, Polynomial.natDegree_add_C, hQd]
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hset : (Q - C u).roots.toFinset = Finset.univ.image z := by
    ext w
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · exact hz_surj w
    · rintro ⟨j, rfl⟩; exact hz_eval j
  dsimp [S_sum]
  rw [hset, Finset.sum_image (fun a _ b _ h => hz_inj h)]

private lemma coe_finset_sum_enat {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma encard_biUnion_finset {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : Set.Pairwise (t : Set ι) (fun i j => Disjoint (f i) (f j))) :
    (⋃ i ∈ t, f i).encard = ∑ i ∈ t, (f i).encard := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    rw [Set.encard_union_eq hdisj_a, ih (hdisj.mono (by simp))]

private lemma hausdorffMeasure_and_crofton_Ioo_curve {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    {α α' : ℝ → ℂ} (hα_inj : Set.InjOn α (Ioo a b))
    (hα_deriv : ∀ r ∈ Ioo a b, HasStrictDerivAt α (α' r) r)
    (hα'_cont : ContinuousOn α' (Ioo a b))
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = α r → Q.derivative.eval z ≠ 0) :
    (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∫⁻ y in Ioo a b, ENNReal.ofReal (S_sum Q (α y) * ‖α' y‖) ∧
    (∀ θ : ℝ, AEMeasurable (fun h : ℝ => (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)) volume) ∧
    AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞))
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) ∧
    2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
  obtain ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩ :=
    exists_branches_on_Ioo_curve hn hQm hQd hab hα_deriv hα'_cont hreg
  have hγ_injOn : ∀ j : Fin n, Set.InjOn (γ j) (Ioo a b) := by
    intro j x hx y hy hxy
    have h1 : α x = α y := by rw [← hγQ j x hx, ← hγQ j y hy, hxy]
    exact hα_inj hx hy h1
  have hset_eq : {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ⋃ j ∈ (Finset.univ : Finset (Fin n)), γ j '' Ioo a b := by
    ext w
    simp only [mem_ofPred_eq, mem_image, mem_iUnion, Finset.mem_univ, exists_true_left]
    constructor
    · rintro ⟨y, hy, hw⟩
      obtain ⟨j, hj⟩ := hγ_surj y hy w hw.symm
      exact ⟨j, y, hy, hj⟩
    · rintro ⟨j, y, hy, rfl⟩
      exact ⟨y, hy, (hγQ j y hy).symm⟩
  have hdisj : Set.Pairwise ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun i j => Disjoint (γ i '' Ioo a b) (γ j '' Ioo a b)) := by
    intro i _ j _ hij
    rw [Set.disjoint_left]
    rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy_eq : x = y := hα_inj hx hy (by rw [← hγQ i x hx, ← hγQ j y hy, hxy])
    subst hxy_eq
    exact hij (hγ_inj x hx hxy.symm)
  have hmeas_img : ∀ j : Fin n, MeasurableSet (γ j '' Ioo a b) := by
    intro j
    have hcont : ContinuousOn (γ j) (Ioo a b) :=
      fun r hr => (hγ_deriv j r hr).hasDerivAt.continuousAt.continuousWithinAt
    exact measurableSet_Ioo.image_of_continuousOn_injOn hcont (hγ_injOn j)
  have hμ_sum : (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∑ j : Fin n, ∫⁻ y in Ioo a b, ENNReal.ofReal ‖α' y / Q.derivative.eval (γ j y)‖ := by
    rw [hset_eq, measure_biUnion_finset hdisj (fun j _ => hmeas_img j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hausdorffMeasure_one_image_Ioo_eq hab (hγ_injOn j) (fun r hr => (hγ_deriv j r hr).hasDerivAt) (hγ'_cont j)).2
  have hpart1 : (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∫⁻ y in Ioo a b, ENNReal.ofReal (S_sum Q (α y) * ‖α' y‖) := by
    rw [hμ_sum, ← lintegral_finsetSum' _ (fun j _ => by
      have hc : ContinuousOn (fun y => ENNReal.ofReal ‖α' y / Q.derivative.eval (γ j y)‖) (Ioo a b) :=
        ENNReal.continuous_ofReal.comp_continuousOn (hγ'_cont j).norm
      exact hc.aemeasurable measurableSet_Ioo)]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
    have hS : S_sum Q (α y) = ∑ j : Fin n, ‖Q.derivative.eval (γ j y)‖⁻¹ :=
      S_sum_eq_sum_branches (by omega) hQd (fun j => γ j y) (hγ_inj y hy)
        (fun j => hγQ j y hy) (hγ_surj y hy)
    rw [hS, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_div, div_eq_inv_mul, mul_comm]
  have hcount : ∀ (θ h : ℝ),
      (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) =
      ∑ j : Fin n, (({y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j y).im = h}).encard : ℝ≥0∞) := by
    intro θ h
    have hsplit : {w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h} =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)),
          γ j '' {y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j y).im = h} := by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left, mem_image]
      constructor
      · rintro ⟨⟨y, hy, hwy⟩, him⟩
        obtain ⟨j, hj⟩ := hγ_surj y hy w hwy.symm
        exact ⟨j, y, ⟨hy, by rw [hj]; exact him⟩, hj⟩
      · rintro ⟨j, y, ⟨hy, him⟩, rfl⟩
        exact ⟨⟨y, hy, (hγQ j y hy).symm⟩, him⟩
    have hdisj' : Set.Pairwise ((Finset.univ : Finset (Fin n)) : Set (Fin n)) (fun i j =>
        Disjoint (γ i '' {y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ i y).im = h})
          (γ j '' {y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j y).im = h})) := by
      intro i hi j hj hij
      exact (hdisj hi hj hij).mono (image_mono (fun y hy => hy.1)) (image_mono (fun y hy => hy.1))
    have hnat : ({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard =
        ∑ j : Fin n, ({y ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j y).im = h}).encard := by
      rw [hsplit, encard_biUnion_finset _ _ hdisj']
      refine Finset.sum_congr rfl fun j _ => ?_
      exact ((hγ_injOn j).mono (fun y hy => hy.1)).encard_image
    rw [hnat, coe_finset_sum_enat]
  have hmeas_h : ∀ θ : ℝ, AEMeasurable (fun h : ℝ => (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)) volume := by
    intro θ
    simp_rw [hcount θ]
    exact Finset.aemeasurable_fun_sum _ fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv j) θ).1
  have hinner : ∀ θ : ℝ,
      ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) =
      ∑ j : Fin n, ∫⁻ y in Ioo a b,
        ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * (α' y / Q.derivative.eval (γ j y))).im| := by
    intro θ
    simp_rw [hcount θ]
    rw [lintegral_finsetSum' _ fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv j) θ).1]
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv j) θ).2
  have hmeas_j : ∀ j : Fin n, AEMeasurable (fun θ : ℝ => ∫⁻ y in Ioo a b,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * (α' y / Q.derivative.eval (γ j y))).im|)
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) := by
    intro j
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * (α' p.2 / Q.derivative.eval (γ j p.2))).im|)
        ((Ioo (0 : ℝ) Real.pi) ×ˢ Ioo a b) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ ((hγ'_cont j).comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hrest : ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)).prod ((volume : Measure ℝ).restrict (Ioo a b)) =
        volume.restrict ((Ioo (0 : ℝ) Real.pi) ×ˢ Ioo a b) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    exact ((hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).mono_measure
      (by rw [hrest])).lintegral_prod_right'
  have hmeas_θ : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞))
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) := by
    simp_rw [hinner]
    exact Finset.aemeasurable_fun_sum _ fun j _ => hmeas_j j
  have hpart2 : 2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo a b} =
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo a b ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
    simp_rw [hinner]
    rw [lintegral_finsetSum' _ fun j _ => hmeas_j j, hμ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc := crofton_1d_curve measurableSet_Ioo (hγ_deriv j) (hγ'_cont j)
    simp_rw [(lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv j) _).2] at hc
    exact hc.symm
  exact ⟨hpart1, hmeas_h, hmeas_θ, hpart2⟩

-- Decomposition of Icc a b by finitely many critical imaginary parts
private lemma finite_decomp_Icc_im {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    {α : ℝ → ℂ} (hα_im : ∀ y, (α y).im = y) :
    ∃ (m : ℕ) (c d : Fin m → ℝ) (S : Finset ℝ),
      (∀ j, c j < d j) ∧
      (∀ j, Ioo (c j) (d j) ⊆ Ioo a b) ∧
      Pairwise (fun i j => Disjoint (Ioo (c i) (d i)) (Ioo (c j) (d j))) ∧
      (∀ j, Disjoint (Ioo (c j) (d j)) (S : Set ℝ)) ∧
      Icc a b = (⋃ j : Fin m, Ioo (c j) (d j)) ∪ (S : Set ℝ) ∧
      (∀ j, ∀ y ∈ Ioo (c j) (d j), ∀ z : ℂ, Q.eval z = α y → Q.derivative.eval z ≠ 0) := by
  let critIm : Finset ℝ :=
    (Q.derivative.roots.toFinset.image (fun z => (Q.eval z).im)).filter (fun y => a < y ∧ y < b)
  let S : Finset ℝ := insert a (insert b critIm)
  let l : List ℝ := S.sort (· ≤ ·)
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ S := fun x => S.mem_sort (· ≤ ·)
  have hlen : l.length = S.card := S.length_sort (· ≤ ·)
  have hS_sub : ∀ x ∈ S, x ∈ Icc a b := by
    intro x hx
    simp only [S, Finset.mem_insert, critIm, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  have ha_S : a ∈ S := Finset.mem_insert_self _ _
  have hb_S : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard_ge2 : 2 ≤ S.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [ha_S, hb_S]
    have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair hab.ne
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
  have hl0 : l[0]'(by omega) = a := by
    have h1 : a ≤ l[0]'(by omega) := (hS_sub _ ((hmem_l _).mp (List.getElem_mem _))).1
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l a).mpr ha_S)
    have h2 : l[0]'(by omega) ≤ l[k] := hget_le (by omega) hk (Nat.zero_le k)
    linarith
  have hllast : l[l.length - 1]'(by omega) = b := by
    have h1 : l[l.length - 1]'(by omega) ≤ b := (hS_sub _ ((hmem_l _).mp (List.getElem_mem _))).2
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l b).mpr hb_S)
    have h2 : l[k] ≤ l[l.length - 1]'(by omega) := hget_le hk (by omega) (by omega)
    linarith
  let m := l.length - 1
  let c : Fin m → ℝ := fun j => l[j.1]'(by omega)
  let d : Fin m → ℝ := fun j => l[j.1 + 1]'(by omega)
  refine ⟨m, c, d, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact hget_lt (by omega) (by omega) (Nat.lt_succ_self j.1)
  · intro j y hy
    have hc : a ≤ c j := by
      rw [← hl0]; exact hget_le (by omega) (by omega) (Nat.zero_le _)
    have hd : d j ≤ b := by
      rw [← hllast]; exact hget_le (by omega) (by omega) (by omega)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : d i ≤ c j := hget_le (by omega) (by omega) (by omega)
      linarith [hyi.2, hyj.1]
    · have : d j ≤ c i := hget_le (by omega) (by omega) (by omega)
      linarith [hyj.2, hyi.1]
  · intro j
    rw [Set.disjoint_left]
    intro y hy hyS
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l y).mpr hyS)
    rcases le_or_gt k j.1 with hle | hgt
    · have : l[k] ≤ c j := hget_le hk (by omega) hle
      linarith [hy.1]
    · have : d j ≤ l[k] := hget_le (by omega) hk (by omega)
      linarith [hy.2]
  · ext y
    simp only [mem_union, mem_iUnion, Finset.mem_coe]
    constructor
    · intro hy
      by_cases hyS : y ∈ S
      · exact Or.inr hyS
      · left
        have hlt_b : y < l[l.length - 1]'(by omega) := by
          rw [hllast]; exact lt_of_le_of_ne hy.2 (fun h => hyS (h ▸ hb_S))
        have hgt_a : l[0]'(by omega) < y := by
          rw [hl0]; exact lt_of_le_of_ne hy.1 (fun h => hyS (h ▸ ha_S))
        have hex : ∃ k : ℕ, ∃ hk : k < l.length, y < l[k]'hk := ⟨l.length - 1, by omega, hlt_b⟩
        classical
        let k := Nat.find hex
        have hk_spec : ∃ hk : k < l.length, y < l[k]'hk := Nat.find_spec hex
        obtain ⟨hk_lt, hy_lt⟩ := hk_spec
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          have heq0 : l[k]'hk_lt = l[0]'(by omega) := by congr 1
          linarith
        have hk_pred : l[k - 1]'(by omega) ≤ y := by
          by_contra hgt
          push Not at hgt
          have := Nat.find_min hex (m := k - 1) (by omega)
          exact this ⟨by omega, hgt⟩
        have hk_pred_lt : l[k - 1]'(by omega) < y := by
          refine lt_of_le_of_ne hk_pred (fun heq => hyS ?_)
          rw [← heq]
          exact (hmem_l _).mp (List.getElem_mem _)
        refine ⟨⟨k - 1, by omega⟩, hk_pred_lt, ?_⟩
        dsimp [d]
        have heq_lk : l[k - 1 + 1]'(by omega) = l[k]'hk_lt := by congr 1; omega
        linarith
    · rintro (⟨j, hy⟩ | hyS)
      · have hc : a ≤ c j := by rw [← hl0]; exact hget_le (by omega) (by omega) (Nat.zero_le _)
        have hd : d j ≤ b := by rw [← hllast]; exact hget_le (by omega) (by omega) (by omega)
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · exact hS_sub y hyS
  · intro j y hy z hz hdz
    have hQ'ne : Q.derivative ≠ 0 := poly_derivative_ne_zero hn hQm hQd
    have hyab : y ∈ Ioo a b := by
      have hc : a ≤ c j := by rw [← hl0]; exact hget_le (by omega) (by omega) (Nat.zero_le _)
      have hd : d j ≤ b := by rw [← hllast]; exact hget_le (by omega) (by omega) (by omega)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyS : y ∈ S := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      simp only [critIm, Finset.mem_filter, Finset.mem_image, Multiset.mem_toFinset,
        Polynomial.mem_roots hQ'ne, Polynomial.IsRoot]
      refine ⟨⟨z, hdz, ?_⟩, hyab⟩
      rw [hz, hα_im]
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((hmem_l y).mpr hyS)
    rcases le_or_gt k j.1 with hle | hgt
    · have : l[k] ≤ c j := hget_le hk (by omega) hle
      linarith [hy.1]
    · have : d j ≤ l[k] := hget_le (by omega) hk (by omega)
      linarith [hy.2]

-- Real and imaginary part polynomials of a complex polynomial
private noncomputable def rePoly (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k).re * Polynomial.X ^ k

private noncomputable def imPoly (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k).im * Polynomial.X ^ k

private lemma rePoly_eval (P : ℂ[X]) (x : ℝ) : (rePoly P).eval x = (P.eval (x : ℂ)).re := by
  dsimp [rePoly]
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma imPoly_eval (P : ℂ[X]) (x : ℝ) : (imPoly P).eval x = (P.eval (x : ℂ)).im := by
  dsimp [imPoly]
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma rePoly_coeff (P : ℂ[X]) (k : ℕ) : (rePoly P).coeff k = (P.coeff k).re := by
  dsimp [rePoly]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_re]

private lemma imPoly_coeff (P : ℂ[X]) (k : ℕ) : (imPoly P).coeff k = (P.coeff k).im := by
  dsimp [imPoly]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_im]

private lemma rePoly_natDegree_le (P : ℂ[X]) : (rePoly P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]

private lemma imPoly_natDegree_le (P : ℂ[X]) : (imPoly P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [imPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_im]

-- Fiber cardinality along a rotated line for circle preimage (ALL θ, h!)
private lemma poly_line_circle_roots_card_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {T : ℝ} (θ h : ℝ) :
    ({w : ℂ | ‖Q.eval w - (T : ℂ)‖ = T ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard ≤ (2 * n : ℕ) := by
  let L : ℂ[X] := Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * Polynomial.X +
    Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I))
  let P : ℂ[X] := Q.comp L - Polynomial.C (T : ℂ)
  have hL_deg : L.natDegree = 1 := by
    dsimp [L]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (Complex.exp_ne_zero _)]
  have hL_lc : L.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [L]
    have hlt : (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I))).natDegree <
        (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ (Complex.exp_ne_zero _)]
      exact zero_lt_one
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_C_mul_X]
  have hP_deg : P.natDegree = n := by
    dsimp [P]
    rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C,
      Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hP_coeff_n : P.coeff n = Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
    have hcomp_lc : (Q.comp L).leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) ^ n := by
      rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hQm.leadingCoeff, one_mul,
        hQd, hL_lc]
    have hcomp_deg : (Q.comp L).natDegree = n := by
      rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
    have hCn : (Polynomial.C (T : ℂ)).coeff n = 0 := by
      rw [Polynomial.coeff_C]; simp [show n ≠ 0 by omega]
    dsimp [P]
    rw [Polynomial.coeff_sub, hCn, sub_zero]
    have hlc : (Q.comp L).coeff n = (Q.comp L).leadingCoeff := by
      rw [← hcomp_deg, Polynomial.coeff_natDegree]
    rw [hlc, hcomp_lc, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  let q : ℝ[X] := (rePoly P) ^ 2 + (imPoly P) ^ 2 - Polynomial.C (T ^ 2)
  have hq_deg : q.natDegree ≤ 2 * n := by
    have h1 : ((rePoly P) ^ 2).natDegree ≤ 2 * n := by
      calc ((rePoly P) ^ 2).natDegree ≤ 2 * (rePoly P).natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * P.natDegree := Nat.mul_le_mul_left 2 (rePoly_natDegree_le P)
        _ = 2 * n := by rw [hP_deg]
    have h2 : ((imPoly P) ^ 2).natDegree ≤ 2 * n := by
      calc ((imPoly P) ^ 2).natDegree ≤ 2 * (imPoly P).natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * P.natDegree := Nat.mul_le_mul_left 2 (imPoly_natDegree_le P)
        _ = 2 * n := by rw [hP_deg]
    dsimp [q]
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2))
        (by rw [Polynomial.natDegree_C]; omega))
  have hq_coeff : q.coeff (2 * n) = 1 := by
    have hmul_coeff : ∀ f : ℝ[X], f.natDegree ≤ n → (f ^ 2).coeff (2 * n) = (f.coeff n) ^ 2 := by
      intro f hf
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_eq_single n]
      · rw [show 2 * n - n = n by omega]; simp [sq]
      · intro k hk hkn
        by_cases hlt : n < k
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hlt), zero_mul]
        · have h2 : n < 2 * n - k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h2), mul_zero]
      · intro hn_mem; exfalso; exact hn_mem (Finset.mem_range.mpr (by omega))
    dsimp [q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add,
      hmul_coeff (rePoly P) (hP_deg ▸ rePoly_natDegree_le P),
      hmul_coeff (imPoly P) (hP_deg ▸ imPoly_natDegree_le P),
      Polynomial.coeff_C, if_neg (by omega), sub_zero,
      rePoly_coeff, imPoly_coeff, hP_coeff_n, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hq_coeff; norm_num at hq_coeff
  let φ : ℝ → ℂ := fun t => Complex.exp ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
  have hsub : {w : ℂ | ‖Q.eval w - (T : ℂ)‖ = T ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h} ⊆
      φ '' (q.roots.toFinset : Set ℝ) := by
    intro w ⟨hcirc, him⟩
    let t : ℝ := (Complex.exp (-(θ : ℂ) * Complex.I) * w).re
    have hw_eq : φ t = w := by
      dsimp [φ, t]
      have hreim : ((Complex.exp (-(θ : ℂ) * Complex.I) * w).re : ℂ) +
          ((Complex.exp (-(θ : ℂ) * Complex.I) * w).im : ℂ) * Complex.I =
          Complex.exp (-(θ : ℂ) * Complex.I) * w := Complex.re_add_im _
      rw [← him, hreim, ← mul_assoc, ← Complex.exp_add]
      have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
    refine ⟨t, ?_, hw_eq⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
    have hL_eval : L.eval (t : ℂ) = w := by
      dsimp [L]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, ← mul_add]
      exact hw_eq
    have hP_eval : P.eval (t : ℂ) = Q.eval w - (T : ℂ) := by
      dsimp [P]
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_C, hL_eval]
    dsimp [q]
    rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_C, rePoly_eval, imPoly_eval, hP_eval]
    have hsq : (Q.eval w - (T : ℂ)).re ^ 2 + (Q.eval w - (T : ℂ)).im ^ 2 = T ^ 2 := by
      have h1 : ‖Q.eval w - (T : ℂ)‖ ^ 2 = T ^ 2 := by rw [hcirc]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    linarith
  calc ({w : ℂ | ‖Q.eval w - (T : ℂ)‖ = T ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard
      ≤ (φ '' (q.roots.toFinset : Set ℝ)).encard := Set.encard_le_encard hsub
    _ ≤ (q.roots.toFinset : Set ℝ).encard := Set.encard_image_le _ _
    _ = (q.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (q.roots.card : ℕ∞) := by exact_mod_cast Multiset.toFinset_card_le q.roots
    _ ≤ (q.natDegree : ℕ∞) := by exact_mod_cast Polynomial.card_roots' q
    _ ≤ (2 * n : ℕ) := by exact_mod_cast hq_deg

-- Fiber cardinality along a rotated line for vertical line Re(Q(w)) = 0 (when cos(nθ) ≠ 0)
private lemma poly_line_re_roots_card_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {θ : ℝ} (hcos : Real.cos ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    ({w : ℂ | (Q.eval w).re = 0 ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard ≤ (2 * n : ℕ) := by
  let L : ℂ[X] := Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * Polynomial.X +
    Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I))
  let P : ℂ[X] := Q.comp L
  have hL_deg : L.natDegree = 1 := by
    dsimp [L]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (Complex.exp_ne_zero _)]
  have hL_lc : L.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [L]
    have hlt : (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I))).natDegree <
        (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ (Complex.exp_ne_zero _)]
      exact zero_lt_one
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_C_mul_X]
  have hP_deg : P.natDegree = n := by
    dsimp [P]; rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hP_coeff_n : P.coeff n = Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
    have hcomp_lc : P.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) ^ n := by
      dsimp [P]
      rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hQm.leadingCoeff, one_mul,
        hQd, hL_lc]
    have hlc : P.coeff n = P.leadingCoeff := by
      rw [← hP_deg, Polynomial.coeff_natDegree]
    rw [hlc, hcomp_lc, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  let q : ℝ[X] := rePoly P
  have hq_deg : q.natDegree ≤ n := hP_deg ▸ rePoly_natDegree_le P
  have hq_coeff : q.coeff n = Real.cos ((n : ℝ) * θ) := by
    dsimp [q]; rw [rePoly_coeff, hP_coeff_n, Complex.exp_ofReal_mul_I_re]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hq_coeff; exact hcos hq_coeff.symm
  let φ : ℝ → ℂ := fun t => Complex.exp ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
  have hsub : {w : ℂ | (Q.eval w).re = 0 ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h} ⊆
      φ '' (q.roots.toFinset : Set ℝ) := by
    intro w ⟨hre, him⟩
    let t : ℝ := (Complex.exp (-(θ : ℂ) * Complex.I) * w).re
    have hw_eq : φ t = w := by
      dsimp [φ, t]
      have hreim : ((Complex.exp (-(θ : ℂ) * Complex.I) * w).re : ℂ) +
          ((Complex.exp (-(θ : ℂ) * Complex.I) * w).im : ℂ) * Complex.I =
          Complex.exp (-(θ : ℂ) * Complex.I) * w := Complex.re_add_im _
      rw [← him, hreim, ← mul_assoc, ← Complex.exp_add]
      have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
    refine ⟨t, ?_, hw_eq⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
    have hL_eval : L.eval (t : ℂ) = w := by
      dsimp [L]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, ← mul_add]
      exact hw_eq
    dsimp [q, P]
    rw [rePoly_eval, Polynomial.eval_comp, hL_eval, hre]
  calc ({w : ℂ | (Q.eval w).re = 0 ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard
      ≤ (φ '' (q.roots.toFinset : Set ℝ)).encard := Set.encard_le_encard hsub
    _ ≤ (q.roots.toFinset : Set ℝ).encard := Set.encard_image_le _ _
    _ = (q.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (q.roots.card : ℕ∞) := by exact_mod_cast Multiset.toFinset_card_le q.roots
    _ ≤ (q.natDegree : ℕ∞) := by exact_mod_cast Polynomial.card_roots' q
    _ ≤ (n : ℕ) := by exact_mod_cast hq_deg
    _ ≤ (2 * n : ℕ) := by exact_mod_cast (show n ≤ 2 * n by omega)

private lemma cos_mul_ne_zero_ae {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)), Real.cos ((n : ℝ) * θ) ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : {θ : ℝ | Real.cos ((n : ℝ) * θ) = 0} ⊆
      ⋃ k : ℤ, {((k : ℝ) * Real.pi + Real.pi / 2) / (n : ℝ)} := by
    intro θ hθ
    rw [Set.mem_ofPred_eq, Real.cos_eq_zero_iff] at hθ
    obtain ⟨k, hk⟩ := hθ
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [Set.mem_singleton_iff]
    field_simp [hn_pos.ne']
    linarith
  have hzero : volume {θ : ℝ | Real.cos ((n : ℝ) * θ) = 0} = 0 := by
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null fun k => by simp
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [compl_mem_ae_iff.mpr hzero] with θ hθ _
  exact hθ

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_lt_of_lt {s : Multiset ℂ} (hs : s ≠ 0) {c : ℝ} (hc : 0 < c)
    {f : ℂ → ℝ} (hf : ∀ z ∈ s, c < f z) :
    c ^ s.card < (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    have ha : c < f a := hf a (Multiset.mem_cons_self a t)
    rcases eq_or_ne t 0 with rfl | ht_ne
    · simp [ha]
    · have ht_lt := ih ht_ne (fun z hz => hf z (Multiset.mem_cons_of_mem hz))
      have hc_pow : 0 < c ^ t.card := pow_pos hc _
      nlinarith

-- Root-product covering lemma: Q⁻¹(closedBall v δ) ⊆ ⋃ z ∈ (Q - C v).roots, closedBall z (δ^(1/n))
private lemma exists_root_close_of_eval_sub_le {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (v : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {w : ℂ} (hw : ‖Q.eval w - v‖ ≤ δ) :
    ∃ z ∈ (Q - Polynomial.C v).roots.toFinset, ‖w - z‖ ≤ δ ^ (1 / (n : ℝ)) := by
  have hPm : (Q - Polynomial.C v).Monic := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    have hlt : (Polynomial.C (-v)).natDegree < Q.natDegree := by
      rw [Polynomial.natDegree_C, hQd]; omega
    rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      hQm.leadingCoeff]
  have hPd : (Q - Polynomial.C v).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, hQd]
  have hsplit : (Q - Polynomial.C v).Splits := IsAlgClosed.splits _
  have hcard : (Q - Polynomial.C v).roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hPd]
  have hprod_poly : ((Q - Polynomial.C v).roots.map
      (fun z => Polynomial.X - Polynomial.C z)).prod = Q - Polynomial.C v :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm (by rw [hcard, hPd])
  have hprod_eval : ‖Q.eval w - v‖ = ((Q - Polynomial.C v).roots.map (fun z => ‖w - z‖)).prod := by
    have hev := congr_arg (Polynomial.eval w) hprod_poly.symm
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at hev
    rw [hev, norm_multiset_prod_complex, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl
    intro z _; simp [Function.comp]
  by_contra hnone
  push Not at hnone
  have hgt : ∀ z ∈ (Q - Polynomial.C v).roots, δ ^ (1 / (n : ℝ)) < ‖w - z‖ := fun z hz =>
    hnone z (Multiset.mem_toFinset.mpr hz)
  have hne : (Q - Polynomial.C v).roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hprod_gt := multiset_prod_lt_of_lt hne (Real.rpow_pos_of_pos hδ _) hgt
  rw [hcard, ← hprod_eval] at hprod_gt
  have hpow_eq : (δ ^ (1 / (n : ℝ))) ^ n = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one]
  linarith

-- Uniform Cauchy-Crofton ball bound for BOTH circle and vertical line!
private lemma crofton_preimage_ball_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    {α α' : ℝ → ℂ} (hα_im : ∀ y, (α y).im = y)
    (hα_deriv : ∀ y ∈ Ioo a b, HasStrictDerivAt α (α' y) y)
    (hα'_cont : ContinuousOn α' (Ioo a b))
    (v : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ y ∈ Icc a b, ‖α y - v‖ ≤ δ)
    (hcurve : (∃ T : ℝ, ∀ y ∈ Icc a b, ‖α y - (T : ℂ)‖ = T) ∨
      (∀ y ∈ Icc a b, (α y).re = 0)) :
    (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc a b} ≤
      ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2 * δ ^ (1 / (n : ℝ))) := by
  have hα_inj : Function.Injective α := fun y₁ y₂ h => by
    have := congr_arg Complex.im h; simpa [hα_im] using this
  obtain ⟨m, c, d, S, hcd, hsub_ab, hdisj_Ioo, hdisj_S, hdecomp, hreg⟩ :=
    finite_decomp_Icc_im hn hQm hQd hab hα_im
  have hS_pre_fin : {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)}.Finite := by
    have hQne : ∀ u : ℂ, Q - Polynomial.C u ≠ 0 := fun u h0 => by
      have : (Q - Polynomial.C u).natDegree = n := by
        rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, hQd]
      rw [h0, Polynomial.natDegree_zero] at this; omega
    have hsub_fin : {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)} ⊆
        ⋃ y ∈ S, ((Q - Polynomial.C (α y)).roots.toFinset : Set ℂ) := by
      rintro w ⟨y, hyS, hwy⟩
      refine Set.mem_iUnion₂.mpr ⟨y, hyS, ?_⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hQne (α y)),
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hwy, sub_self]
    exact (S.finite_toSet.biUnion fun y _ => Finset.finite_toSet _).subset hsub_fin
  have hS_zero : (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)} = 0 :=
    hausdorffMeasure_one_finite_eq_zero hS_pre_fin
  have hpre_eq : {w : ℂ | Q.eval w ∈ α '' Icc a b} =
      (⋃ j ∈ (Finset.univ : Finset (Fin m)), {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)}) ∪
      {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)} := by
    ext w
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_univ, exists_true_left, mem_image]
    constructor
    · rintro ⟨y, hy, hwy⟩
      rw [hdecomp] at hy
      rcases hy with hyI | hyS
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyI
        exact Or.inl ⟨j, y, hj, hwy⟩
      · exact Or.inr ⟨y, hyS, hwy⟩
    · rintro (⟨j, y, hj, hwy⟩ | ⟨y, hyS, hwy⟩)
      · exact ⟨y, by rw [hdecomp]; exact Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩), hwy⟩
      · exact ⟨y, by rw [hdecomp]; exact Or.inr hyS, hwy⟩
  have hle_sum : (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc a b} ≤
      ∑ j : Fin m, (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} := by
    rw [hpre_eq]
    calc (μH[1] : Measure ℂ) ((⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)}) ∪ {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)})
        ≤ (μH[1] : Measure ℂ) (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)}) +
          (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' (S : Set ℝ)} := measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)}) := by rw [hS_zero, add_zero]
      _ ≤ ∑ j : Fin m, (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} :=
          measure_biUnion_finset_le _ _
  have hcr_all : ∀ j : Fin m,
      (∀ θ : ℝ, AEMeasurable (fun h : ℝ => (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)) volume) ∧
      AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞))
        ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) ∧
      2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} =
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := fun j =>
    let h := hausdorffMeasure_and_crofton_Ioo_curve hn hQm hQd (hcd j) hα_inj.injOn
      (fun y hy => hα_deriv y (hsub_ab j hy)) (hα'_cont.mono (hsub_ab j)) (hreg j)
    ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  let ρ : ℝ := δ ^ (1 / (n : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hδ _
  let U : ℝ → Set ℝ := fun θ =>
    ⋃ z ∈ (Q - Polynomial.C v).roots.toFinset,
      Icc ((Complex.exp (-(θ : ℂ) * Complex.I) * z).im - ρ)
          ((Complex.exp (-(θ : ℂ) * Complex.I) * z).im + ρ)
  have hU_meas : ∀ θ : ℝ, MeasurableSet (U θ) := fun θ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hU_vol : ∀ θ : ℝ, (volume : Measure ℝ) (U θ) ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) := by
    intro θ
    calc (volume : Measure ℝ) (U θ)
        ≤ ∑ z ∈ (Q - Polynomial.C v).roots.toFinset,
            (volume : Measure ℝ) (Icc ((Complex.exp (-(θ : ℂ) * Complex.I) * z).im - ρ)
              ((Complex.exp (-(θ : ℂ) * Complex.I) * z).im + ρ)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _z ∈ (Q - Polynomial.C v).roots.toFinset, ENNReal.ofReal (2 * ρ) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = ((Q - Polynomial.C v).roots.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * ρ) := by
          gcongr
          have hcard : (Q - Polynomial.C v).roots.toFinset.card ≤ n := by
            calc (Q - Polynomial.C v).roots.toFinset.card
                ≤ (Q - Polynomial.C v).roots.card := Multiset.toFinset_card_le _
              _ ≤ (Q - Polynomial.C v).natDegree := Polynomial.card_roots' _
              _ = n := by rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, hQd]
          exact_mod_cast hcard
  have hfiber_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)),
      ∀ h : ℝ,
        (∑ j : Fin m, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)) ≤
        (U θ).indicator (fun _ => ((2 * n : ℕ) : ℝ≥0∞)) h := by
    have hcard_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)),
        ∀ h : ℝ, ({w : ℂ | Q.eval w ∈ α '' Icc a b ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard ≤ (2 * n : ℕ) := by
      rcases hcurve with ⟨T, hT⟩ | hre0
      · filter_upwards with θ h
        refine le_trans (Set.encard_le_encard ?_) (poly_line_circle_roots_card_le hn hQm hQd (T := T) θ h)
        rintro w ⟨⟨y, hy, hwy⟩, him⟩
        exact ⟨by rw [← hwy]; exact hT y hy, him⟩
      · filter_upwards [cos_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hcos h
        refine le_trans (Set.encard_le_encard ?_) (poly_line_re_roots_card_le hn hQm hQd hcos h)
        rintro w ⟨⟨y, hy, hwy⟩, him⟩
        exact ⟨by rw [← hwy]; exact hre0 y hy, him⟩
    filter_upwards [hcard_ae] with θ hcard h
    have hdisj_w : Set.Pairwise ((Finset.univ : Finset (Fin m)) : Set (Fin m)) (fun i j =>
        Disjoint
          {w : ℂ | Q.eval w ∈ α '' Ioo (c i) (d i) ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}) := by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      rintro w ⟨⟨y₁, hy₁, h₁⟩, _⟩ ⟨⟨y₂, hy₂, h₂⟩, _⟩
      have heq : y₁ = y₂ := hα_inj (h₁.trans h₂.symm)
      subst heq
      exact Set.disjoint_left.mp (hdisj_Ioo hij) hy₁ hy₂
    rw [← coe_finset_sum_enat, ← encard_biUnion_finset _ _ hdisj_w]
    by_cases hh : h ∈ U θ
    · rw [Set.indicator_of_mem hh]
      have hle_nat : (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard ≤ (2 * n : ℕ) := by
        refine le_trans (Set.encard_le_encard ?_) (hcard h)
        intro w hw
        simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, mem_image] at hw ⊢
        obtain ⟨j, ⟨y, hy, hwy⟩, him⟩ := hw
        exact ⟨⟨y, Ioo_subset_Icc_self (hsub_ab j hy), hwy⟩, him⟩
      exact_mod_cast hle_nat
    · rw [Set.indicator_of_notMem hh]
      suffices hemp : (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}) = ∅ by
        rw [hemp, Set.encard_empty]; simp
      rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, mem_image] at hw
      obtain ⟨j, ⟨y, hy, hwy⟩, him⟩ := hw
      have hyIcc : y ∈ Icc a b := Ioo_subset_Icc_self (hsub_ab j hy)
      have hclose : ‖Q.eval w - v‖ ≤ δ := by rw [← hwy]; exact hball y hyIcc
      obtain ⟨z, hz, hwz⟩ := exists_root_close_of_eval_sub_le (by omega) hQm hQd v hδ hclose
      apply hh
      refine Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩
      have hdiff : |h - (Complex.exp (-(θ : ℂ) * Complex.I) * z).im| ≤ ρ := by
        rw [← him, ← Complex.sub_im, ← mul_sub]
        calc |(Complex.exp (-(θ : ℂ) * Complex.I) * (w - z)).im|
            ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * (w - z)‖ := Complex.abs_im_le_norm _
          _ = ‖w - z‖ := by
              rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul]
          _ ≤ ρ := hwz
      exact ⟨by linarith [(abs_le.mp hdiff).1], by linarith [(abs_le.mp hdiff).2]⟩
  have h2le : 2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc a b} ≤
      ENNReal.ofReal (4 * Real.pi * (n : ℝ) ^ 2 * ρ) := by
    calc 2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc a b}
        ≤ 2 * ∑ j : Fin m, (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} := by
          gcongr
      _ = ∑ j : Fin m, 2 * (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j)} := by
          rw [Finset.mul_sum]
      _ = ∑ j : Fin m, ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
              (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
          exact Finset.sum_congr rfl fun j _ => (hcr_all j).2.2
      _ = ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ∑ j : Fin m, ∫⁻ h : ℝ, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
              (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
          rw [← lintegral_finsetSum' _ fun j _ => (hcr_all j).2.1]
      _ = ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            ∫⁻ h : ℝ, ∑ j : Fin m, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
              (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞) := by
          refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
          rw [← lintegral_finsetSum' _ fun j _ => (hcr_all j).1 θ]
      _ ≤ ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
            (((2 * n : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (2 * ρ))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfiber_ae] with θ hθ
          calc ∫⁻ h : ℝ, ∑ j : Fin m, (({w : ℂ | Q.eval w ∈ α '' Ioo (c j) (d j) ∧
                (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = h}).encard : ℝ≥0∞)
              ≤ ∫⁻ h : ℝ, (U θ).indicator (fun _ => ((2 * n : ℕ) : ℝ≥0∞)) h :=
                lintegral_mono hθ
            _ = ((2 * n : ℕ) : ℝ≥0∞) * (volume : Measure ℝ) (U θ) := by
                rw [lintegral_indicator (hU_meas θ), setLIntegral_const]
            _ ≤ ((2 * n : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (2 * ρ)) := by
                gcongr; exact hU_vol θ
      _ = ENNReal.ofReal (4 * Real.pi * (n : ℝ) ^ 2 * ρ) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
          have h1 : ((2 * n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (n : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          have h2 : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
          rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hhalf : ENNReal.ofReal (4 * Real.pi * (n : ℝ) ^ 2 * ρ) =
      2 * ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2 * ρ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [hhalf] at h2le
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp h2le

-- ============================================================================
-- Section 4: Convergence on a compact regular interval [a, b]
-- ============================================================================

private lemma poly_eval_uniform_converge {n : ℕ} (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hHd : H_t.natDegree = n)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in nhdsWithin 1 (Iio 1),
      (∀ z : ℂ, ‖z‖ ≤ M → ‖(H r).eval z - H_t.eval z‖ ≤ ε) ∧
      (∀ z : ℂ, ‖z‖ ≤ M → ‖(H r).derivative.eval z - H_t.derivative.eval z‖ ≤ ε) := by
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  have hsum1 : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range (n + 1),
      ‖(H r).coeff k - H_t.coeff k‖ * M ^ k) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ k ∈ Finset.range (n + 1), (0 : ℝ) * M ^ k := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hk : Tendsto (fun r => ‖(H r).coeff k - H_t.coeff k‖) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using ((hconv k).sub (tendsto_const_nhds (x := H_t.coeff k))).norm
    exact hk.mul tendsto_const_nhds
  have hsum2 : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range n,
      ((k + 1 : ℕ) : ℝ) * ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖ * M ^ k)
      (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (0 : ℝ) * M ^ k := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hk : Tendsto (fun r => ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖)
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using ((hconv (k + 1)).sub (tendsto_const_nhds (x := H_t.coeff (k + 1)))).norm
    exact (tendsto_const_nhds.mul hk).mul tendsto_const_nhds
  have hev1 : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ∑ k ∈ Finset.range (n + 1), ‖(H r).coeff k - H_t.coeff k‖ * M ^ k ≤ ε :=
    (hsum1.eventually (gt_mem_nhds hε)).mono fun r hr => hr.le
  have hev2 : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖ * M ^ k ≤ ε :=
    (hsum2.eventually (gt_mem_nhds hε)).mono fun r hr => hr.le
  filter_upwards [hmem_Ioo, hev1, hev2] with r hr h1 h2
  constructor
  · intro z hz
    have heq : (H r).eval z - H_t.eval z =
        ∑ k ∈ Finset.range (n + 1), ((H r).coeff k - H_t.coeff k) * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, (hH r hr).2, hHd,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    calc ‖∑ k ∈ Finset.range (n + 1), ((H r).coeff k - H_t.coeff k) * z ^ k‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖((H r).coeff k - H_t.coeff k) * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), ‖(H r).coeff k - H_t.coeff k‖ * M ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)
      _ ≤ ε := h1
  · intro z hz
    have hev_der : ∀ (Q : ℂ[X]), Q.natDegree = n →
        Q.derivative.eval z = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k := by
      intro Q hQd
      by_cases hn0 : n = 0
      · subst hn0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQd, Polynomial.derivative_C]
        simp
      · rw [Polynomial.eval_eq_sum_range' (n := n)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.coeff_derivative]; push_cast; ring
        · calc Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le _
            _ = n - 1 := by rw [hQd]
            _ < n := by omega
    have heq : (H r).derivative.eval z - H_t.derivative.eval z =
        ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * ((H r).coeff (k + 1) - H_t.coeff (k + 1)) * z ^ k := by
      rw [hev_der (H r) (hH r hr).2, hev_der H_t hHd, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    calc ‖∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * ((H r).coeff (k + 1) - H_t.coeff (k + 1)) * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖((k + 1 : ℕ) : ℂ) * ((H r).coeff (k + 1) - H_t.coeff (k + 1)) * z ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖ * M ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
          have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ‖(H r).coeff (k + 1) - H_t.coeff (k + 1)‖ := by positivity
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) hnn
      _ ≤ ε := h2

private lemma poly_uniform_norm_bound {n : ℕ} (hn : 1 ≤ n) (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ M > 0, ∀ᶠ r in nhdsWithin 1 (Iio 1), ∀ z : ℂ, ‖(H r).eval z‖ ≤ B → ‖z‖ ≤ M := by
  let C : ℝ := (∑ k ∈ Finset.range n, ‖H_t.coeff k‖) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range n, ‖H_t.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨max 1 (B + C + 1), by positivity, ?_⟩
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  have hsum : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range n, ‖(H r).coeff k‖)
      (nhdsWithin 1 (Iio 1)) (nhds (∑ k ∈ Finset.range n, ‖H_t.coeff k‖)) :=
    tendsto_finsetSum _ fun k _ => (hconv k).norm
  have hsum_le : ∀ᶠ r in nhdsWithin 1 (Iio 1), ∑ k ∈ Finset.range n, ‖(H r).coeff k‖ ≤ C :=
    (hsum.eventually (gt_mem_nhds (show ∑ k ∈ Finset.range n, ‖H_t.coeff k‖ < C by linarith))).mono
      fun _ h => h.le
  filter_upwards [hmem_Ioo, hsum_le] with r hr hC z hz
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hgt.le
  have hzBC : B + C + 1 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hgt
  have heval : (H r).eval z = z ^ n + ∑ k ∈ Finset.range n, (H r).coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, (hH r hr).2, Finset.sum_range_succ, add_comm]
    have hlc : (H r).coeff n = 1 := by
      rw [← (hH r hr).2, Polynomial.coeff_natDegree, (hH r hr).1.leadingCoeff]
    rw [hlc, one_mul]
  have hsum_bd : ‖∑ k ∈ Finset.range n, (H r).coeff k * z ^ k‖ ≤ C * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, (H r).coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖(H r).coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖(H r).coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hk' : k ≤ n - 1 := by rw [Finset.mem_range] at hk; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hk') (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖(H r).coeff k‖) * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * ‖z‖ ^ (n - 1) := mul_le_mul_of_nonneg_right hC (pow_nonneg (norm_nonneg z) _)
  have hpow : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hpow1 : 1 ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have htri : ‖z‖ ^ n - ‖∑ k ∈ Finset.range n, (H r).coeff k * z ^ k‖ ≤ ‖(H r).eval z‖ := by
    rw [heval, ← norm_pow]
    have := norm_sub_norm_le (z ^ n) (-(∑ k ∈ Finset.range n, (H r).coeff k * z ^ k))
    simpa [sub_neg_eq_add, norm_neg] using this
  nlinarith

-- Uniform lower bound on ‖(H r)'(w)‖ along arcγ (1 - r^2) '' Icc a b
private lemma uniform_deriv_lower_bound {n : ℕ} (hn : 2 ≤ n) (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hHm : H_t.Monic) (hHd : H_t.natDegree = n)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {R a b : ℝ} (hR : 0 < R) (hab : a < b) (hsub : Icc a b ⊆ Ioo (-R) R)
    (hreg : ∀ y ∈ Icc a b, ∀ z : ℂ, H_t.eval z = (y : ℂ) * I → H_t.derivative.eval z ≠ 0) :
    ∃ c₀ > 0, ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ∀ y ∈ Icc a b, ∀ w : ℂ, (H r).eval w = arcγ (1 - r ^ 2) y →
        c₀ ≤ ‖(H r).derivative.eval w‖ := by
  let Lset : Set ℂ := (fun y : ℝ => (y : ℂ) * I) '' Icc a b
  have hL_comp : IsCompact Lset :=
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hL_closed : IsClosed Lset := hL_comp.isClosed
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := poly_norm_bound_of_eval_le hHm (by omega) R hR.le
  let K₀ : Set ℂ := {w : ℂ | H_t.eval w ∈ Lset}
  have hK₀_closed : IsClosed K₀ := hL_closed.preimage H_t.continuous
  have hK₀_sub : K₀ ⊆ Metric.closedBall (0 : ℂ) M₀ := by
    rintro w ⟨y, hy, hwy⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply hM₀ w
    rw [← hwy, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    exact (abs_le.mpr ⟨(hsub hy).1.le, (hsub hy).2.le⟩)
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : ℂ) M₀).of_isClosed_subset hK₀_closed hK₀_sub
  have hK₀_ne : K₀.Nonempty := by
    have hdeg : (H_t - Polynomial.C ((a : ℂ) * I)).degree ≠ 0 := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.degree_eq_natDegree (by
        intro h0; have : (H_t + Polynomial.C (-((a : ℂ) * I))).natDegree = n := by
          rw [Polynomial.natDegree_add_C, hHd]
        rw [h0, Polynomial.natDegree_zero] at this; omega)]
      rw [Polynomial.natDegree_add_C, hHd]
      exact_mod_cast (show n ≠ 0 by omega)
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root (H_t - Polynomial.C ((a : ℂ) * I)) hdeg
    refine ⟨w₀, a, left_mem_Icc.mpr hab.le, ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hw₀
    exact hw₀.symm
  obtain ⟨w₁, hw₁K, hw₁min⟩ := hK₀_comp.exists_isMinOn hK₀_ne
    (H_t.derivative.continuous.norm.continuousOn)
  set c₁ : ℝ := ‖H_t.derivative.eval w₁‖
  have hc₁_pos : 0 < c₁ := by
    rcases hw₁K with ⟨y, hy, hwy⟩
    exact norm_pos_iff.mpr (hreg y hy w₁ hwy.symm)
  obtain ⟨M, hM_pos, hM_ev⟩ := poly_uniform_norm_bound (by omega : 1 ≤ n) H_t H hH hconv
    (show (0 : ℝ) ≤ R + 1 by linarith)
  let K_bad : Set ℂ := Metric.closedBall (0 : ℂ) M ∩ {w : ℂ | ‖H_t.derivative.eval w‖ ≤ 3 * c₁ / 4}
  have hK_bad_comp : IsCompact K_bad :=
    (isCompact_closedBall (0 : ℂ) M).inter_right
      (isClosed_le H_t.derivative.continuous.norm continuous_const)
  have hδ₀_exists : ∃ δ₀ > 0, ∀ w ∈ K_bad, ∀ y ∈ Icc a b, δ₀ ≤ ‖H_t.eval w - (y : ℂ) * I‖ := by
    by_cases hne : K_bad.Nonempty
    · have hcont : ContinuousOn (fun w : ℂ => Metric.infDist (H_t.eval w) Lset) K_bad :=
        ((Metric.continuous_infDist_pt Lset).comp H_t.continuous).continuousOn
      obtain ⟨w₂, hw₂, hw₂min⟩ := hK_bad_comp.exists_isMinOn hne hcont
      have hpos : 0 < Metric.infDist (H_t.eval w₂) Lset := by
        have hL_ne : Lset.Nonempty := ⟨(a : ℂ) * I, a, left_mem_Icc.mpr hab.le, rfl⟩
        rw [← hL_closed.notMem_iff_infDist_pos hL_ne]
        intro hmem
        have : c₁ ≤ ‖H_t.derivative.eval w₂‖ := hw₁min hmem
        have : ‖H_t.derivative.eval w₂‖ ≤ 3 * c₁ / 4 := hw₂.2
        linarith
      refine ⟨Metric.infDist (H_t.eval w₂) Lset, hpos, fun w hw y hy => ?_⟩
      calc Metric.infDist (H_t.eval w₂) Lset ≤ Metric.infDist (H_t.eval w) Lset := hw₂min hw
        _ ≤ dist (H_t.eval w) ((y : ℂ) * I) := Metric.infDist_le_dist_of_mem ⟨y, hy, rfl⟩
        _ = ‖H_t.eval w - (y : ℂ) * I‖ := Complex.dist_eq _ _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hne] at hw; exact hw.elim⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hδ₀_exists
  have hτ_tend : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhds 1) (nhds (1 - 1 ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  have hτ_pos : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio (1 : ℝ)), 0 < 1 - r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    nlinarith [Set.mem_Iio.mp hr1, Set.mem_Ioi.mp hr0]
  have hτR_small : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      (1 - r ^ 2) * R < 1 ∧ (1 - r ^ 2) * R ^ 2 < min (δ₀ / 2) 1 := by
    have h1 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    have h2 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    exact (h1.eventually (gt_mem_nhds zero_lt_one)).and
      (h2.eventually (gt_mem_nhds (lt_min (half_pos hδ₀_pos) zero_lt_one)))
  have hunif := poly_eval_uniform_converge H_t H hHd hH hconv hM_pos.le
    (lt_min (half_pos hδ₀_pos) (show 0 < c₁ / 4 by linarith))
  refine ⟨c₁ / 2, half_pos hc₁_pos, ?_⟩
  filter_upwards [hM_ev, hτ_pos, hτR_small, hunif] with r hMr hτp hτs ⟨hu1, hu2⟩ y hy w hw
  have habs : |y| ≤ R := abs_le.mpr ⟨(hsub hy).1.le, (hsub hy).2.le⟩
  have hax := arcX_bounds hτp hτs.1 habs
  have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR] using habs)
  have hax_lt : arcX (1 - r ^ 2) y < min (δ₀ / 2) 1 := by
    calc arcX (1 - r ^ 2) y ≤ (1 - r ^ 2) * y ^ 2 := hax.2
      _ ≤ (1 - r ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hy_sq hτp.le
      _ < min (δ₀ / 2) 1 := hτs.2
  have hw_norm : ‖w‖ ≤ M := by
    apply hMr w
    rw [hw]
    have hnorm : ‖arcγ (1 - r ^ 2) y‖ ≤ ‖(arcX (1 - r ^ 2) y : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hax.1, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs] at hnorm
    have : arcX (1 - r ^ 2) y < 1 := lt_of_lt_of_le hax_lt (min_le_right _ _)
    linarith
  by_contra hlt
  push Not at hlt
  have hHt'_le : ‖H_t.derivative.eval w‖ ≤ 3 * c₁ / 4 := by
    have hdiff : ‖H_t.derivative.eval w - (H r).derivative.eval w‖ ≤ c₁ / 4 := by
      rw [norm_sub_rev]
      exact le_trans (hu2 w hw_norm) (min_le_right _ _)
    have htri' : ‖H_t.derivative.eval w‖ ≤ ‖H_t.derivative.eval w - (H r).derivative.eval w‖ +
        ‖(H r).derivative.eval w‖ := by
      simpa using norm_add_le (H_t.derivative.eval w - (H r).derivative.eval w) ((H r).derivative.eval w)
    linarith
  have hw_bad : w ∈ K_bad := ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw_norm, hHt'_le⟩
  have hge := hδ₀ w hw_bad y hy
  have hdiff1 : ‖H_t.eval w - (H r).eval w‖ ≤ δ₀ / 2 := by
    rw [norm_sub_rev]
    exact le_trans (hu1 w hw_norm) (min_le_left _ _)
  have hdiff2 : ‖(H r).eval w - (y : ℂ) * I‖ < δ₀ / 2 := by
    rw [hw, arcγ, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hax.1]
    exact lt_of_lt_of_le hax_lt (min_le_left _ _)
  have htri : ‖H_t.eval w - (y : ℂ) * I‖ ≤ ‖H_t.eval w - (H r).eval w‖ + ‖(H r).eval w - (y : ℂ) * I‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (H_t.eval w - (H r).eval w) ((H r).eval w - (y : ℂ) * I)
  linarith

-- Pointwise convergence of S_sum (H r) (arcγ (1 - r^2) y) → S_sum H_t (y * I) via Banach fixed point!
private lemma S_sum_tendsto_at_reg {n : ℕ} (hn : 2 ≤ n) (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hHd : H_t.natDegree = n)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {R y : ℝ} (hR : 0 < R) (hy : |y| ≤ R)
    (hreg : ∀ z : ℂ, H_t.eval z = (y : ℂ) * I → H_t.derivative.eval z ≠ 0) :
    Tendsto (fun r : ℝ => S_sum (H r) (arcγ (1 - r ^ 2) y))
      (nhdsWithin 1 (Iio 1)) (nhds (S_sum H_t ((y : ℂ) * I))) := by
  obtain ⟨z, hz_inj, hz_eval, hz_surj, hz_der⟩ := poly_regular_roots_equiv (by omega) hHd hreg
  have hz_der_ne : ∀ j : Fin n, H_t.derivative.eval (z j) ≠ 0 := fun j => hreg (z j) (hz_eval j)
  have hS_t : S_sum H_t ((y : ℂ) * I) = ∑ j : Fin n, ‖H_t.derivative.eval (z j)‖⁻¹ :=
    S_sum_eq_sum_branches (by omega) hHd z hz_inj hz_eval hz_surj
  have htrack : ∀ η > 0, ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ∃ w : Fin n → ℂ, (∀ j, ‖w j - z j‖ ≤ η) ∧
        Function.Injective w ∧
        (∀ j, (H r).eval (w j) = arcγ (1 - r ^ 2) y) ∧
        (∀ u, (H r).eval u = arcγ (1 - r ^ 2) y → ∃ j, w j = u) := by
    intro η hη
    have hsep : ∃ d > 0, ∀ i j : Fin n, i ≠ j → 2 * d < ‖z i - z j‖ := by
      have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → 2 * d < ‖z i - z j‖ := by
        intro i j
        by_cases h : i = j
        · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
        · refine ⟨‖z i - z j‖ / 3, by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr (hz_inj.ne h))],
            fun _ => by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (hz_inj.ne h))]⟩
      choose d hd_pos hd_lt using hpair
      have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne (fun p : Fin n × Fin n => d p.1 p.2), ?_, ?_⟩
      · show 0 < Finset.univ.inf' hne (fun p : Fin n × Fin n => d p.1 p.2)
        rw [Finset.lt_inf'_iff]; intro p _; exact hd_pos p.1 p.2
      · intro i j hij
        have hle := Finset.inf'_le (f := fun p : Fin n × Fin n => d p.1 p.2) (Finset.mem_univ (i, j))
        linarith [hd_lt i j hij]
    obtain ⟨d, hd_pos, hd_sep⟩ := hsep
    have hcont_j : ∀ j : Fin n, ∃ εj > 0, ∀ w ∈ Metric.closedBall (z j) εj,
        ‖H_t.derivative.eval w - H_t.derivative.eval (z j)‖ ≤ ‖H_t.derivative.eval (z j)‖ / 4 := by
      intro j
      have hc := Metric.continuousAt_iff.mp (H_t.derivative.continuous.continuousAt (x := z j))
        (‖H_t.derivative.eval (z j)‖ / 4) (by positivity [norm_pos_iff.mpr (hz_der_ne j)])
      obtain ⟨δ, hδ_pos, hδ⟩ := hc
      refine ⟨δ / 2, half_pos hδ_pos, fun w hw => ?_⟩
      have hw' : dist w (z j) < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith)
      exact (by simpa [Complex.dist_eq] using (hδ hw').le)
    choose εj hεj_pos hεj_le using hcont_j
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let ε₁ : ℝ := min (min η d) (Finset.univ.inf' hne_fin εj)
    have hε₁_pos : 0 < ε₁ := by
      refine lt_min (lt_min hη hd_pos) ?_
      rw [Finset.lt_inf'_iff]; intro j _; exact hεj_pos j
    have hε₁_le_η : ε₁ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    have hε₁_le_d : ε₁ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    have hε₁_le_j : ∀ j : Fin n, ε₁ ≤ εj j := fun j =>
      (min_le_right _ _).trans (Finset.inf'_le (f := εj) (Finset.mem_univ j))
    let c_min : ℝ := Finset.univ.inf' hne_fin (fun j => ‖H_t.derivative.eval (z j)‖)
    have hc_min_pos : 0 < c_min := by
      rw [Finset.lt_inf'_iff]; intro j _; exact norm_pos_iff.mpr (hz_der_ne j)
    let M : ℝ := (Finset.univ.sup' hne_fin (fun j => ‖z j‖)) + ε₁
    have hM_nn : 0 ≤ M := by
      have : 0 ≤ Finset.univ.sup' hne_fin (fun j => ‖z j‖) :=
        le_trans (norm_nonneg (z ⟨0, by omega⟩)) (Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ _))
      linarith
    have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
      exact ⟨hr0, hr1⟩
    have hτ_tend : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhds 1) (nhds (1 - 1 ^ 2)) :=
        (continuous_const.sub (continuous_pow 2)).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    have hτ_small : ∀ᶠ r in nhdsWithin 1 (Iio 1),
        0 < 1 - r ^ 2 ∧ (1 - r ^ 2) * R < 1 ∧ (1 - r ^ 2) * R ^ 2 < c_min * ε₁ / 4 := by
      have h1 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
        simpa using hτ_tend.mul tendsto_const_nhds
      have h2 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
        simpa using hτ_tend.mul tendsto_const_nhds
      filter_upwards [hmem_Ioo, h1.eventually (gt_mem_nhds zero_lt_one),
        h2.eventually (gt_mem_nhds (by positivity : 0 < c_min * ε₁ / 4))] with r hr h1' h2'
      exact ⟨by nlinarith [hr.1, hr.2], h1', h2'⟩
    have hunif := poly_eval_uniform_converge H_t H hHd hH hconv hM_nn
      (lt_min (show 0 < c_min / 4 by positivity) (show 0 < c_min * ε₁ / 4 by positivity))
    filter_upwards [hmem_Ioo, hτ_small, hunif] with r hr ⟨hτp, hτR, hτR2⟩ ⟨hu1, hu2⟩
    have hex_j : ∀ j : Fin n, ∃ wj ∈ Metric.closedBall (z j) ε₁,
        (H r).eval wj = arcγ (1 - r ^ 2) y := by
      intro j
      let a_inv : ℂ := (H_t.derivative.eval (z j))⁻¹
      let T : ℂ → ℂ := fun w => w - a_inv * ((H r).eval w - arcγ (1 - r ^ 2) y)
      have hcj : c_min ≤ ‖H_t.derivative.eval (z j)‖ :=
        Finset.inf'_le (f := fun j => ‖H_t.derivative.eval (z j)‖) (Finset.mem_univ j)
      have hnorm_a : ‖a_inv‖ = ‖H_t.derivative.eval (z j)‖⁻¹ := norm_inv _
      have hT_deriv : ∀ w : ℂ, HasDerivAt T (1 - a_inv * (H r).derivative.eval w) w := fun w =>
        (hasDerivAt_id w).sub (((poly_hasStrictDerivAt (H r) w).hasDerivAt.sub_const _).const_mul a_inv)
      have hT_deriv_bd : ∀ w ∈ Metric.closedBall (z j) ε₁, ‖deriv T w‖ ≤ (1 / 2 : ℝ) := by
        intro w hw
        rw [(hT_deriv w).deriv]
        have hwM : ‖w‖ ≤ M := by
          have h1 : ‖w - z j‖ ≤ ε₁ := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hw
          have h2 : ‖z j‖ ≤ Finset.univ.sup' hne_fin (fun j => ‖z j‖) :=
            Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ j)
          have h3 : ‖w‖ ≤ ‖w - z j‖ + ‖z j‖ := by simpa using norm_add_le (w - z j) (z j)
          linarith
        have hfac : 1 - a_inv * (H r).derivative.eval w =
            a_inv * (H_t.derivative.eval (z j) - (H r).derivative.eval w) := by
          dsimp [a_inv]; field_simp [hz_der_ne j]
        rw [hfac, norm_mul, hnorm_a]
        have hd1 : ‖H_t.derivative.eval (z j) - H_t.derivative.eval w‖ ≤ ‖H_t.derivative.eval (z j)‖ / 4 := by
          rw [norm_sub_rev]
          exact hεj_le j w (Metric.closedBall_subset_closedBall (hε₁_le_j j) hw)
        have hd2 : ‖H_t.derivative.eval w - (H r).derivative.eval w‖ ≤ ‖H_t.derivative.eval (z j)‖ / 4 := by
          rw [norm_sub_rev]
          exact le_trans (hu2 w hwM) (le_trans (min_le_left _ _) (by linarith))
        have hdtri : ‖H_t.derivative.eval (z j) - (H r).derivative.eval w‖ ≤
            ‖H_t.derivative.eval (z j)‖ / 2 := by
          have htri := norm_add_le (H_t.derivative.eval (z j) - H_t.derivative.eval w)
            (H_t.derivative.eval w - (H r).derivative.eval w)
          rw [sub_add_sub_cancel] at htri
          linarith
        have hpos_j : 0 < ‖H_t.derivative.eval (z j)‖ := norm_pos_iff.mpr (hz_der_ne j)
        calc ‖H_t.derivative.eval (z j)‖⁻¹ * ‖H_t.derivative.eval (z j) - (H r).derivative.eval w‖
            ≤ ‖H_t.derivative.eval (z j)‖⁻¹ * (‖H_t.derivative.eval (z j)‖ / 2) := by gcongr
          _ = 1 / 2 := by field_simp [hpos_j.ne']
      have hT_lip : ∀ w₁ ∈ Metric.closedBall (z j) ε₁, ∀ w₂ ∈ Metric.closedBall (z j) ε₁,
          ‖T w₁ - T w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
        intro w₁ hw₁ w₂ hw₂
        exact Convex.norm_image_sub_le_of_norm_deriv_le
          (fun w _ => (hT_deriv w).differentiableAt) hT_deriv_bd
          (convex_closedBall (z j) ε₁) hw₂ hw₁
      have hT_z0 : ‖T (z j) - z j‖ ≤ ε₁ / 2 := by
        have hsub_eq : T (z j) - z j = -(a_inv * ((H r).eval (z j) - arcγ (1 - r ^ 2) y)) := by
          dsimp [T]; ring
        rw [hsub_eq, norm_neg, norm_mul, hnorm_a]
        have hzM : ‖z j‖ ≤ M := by
          have := Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ j)
          linarith
        have hd1 : ‖(H r).eval (z j) - H_t.eval (z j)‖ ≤ c_min * ε₁ / 4 :=
          le_trans (hu1 (z j) hzM) (min_le_right _ _)
        have hd2 : ‖H_t.eval (z j) - arcγ (1 - r ^ 2) y‖ ≤ c_min * ε₁ / 4 := by
          rw [hz_eval j, arcγ, show (y : ℂ) * I - ((arcX (1 - r ^ 2) y : ℂ) + (y : ℂ) * I) =
            -(arcX (1 - r ^ 2) y : ℂ) by ring, norm_neg, Complex.norm_real]
          have hax := arcX_bounds hτp hτR hy
          rw [Real.norm_of_nonneg hax.1]
          have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR] using hy)
          calc arcX (1 - r ^ 2) y ≤ (1 - r ^ 2) * y ^ 2 := hax.2
            _ ≤ (1 - r ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hy_sq hτp.le
            _ ≤ c_min * ε₁ / 4 := hτR2.le
        have hdtri : ‖(H r).eval (z j) - arcγ (1 - r ^ 2) y‖ ≤ c_min * ε₁ / 2 := by
          have htri := norm_add_le ((H r).eval (z j) - H_t.eval (z j))
            (H_t.eval (z j) - arcγ (1 - r ^ 2) y)
          rw [sub_add_sub_cancel] at htri
          linarith
        have hpos_j : 0 < ‖H_t.derivative.eval (z j)‖ := norm_pos_iff.mpr (hz_der_ne j)
        calc ‖H_t.derivative.eval (z j)‖⁻¹ * ‖(H r).eval (z j) - arcγ (1 - r ^ 2) y‖
            ≤ ‖H_t.derivative.eval (z j)‖⁻¹ * (c_min * ε₁ / 2) := by gcongr
          _ ≤ ‖H_t.derivative.eval (z j)‖⁻¹ * (‖H_t.derivative.eval (z j)‖ * ε₁ / 2) := by gcongr
          _ = ε₁ / 2 := by field_simp [hpos_j.ne']
      have hmaps : MapsTo T (Metric.closedBall (z j) ε₁) (Metric.closedBall (z j) ε₁) := by
        intro w hw
        have hw' : ‖w - z j‖ ≤ ε₁ := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hw
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have h1 := hT_lip w hw (z j) (Metric.mem_closedBall_self hε₁_pos.le)
        have htri : ‖T w - z j‖ ≤ ‖T w - T (z j)‖ + ‖T (z j) - z j‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (T w - T (z j)) (T (z j) - z j)
        linarith
      have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T _ _) := by
        refine ⟨by norm_num, ?_⟩
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        simpa [Subtype.dist_eq, Complex.dist_eq] using hT_lip x.1 x.2 y.1 y.2
      obtain ⟨wj, hwj_mem, hwj_fix, -, -⟩ := hcontr.exists_fixedPoint'
        (Metric.isClosed_closedBall.isComplete) hmaps
        (Metric.mem_closedBall_self hε₁_pos.le) (edist_ne_top _ _)
      refine ⟨wj, hwj_mem, ?_⟩
      have hfix : wj - a_inv * ((H r).eval wj - arcγ (1 - r ^ 2) y) = wj := hwj_fix
      have h0 : a_inv * ((H r).eval wj - arcγ (1 - r ^ 2) y) = 0 := by
        linear_combination -hfix
      have ha_ne : a_inv ≠ 0 := inv_ne_zero (hz_der_ne j)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha_ne)
    choose w hw_mem hw_eval using hex_j
    have hw_inj : Function.Injective w := by
      intro i j hij
      by_contra hne
      have hi : ‖w i - z i‖ ≤ d := le_trans (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp (hw_mem i)) hε₁_le_d
      have hj : ‖w j - z j‖ ≤ d := le_trans (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp (hw_mem j)) hε₁_le_d
      have hsep_ij := hd_sep i j hne
      have htri : ‖z i - z j‖ ≤ ‖z i - w i‖ + ‖w j - z j‖ := by
        rw [← hij]
        simpa [sub_add_sub_cancel] using norm_add_le (z i - w i) (w i - z j)
      rw [norm_sub_rev (z i) (w i)] at htri
      linarith
    have hw_surj : ∀ u : ℂ, (H r).eval u = arcγ (1 - r ^ 2) y → ∃ j, w j = u := by
      intro u hu
      have hPne : H r - Polynomial.C (arcγ (1 - r ^ 2) y) ≠ 0 := by
        intro h0
        have : (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).natDegree = n := by
          rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, (hH r hr).2]
        rw [h0, Polynomial.natDegree_zero] at this; omega
      have hsub_fin : Finset.univ.image w ⊆ (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.toFinset := by
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨j, _, rfl⟩ := hv
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_C, hw_eval j, sub_self]
      have hcard_le : (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.toFinset.card ≤ n := by
        calc (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.toFinset.card
            ≤ (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).natDegree := Polynomial.card_roots' _
          _ = n := by rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C, (hH r hr).2]
      have hcard_img : (Finset.univ.image w).card = n := by
        rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
      have heq_fin : Finset.univ.image w = (H r - Polynomial.C (arcγ (1 - r ^ 2) y)).roots.toFinset :=
        Finset.eq_of_subset_of_card_le hsub_fin (by omega)
      have hu_mem : u ∈ Finset.univ.image w := by
        rw [heq_fin, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_C, hu, sub_self]
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu_mem
      exact ⟨j, hj⟩
    refine ⟨w, fun j => le_trans (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp (hw_mem j)) hε₁_le_η,
      hw_inj, hw_eval, hw_surj⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hδ_j : ∀ j : Fin n, ∃ δj > 0, ∀ w : ℂ, ‖w - z j‖ ≤ δj →
      ∀ v : ℂ, ‖v - H_t.derivative.eval w‖ ≤ δj →
        |‖v‖⁻¹ - ‖H_t.derivative.eval (z j)‖⁻¹| < ε / (n : ℝ) := by
    intro j
    have hcont : ContinuousAt (fun v : ℂ => ‖v‖⁻¹) (H_t.derivative.eval (z j)) :=
      (continuous_norm.continuousAt.inv₀ (norm_pos_iff.mpr (hz_der_ne j)).ne')
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont (ε / (n : ℝ)) (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
      (H_t.derivative.continuous.continuousAt (x := z j)) (ρ / 2) (half_pos hρ_pos)
    refine ⟨min (δ₁ / 2) (ρ / 3), by positivity, fun w hw v hv => ?_⟩
    have hw' : dist w (z j) < δ₁ := by
      rw [Complex.dist_eq]; exact lt_of_le_of_lt (le_trans hw (min_le_left _ _)) (by linarith)
    have h1 : ‖H_t.derivative.eval w - H_t.derivative.eval (z j)‖ < ρ / 2 := by
      simpa [Complex.dist_eq] using hδ₁ hw'
    have h2 : ‖v - H_t.derivative.eval w‖ ≤ ρ / 3 := le_trans hv (min_le_right _ _)
    have hv_close : dist v (H_t.derivative.eval (z j)) < ρ := by
      rw [Complex.dist_eq]
      have htri := norm_add_le (v - H_t.derivative.eval w)
        (H_t.derivative.eval w - H_t.derivative.eval (z j))
      rw [sub_add_sub_cancel] at htri
      linarith
    simpa [Real.dist_eq] using hρ hv_close
  choose δj hδj_pos hδj using hδ_j
  let δ : ℝ := Finset.univ.inf' hne_fin δj
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro j _; exact hδj_pos j
  let M : ℝ := (Finset.univ.sup' hne_fin (fun j => ‖z j‖)) + δ
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ Finset.univ.sup' hne_fin (fun j => ‖z j‖) :=
      le_trans (norm_nonneg (z ⟨0, by omega⟩)) (Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ _))
    linarith
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  filter_upwards [hmem_Ioo, htrack δ hδ_pos, poly_eval_uniform_converge H_t H hHd hH hconv hM_nn hδ_pos]
    with r hr ⟨w, hw_close, hw_inj, hw_eval, hw_surj⟩ ⟨_, hu2⟩
  have hSr : S_sum (H r) (arcγ (1 - r ^ 2) y) = ∑ j : Fin n, ‖(H r).derivative.eval (w j)‖⁻¹ :=
    S_sum_eq_sum_branches (by omega) (hH r hr).2 w hw_inj hw_eval hw_surj
  rw [Real.dist_eq, hSr, hS_t, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin n, (‖(H r).derivative.eval (w j)‖⁻¹ - ‖H_t.derivative.eval (z j)‖⁻¹)|
      ≤ ∑ j : Fin n, |‖(H r).derivative.eval (w j)‖⁻¹ - ‖H_t.derivative.eval (z j)‖⁻¹| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _j : Fin n, (ε / (n : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty hne_fin fun j _ => ?_
        have hδle : δ ≤ δj j := Finset.inf'_le (f := δj) (Finset.mem_univ j)
        have hwM : ‖w j‖ ≤ M := by
          have h1 : ‖z j‖ ≤ Finset.univ.sup' hne_fin (fun j => ‖z j‖) :=
            Finset.le_sup' (f := fun j => ‖z j‖) (Finset.mem_univ j)
          have h2 : ‖w j‖ ≤ ‖w j - z j‖ + ‖z j‖ := by simpa using norm_add_le (w j - z j) (z j)
          linarith [hw_close j]
        exact hδj j (w j) (le_trans (hw_close j) hδle) ((H r).derivative.eval (w j))
          (le_trans (hu2 (w j) hwM) hδle)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [show (n : ℝ) ≠ 0 by positivity]

-- Convergence of μH[1] on a single regular open interval Ioo a b (with Icc a b ⊆ Ioo (-R) R)
private lemma tendsto_regular_Ioo {n : ℕ} (hn : 2 ≤ n) (H_t : ℂ[X]) (H : ℝ → ℂ[X])
    (hHm : H_t.Monic) (hHd : H_t.natDegree = n)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n)
    (hconv : ∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k)))
    {R a b : ℝ} (hR : 0 < R) (hab : a < b) (hsub : Icc a b ⊆ Ioo (-R) R)
    (hreg : ∀ y ∈ Icc a b, ∀ z : ℂ, H_t.eval z = (y : ℂ) * I → H_t.derivative.eval z ≠ 0) :
    Tendsto (fun r : ℝ =>
        ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo a b}).toReal)
      (nhdsWithin 1 (Iio 1))
      (nhds ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo a b}).toReal) := by
  obtain ⟨c₀, hc₀_pos, hc₀_ev⟩ :=
    uniform_deriv_lower_bound hn H_t H hHm hHd hH hconv hR hab hsub hreg
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  have hτ_tend : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhds 1) (nhds (1 - 1 ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  have hτR_half : ∀ᶠ r in nhdsWithin 1 (Iio 1), 0 < 1 - r ^ 2 ∧ (1 - r ^ 2) * R < 1 / 2 := by
    have h1 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    filter_upwards [hmem_Ioo, h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr h1'
    exact ⟨by nlinarith [hr.1, hr.2], h1'⟩
  have hline_deriv : ∀ y ∈ Ioo a b, HasStrictDerivAt (fun t : ℝ => (t : ℂ) * I) I y := fun y _ =>
    hasStrictDerivAt_ofReal_mul_I y
  have hline_inj : Set.InjOn (fun t : ℝ => (t : ℂ) * I) (Ioo a b) := fun y₁ _ y₂ _ h => by
    have := congr_arg Complex.im h; simpa using this
  have hHt_eq := (hausdorffMeasure_and_crofton_Ioo_curve hn hHm hHd hab hline_inj hline_deriv
    continuousOn_const (fun y hy => hreg y (Ioo_subset_Icc_self hy))).1
  have hHt_int : ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo a b}).toReal =
      ∫ y in a..b, S_sum H_t ((y : ℂ) * I) := by
    rw [hHt_eq]
    simp only [Complex.norm_I, mul_one]
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hnn : ∀ y ∈ Ioo a b, 0 ≤ S_sum H_t ((y : ℂ) * I) := fun y _ =>
      Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
    obtain ⟨γt, hγtQ, hγt_d, hγt'_c, hγt_inj, hγt_surj⟩ :=
      exists_branches_on_Ioo_curve hn hHm hHd hab hline_deriv continuousOn_const
        (fun y hy => hreg y (Ioo_subset_Icc_self hy))
    have hSt_eq_on : Set.EqOn (fun y : ℝ => S_sum H_t ((y : ℂ) * I))
        (fun y : ℝ => ∑ j : Fin n, ‖I / H_t.derivative.eval (γt j y)‖) (Ioo a b) := by
      intro y hy
      dsimp only
      rw [S_sum_eq_sum_branches (by omega) hHd (fun j => γt j y) (hγt_inj y hy)
        (fun j => hγtQ j y hy) (hγt_surj y hy)]
      refine Finset.sum_congr rfl fun j _ => by simp [norm_div]
    have hSt_cont : ContinuousOn (fun y : ℝ => S_sum H_t ((y : ℂ) * I)) (Ioo a b) :=
      (continuousOn_finsetSum _ fun j _ => (hγt'_c j).norm).congr hSt_eq_on
    have hSt_fin : ∫⁻ y in Ioo a b, ENNReal.ofReal (S_sum H_t ((y : ℂ) * I)) ≠ ⊤ := by
      have hHt_eq1 : (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo a b} =
          ∫⁻ y in Ioo a b, ENNReal.ofReal (S_sum H_t ((y : ℂ) * I)) := by
        simpa [Complex.norm_I] using hHt_eq
      rw [← hHt_eq1]
      have hsub_Icc : {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo a b} ⊆
          {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc a b} :=
        fun w ⟨y, hy, hw⟩ => ⟨y, Ioo_subset_Icc_self hy, hw⟩
      have hbd := crofton_preimage_ball_le hn hHm hHd hab (fun y => by simp) hline_deriv
        continuousOn_const 0 hR (fun y hy => by
          rw [sub_zero, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          exact abs_le.mpr ⟨(hsub hy).1.le, (hsub hy).2.le⟩) (Or.inr fun y _ => by simp)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub_Icc).trans hbd)
    have hint : IntegrableOn (fun y : ℝ => S_sum H_t ((y : ℂ) * I)) (Ioo a b) volume := by
      refine ⟨hSt_cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hSt_fin.lt_top
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with y hy
      rw [Real.enorm_eq_ofReal (hnn y hy)]
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn))
      hint.aestronglyMeasurable]
  let F : ℝ → ℝ → ℝ := fun r y => S_sum (H r) (arcγ (1 - r ^ 2) y) * ‖arcγ' (1 - r ^ 2) y‖
  have hHr_int : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo a b}).toReal =
        ∫ y in a..b, F r y ∧
      AEStronglyMeasurable (F r) (volume.restrict (uIoc a b)) ∧
      (∀ y ∈ Ioo a b, ‖F r y‖ ≤ (n : ℝ) * c₀⁻¹ * 2) := by
    filter_upwards [hmem_Ioo, hτR_half, hc₀_ev] with r hr ⟨hτp, hτR_h⟩ hc₀_r
    have hτR : (1 - r ^ 2) * R < 1 := by linarith
    have hreg_r : ∀ y ∈ Ioo a b, ∀ w : ℂ, (H r).eval w = arcγ (1 - r ^ 2) y →
        (H r).derivative.eval w ≠ 0 := by
      intro y hy w hw
      have hge := hc₀_r y (Ioo_subset_Icc_self hy) w hw
      exact norm_pos_iff.mp (lt_of_lt_of_le hc₀_pos hge)
    have hderiv_r : ∀ y ∈ Ioo a b, HasStrictDerivAt (arcγ (1 - r ^ 2)) (arcγ' (1 - r ^ 2) y) y :=
      fun y hy => arcγ_hasStrictDerivAt hτp hτR
        (abs_le.mpr ⟨(hsub (Ioo_subset_Icc_self hy)).1.le, (hsub (Ioo_subset_Icc_self hy)).2.le⟩)
    have hcont'_r : ContinuousOn (arcγ' (1 - r ^ 2)) (Ioo a b) :=
      (arcγ'_continuousOn hτp hτR).mono (fun y hy =>
        ⟨(hsub (Ioo_subset_Icc_self hy)).1.le, (hsub (Ioo_subset_Icc_self hy)).2.le⟩)
    have hμ_r := (hausdorffMeasure_and_crofton_Ioo_curve hn (hH r hr).1 (hH r hr).2 hab
      (arcγ_injective (1 - r ^ 2)).injOn hderiv_r hcont'_r hreg_r).1
    obtain ⟨γr, hγrQ, hγr_d, hγr'_c, hγr_inj, hγr_surj⟩ :=
      exists_branches_on_Ioo_curve hn (hH r hr).1 (hH r hr).2 hab hderiv_r hcont'_r hreg_r
    have hFr_eq_on : Set.EqOn (F r)
        (fun y => ∑ j : Fin n, ‖arcγ' (1 - r ^ 2) y / (H r).derivative.eval (γr j y)‖) (Ioo a b) := by
      intro y hy
      dsimp [F]
      rw [S_sum_eq_sum_branches (by omega) (hH r hr).2 (fun j => γr j y) (hγr_inj y hy)
        (fun j => hγrQ j y hy) (hγr_surj y hy), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [norm_div, div_eq_inv_mul, mul_comm]
    have hFr_cont : ContinuousOn (F r) (Ioo a b) :=
      (continuousOn_finsetSum _ fun j _ => (hγr'_c j).norm).congr hFr_eq_on
    have hFr_nn : ∀ y ∈ Ioo a b, 0 ≤ F r y := fun y _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
    have hFr_bd : ∀ y ∈ Ioo a b, ‖F r y‖ ≤ (n : ℝ) * c₀⁻¹ * 2 := by
      intro y hy
      rw [Real.norm_of_nonneg (hFr_nn y hy)]
      have habs : |y| ≤ R := abs_le.mpr ⟨(hsub (Ioo_subset_Icc_self hy)).1.le, (hsub (Ioo_subset_Icc_self hy)).2.le⟩
      have hS_bd : S_sum (H r) (arcγ (1 - r ^ 2) y) ≤ (n : ℝ) * c₀⁻¹ := by
        rw [S_sum_eq_sum_branches (by omega) (hH r hr).2 (fun j => γr j y) (hγr_inj y hy)
          (fun j => hγrQ j y hy) (hγr_surj y hy)]
        calc ∑ j : Fin n, ‖(H r).derivative.eval (γr j y)‖⁻¹
            ≤ ∑ _j : Fin n, c₀⁻¹ := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact inv_anti₀ hc₀_pos (hc₀_r y (Ioo_subset_Icc_self hy) (γr j y) (hγrQ j y hy))
          _ = (n : ℝ) * c₀⁻¹ := by simp
      have hγ'_bd : ‖arcγ' (1 - r ^ 2) y‖ ≤ 2 := by
        rw [arcγ'_norm hτp hτR habs]
        have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR] using habs)
        have h1 : (1 - r ^ 2) ^ 2 * y ^ 2 ≤ 1 / 4 := by
          have : (1 - r ^ 2) ^ 2 * R ^ 2 < 1 / 4 := by nlinarith [mul_pos hτp hR]
          nlinarith [sq_nonneg (1 - r ^ 2)]
        have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (1 - r ^ 2) ^ 2 * y ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]
          linarith
        calc (Real.sqrt (1 - (1 - r ^ 2) ^ 2 * y ^ 2))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
              inv_anti₀ (by norm_num) hsq_ge
          _ = 2 := by norm_num
      dsimp [F]
      exact mul_le_mul hS_bd hγ'_bd (norm_nonneg _) (by positivity)
    have hFr_meas_Ioo : AEStronglyMeasurable (F r) (volume.restrict (Ioo a b)) :=
      hFr_cont.aestronglyMeasurable measurableSet_Ioo
    have hFr_meas_uIoc : AEStronglyMeasurable (F r) (volume.restrict (uIoc a b)) := by
      rw [Set.uIoc_of_le hab.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      exact hFr_meas_Ioo
    have hEq_int : ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo a b}).toReal =
        ∫ y in a..b, F r y := by
      rw [hμ_r, intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hFr_nn)) hFr_meas_Ioo]
    exact ⟨hEq_int, hFr_meas_uIoc, hFr_bd⟩
  have hpt : ∀ y ∈ Ioo a b, Tendsto (fun r => F r y) (nhdsWithin 1 (Iio 1)) (nhds (S_sum H_t ((y : ℂ) * I))) := by
    intro y hy
    have habs : |y| ≤ R := abs_le.mpr ⟨(hsub (Ioo_subset_Icc_self hy)).1.le, (hsub (Ioo_subset_Icc_self hy)).2.le⟩
    have hS_lim := S_sum_tendsto_at_reg hn H_t H hHd hH hconv hR habs (hreg y (Ioo_subset_Icc_self hy))
    have hγ'_lim : Tendsto (fun r : ℝ => ‖arcγ' (1 - r ^ 2) y‖) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
      have hev : (fun r : ℝ => ‖arcγ' (1 - r ^ 2) y‖) =ᶠ[nhdsWithin 1 (Iio 1)]
          (fun r : ℝ => (Real.sqrt (1 - (1 - r ^ 2) ^ 2 * y ^ 2))⁻¹) := by
        filter_upwards [hτR_half] with r ⟨hτp, hτR_h⟩
        exact arcγ'_norm hτp (by linarith) habs
      refine Tendsto.congr' hev.symm ?_
      have hc : Tendsto (fun r : ℝ => (Real.sqrt (1 - (1 - r ^ 2) ^ 2 * y ^ 2))⁻¹)
          (nhds 1) (nhds ((Real.sqrt (1 - (1 - (1 : ℝ) ^ 2) ^ 2 * y ^ 2))⁻¹)) := by
        refine ((ContinuousAt.sqrt ?_).inv₀ ?_)
        · exact continuousAt_const.sub (((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2).mul continuousAt_const)
        · norm_num
      simpa using hc.mono_left nhdsWithin_le_nhds
    simpa [F] using hS_lim.mul hγ'_lim
  have hdct : Tendsto (fun r => ∫ y in a..b, F r y) (nhdsWithin 1 (Iio 1))
      (nhds (∫ y in a..b, S_sum H_t ((y : ℂ) * I))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (n : ℝ) * c₀⁻¹ * 2) ?_ ?_ intervalIntegrable_const ?_
    · exact hHr_int.mono fun r hr => hr.2.1
    · filter_upwards [hHr_int] with r hr
      have hne_b : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [hne_b] with y hyb hyI
      rw [Set.uIoc_of_le hab.le] at hyI
      exact hr.2.2 y ⟨hyI.1, lt_of_le_of_ne hyI.2 hyb⟩
    · have hne_b : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [hne_b] with y hyb hyI
      rw [Set.uIoc_of_le hab.le] at hyI
      exact hpt y ⟨hyI.1, lt_of_le_of_ne hyI.2 hyb⟩
  rw [hHt_int]
  exact hdct.congr' (hHr_int.mono fun r hr => hr.1.symm)

-- ============================================================================
-- Section 5: Assemble main_H1
-- ============================================================================

theorem main_H1 :
    ∀ n : ℕ, 2 ≤ n → ∀ (H_t : ℂ[X]) (H : ℝ → ℂ[X]),
      H_t.Monic → H_t.natDegree = n →
      (∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n) →
      (∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k))) →
      ∀ R : ℝ, 0 < R →
        (∀ᶠ r in nhdsWithin 1 (Iio 1),
          μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
            ‖(H r).eval w‖ ≤ R} ≠ ⊤) ∧
        Tendsto (fun r : ℝ =>
          (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
            ‖(H r).eval w‖ ≤ R}).toReal)
          (nhdsWithin 1 (Iio 1))
          (nhds (μH[1] {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R}).toReal) := by
  intro n hn H_t H hHm hHd hH hconv R hR
  have hmem_Ioo : ∀ᶠ r in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with r hr1 hr0
    exact ⟨hr0, hr1⟩
  have hτ_tend : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhds 1) (nhds (1 - 1 ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  have hτR_lt : ∀ᶠ r in nhdsWithin 1 (Iio 1), 0 < 1 - r ^ 2 ∧ (1 - r ^ 2) * R < 1 := by
    have h1 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    filter_upwards [hmem_Ioo, h1.eventually (gt_mem_nhds zero_lt_one)] with r hr h1'
    exact ⟨by nlinarith [hr.1, hr.2], h1'⟩
  have hfin_Er : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      (μH[1] : Measure ℂ) {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        ‖(H r).eval w‖ ≤ R} ≠ ⊤ := by
    filter_upwards [hmem_Ioo, hτR_lt] with r hr ⟨hτp, hτR⟩
    have hR_pos := (arcR_pos_le hτp hR hτR).1
    have hR_le := (arcR_pos_le hτp hR hτR).2
    have hset : {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
          ‖(H r).eval w‖ ≤ R} =
        {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Icc (-arcR (1 - r ^ 2) R) (arcR (1 - r ^ 2) R)} := by
      ext w
      have hiff := mem_clipped_circle_iff hτp hR hτR ((H r).eval w)
      simpa [Complex.ofReal_inv] using hiff
    rw [hset]
    have hbd := crofton_preimage_ball_le hn (hH r hr).1 (hH r hr).2 (by linarith : -arcR (1 - r ^ 2) R < arcR (1 - r ^ 2) R)
      (arcγ_im (1 - r ^ 2))
      (fun y hy => arcγ_hasStrictDerivAt hτp hτR (le_trans (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) hR_le))
      ((arcγ'_continuousOn hτp hτR).mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      0 hR
      (fun y hy => by
        rw [sub_zero]
        exact ((mem_clipped_circle_iff hτp hR hτR (arcγ (1 - r ^ 2) y)).mpr ⟨y, hy, rfl⟩).2)
      (Or.inl ⟨(1 - r ^ 2)⁻¹, fun y hy => by
        simpa [Complex.ofReal_inv] using
          ((mem_clipped_circle_iff hτp hR hτR (arcγ (1 - r ^ 2) y)).mpr ⟨y, hy, rfl⟩).1⟩)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd
  refine ⟨hfin_Er, ?_⟩
  let critIm : Finset ℝ :=
    (H_t.derivative.roots.toFinset.image (fun z => (H_t.eval z).im)).filter (fun y => -R < y ∧ y < R)
  let S_bad : Finset ℝ := insert (-R) (insert R critIm)
  let l : List ℝ := S_bad.sort (· ≤ ·)
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ S_bad := fun x => S_bad.mem_sort (· ≤ ·)
  have hS_sub : ∀ x ∈ S_bad, x ∈ Icc (-R) R := by
    intro x hx
    simp only [S_bad, Finset.mem_insert, critIm, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  have hnegR_S : -R ∈ S_bad := Finset.mem_insert_self _ _
  have hR_S : R ∈ S_bad := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hlen_ge2 : 2 ≤ l.length := by
    rw [S_bad.length_sort (· ≤ ·)]
    have hsub : ({-R, R} : Finset ℝ) ⊆ S_bad := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [hnegR_S, hR_S]
    have h2 : ({-R, R} : Finset ℝ).card = 2 := Finset.card_pair (by linarith)
    exact h2 ▸ Finset.card_le_card hsub
  have hget_le : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i] ≤ l[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (S_bad.pairwise_sort (· ≤ ·)) _ _ hi hj hlt
  have hget_lt : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
    fun hi hj hij => lt_of_le_of_ne (hget_le hi hj hij.le)
      (List.pairwise_iff_getElem.mp (S_bad.sort_nodup (· ≤ ·)) _ _ hi hj hij)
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
  have hm_pos : 0 < m := by omega
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let gap : ℝ := Finset.univ.inf' hne_m (fun k : Fin m => l[k.1 + 1]'(by omega) - l[k.1]'(by omega))
  have hgap_pos : 0 < gap := by
    rw [Finset.lt_inf'_iff]; intro k _
    exact sub_pos.mpr (hget_lt (by omega) (by omega) (Nat.lt_succ_self k.1))
  have hgap_le : ∀ k : Fin m, gap ≤ l[k.1 + 1]'(by omega) - l[k.1]'(by omega) := fun k =>
    Finset.inf'_le (f := fun k : Fin m => l[k.1 + 1]'(by omega) - l[k.1]'(by omega)) (Finset.mem_univ k)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_err : ℝ := (l.length : ℝ) * (2 * Real.pi * (n : ℝ) ^ 2)
  have hC_pos : 0 < C_err := by positivity
  let η : ℝ := min (gap / 3) (((ε / (8 * C_err)) ^ n) / 3)
  have hη_pos : 0 < η := by positivity
  have hη_gap : 3 * η ≤ gap := by linarith [min_le_left (gap / 3) (((ε / (8 * C_err)) ^ n) / 3)]
  have hη_err : C_err * (3 * η) ^ (1 / (n : ℝ)) ≤ ε / 8 := by
    have h1 : 3 * η ≤ (ε / (8 * C_err)) ^ n := by
      linarith [min_le_right (gap / 3) (((ε / (8 * C_err)) ^ n) / 3)]
    have h2 : (3 * η) ^ (1 / (n : ℝ)) ≤ ((ε / (8 * C_err)) ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : ((ε / (8 * C_err)) ^ n) ^ (1 / (n : ℝ)) = ε / (8 * C_err) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [h3] at h2
    calc C_err * (3 * η) ^ (1 / (n : ℝ)) ≤ C_err * (ε / (8 * C_err)) :=
          mul_le_mul_of_nonneg_left h2 hC_pos.le
      _ = ε / 8 := by field_simp [hC_pos.ne']
  let aG : Fin m → ℝ := fun k => l[k.1]'(by omega) + η
  let bG : Fin m → ℝ := fun k => l[k.1 + 1]'(by omega) - η
  have hG_lt : ∀ k : Fin m, aG k < bG k := fun k => by
    dsimp [aG, bG]; linarith [hgap_le k]
  have hG_sub : ∀ k : Fin m, Icc (aG k) (bG k) ⊆ Ioo (-R) R := by
    intro k y hy
    have h1 : -R ≤ l[k.1]'(by omega) := by
      calc -R = l[0]'(by omega) := hl0.symm
        _ ≤ l[k.1]'(by omega) := hget_le (by omega) (by omega) (Nat.zero_le _)
    have h2 : l[k.1 + 1]'(by omega) ≤ R := by
      calc l[k.1 + 1]'(by omega) ≤ l[l.length - 1]'(by omega) := hget_le (by omega) (by omega) (by omega)
        _ = R := hllast
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hG_reg : ∀ k : Fin m, ∀ y ∈ Icc (aG k) (bG k), ∀ z : ℂ,
      H_t.eval z = (y : ℂ) * I → H_t.derivative.eval z ≠ 0 := by
    intro k y hy z hz hdz
    have hHt'ne : H_t.derivative ≠ 0 := poly_derivative_ne_zero hn hHm hHd
    have hyS : y ∈ S_bad := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      simp only [critIm, Finset.mem_filter, Finset.mem_image, Multiset.mem_toFinset,
        Polynomial.mem_roots hHt'ne, Polynomial.IsRoot]
      refine ⟨⟨z, hdz, ?_⟩, hG_sub k hy⟩
      rw [hz]; simp
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hmem_l y).mpr hyS)
    rcases le_or_gt j k.1 with hle | hgt
    · have : l[j] ≤ l[k.1]'(by omega) := hget_le hj (by omega) hle
      linarith [hy.1]
    · have : l[k.1 + 1]'(by omega) ≤ l[j] := hget_le (by omega) hj (by omega)
      linarith [hy.2]
  have hG_disj : Pairwise (fun i j : Fin m => Disjoint (Ioo (aG i) (bG i)) (Ioo (aG j) (bG j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : l[i.1 + 1]'(by omega) ≤ l[j.1]'(by omega) := hget_le (by omega) (by omega) (by omega)
      linarith [hyi.2, hyj.1]
    · have : l[j.1 + 1]'(by omega) ≤ l[i.1]'(by omega) := hget_le (by omega) (by omega) (by omega)
      linarith [hyj.2, hyi.1]
  have hη_le_R : 3 * η ≤ 2 * R := by
    have h01 := hgap_le ⟨0, hm_pos⟩
    have hl1_le : l[1]'(by omega) ≤ R := by
      calc l[1]'(by omega) ≤ l[l.length - 1]'(by omega) := hget_le (by omega) (by omega) (by omega)
        _ = R := hllast
    linarith [hη_gap, hl0]
  have hpart_L : ∀ L : ℝ, R - η < L → L ≤ R →
      let BL : Fin l.length → Set ℝ := fun j =>
        Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η))
      (∀ j : Fin l.length, max (-L) (l[j.1]'j.2 - η) < min L (l[j.1]'j.2 + η)) ∧
      Icc (-L) L = (⋃ k : Fin m, Ioo (aG k) (bG k)) ∪ (⋃ j : Fin l.length, BL j) ∧
      Disjoint (⋃ k : Fin m, Ioo (aG k) (bG k)) (⋃ j : Fin l.length, BL j) := by
    intro L hL_gt hL_le
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hlj_lo : -R ≤ l[j.1]'j.2 := by
        calc -R = l[0]'(by omega) := hl0.symm
          _ ≤ l[j.1]'j.2 := hget_le (by omega) j.2 (Nat.zero_le _)
      have hlj_hi : l[j.1]'j.2 ≤ R := by
        calc l[j.1]'j.2 ≤ l[l.length - 1]'(by omega) := hget_le j.2 (by omega) (by omega)
          _ = R := hllast
      simp only [max_lt_iff, lt_min_iff]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · ext y
      simp only [mem_union, mem_iUnion]
      constructor
      · intro hy
        by_cases hex : ∃ j : Fin l.length, |y - l[j.1]'j.2| ≤ η
        · obtain ⟨j, hj⟩ := hex
          right; refine ⟨j, ?_, ?_⟩
          · exact max_le hy.1 (by linarith [(abs_le.mp hj).1])
          · exact le_min hy.2 (by linarith [(abs_le.mp hj).2])
        · push Not at hex
          left
          have hy_lt : y < l[l.length - 1]'(by omega) := by
            rw [hllast]
            have hlast := hex ⟨l.length - 1, by omega⟩
            rw [hllast] at hlast
            rcases lt_or_ge y R with h | h
            · exact h
            · have hyR : y = R := by linarith [hy.2]
              rw [hyR, sub_self, abs_zero] at hlast
              linarith
          have hhex : ∃ k : ℕ, ∃ hk : k < l.length, y < l[k]'hk := ⟨l.length - 1, by omega, hy_lt⟩
          classical
          let k := Nat.find hhex
          obtain ⟨hk_lt, hy_lt_k⟩ := Nat.find_spec hhex
          have hk_pos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            have h0' := hex ⟨0, by omega⟩
            have heq0 : l[k]'hk_lt = l[0]'(by omega) := by congr 1
            rw [heq0, hl0] at hy_lt_k
            rw [hl0] at h0'
            have : |y - (-R)| ≤ η := by
              rw [abs_le]; constructor <;> linarith [hy.1]
            linarith
          have hk_pred : l[k - 1]'(by omega) ≤ y := by
            by_contra hgt; push Not at hgt
            exact Nat.find_min hhex (m := k - 1) (by omega) ⟨by omega, hgt⟩
          have h1 := hex ⟨k - 1, by omega⟩
          have h2 := hex ⟨k, hk_lt⟩
          refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
          · dsimp [aG]
            have : η < y - l[k - 1]'(by omega) := by
              rwa [abs_of_nonneg (sub_nonneg.mpr hk_pred)] at h1
            linarith
          · dsimp [bG]
            have h2' : η < l[k]'hk_lt - y := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy_lt_k)] at h2
              exact h2
            have heq_lk : l[k - 1 + 1]'(by omega) = l[k]'hk_lt := by congr 1; omega
            linarith
      · rintro (⟨k, hy⟩ | ⟨j, hy⟩)
        · have h1 : -R ≤ l[k.1]'(by omega) := by
            calc -R = l[0]'(by omega) := hl0.symm
              _ ≤ l[k.1]'(by omega) := hget_le (by omega) (by omega) (Nat.zero_le _)
          have h2 : l[k.1 + 1]'(by omega) ≤ R := by
            calc l[k.1 + 1]'(by omega) ≤ l[l.length - 1]'(by omega) := hget_le (by omega) (by omega) (by omega)
              _ = R := hllast
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · exact ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
    · rw [Set.disjoint_left]
      intro y hyG hyB
      obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hyG
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyB
      have hyj1 : l[j.1]'j.2 - η ≤ y := le_trans (le_max_right _ _) hyj.1
      have hyj2 : y ≤ l[j.1]'j.2 + η := le_trans hyj.2 (min_le_right _ _)
      rcases le_or_gt j.1 k.1 with hle | hgt
      · have : l[j.1]'j.2 ≤ l[k.1]'(by omega) := hget_le j.2 (by omega) hle
        linarith [hyk.1]
      · have : l[k.1 + 1]'(by omega) ≤ l[j.1]'j.2 := hget_le (by omega) j.2 (by omega)
        linarith [hyk.2]
  have hsplit_meas : ∀ (Q : ℂ[X]) (α : ℝ → ℂ) (hα_cont : ContinuousOn α (Icc (-R) R))
      (hα_inj : Function.Injective α) (L : ℝ) (hL_gt : R - η < L) (hL_le : L ≤ R),
      let BL : Fin l.length → Set ℝ := fun j =>
        Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η))
      (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Icc (-L) L} =
        (∑ k : Fin m, (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' Ioo (aG k) (bG k)}) +
        (μH[1] : Measure ℂ) {w : ℂ | Q.eval w ∈ α '' (⋃ j : Fin l.length, BL j)} := by
    intro Q α hα_cont hα_inj L hL_gt hL_le
    dsimp only
    obtain ⟨_, hunion, hdisj⟩ := hpart_L L hL_gt hL_le
    have hpre_eq : {w : ℂ | Q.eval w ∈ α '' Icc (-L) L} =
        {w : ℂ | Q.eval w ∈ α '' (⋃ k : Fin m, Ioo (aG k) (bG k))} ∪
        {w : ℂ | Q.eval w ∈ α '' (⋃ j : Fin l.length, Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η)))} := by
      ext w; simp only [mem_ofPred_eq, mem_union, mem_image, hunion, Set.image_union]
    have hpre_disj : Disjoint
        {w : ℂ | Q.eval w ∈ α '' (⋃ k : Fin m, Ioo (aG k) (bG k))}
        {w : ℂ | Q.eval w ∈ α '' (⋃ j : Fin l.length, Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η)))} := by
      rw [Set.disjoint_left]
      rintro w ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
      have heq := hα_inj (h₁.trans h₂.symm)
      subst heq
      exact Set.disjoint_left.mp hdisj hy₁ hy₂
    have hB_meas : MeasurableSet {w : ℂ | Q.eval w ∈ α '' (⋃ j : Fin l.length,
        Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η)))} := by
      have hcomp : IsCompact (α '' (⋃ j : Fin l.length,
          Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η)))) := by
        have hsub_R : (⋃ j : Fin l.length,
            Icc (max (-L) (l[j.1]'j.2 - η)) (min L (l[j.1]'j.2 + η))) ⊆ Icc (-R) R := by
          intro y hy
          obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
          exact ⟨by linarith [le_trans (le_max_left _ _) hyj.1],
            by linarith [le_trans hyj.2 (min_le_left _ _)]⟩
        exact (isCompact_iUnion fun j => isCompact_Icc).image_of_continuousOn (hα_cont.mono hsub_R)
      exact (hcomp.isClosed.preimage Q.continuous).measurableSet
    have hG_pre_eq : {w : ℂ | Q.eval w ∈ α '' (⋃ k : Fin m, Ioo (aG k) (bG k))} =
        ⋃ k ∈ (Finset.univ : Finset (Fin m)), {w : ℂ | Q.eval w ∈ α '' Ioo (aG k) (bG k)} := by
      ext w; simp only [mem_ofPred_eq, mem_image, mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · rintro ⟨y, ⟨k, hy⟩, hwy⟩; exact ⟨k, y, hy, hwy⟩
      · rintro ⟨k, y, hy, hwy⟩; exact ⟨y, ⟨k, hy⟩, hwy⟩
    have hG_pre_disj : Set.Pairwise ((Finset.univ : Finset (Fin m)) : Set (Fin m)) (fun i j =>
        Disjoint {w : ℂ | Q.eval w ∈ α '' Ioo (aG i) (bG i)}
          {w : ℂ | Q.eval w ∈ α '' Ioo (aG j) (bG j)}) := by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      rintro w ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
      have heq := hα_inj (h₁.trans h₂.symm)
      subst heq
      exact Set.disjoint_left.mp (hG_disj hij) hy₁ hy₂
    have hG_meas : ∀ k : Fin m, MeasurableSet {w : ℂ | Q.eval w ∈ α '' Ioo (aG k) (bG k)} := by
      intro k
      have hsub_R : Icc (aG k) (bG k) ⊆ Icc (-R) R :=
        (hG_sub k).trans Ioo_subset_Icc_self
      have hIoo_eq : α '' Ioo (aG k) (bG k) = (α '' Icc (aG k) (bG k)) \ {α (aG k), α (bG k)} := by
        ext u; simp only [mem_image, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨⟨y, Ioo_subset_Icc_self hy, rfl⟩, ?_⟩
          rintro (h | h)
          · linarith [hα_inj h, hy.1]
          · linarith [hα_inj h, hy.2]
        · rintro ⟨⟨y, hy, rfl⟩, hne⟩
          refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun h => hne (Or.inl (by rw [h]))),
            lt_of_le_of_ne hy.2 (fun h => hne (Or.inr (by rw [h])))⟩, rfl⟩
      have hmeas_img : MeasurableSet (α '' Ioo (aG k) (bG k)) := by
        rw [hIoo_eq]
        exact (isCompact_Icc.image_of_continuousOn (hα_cont.mono hsub_R)).isClosed.measurableSet.diff
          ((isClosed_singleton.union isClosed_singleton).measurableSet)
      exact hmeas_img.preimage Q.continuous.measurable
    rw [hpre_eq, measure_union hpre_disj hB_meas, hG_pre_eq,
      measure_biUnion_finset hG_pre_disj (fun k _ => hG_meas k)]
  have hBt_le : (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
      (⋃ j : Fin l.length, Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η)))} ≤
      ENNReal.ofReal (ε / 8) := by
    have hsub_u : {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
          (⋃ j : Fin l.length, Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η)))} ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin l.length)),
          {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
            Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η))} := by
      rintro w ⟨y, hy, hwy⟩
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ⟨y, hyj, hwy⟩⟩
    have hlt_j := (hpart_L R (by linarith) le_rfl).1
    calc (μH[1] : Measure ℂ) _
        ≤ ∑ j : Fin l.length, (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
            Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η))} :=
          (measure_mono hsub_u).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _j : Fin l.length, ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2 * (3 * η) ^ (1 / (n : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine crofton_preimage_ball_le hn hHm hHd (hlt_j j) (fun y => by simp)
            (fun y _ => hasStrictDerivAt_ofReal_mul_I y)
            continuousOn_const ((l[j.1]'j.2 : ℂ) * I) (by positivity)
            (fun y hy => by
              rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs]
              have h1 : l[j.1]'j.2 - η ≤ y := le_trans (le_max_right _ _) hy.1
              have h2 : y ≤ l[j.1]'j.2 + η := le_trans hy.2 (min_le_right _ _)
              rw [abs_le]; constructor <;> linarith)
            (Or.inr fun y _ => by simp)
      _ = ENNReal.ofReal (C_err * (3 * η) ^ (1 / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; dsimp [C_err]; ring
      _ ≤ ENNReal.ofReal (ε / 8) := ENNReal.ofReal_le_ofReal hη_err
  have hfin_Et : (μH[1] : Measure ℂ) {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R} ≠ ⊤ := by
    have hset : {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R} =
        {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R} := by
      ext w; exact mem_clipped_line_iff (H_t.eval w)
    rw [hset]
    have hbd := crofton_preimage_ball_le hn hHm hHd (by linarith : -R < R)
      (fun y => by simp [Complex.mul_im])
      (fun y _ => hasStrictDerivAt_ofReal_mul_I y)
      continuousOn_const 0 hR
      (fun y hy => by
        rw [sub_zero, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact abs_le.mpr hy)
      (Or.inr fun y _ => by simp)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd
  have hG_conv : ∀ᶠ r in nhdsWithin 1 (Iio 1), ∀ k : Fin m,
      |((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
        ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal| <
      ε / (2 * (m : ℝ)) := by
    rw [Filter.eventually_all]
    intro k
    have ht := tendsto_regular_Ioo hn H_t H hHm hHd hH hconv hR (hG_lt k) (hG_sub k) (hG_reg k)
    exact (Metric.tendsto_nhds.mp ht (ε / (2 * (m : ℝ))) (by positivity)).mono
      fun r hr => by simpa [Real.dist_eq] using hr
  have harcR_close : ∀ᶠ r in nhdsWithin 1 (Iio 1),
      R - η < arcR (1 - r ^ 2) R ∧ (1 - r ^ 2) * R ^ 2 < η := by
    have h1 : Tendsto (fun r : ℝ => arcR (1 - r ^ 2) R) (nhdsWithin 1 (Iio 1)) (nhds R) := by
      have hc : Tendsto (fun r : ℝ => R * Real.sqrt (1 - (1 - r ^ 2) ^ 2 * R ^ 2 / 4))
          (nhds 1) (nhds (R * Real.sqrt (1 - (1 - (1 : ℝ) ^ 2) ^ 2 * R ^ 2 / 4))) := by
        refine continuousAt_const.mul (ContinuousAt.sqrt ?_)
        exact continuousAt_const.sub ((((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2).mul continuousAt_const).div_const 4)
      simpa [arcR] using hc.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => (1 - r ^ 2) * R ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      simpa using hτ_tend.mul tendsto_const_nhds
    exact (h1.eventually (lt_mem_nhds (by linarith : R - η < R))).and
      (h2.eventually (gt_mem_nhds hη_pos))
  filter_upwards [hmem_Ioo, hτR_lt, hfin_Er, hG_conv, harcR_close]
    with r hr ⟨hτp, hτR⟩ hfin_r hGk ⟨hLr_gt, hτR2⟩
  have hLr_le : arcR (1 - r ^ 2) R ≤ R := (arcR_pos_le hτp hR hτR).2
  have hset_r : {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
        ‖(H r).eval w‖ ≤ R} =
      {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Icc (-arcR (1 - r ^ 2) R) (arcR (1 - r ^ 2) R)} := by
    ext w
    simpa [Complex.ofReal_inv] using mem_clipped_circle_iff hτp hR hτR ((H r).eval w)
  have hset_t : {w : ℂ | (H_t.eval w).re = 0 ∧ |(H_t.eval w).im| ≤ R} =
      {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R} := by
    ext w; exact mem_clipped_line_iff (H_t.eval w)
  have harc_cont : ContinuousOn (arcγ (1 - r ^ 2)) (Icc (-R) R) := fun y hy =>
    (arcγ_hasStrictDerivAt hτp hτR (abs_le.mpr hy)).hasDerivAt.continuousAt.continuousWithinAt
  have hline_cont : ContinuousOn (fun y : ℝ => (y : ℂ) * I) (Icc (-R) R) :=
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hline_inj : Function.Injective (fun y : ℝ => (y : ℂ) * I) := fun y₁ y₂ h => by
    have := congr_arg Complex.im h; simpa using this
  have hsp_r := hsplit_meas (H r) (arcγ (1 - r ^ 2)) harc_cont (arcγ_injective (1 - r ^ 2))
    (arcR (1 - r ^ 2) R) hLr_gt hLr_le
  have hsp_t := hsplit_meas H_t (fun y : ℝ => (y : ℂ) * I) hline_cont hline_inj R (by linarith) le_rfl
  have hBr_le : (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
      (⋃ j : Fin l.length, Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
        (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)))} ≤ ENNReal.ofReal (ε / 8) := by
    have hsub_u : {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
          (⋃ j : Fin l.length, Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
            (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)))} ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin l.length)),
          {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
            Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
              (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η))} := by
      rintro w ⟨y, hy, hwy⟩
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ⟨y, hyj, hwy⟩⟩
    have hlt_j := (hpart_L (arcR (1 - r ^ 2) R) hLr_gt hLr_le).1
    calc (μH[1] : Measure ℂ) _
        ≤ ∑ j : Fin l.length, (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
            Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
              (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η))} :=
          (measure_mono hsub_u).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _j : Fin l.length, ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2 * (3 * η) ^ (1 / (n : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsub_j : Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
              (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)) ⊆
              Icc (-arcR (1 - r ^ 2) R) (arcR (1 - r ^ 2) R) :=
            fun y hy => ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
          have hsub_jR : ∀ y ∈ Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
              (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)), |y| ≤ R :=
            fun y hy => le_trans (abs_le.mpr (hsub_j hy)) hLr_le
          refine crofton_preimage_ball_le hn (hH r hr).1 (hH r hr).2 (hlt_j j) (arcγ_im (1 - r ^ 2))
            (fun y hy => arcγ_hasStrictDerivAt hτp hτR (hsub_jR y (Ioo_subset_Icc_self hy)))
            ((arcγ'_continuousOn hτp hτR).mono (fun y hy => abs_le.mp (hsub_jR y (Ioo_subset_Icc_self hy))))
            ((l[j.1]'j.2 : ℂ) * I) (by positivity)
            (fun y hy => by
              have hax := arcX_bounds hτp hτR (hsub_jR y hy)
              have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR] using hsub_jR y hy)
              have hax_lt : arcX (1 - r ^ 2) y < η := by
                calc arcX (1 - r ^ 2) y ≤ (1 - r ^ 2) * y ^ 2 := hax.2
                  _ ≤ (1 - r ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hy_sq hτp.le
                  _ < η := hτR2
              have hdiff : arcγ (1 - r ^ 2) y - (l[j.1]'j.2 : ℂ) * I =
                  (arcX (1 - r ^ 2) y : ℂ) + (((y - l[j.1]'j.2 : ℝ) : ℂ) * I) := by
                dsimp [arcγ]; push_cast; ring
              rw [hdiff]
              have htri := norm_add_le (arcX (1 - r ^ 2) y : ℂ) (((y - l[j.1]'j.2 : ℝ) : ℂ) * I)
              rw [Complex.norm_real, Real.norm_of_nonneg hax.1, norm_mul, Complex.norm_real,
                Complex.norm_I, mul_one, Real.norm_eq_abs] at htri
              have h1 : l[j.1]'j.2 - η ≤ y := le_trans (le_max_right _ _) hy.1
              have h2 : y ≤ l[j.1]'j.2 + η := le_trans hy.2 (min_le_right _ _)
              have habs_y : |y - l[j.1]'j.2| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
              linarith)
            (Or.inl ⟨(1 - r ^ 2)⁻¹, fun y hy => by
              simpa [Complex.ofReal_inv] using
                ((mem_clipped_circle_iff hτp hR hτR (arcγ (1 - r ^ 2) y)).mpr ⟨y, hsub_j hy, rfl⟩).1⟩)
      _ = ENNReal.ofReal (C_err * (3 * η) ^ (1 / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; dsimp [C_err]; ring
      _ ≤ ENNReal.ofReal (ε / 8) := ENNReal.ofReal_le_ofReal hη_err
  rw [Real.dist_eq, hset_r, hset_t]
  rw [hset_r] at hfin_r
  rw [hset_t] at hfin_Et
  have hGr_fin : ∀ k : Fin m, (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)} ≠ ⊤ := by
    intro k
    have hle : (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)} ≤
        (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Icc (-arcR (1 - r ^ 2) R) (arcR (1 - r ^ 2) R)} := by
      rw [hsp_r]
      exact le_trans (Finset.single_le_sum
        (f := fun k : Fin m => (μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)})
        (fun _ _ => bot_le) (Finset.mem_univ k)) le_self_add
    exact ne_top_of_le_ne_top hfin_r hle
  have hGt_fin : ∀ k : Fin m, (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)} ≠ ⊤ := by
    intro k
    have hle : (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)} ≤
        (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R} := by
      rw [hsp_t]
      exact le_trans (Finset.single_le_sum
        (f := fun k : Fin m => (μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)})
        (fun _ _ => bot_le) (Finset.mem_univ k)) le_self_add
    exact ne_top_of_le_ne_top hfin_Et hle
  have hBr_fin : _ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBr_le
  have hBt_fin : _ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBt_le
  rw [hsp_r, hsp_t,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun k _ => hGr_fin k) hBr_fin,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun k _ => hGt_fin k) hBt_fin,
    ENNReal.toReal_sum (fun k _ => hGr_fin k),
    ENNReal.toReal_sum (fun k _ => hGt_fin k)]
  have hBr_real : ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
      (⋃ j : Fin l.length, Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
        (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)))}).toReal ≤ ε / 8 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBr_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hBt_real : ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
      (⋃ j : Fin l.length, Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η)))}).toReal ≤ ε / 8 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBt_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set bR := ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) ''
      (⋃ j : Fin l.length, Icc (max (-arcR (1 - r ^ 2) R) (l[j.1]'j.2 - η))
        (min (arcR (1 - r ^ 2) R) (l[j.1]'j.2 + η)))}).toReal
  set bT := ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) ''
      (⋃ j : Fin l.length, Icc (max (-R) (l[j.1]'j.2 - η)) (min R (l[j.1]'j.2 + η)))}).toReal
  have hdiff_sum : |∑ k : Fin m, (((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
      ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal)| < ε / 2 := by
    calc |∑ k : Fin m, _|
        ≤ ∑ k : Fin m, |((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
            ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _k : Fin m, (ε / (2 * (m : ℝ))) := Finset.sum_lt_sum_of_nonempty hne_m fun k _ => hGk k
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [show (m : ℝ) ≠ 0 by positivity]
  have hrew : (∑ k : Fin m, ((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal + bR) -
      (∑ k : Fin m, ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal + bT) =
      (∑ k : Fin m, (((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
        ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal)) + (bR - bT) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  have htri := abs_add_le
    (∑ k : Fin m, (((μH[1] : Measure ℂ) {w : ℂ | (H r).eval w ∈ arcγ (1 - r ^ 2) '' Ioo (aG k) (bG k)}).toReal -
      ((μH[1] : Measure ℂ) {w : ℂ | H_t.eval w ∈ (fun y : ℝ => (y : ℂ) * I) '' Ioo (aG k) (bG k)}).toReal))
    (bR - bT)
  have hbR_nn : 0 ≤ bR := ENNReal.toReal_nonneg
  have hbT_nn : 0 ≤ bT := ENNReal.toReal_nonneg
  have hb_abs : |bR - bT| ≤ ε / 4 := by
    rw [abs_le]; constructor <;> linarith
  linarith

end Erdos114NearPart

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  Erdos114NearPart.main_H1
