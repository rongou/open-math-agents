import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2:
Upper semicontinuity of lemniscate length as r -> 1^+ via Crofton identity and reverse Fatou.
-/

namespace OMA.Erdos114CroftonLemniscate

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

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

-- Section 2: 1D Crofton formula for C1 curves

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

-- Section 4: Crofton identity for lemniscates of monic polynomials

private lemma lemniscate_line_roots_finite_and_card_le {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (θ h : ℝ) :
    let S : Set ℝ := {x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}
    S.Finite ∧ S.ncard ≤ 2 * n := by
  intro S
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  let L : ℂ[X] := C u * X + C (u * ((h : ℂ) * Complex.I))
  have hL_deg : L.natDegree = 1 := by
    have h1 : (C u * X : ℂ[X]).natDegree = 1 := Polynomial.natDegree_C_mul_X u hu_ne
    have hlt : (C (u * ((h : ℂ) * Complex.I)) : ℂ[X]).natDegree < (C u * X : ℂ[X]).natDegree := by
      rw [Polynomial.natDegree_C, h1]; exact zero_lt_one
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
  have hL_lc : L.leadingCoeff = u := by
    rw [Polynomial.leadingCoeff, hL_deg]
    simp [L]
  let q : ℂ[X] := P.comp L
  have hq_deg : q.natDegree = n := by
    rw [Polynomial.natDegree_comp, hPd, hL_deg, mul_one]
  have hq_lc : q.leadingCoeff = u ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero), hPm.leadingCoeff,
      one_mul, hL_lc, hPd]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hq_lc
    exact pow_ne_zero n hu_ne hq_lc.symm
  let qbar : ℂ[X] := q.map (starRingEnd ℂ)
  have hqb_deg : qbar.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hq_deg]
  have hqb_lc : qbar.leadingCoeff = starRingEnd ℂ (u ^ n) := by
    rw [Polynomial.leadingCoeff_map_of_injective (starRingEnd ℂ).injective, hq_lc]
  have hqb_ne : qbar ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hqb_lc
    exact (map_ne_zero (starRingEnd ℂ)).mpr (pow_ne_zero n hu_ne) hqb_lc.symm
  have hprod_deg : (q * qbar).natDegree = 2 * n := by
    rw [Polynomial.natDegree_mul hq_ne hqb_ne, hq_deg, hqb_deg]; omega
  let R : ℂ[X] := q * qbar - 1
  have hR_deg : R.natDegree = 2 * n := by
    have hlt : (1 : ℂ[X]).natDegree < (q * qbar).natDegree := by
      rw [Polynomial.natDegree_one, hprod_deg]; omega
    dsimp only [R]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_neg]),
      hprod_deg]
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hR_deg; omega
  have hsub : (fun x : ℝ => (x : ℂ)) '' S ⊆ (R.roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    have hLx : L.eval (x : ℂ) = u * ((x : ℂ) + (h : ℂ) * Complex.I) := by
      simp [L, mul_add]
    have hqx : q.eval (x : ℂ) = P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      rw [Polynomial.eval_comp, hLx]
    have hqbx : qbar.eval (x : ℂ) = starRingEnd ℂ (q.eval (x : ℂ)) := by
      dsimp only [qbar]
      rw [Polynomial.eval_map]
      have h1 : Polynomial.eval₂ (starRingEnd ℂ) (x : ℂ) q =
          (starRingEnd ℂ) (q.eval ((starRingEnd ℂ) (x : ℂ))) := by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, Polynomial.eval_add, map_add, hp₁, hp₂]
        | monomial k a =>
          simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow,
            RingHomCompTriple.comp_apply]
          congr 1
      rw [h1, Complex.conj_ofReal]
    have hnorm : ‖q.eval (x : ℂ)‖ = 1 := by rw [hqx]; exact hx
    have hns : Complex.normSq (q.eval (x : ℂ)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, hqbx]
    rw [Complex.mul_conj, hns, Complex.ofReal_one, sub_self]
  have hfin_img : ((fun x : ℝ => (x : ℂ)) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  have hfin : S.Finite := hfin_img.of_finite_image Complex.ofReal_injective.injOn
  refine ⟨hfin, ?_⟩
  calc S.ncard = ((fun x : ℝ => (x : ℂ)) '' S).ncard :=
        (Set.ncard_image_of_injective S Complex.ofReal_injective).symm
    _ ≤ (R.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = R.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ R.roots.card := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ = 2 * n := hR_deg

private lemma lemniscate_line_empty_of_abs_gt {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    ∃ R > 0, ∀ θ h : ℝ, R < |h| →
      {x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} = ∅ := by
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hPm (by omega) 1 (by norm_num)
  refine ⟨R, hR_pos, fun θ h hh => ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hx
  have hle := hR_bound _ (le_of_eq hx)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at hle
  have him : |h| ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
    calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  linarith

private lemma encard_biUnion_finset {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : (t : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ t, f i).encard = ∑ i ∈ t, (f i).encard := by
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    rw [Set.encard_union_eq hdisj_a, ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private lemma crofton_lemniscate_eq_hausdorff {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let Ncirc : ℝ → ℝ → ℝ := fun θ h =>
      (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)
    (∀ θ : ℝ, Integrable (fun h => Ncirc θ h) volume) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, Ncirc θ h) (Ioo (0 : ℝ) Real.pi) volume ∧
    ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc θ h) =
      2 * Erdos114.lemniscateLength P ∧
    (∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume, ∀ x : ℝ,
      ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      (starRingEnd ℂ (P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))) *
        P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re ≠ 0) := by
  intro Ncirc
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
  have hline_ae : ∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume,
      (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) =
      ∑ p : Fin m × Fin n,
        (({t ∈ Ioo (lo p.1) (hi p.1) |
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞) := by
    intro θ
    let badH : Set ℝ := (fun z : ℂ => (Complex.exp (-(θ : ℂ) * Complex.I) * z).im) '' Fbad
    have hbadH_fin : badH.Finite := hFbad_fin.image _
    have hbadH_zero : volume badH = 0 := hbadH_fin.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hbadH_zero] with h hh
    let lineMap : ℝ → ℂ := fun x =>
      Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hline_inj : Function.Injective lineMap := by
      intro x₁ x₂ heq
      have h1 : (x₁ : ℂ) + (h : ℂ) * Complex.I = (x₂ : ℂ) + (h : ℂ) * Complex.I :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) heq
      have h2 := congr_arg Complex.re h1
      simpa using h2
    have hset_eq : {x : ℝ | ‖P.eval (lineMap x)‖ = 1} =
        ⋃ p ∈ (Finset.univ : Finset (Fin m × Fin n)), {x : ℝ | lineMap x ∈ imgSet p} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · intro hx
        have hx' : lineMap x ∈ Erdos114.lemniscate P := hx
        rw [hlem_eq] at hx'
        rcases hx' with hu | hbad
        · exact mem_iUnion.mp hu
        · exfalso; apply hh
          refine ⟨lineMap x, hbad, ?_⟩
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
      · rintro ⟨p, hp⟩
        have : lineMap x ∈ Erdos114.lemniscate P := by
          rw [hlem_eq]; exact Or.inl (mem_iUnion.mpr ⟨p, hp⟩)
        exact this
    have hdisj_x : ((Finset.univ : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)).PairwiseDisjoint
        (fun p => {x : ℝ | lineMap x ∈ imgSet p}) := by
      intro p₁ _ p₂ _ hne
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ => Set.disjoint_left.mp (himg_disj hne) hx₁ hx₂
    have hcoe_sum : ∀ (s : Finset (Fin m × Fin n)) (f : Fin m × Fin n → ℕ∞),
        ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]
    rw [hset_eq, encard_biUnion_finset Finset.univ _ hdisj_x, hcoe_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    -- Bijection between {x | lineMap x ∈ imgSet p} and {t ∈ I_p | (exp (-θ I) * γ p t).im = h}
    let toX : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).re
    have himg_eq : toX '' {t ∈ Ioo (lo p.1) (hi p.1) |
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h} =
        {x : ℝ | lineMap x ∈ imgSet p} := by
      ext x
      constructor
      · rintro ⟨t, ⟨ht, him⟩, rfl⟩
        refine ⟨t, ht, ?_⟩
        dsimp only [lineMap, toX]
        have hre_im : ((Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).re : ℂ) +
            (h : ℂ) * Complex.I = Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t := by
          rw [← him, Complex.re_add_im]
        rw [hre_im, ← mul_assoc, ← Complex.exp_add]
        have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
      · rintro ⟨t, ht, hteq⟩
        refine ⟨t, ⟨ht, ?_⟩, ?_⟩
        · rw [hteq]
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
        · dsimp only [toX]
          rw [hteq]
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
    have htoX_inj : InjOn toX {t ∈ Ioo (lo p.1) (hi p.1) |
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h} := by
      rintro t₁ ⟨ht₁, him₁⟩ t₂ ⟨ht₂, him₂⟩ heq
      have hce : Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t₁ =
          Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t₂ :=
        Complex.ext heq (by rw [him₁, him₂])
      have hge : γ p.1 p.2 t₁ = γ p.1 p.2 t₂ :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) hce
      exact hγ_injOn p.1 p.2 ht₁ ht₂ hge
    rw [← himg_eq, htoX_inj.encard_image]
  -- Bounds on Ncirc
  obtain ⟨R, hR_pos, hR_empty⟩ := lemniscate_line_empty_of_abs_gt (by omega) hPm hPd
  have hNcirc_le : ∀ θ h : ℝ, Ncirc θ h ≤ (2 * n : ℝ) := by
    intro θ h
    dsimp only [Ncirc]
    exact_mod_cast (lemniscate_line_roots_finite_and_card_le (by omega) hPm hPd θ h).2
  have hNcirc_zero : ∀ θ h : ℝ, R < |h| → Ncirc θ h = 0 := by
    intro θ h hh
    simp only [Ncirc, hR_empty θ h hh, Set.ncard_empty, Nat.cast_zero]
  have hNcirc_ofReal : ∀ θ h : ℝ,
      ENNReal.ofReal (Ncirc θ h) =
      (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) := by
    intro θ h
    dsimp only [Ncirc]
    have hfin := (lemniscate_line_roots_finite_and_card_le (by omega) hPm hPd θ h).1
    rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, hfin.cast_ncard_eq]
  -- Integrability in h for every θ and inner integral formula
  have hint_h : ∀ θ : ℝ, Integrable (fun h => Ncirc θ h) volume := by
    intro θ
    have hmeas_sum : AEMeasurable (fun h : ℝ => ∑ p : Fin m × Fin n,
        (({t ∈ Ioo (lo p.1) (hi p.1) |
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞)) volume := by
      convert Finset.aemeasurable_sum (Finset.univ : Finset (Fin m × Fin n)) (fun p _ =>
          (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).1) using 1
      ext h
      rw [Finset.sum_apply]
    have hmeas_encard : AEMeasurable (fun h : ℝ =>
        (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞)) volume :=
      hmeas_sum.congr (Filter.EventuallyEq.symm (hline_ae θ))
    have hmeas_real : AEStronglyMeasurable (fun h => Ncirc θ h) volume := by
      have h1 : (fun h => Ncirc θ h) = fun h => (ENNReal.ofReal (Ncirc θ h)).toReal := by
        ext h; exact (ENNReal.toReal_ofReal (Nat.cast_nonneg _)).symm
      rw [h1]
      have h2 : AEMeasurable (fun h => ENNReal.ofReal (Ncirc θ h)) volume := by
        simpa [hNcirc_ofReal] using hmeas_encard
      exact h2.ennreal_toReal.aestronglyMeasurable
    refine Integrable.mono' ((integrable_indicator_iff (measurableSet_Icc (a := -R) (b := R))).mpr
      (integrableOn_const (C := (2 * n : ℝ)) (hs := measure_Icc_lt_top.ne))) hmeas_real (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases hh : h ∈ Icc (-R) R
    · rw [indicator_of_mem hh]; exact hNcirc_le θ h
    · rw [indicator_of_notMem hh]
      have habs : R < |h| := by
        rw [mem_Icc] at hh; push Not at hh
        by_cases h0 : 0 ≤ h
        · rw [abs_of_nonneg h0]; exact hh (by linarith)
        · rw [abs_of_neg (lt_of_not_ge h0)]
          by_contra hle; push Not at hle
          have := hh (by linarith); linarith
      rw [hNcirc_zero θ h habs]
  have hinner_lint : ∀ θ : ℝ,
      ENNReal.ofReal (∫ h : ℝ, Ncirc θ h) =
      ∑ p : Fin m × Fin n,
        ∫⁻ t in Ioo (lo p.1) (hi p.1),
          ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im| := by
    intro θ
    rw [ofReal_integral_eq_lintegral_ofReal (hint_h θ) (ae_of_all _ fun _ => Nat.cast_nonneg _)]
    simp_rw [hNcirc_ofReal]
    rw [lintegral_congr_ae (hline_ae θ)]
    rw [lintegral_finsetSum' (Finset.univ : Finset (Fin m × Fin n)) fun p _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).1]
    exact Finset.sum_congr rfl fun p _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).2
  -- Outer measurability and integrability on (0, pi)
  have houter_meas_term : ∀ p : Fin m × Fin n,
      AEMeasurable (fun θ : ℝ => ∫⁻ t in Ioo (lo p.1) (hi p.1),
        ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im|)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
    intro p
    have hcont : ContinuousOn (fun q : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(q.1 : ℂ) * Complex.I) * γ' p.1 p.2 q.2).im|)
        ((Ioo (0 : ℝ) Real.pi) ×ˢ (Ioo (lo p.1) (hi p.1))) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ ((hγ'_cont p.1 p.2).comp continuousOn_snd fun q hq => hq.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod : AEMeasurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(q.1 : ℂ) * Complex.I) * γ' p.1 p.2 q.2).im|)
        ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (lo p.1) (hi p.1)))) := by
      have hrest : (volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (lo p.1) (hi p.1))) =
          volume.restrict ((Ioo (0 : ℝ) Real.pi) ×ˢ (Ioo (lo p.1) (hi p.1))) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hrest]
      exact hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    exact hprod.lintegral_prod_right'
  have houter_bound : ∀ θ : ℝ, 0 ≤ ∫ h : ℝ, Ncirc θ h ∧
      ∫ h : ℝ, Ncirc θ h ≤ (2 * n : ℝ) * (2 * R) := by
    intro θ
    refine ⟨integral_nonneg fun _ => Nat.cast_nonneg _, ?_⟩
    have hle : ∫ h : ℝ, Ncirc θ h ≤
        ∫ h : ℝ, (Icc (-R) R).indicator (fun _ => (2 * n : ℝ)) h := by
      refine integral_mono (hint_h θ)
        ((integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))) fun h => ?_
      by_cases hh : h ∈ Icc (-R) R
      · rw [indicator_of_mem hh]; exact hNcirc_le θ h
      · rw [indicator_of_notMem hh]
        have habs : R < |h| := by
          rw [mem_Icc] at hh; push Not at hh
          by_cases h0 : 0 ≤ h
          · rw [abs_of_nonneg h0]; exact hh (by linarith)
          · rw [abs_of_neg (lt_of_not_ge h0)]
            by_contra hle; push Not at hle
            have := hh (by linarith); linarith
        rw [hNcirc_zero θ h habs]
    calc ∫ h : ℝ, Ncirc θ h
        ≤ ∫ h : ℝ, (Icc (-R) R).indicator (fun _ => (2 * n : ℝ)) h := hle
      _ = (2 * n : ℝ) * (2 * R) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          ring
  have hint_θ : IntegrableOn (fun θ => ∫ h : ℝ, Ncirc θ h) (Ioo (0 : ℝ) Real.pi) volume := by
    have hmeas_sum : AEMeasurable (fun θ => ENNReal.ofReal (∫ h : ℝ, Ncirc θ h))
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      simp_rw [hinner_lint]
      convert Finset.aemeasurable_sum (Finset.univ : Finset (Fin m × Fin n)) (fun p _ =>
          houter_meas_term p) using 1
      ext θ
      rw [Finset.sum_apply]
    have hmeas_real : AEStronglyMeasurable (fun θ => ∫ h : ℝ, Ncirc θ h)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      have h1 : (fun θ => ∫ h : ℝ, Ncirc θ h) =
          fun θ => (ENNReal.ofReal (∫ h : ℝ, Ncirc θ h)).toReal := by
        ext θ; exact (ENNReal.toReal_ofReal (houter_bound θ).1).symm
      rw [h1]
      exact hmeas_sum.ennreal_toReal.aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := (2 * n : ℝ) * (2 * R))
      (hs := measure_Ioo_lt_top.ne)) hmeas_real (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (houter_bound θ).1]
    exact (houter_bound θ).2
  -- Combine outer integral with crofton_1d_curve and hhaus_eq
  have hofReal_eq : ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc θ h) =
      2 * Erdos114.lemniscateLength P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ => (houter_bound θ).1)]
    simp_rw [hinner_lint]
    rw [lintegral_finsetSum' (Finset.univ : Finset (Fin m × Fin n)) fun p _ => houter_meas_term p]
    have hterm : ∀ p : Fin m × Fin n,
        (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ t in Ioo (lo p.1) (hi p.1),
          ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im|) =
        2 * ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ := by
      intro p
      have hc := crofton_1d_curve measurableSet_Ioo (hγ_deriv p.1 p.2) (hγ'_cont p.1 p.2)
      simp_rw [fun θ => (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).2] at hc
      exact hc
    simp_rw [hterm]
    rw [← Finset.mul_sum, hhaus_eq]
  -- Almost every height h is regular (no horizontal tangencies or critical points on the line)
  have hreg_ae : ∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume, ∀ x : ℝ,
      ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      (starRingEnd ℂ (P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))) *
        P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re ≠ 0 := by
    intro θ
    let badH : Set ℝ := (fun z : ℂ => (Complex.exp (-(θ : ℂ) * Complex.I) * z).im) '' Fbad
    have hbadH_zero : volume badH = 0 := (hFbad_fin.image _).measure_zero volume
    have hbranch_ae : ∀ p : Fin m × Fin n, ∀ᵐ h : ℝ ∂volume,
        ∀ t ∈ Ioo (lo p.1) (hi p.1),
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h →
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im ≠ 0 := by
      intro p
      let f : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im
      let f' : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im
      let Z : Set ℝ := Ioo (lo p.1) (hi p.1) ∩ f' ⁻¹' {0}
      have hf'_cont : ContinuousOn f' (Ioo (lo p.1) (hi p.1)) :=
        Complex.continuous_im.comp_continuousOn
          (continuousOn_const.mul (hγ'_cont p.1 p.2))
      have hZ_meas : MeasurableSet Z := by
        have hclosed_sub : IsClosed ((Subtype.val : Ioo (lo p.1) (hi p.1) → ℝ) ⁻¹' (f' ⁻¹' {0})) := by
          have hcont_sub : Continuous (fun t : Ioo (lo p.1) (hi p.1) => f' t.1) :=
            hf'_cont.domRestrict
          exact isClosed_singleton.preimage hcont_sub
        obtain ⟨C, hC_closed, hC_eq⟩ := isClosed_induced_iff.mp hclosed_sub
        have hZ_eq : Z = Ioo (lo p.1) (hi p.1) ∩ C := by
          ext t
          simp only [Z, mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨ht, hft⟩
            refine ⟨ht, ?_⟩
            have hmem : (⟨t, ht⟩ : Ioo (lo p.1) (hi p.1)) ∈
                (Subtype.val : Ioo (lo p.1) (hi p.1) → ℝ) ⁻¹' C := by
              rw [hC_eq]; exact hft
            exact hmem
          · rintro ⟨ht, hCt⟩
            refine ⟨ht, ?_⟩
            have hmem : (⟨t, ht⟩ : Ioo (lo p.1) (hi p.1)) ∈
                (Subtype.val : Ioo (lo p.1) (hi p.1) → ℝ) ⁻¹' (f' ⁻¹' {0}) := by
              rw [← hC_eq]; exact hCt
            exact hmem
        rw [hZ_eq]
        exact measurableSet_Ioo.inter hC_closed.measurableSet
      have hf_deriv : ∀ t ∈ Ioo (lo p.1) (hi p.1), HasDerivAt f (f' t) t := by
        intro t ht
        have hd1 : HasDerivAt (fun s => Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 s)
            (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t) t :=
          (hγ_deriv p.1 p.2 t ht).hasDerivAt.const_mul _
        exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd1
      obtain ⟨g, hg_meas, hg_ae, hg_int⟩ := area_formula_real hZ_meas
        (fun t ht => (hf_deriv t ht.1).hasDerivWithinAt)
        (fun t ht hne => absurd ht.2 hne)
      have hg_zero_int : ∫⁻ y, g y = 0 := by
        rw [hg_int]
        have h0 : ∀ t ∈ Z, ENNReal.ofReal |f' t| = 0 := by
          intro t ht
          have hft : f' t = 0 := ht.2
          rw [hft, abs_zero, ENNReal.ofReal_zero]
        rw [setLIntegral_congr_fun hZ_meas h0, lintegral_zero]
      have hg_zero_ae : g =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg_meas).mp hg_zero_int
      filter_upwards [hg_ae, hg_zero_ae] with h hgh hg0
      intro t ht hft hf't
      have hmem : t ∈ f ⁻¹' {h} ∩ Z := ⟨hft, ht, hf't⟩
      have hcard_zero : (f ⁻¹' {h} ∩ Z).encard = 0 := by
        have h1 : g h = 0 := hg0
        rw [hgh] at h1
        exact_mod_cast h1
      have hempty : f ⁻¹' {h} ∩ Z = ∅ := Set.encard_eq_zero.mp hcard_zero
      rw [hempty] at hmem
      exact hmem
    have hall_ae : ∀ᵐ h : ℝ ∂volume, ∀ p : Fin m × Fin n,
        ∀ t ∈ Ioo (lo p.1) (hi p.1),
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h →
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im ≠ 0 :=
      ae_all_iff.mpr hbranch_ae
    filter_upwards [compl_mem_ae_iff.mpr hbadH_zero, hall_ae] with h hh_not_bad hh_br
    intro x hx
    set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set z : ℂ := u * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hconj_u : Complex.exp (-(θ : ℂ) * Complex.I) = starRingEnd ℂ u := by
      dsimp only [u]
      rw [← Complex.exp_conj]
      congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hrot_z : Complex.exp (-(θ : ℂ) * Complex.I) * z = (x : ℂ) + (h : ℂ) * Complex.I := by
      dsimp only [z, u]
      rw [← mul_assoc, ← Complex.exp_add]
      have hexp : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [hexp, Complex.exp_zero, one_mul]
    have him_z : (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h := by
      rw [hrot_z]; simp
    have hz_not_bad : z ∉ Fbad := by
      intro hz_bad
      exact hh_not_bad ⟨z, hz_bad, him_z⟩
    have hz_mem : z ∈ Erdos114.lemniscate P := hx
    rw [hlem_eq] at hz_mem
    rcases hz_mem with hz_img | hz_bad
    · obtain ⟨p, t, ht, hγ_eq_z⟩ := mem_iUnion.mp hz_img
      rw [← hγ_eq_z] at him_z ⊢
      have hf'_ne : (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im ≠ 0 :=
        hh_br p t ht him_z
      have hPz : P.eval (γ p.1 p.2 t) = unitCirc t := hγP p.1 p.2 t ht
      have hP'z_ne : P.derivative.eval (γ p.1 p.2 t) ≠ 0 := hIoo_reg p.1 t ht _ hPz
      have hγ'_eq : γ' p.1 p.2 t = Complex.I * P.eval (γ p.1 p.2 t) / P.derivative.eval (γ p.1 p.2 t) := by
        simp only [γ', unitCirc', unitCirc, hPz]
      have him_eq : (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im =
          (starRingEnd ℂ u * P.eval (γ p.1 p.2 t) / P.derivative.eval (γ p.1 p.2 t)).re := by
        rw [hγ'_eq, hconj_u]
        have hmul : starRingEnd ℂ u * (Complex.I * P.eval (γ p.1 p.2 t) / P.derivative.eval (γ p.1 p.2 t)) =
            Complex.I * (starRingEnd ℂ u * P.eval (γ p.1 p.2 t) / P.derivative.eval (γ p.1 p.2 t)) := by
          ring
        rw [hmul, Complex.mul_im]
        simp
      rw [him_eq] at hf'_ne
      set w : ℂ := P.eval (γ p.1 p.2 t)
      set d : ℂ := P.derivative.eval (γ p.1 p.2 t)
      have hdiv_re : (starRingEnd ℂ u * w / d).re =
          (starRingEnd ℂ u * w * starRingEnd ℂ d).re / Complex.normSq d := by
        rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        ring
      rw [hdiv_re] at hf'_ne
      have hre_ne : (starRingEnd ℂ u * w * starRingEnd ℂ d).re ≠ 0 := by
        intro h0; rw [h0, zero_div] at hf'_ne; exact hf'_ne rfl
      have hconj_eq : starRingEnd ℂ (starRingEnd ℂ u * w * starRingEnd ℂ d) =
          starRingEnd ℂ w * d * u := by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      have hre_conj : (starRingEnd ℂ w * d * u).re =
          (starRingEnd ℂ u * w * starRingEnd ℂ d).re := by
        rw [← hconj_eq, Complex.conj_re]
      rw [hre_conj]
      exact hre_ne
    · exact absurd hz_bad hz_not_bad
  exact ⟨hint_h, hint_θ, hofReal_eq, hreg_ae⟩

-- Section 5: Upper semicontinuity of lemniscate length as r -> 1^+

private lemma limsup_lintegral_le_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ≥0∞} (g : α → ℝ≥0∞)
    (hf : ∀ k, AEMeasurable (f k) μ)
    (hle : ∀ k, f k ≤ᵐ[μ] g)
    (hg : ∫⁻ a, g a ∂μ ≠ ⊤) :
    Filter.limsup (fun k => ∫⁻ a, f k a ∂μ) atTop ≤
      ∫⁻ a, Filter.limsup (fun k => f k a) atTop ∂μ := by
  let fm : ℕ → α → ℝ≥0∞ := fun k => (hf k).mk (f k)
  have hfm_meas : ∀ k, Measurable (fm k) := fun k => (hf k).measurable_mk
  have hfm_ae : ∀ k, f k =ᵐ[μ] fm k := fun k => (hf k).ae_eq_mk
  have hfm_le : ∀ k, fm k ≤ᵐ[μ] g := fun k => by
    filter_upwards [hfm_ae k, hle k] with a ha hga
    rw [← ha]; exact hga
  have hint_eq : (fun k => ∫⁻ a, f k a ∂μ) = (fun k => ∫⁻ a, fm k a ∂μ) := by
    ext k; exact lintegral_congr_ae (hfm_ae k)
  have hlimsup_ae : (fun a => Filter.limsup (fun k => fm k a) atTop) =ᵐ[μ]
      (fun a => Filter.limsup (fun k => f k a) atTop) := by
    have hall : ∀ᵐ a ∂μ, ∀ k, f k a = fm k a := ae_all_iff.mpr hfm_ae
    filter_upwards [hall] with a ha
    congr 1; ext k; exact (ha k).symm
  rw [hint_eq, ← lintegral_congr_ae hlimsup_ae]
  exact MeasureTheory.limsup_lintegral_le g hfm_meas hfm_le hg

private lemma dilated_poly_monic_and_deg {n : ℕ} {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {r : ℝ} (hr : 0 < r) :
    let Qr : ℂ[X] := C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)
    Qr.Monic ∧ Qr.natDegree = n := by
  intro Qr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrnC : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n hrC
  have hL_deg : (C (r : ℂ) * X : ℂ[X]).natDegree = 1 := Polynomial.natDegree_C_mul_X _ hrC
  have hL_lc : (C (r : ℂ) * X : ℂ[X]).leadingCoeff = (r : ℂ) := by
    rw [Polynomial.leadingCoeff, hL_deg]; simp
  have hcomp_deg : (Q.comp (C (r : ℂ) * X)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hcomp_lc : (Q.comp (C (r : ℂ) * X)).leadingCoeff = (r : ℂ) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero),
      hQm.leadingCoeff, one_mul, hL_lc, hQd]
  have hQr_deg : Qr.natDegree = n := by
    dsimp only [Qr]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hrnC), hcomp_deg]
  have hQr_lc : Qr.leadingCoeff = 1 := by
    dsimp only [Qr]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, inv_mul_cancel₀ hrnC]
  exact ⟨hQr_lc, hQr_deg⟩

private lemma dilated_lemniscate_eval_iff {n : ℕ} {Q : ℂ[X]} {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖(C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)).eval z‖ = 1 ↔
      Complex.normSq (Q.eval ((r : ℂ) * z)) - r ^ (2 * n) = 0 := by
  have hrn_pos : 0 < r ^ n := pow_pos hr n
  have heval : (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)).eval z =
      ((r : ℂ) ^ n)⁻¹ * Q.eval ((r : ℂ) * z) := by
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  rw [heval, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  constructor
  · intro h
    have hnorm : ‖Q.eval ((r : ℂ) * z)‖ = r ^ n := by
      have h1 : (r ^ n) * ((r ^ n)⁻¹ * ‖Q.eval ((r : ℂ) * z)‖) = r ^ n * 1 :=
        congr_arg (fun t => r ^ n * t) h
      rwa [← mul_assoc, mul_inv_cancel₀ hrn_pos.ne', one_mul, mul_one] at h1
    rw [Complex.normSq_eq_norm_sq, hnorm, ← pow_mul, mul_comm n 2, sub_self]
  · intro h
    have hsq : ‖Q.eval ((r : ℂ) * z)‖ ^ 2 = (r ^ n) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← pow_mul, mul_comm n 2]
      linarith
    have hnorm : ‖Q.eval ((r : ℂ) * z)‖ = r ^ n := by
      nlinarith [norm_nonneg (Q.eval ((r : ℂ) * z)), hrn_pos.le]
    rw [hnorm, inv_mul_cancel₀ hrn_pos.ne']

private lemma uniform_dilated_root_bound {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) :
    ∃ R₀ > 0, ∀ r ∈ Icc (1 : ℝ) 2, ∀ θ h x : ℝ,
      ‖(C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)).eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      |x| ≤ R₀ ∧ |h| ≤ R₀ := by
  obtain ⟨R₀, hR₀_pos, hR₀_bound⟩ :=
    poly_norm_bound_of_eval_le hQm (by omega) ((2 : ℝ) ^ n) (by positivity)
  refine ⟨R₀, hR₀_pos, fun r hr θ h x hx => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hns : Complex.normSq (Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)))) = r ^ (2 * n) := by
    have := (dilated_lemniscate_eval_iff hr_pos _).mp hx
    linarith
  have hnorm_Q : ‖Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)))‖ ≤ 2 ^ n := by
    have hsq : ‖Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)))‖ ^ 2 = (r ^ n) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hns, ← pow_mul, mul_comm n 2]
    have h1 : ‖Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)))‖ = r ^ n := by
      nlinarith [norm_nonneg (Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)))), pow_nonneg hr_pos.le n]
    rw [h1]
    exact pow_le_pow_left₀ hr_pos.le hr.2 n
  have hrz : ‖(r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ ≤ R₀ := hR₀_bound _ hnorm_Q
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    Complex.norm_exp_ofReal_mul_I, one_mul] at hrz
  have hxh : ‖(x : ℂ) + (h : ℂ) * Complex.I‖ ≤ R₀ := by
    nlinarith [hr.1, norm_nonneg ((x : ℂ) + (h : ℂ) * Complex.I)]
  have hx_le : |x| ≤ R₀ := by
    calc |x| = |((x : ℂ) + (h : ℂ) * Complex.I).re| := by simp
      _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      _ ≤ R₀ := hxh
  have hh_le : |h| ≤ R₀ := by
    calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      _ ≤ R₀ := hxh
  exact ⟨hx_le, hh_le⟩

private lemma hasDerivAt_normSq_poly_line (n : ℕ) (Q : ℂ[X]) (θ h r x : ℝ) :
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let z : ℝ → ℂ := fun t => (r : ℂ) * (u * ((t : ℂ) + (h : ℂ) * Complex.I))
    HasDerivAt (fun t : ℝ => Complex.normSq (Q.eval (z t)) - r ^ (2 * n))
      (2 * (starRingEnd ℂ (Q.eval (z x)) * Q.derivative.eval (z x) * ((r : ℂ) * u)).re) x := by
  intro u z
  have hz_deriv : HasDerivAt z ((r : ℂ) * u) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const ((h : ℂ) * Complex.I)
    have h2 : HasDerivAt (fun t : ℝ => ((r : ℂ) * u) * ((t : ℂ) + (h : ℂ) * Complex.I))
        ((r : ℂ) * u * 1) x := h1.const_mul ((r : ℂ) * u)
    simpa [z, mul_assoc] using h2
  have hQ_deriv : HasDerivAt (fun t : ℝ => Q.eval (z t))
      (Q.derivative.eval (z x) * ((r : ℂ) * u)) x :=
    (Q.hasDerivAt (z x)).comp x hz_deriv
  have hre : HasDerivAt (fun t : ℝ => (Q.eval (z t)).re)
      (Q.derivative.eval (z x) * ((r : ℂ) * u)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hQ_deriv
  have him : HasDerivAt (fun t : ℝ => (Q.eval (z t)).im)
      (Q.derivative.eval (z x) * ((r : ℂ) * u)).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hQ_deriv
  have hns : HasDerivAt (fun t : ℝ => Complex.normSq (Q.eval (z t)))
      ((Q.derivative.eval (z x) * ((r : ℂ) * u)).re * (Q.eval (z x)).re +
        (Q.eval (z x)).re * (Q.derivative.eval (z x) * ((r : ℂ) * u)).re +
      ((Q.derivative.eval (z x) * ((r : ℂ) * u)).im * (Q.eval (z x)).im +
        (Q.eval (z x)).im * (Q.derivative.eval (z x) * ((r : ℂ) * u)).im)) x := by
    have heq : (fun t : ℝ => Complex.normSq (Q.eval (z t))) =
        (fun t : ℝ => (Q.eval (z t)).re * (Q.eval (z t)).re +
          (Q.eval (z t)).im * (Q.eval (z t)).im) := by
      ext t; rfl
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  have hsub := hns.sub_const (r ^ (2 * n))
  have hd_eq :
      ((Q.derivative.eval (z x) * ((r : ℂ) * u)).re * (Q.eval (z x)).re +
        (Q.eval (z x)).re * (Q.derivative.eval (z x) * ((r : ℂ) * u)).re +
      ((Q.derivative.eval (z x) * ((r : ℂ) * u)).im * (Q.eval (z x)).im +
        (Q.eval (z x)).im * (Q.derivative.eval (z x) * ((r : ℂ) * u)).im)) =
      2 * (starRingEnd ℂ (Q.eval (z x)) * Q.derivative.eval (z x) * ((r : ℂ) * u)).re := by
    simp only [mul_assoc, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rwa [hd_eq] at hsub

private lemma eventually_ncard_le_at_regular_line {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {R₀ : ℝ}
    (hR₀ : ∀ r ∈ Icc (1 : ℝ) 2, ∀ θ h x : ℝ,
      ‖(C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)).eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      |x| ≤ R₀ ∧ |h| ≤ R₀)
    (θ h : ℝ) {rseq : ℕ → ℝ} (hr_tend : Tendsto rseq atTop (nhds 1))
    (hr_mem : ∀ k, rseq k ∈ Icc (1 : ℝ) 2)
    (hreg : ∀ x : ℝ,
      ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      (starRingEnd ℂ (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))) *
        Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re ≠ 0) :
    ∀ᶠ k in atTop,
      ({x : ℝ | ‖(C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)).eval
        (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard ≤
      ({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard := by
  classical
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let S₁ : Set ℝ := {x : ℝ | ‖Q.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}
  have hS₁_fin : S₁.Finite := (lemniscate_line_roots_finite_and_card_le hn hQm hQd θ h).1
  let z : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * (u * ((p.2 : ℂ) + (h : ℂ) * Complex.I))
  let F : ℝ × ℝ → ℝ := fun p => Complex.normSq (Q.eval (z p)) - p.1 ^ (2 * n)
  let Fx : ℝ × ℝ → ℝ := fun p =>
    2 * (starRingEnd ℂ (Q.eval (z p)) * Q.derivative.eval (z p) * ((p.1 : ℂ) * u)).re
  have hz_cont : Continuous z := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)) := Complex.continuous_ofReal.comp continuous_snd
    exact h1.mul (continuous_const.mul (h2.add continuous_const))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun p : ℝ × ℝ => Complex.normSq (Q.eval (z p))) :=
      Complex.continuous_normSq.comp (Q.continuous.comp hz_cont)
    exact h1.sub (continuous_fst.pow (2 * n))
  have hFx_cont : Continuous Fx := by
    have h1 : Continuous (fun p : ℝ × ℝ => starRingEnd ℂ (Q.eval (z p))) :=
      Complex.continuous_conj.comp (Q.continuous.comp hz_cont)
    have h2 : Continuous (fun p : ℝ × ℝ => Q.derivative.eval (z p)) :=
      Q.derivative.continuous.comp hz_cont
    have h3 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * u) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const
    exact continuous_const.mul (Complex.continuous_re.comp ((h1.mul h2).mul h3))
  -- For each a in S₁, get a small radius δ a > 0 where Fx ≠ 0
  have hδ_ex : ∀ a : ℝ, ∃ δ > 0, a ∈ S₁ →
      ∀ r x : ℝ, |r - 1| < δ → |x - a| < δ → Fx (r, x) ≠ 0 := by
    intro a
    by_cases ha : a ∈ S₁
    · have hFx_ne : Fx (1, a) ≠ 0 := by
        have h1 := hreg a ha
        simp only [Fx, z, Complex.ofReal_one, one_mul]
        exact mul_ne_zero two_ne_zero h1
      have hopen : IsOpen {p : ℝ × ℝ | Fx p ≠ 0} :=
        isOpen_ne.preimage hFx_cont
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (1, a) hFx_ne
      refine ⟨δ, hδ_pos, fun _ r x hr hx => hball ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hr, by simpa [Real.dist_eq] using hx⟩
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ hδ_pos hδ_ne using hδ_ex
  let U : Set ℝ := ⋃ a ∈ hS₁_fin.toFinset, Ioo (a - δ a) (a + δ a)
  have hU_open : IsOpen U := isOpen_biUnion fun a _ => isOpen_Ioo
  let K : Set ℝ := Icc (-R₀) R₀ \ U
  have hK_comp : IsCompact K := isCompact_Icc.diff hU_open
  -- Eventually F (rseq k, x) ≠ 0 for all x in K
  have hK_ev : ∀ᶠ k in atTop, ∀ x ∈ K, F (rseq k, x) ≠ 0 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∀ m : ℕ, ∃ k ≥ m, ∃ x ∈ K, F (rseq k, x) = 0 := by
      intro m
      obtain ⟨k, hk, hx⟩ := Filter.frequently_atTop.mp hnot m
      push Not at hx
      exact ⟨k, hk, hx⟩
    choose kseq hk_ge xseq hx_mem hx_zero using hfreq
    have hrk_tend : Tendsto (fun m => rseq (kseq m)) atTop (nhds 1) :=
      hr_tend.comp (tendsto_atTop_mono hk_ge tendsto_id)
    obtain ⟨x₀, hx₀_K, φ, hφ_mono, hxφ_tend⟩ := hK_comp.tendsto_subseq hx_mem
    have hp_tend : Tendsto (fun j => (rseq (kseq (φ j)), xseq (φ j))) atTop (nhds (1, x₀)) :=
      (hrk_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hxφ_tend
    have hF_tend : Tendsto (fun j => F (rseq (kseq (φ j)), xseq (φ j))) atTop (nhds (F (1, x₀))) :=
      (hF_cont.tendsto (1, x₀)).comp hp_tend
    have hF_zero : F (1, x₀) = 0 := by
      have h0 : (fun j => F (rseq (kseq (φ j)), xseq (φ j))) = fun _ => (0 : ℝ) := by
        ext j; exact hx_zero (φ j)
      rw [h0] at hF_tend
      exact tendsto_nhds_unique hF_tend tendsto_const_nhds
    have hx₀_S₁ : x₀ ∈ S₁ := by
      have h1 : Complex.normSq (Q.eval (u * ((x₀ : ℂ) + (h : ℂ) * Complex.I))) = 1 := by
        have := hF_zero
        simp only [F, z, Complex.ofReal_one, one_mul, one_pow] at this
        linarith
      have h2 : ‖Q.eval (u * ((x₀ : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 = 1 := by
        rwa [← Complex.normSq_eq_norm_sq]
      show ‖Q.eval (u * ((x₀ : ℂ) + (h : ℂ) * Complex.I))‖ = 1
      nlinarith [norm_nonneg (Q.eval (u * ((x₀ : ℂ) + (h : ℂ) * Complex.I)))]
    have hx₀_U : x₀ ∈ U := by
      refine mem_biUnion (hS₁_fin.mem_toFinset.mpr hx₀_S₁) ?_
      exact ⟨by linarith [hδ_pos x₀], by linarith [hδ_pos x₀]⟩
    exact hx₀_K.2 hx₀_U
  -- Eventually |rseq k - 1| < δ a for all a in S₁
  have hδ_ev : ∀ᶠ k in atTop, ∀ a ∈ hS₁_fin.toFinset, |rseq k - 1| < δ a := by
    rw [Finset.eventually_all]
    intro a _
    have hmem : Ioo (1 - δ a) (1 + δ a) ∈ nhds (1 : ℝ) :=
      Ioo_mem_nhds (by linarith [hδ_pos a]) (by linarith [hδ_pos a])
    filter_upwards [hr_tend.eventually hmem] with k hk
    rw [abs_sub_lt_iff]
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
  filter_upwards [hK_ev, hδ_ev] with k hKk hδk
  set Sk : Set ℝ := {x : ℝ | ‖(C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)).eval
    (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}
  have hrk_pos : 0 < rseq k := lt_of_lt_of_le zero_lt_one (hr_mem k).1
  have hSk_in_U : ∀ x ∈ Sk, ∃ a ∈ hS₁_fin.toFinset, x ∈ Ioo (a - δ a) (a + δ a) := by
    intro x hx
    have hx_R₀ : x ∈ Icc (-R₀) R₀ := abs_le.mp (hR₀ (rseq k) (hr_mem k) θ h x hx).1
    have hFx0 : F (rseq k, x) = 0 := (dilated_lemniscate_eval_iff hrk_pos _).mp hx
    have hx_not_K : x ∉ K := fun hxK => hKk x hxK hFx0
    have hx_U : x ∈ U := by
      by_contra hnotU; exact hx_not_K ⟨hx_R₀, hnotU⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx_U
    exact ⟨a, ha, hxa⟩
  let φ : ℝ → ℝ := fun x =>
    if hx : x ∈ Sk then (hSk_in_U x hx).choose else 0
  have hφ_mem : ∀ x ∈ Sk, φ x ∈ S₁ := by
    intro x hx
    simp only [φ, dif_pos hx]
    exact hS₁_fin.mem_toFinset.mp (hSk_in_U x hx).choose_spec.1
  have hφ_ball : ∀ x ∈ Sk, |x - φ x| < δ (φ x) := by
    intro x hx
    simp only [φ, dif_pos hx]
    have hIoo := (hSk_in_U x hx).choose_spec.2
    rw [abs_sub_lt_iff]
    exact ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
  have hφ_inj : InjOn φ Sk := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    set a := φ x₁
    have ha_S₁ : a ∈ S₁ := hφ_mem x₁ hx₁
    have ha_fin : a ∈ hS₁_fin.toFinset := hS₁_fin.mem_toFinset.mpr ha_S₁
    have h1_ball : |x₁ - a| < δ a := hφ_ball x₁ hx₁
    have h2_ball : |x₂ - a| < δ a := by
      have := hφ_ball x₂ hx₂; rwa [← heq] at this
    have hF1 : F (rseq k, x₁) = 0 := (dilated_lemniscate_eval_iff hrk_pos _).mp hx₁
    have hF2 : F (rseq k, x₂) = 0 := (dilated_lemniscate_eval_iff hrk_pos _).mp hx₂
    have hrolle : ∀ y₁ y₂ : ℝ, y₁ < y₂ → |y₁ - a| < δ a → |y₂ - a| < δ a →
        F (rseq k, y₁) = 0 → F (rseq k, y₂) = 0 → False := by
      intro y₁ y₂ hlt hy₁ hy₂ hFy₁ hFy₂
      have hcont_y : ContinuousOn (fun t : ℝ => F (rseq k, t)) (Icc y₁ y₂) :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hlt hcont_y (hFy₁.trans hFy₂.symm)
      have hderiv_c : HasDerivAt (fun t : ℝ => F (rseq k, t)) (Fx (rseq k, c)) c :=
        hasDerivAt_normSq_poly_line n Q θ h (rseq k) c
      have hFxc : Fx (rseq k, c) = 0 := hderiv_c.deriv.symm.trans hc_deriv
      have hc_ball : |c - a| < δ a := by
        rw [abs_sub_lt_iff] at hy₁ hy₂ ⊢
        exact ⟨by linarith [hc_mem.2, hy₂.1], by linarith [hc_mem.1, hy₁.2]⟩
      exact hδ_ne a ha_S₁ (rseq k) c (hδk a ha_fin) hc_ball hFxc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hrolle x₁ x₂ hlt h1_ball h2_ball hF1 hF2
    · exact hrolle x₂ x₁ hgt h2_ball h1_ball hF2 hF1
  calc Sk.ncard = (φ '' Sk).ncard := (hφ_inj.ncard_image).symm
    _ ≤ S₁.ncard := Set.ncard_le_ncard (by rintro _ ⟨x, hx, rfl⟩; exact hφ_mem x hx) hS₁_fin

theorem main_H2 :
    ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
      Filter.liminf (fun r : ℝ =>
        Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)))
        (nhdsWithin 1 (Set.Ioi 1)) ≤
      Erdos114.lemniscateLength Q := by
  intro n hn Q hQm hQd _hcrit
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let rseq : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have hr_gt_one : ∀ k : ℕ, 1 < rseq k := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    dsimp only [rseq]
    linarith
  have hr_mem : ∀ k : ℕ, rseq k ∈ Icc (1 : ℝ) 2 := by
    intro k
    refine ⟨(hr_gt_one k).le, ?_⟩
    dsimp only [rseq]
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hr_tend : Tendsto rseq atTop (nhds 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [rseq] using tendsto_const_nhds.add h0
  have hr_tend_within : Tendsto rseq atTop (nhdsWithin 1 (Set.Ioi 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rseq hr_tend
      (Eventually.of_forall hr_gt_one)
  -- Reduce liminf along nhdsWithin 1 (Ioi 1) to limsup along rseq
  let L : ℝ → ℝ≥0∞ := fun r =>
    Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X))
  have hliminf_le_seq : Filter.liminf L (nhdsWithin 1 (Set.Ioi 1)) ≤
      Filter.liminf (fun k => L (rseq k)) atTop := by
    rw [Filter.liminf_eq, Filter.liminf_eq]
    exact sSup_le_sSup fun a ha => hr_tend_within.eventually ha
  have hseq_le_limsup : Filter.liminf (fun k => L (rseq k)) atTop ≤
      Filter.limsup (fun k => L (rseq k)) atTop :=
    Filter.liminf_le_limsup
  refine le_trans (le_trans hliminf_le_seq hseq_le_limsup) ?_
  -- Apply Crofton identity to Q and Q_r (rseq k)
  let Ncirc : ℂ[X] → ℝ → ℝ → ℝ := fun P θ h =>
    (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)
  have hcroft_Q := crofton_lemniscate_eq_hausdorff hn2 hQm hQd
  have hcroft_Qr : ∀ k : ℕ,
      let Qk := C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)
      (∀ θ : ℝ, Integrable (fun h => Ncirc Qk θ h) volume) ∧
      IntegrableOn (fun θ => ∫ h : ℝ, Ncirc Qk θ h) (Ioo (0 : ℝ) Real.pi) volume ∧
      ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc Qk θ h) =
        2 * L (rseq k) := by
    intro k
    have hrk_pos : 0 < rseq k := lt_of_lt_of_le zero_lt_one (hr_mem k).1
    obtain ⟨hQkm, hQkd⟩ := dilated_poly_monic_and_deg hQm hQd hrk_pos
    have hc := crofton_lemniscate_eq_hausdorff hn2 hQkm hQkd
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  -- Rewrite L P as double lintegral with factor (2 : ENNReal)⁻¹
  have hL_eq_lint : ∀ {P : ℂ[X]},
      (∀ θ : ℝ, Integrable (fun h => Ncirc P θ h) volume) →
      IntegrableOn (fun θ => ∫ h : ℝ, Ncirc P θ h) (Ioo (0 : ℝ) Real.pi) volume →
      ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc P θ h) =
        2 * Erdos114.lemniscateLength P →
      Erdos114.lemniscateLength P =
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc P θ h) := by
    intro P hint_h hint_θ hof
    have hnn_h : ∀ θ : ℝ, 0 ≤ᵐ[volume] fun h => Ncirc P θ h :=
      fun θ => ae_of_all _ fun h => Nat.cast_nonneg _
    have hnn_θ : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] fun θ => ∫ h : ℝ, Ncirc P θ h :=
      ae_of_all _ fun θ => integral_nonneg fun h => Nat.cast_nonneg _
    have hdouble : ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc P θ h) =
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, ENNReal.ofReal (Ncirc P θ h) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_θ hnn_θ]
      refine lintegral_congr fun θ => ?_
      exact ofReal_integral_eq_lintegral_ofReal (hint_h θ) (hnn_h θ)
    have h2 : (2 : ℝ≥0∞)⁻¹ * (2 * Erdos114.lemniscateLength P) = Erdos114.lemniscateLength P := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [← h2, ← hof, hdouble, ← lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by norm_num)]
    refine lintegral_congr fun θ => ?_
    exact (lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by norm_num)).symm
  -- Uniform root bound for r in [1, 2]
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := uniform_dilated_root_bound hn1 hQm hQd
  -- Inner reverse Fatou for every θ
  let g_in : ℝ → ℝ≥0∞ := (Icc (-R₀) R₀).indicator (fun _ => ((2 * n : ℕ) : ℝ≥0∞))
  have hg_in_int : ∫⁻ h : ℝ, g_in h ≠ ⊤ := by
    have heq : ∫⁻ h : ℝ, g_in h = ((2 * n : ℕ) : ℝ≥0∞) * volume (Icc (-R₀) R₀) := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    rw [heq, Real.volume_Icc]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * n)) ENNReal.ofReal_ne_top
  have hpt_dom : ∀ k : ℕ, ∀ θ h : ℝ,
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h) ≤ g_in h := by
    intro k θ h
    set Qk := C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)
    by_cases hh : |h| ≤ R₀
    · have hmem : h ∈ Icc (-R₀) R₀ := abs_le.mp hh
      simp only [g_in, indicator_of_mem hmem]
      have hrk_pos : 0 < rseq k := lt_of_lt_of_le zero_lt_one (hr_mem k).1
      obtain ⟨hQkm, hQkd⟩ := dilated_poly_monic_and_deg hQm hQd hrk_pos
      have hcard : ({x : ℝ | ‖Qk.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard ≤ 2 * n :=
        (lemniscate_line_roots_finite_and_card_le hn1 hQkm hQkd θ h).2
      have h1 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc Qk θ h) ≤ ENNReal.ofReal (Ncirc Qk θ h) := by
        calc (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc Qk θ h)
            ≤ 1 * ENNReal.ofReal (Ncirc Qk θ h) := by
              gcongr; exact ENNReal.inv_le_one.mpr (by norm_num)
          _ = ENNReal.ofReal (Ncirc Qk θ h) := one_mul _
      have h2 : ENNReal.ofReal (Ncirc Qk θ h) ≤ ((2 * n : ℕ) : ℝ≥0∞) := by
        dsimp only [Ncirc]
        rw [ENNReal.ofReal_natCast]
        exact Nat.cast_le.mpr hcard
      exact le_trans h1 h2
    · have hempty : {x : ℝ | ‖Qk.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hx
        exact hh (hR₀ (rseq k) (hr_mem k) θ h x hx).2
      simp [Ncirc, hempty]
  have hinner_le : ∀ θ : ℝ,
      Filter.limsup (fun k => ∫⁻ h : ℝ,
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) atTop ≤
      ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc Q θ h) := by
    intro θ
    have hmeas_k : ∀ k : ℕ, AEMeasurable (fun h : ℝ =>
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) volume := by
      intro k
      exact aemeasurable_const.mul
        ((hcroft_Qr k).1 θ).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hdom_k : ∀ k : ℕ, (fun h : ℝ =>
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) ≤ᵐ[volume] g_in :=
      fun k => ae_of_all _ fun h => hpt_dom k θ h
    have hfatou := limsup_lintegral_le_ae g_in hmeas_k hdom_k hg_in_int
    refine le_trans hfatou (lintegral_mono_ae ?_)
    filter_upwards [hcroft_Q.2.2.2 θ] with h hreg
    have hev := eventually_ncard_le_at_regular_line hn1 hQm hQd hR₀ θ h hr_tend hr_mem hreg
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with k hk
    gcongr
    dsimp only [Ncirc]
    exact Nat.cast_le.mpr hk
  -- Outer reverse Fatou on Ioo 0 pi
  let G_out : ℝ → ℝ≥0∞ := fun _ => ∫⁻ h : ℝ, g_in h
  have hG_out_int : ∫⁻ θ in Ioo (0 : ℝ) Real.pi, G_out θ ≠ ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hg_in_int measure_Ioo_lt_top.ne
  have hmeas_out : ∀ k : ℕ, AEMeasurable (fun θ : ℝ =>
      ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h))
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
    intro k
    have heq : (fun θ : ℝ => ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
          (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) =
        (fun θ : ℝ => (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
          (∫ h : ℝ, Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) := by
      ext θ
      rw [lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by norm_num),
        ← ofReal_integral_eq_lintegral_ofReal ((hcroft_Qr k).1 θ)
          (ae_of_all _ fun h => Nat.cast_nonneg _)]
    rw [heq]
    exact aemeasurable_const.mul (hcroft_Qr k).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdom_out : ∀ k : ℕ, (fun θ : ℝ =>
      ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] G_out :=
    fun k => ae_of_all _ fun θ => lintegral_mono fun h => hpt_dom k θ h
  have hL_seq_eq : (fun k => L (rseq k)) = fun k =>
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h) := by
    ext k
    exact hL_eq_lint (hcroft_Qr k).1 (hcroft_Qr k).2.1 (hcroft_Qr k).2.2
  have hL_Q_eq : Erdos114.lemniscateLength Q =
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc Q θ h) :=
    hL_eq_lint hcroft_Q.1 hcroft_Q.2.1 hcroft_Q.2.2.1
  rw [hL_seq_eq, hL_Q_eq]
  exact le_trans (limsup_lintegral_le_ae G_out hmeas_out hdom_out hG_out_int)
    (lintegral_mono hinner_le)

end
end OMA.Erdos114CroftonLemniscate

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.Erdos114CroftonLemniscate.main_H2
