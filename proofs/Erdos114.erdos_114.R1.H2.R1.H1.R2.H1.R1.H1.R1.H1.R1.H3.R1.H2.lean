import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R2.H1:
Crofton length identity for lemniscates on the punctured circle M(R).
-/

namespace OMA.Erdos114CroftonLemniscate

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Real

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
      2 * Erdos114.lemniscateLength P := by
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
  refine ⟨hint_h, hint_θ, ?_⟩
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
  exact hofReal_eq

-- Section 4: Polya projection inequality (volume (re '' {|P| <= 1}) <= 4)

private lemma fin_sum_card_Ioi_mul_two (m : ℕ) :
    2 * ∑ i : Fin m, (Finset.Ioi i).card = m * (m - 1) := by
  have hpair : ∀ i : Fin m, (Finset.Iio i).card + (Finset.Ioi i).card = m - 1 := by
    intro i
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Iio] at hx1; rw [Finset.mem_Ioi] at hx2
      exact lt_asymm hx1 hx2
    have hunion : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ne_iff_lt_or_gt.symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  have hsymm : ∑ i : Fin m, (Finset.Iio i).card = ∑ i : Fin m, (Finset.Ioi i).card := by
    have h1 : ∑ i : Fin m, (Finset.Iio i).card =
        ∑ i : Fin m, ∑ j : Fin m, if j < i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]; congr 1; ext j; simp
    have h2 : ∑ i : Fin m, (Finset.Ioi i).card =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]; congr 1; ext j; simp
    rw [h1, h2, Finset.sum_comm]
  have htot : ∑ i : Fin m, ((Finset.Iio i).card + (Finset.Ioi i).card) = m * (m - 1) := by
    simp_rw [hpair]; simp
  rw [Finset.sum_add_distrib, hsymm, ← two_mul] at htot
  exact htot

private lemma prod_erase_eq_sq_prod_Ioi {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsymm : ∀ i j, f i j = f j i) :
    (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f i j) ^ 2 := by
  have hsplit : ∀ i : Fin m,
      ∏ j ∈ Finset.univ.erase i, f i j =
        (∏ j ∈ Finset.Iio i, f i j) * (∏ j ∈ Finset.Ioi i, f i j) := by
    intro i
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Iio] at hx1; rw [Finset.mem_Ioi] at hx2
      exact lt_asymm hx1 hx2
    have hunion : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ne_iff_lt_or_gt.symm
    rw [← hunion, Finset.prod_union hdisj]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, sq]
  congr 1
  have h1 : ∀ i : Fin m, ∏ j ∈ Finset.Iio i, f i j =
      ∏ j : Fin m, if j < i then f i j else 1 := fun i => by
    rw [← Finset.prod_filter]; congr 1; ext j; simp
  have h2 : ∀ j : Fin m, ∏ i ∈ Finset.Ioi j, f j i =
      ∏ i : Fin m, if j < i then f j i else 1 := fun j => by
    rw [← Finset.prod_filter]; congr 1; ext i; simp
  simp_rw [h1, h2]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> [exact hsymm i j; rfl]

private lemma derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) :
    (∏ k ∈ s, (X - C (u k))).derivative =
      ∑ k ∈ s, ∏ l ∈ s.erase k, (X - C (u l)) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]

private lemma chebyshev_vandermonde_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    let u : Fin m → ℝ := fun j => Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))
    (∀ j : Fin m, -1 < u j ∧ u j < 1) ∧
    (1 : ℝ) ≤ (2 : ℝ) ^ (m * (m - 1)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 := by
  intro u
  let θ : Fin m → ℝ := fun j => (2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hθ_bounds : ∀ j : Fin m, 0 < θ j ∧ θ j < Real.pi := by
    intro j
    have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
    constructor
    · dsimp only [θ]; positivity
    · dsimp only [θ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      nlinarith [Real.pi_pos]
  have hu_bounds : ∀ j : Fin m, -1 < u j ∧ u j < 1 := by
    intro j
    have h1 := hθ_bounds j
    constructor
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨le_of_lt h1.1, le_of_lt h1.2⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ h1.2
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt h1.1, le_of_lt h1.2⟩ h1.1
  refine ⟨hu_bounds, ?_⟩
  have hθ_strictMono : StrictMono θ := by
    intro i j hij
    dsimp only [θ]
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Real.strictAntiOn_cos ⟨le_of_lt (hθ_bounds i).1, le_of_lt (hθ_bounds i).2⟩
        ⟨le_of_lt (hθ_bounds j).1, le_of_lt (hθ_bounds j).2⟩ (hθ_strictMono hlt)
      exact ne_of_gt h1 hij
    · have h1 := Real.strictAntiOn_cos ⟨le_of_lt (hθ_bounds j).1, le_of_lt (hθ_bounds j).2⟩
        ⟨le_of_lt (hθ_bounds i).1, le_of_lt (hθ_bounds i).2⟩ (hθ_strictMono hgt)
      exact ne_of_lt h1 hij
  let T : ℝ[X] := Polynomial.Chebyshev.T ℝ (m : ℤ)
  have hT_deg : T.natDegree = m := by
    simp [T, Polynomial.Chebyshev.natDegree_T]
  have hT_lc : T.leadingCoeff = (2 : ℝ) ^ (m - 1) := by
    simp [T, Polynomial.Chebyshev.leadingCoeff_T]
  have hmθ : ∀ j : Fin m, (m : ℝ) * θ j = (j.1 : ℝ) * Real.pi + Real.pi / 2 := by
    intro j; dsimp only [θ]; field_simp
  have hT_root : ∀ j : Fin m, T.eval (u j) = 0 := by
    intro j
    dsimp only [T, u]
    rw [Polynomial.Chebyshev.T_real_cos]
    simp only [Int.cast_natCast]
    rw [hmθ j, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  let D : ℝ[X] := ∏ j : Fin m, (X - C (u j))
  have hD_monic : D.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hD_deg : D.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp
  have hD_dvd : D ∣ T := by
    refine Finset.prod_dvd_of_coprime ?_ (fun j _ => Polynomial.dvd_iff_isRoot.mpr (hT_root j))
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hij (hu_inj h))))
  obtain ⟨R, hTR⟩ := hD_dvd
  have hT_ne : T ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hT_lc
    exact (pow_ne_zero (m - 1) (by norm_num : (2 : ℝ) ≠ 0)) hT_lc.symm
  have hR_ne : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hTR; exact hT_ne hTR
  have hR_deg : R.natDegree = 0 := by
    have h1 := congr_arg Polynomial.natDegree hTR
    rw [Polynomial.natDegree_mul hD_monic.ne_zero hR_ne, hT_deg, hD_deg] at h1
    omega
  have hR_eq : R = C ((2 : ℝ) ^ (m - 1)) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    have hlc := congr_arg Polynomial.leadingCoeff hTR
    rw [Polynomial.leadingCoeff_mul, hD_monic.leadingCoeff, one_mul, hT_lc,
      Polynomial.leadingCoeff, hR_deg] at hlc
    rw [← hlc]
  have hT_fact : T = C ((2 : ℝ) ^ (m - 1)) * ∏ j : Fin m, (X - C (u j)) := by
    rw [hTR, hR_eq, mul_comm]
  have hT'_eval : ∀ j : Fin m,
      T.derivative.eval (u j) = (2 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.univ.erase j, (u j - u k) := by
    intro j
    rw [hT_fact, Polynomial.derivative_C_mul, derivative_prod_X_sub_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    · intro k _ hkj
      rw [Polynomial.eval_prod]
      have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
      rw [Finset.prod_eq_zero hj_mem (by simp)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hT'_ge_one : ∀ j : Fin m, 1 ≤ |T.derivative.eval (u j)| := by
    intro j
    have hfun : (fun t : ℝ => T.eval (Real.cos t)) = (fun t : ℝ => Real.cos ((m : ℝ) * t)) := by
      ext t
      dsimp only [T]
      rw [Polynomial.Chebyshev.T_real_cos]
      simp
    have hT_deriv : HasDerivAt (fun x : ℝ => T.eval x) (T.derivative.eval (u j)) (u j) :=
      T.hasDerivAt (u j)
    have hd1 : HasDerivAt (fun t : ℝ => T.eval (Real.cos t))
        (T.derivative.eval (u j) * (-Real.sin (θ j))) (θ j) := by
      simpa [Function.comp_def] using hT_deriv.comp (θ j) (Real.hasDerivAt_cos (θ j))
    have hd2 : HasDerivAt (fun t : ℝ => Real.cos ((m : ℝ) * t))
        (-Real.sin ((m : ℝ) * θ j) * (m : ℝ)) (θ j) := by
      have hlin : HasDerivAt (fun t : ℝ => (m : ℝ) * t) (m : ℝ) (θ j) := by
        simpa using (hasDerivAt_id (θ j)).const_mul (m : ℝ)
      exact (Real.hasDerivAt_cos ((m : ℝ) * θ j)).comp (θ j) hlin
    rw [hfun] at hd1
    have heq := hd1.unique hd2
    have hsin_pos : 0 < Real.sin (θ j) := Real.sin_pos_of_pos_of_lt_pi (hθ_bounds j).1 (hθ_bounds j).2
    have hsin_le : Real.sin (θ j) ≤ 1 := Real.sin_le_one (θ j)
    have hsin_m : |Real.sin ((m : ℝ) * θ j)| = 1 := by
      rw [hmθ j, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      simp [abs_pow]
    have habs : |T.derivative.eval (u j)| * Real.sin (θ j) = (m : ℝ) := by
      have h1 := congr_arg abs heq
      simp only [abs_mul, abs_neg, abs_of_pos hsin_pos, hsin_m, one_mul, abs_of_pos hm_pos] at h1
      exact h1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [abs_nonneg (T.derivative.eval (u j))]
  have hprod_ge : (1 : ℝ) ≤ ∏ j : Fin m, |T.derivative.eval (u j)| :=
    Finset.one_le_prod (fun j _ => hT'_ge_one j)
  have hprod_eq : (∏ j : Fin m, |T.derivative.eval (u j)|) =
      (2 : ℝ) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 := by
    have hstep : ∀ j : Fin m, |T.derivative.eval (u j)| =
        (2 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.univ.erase j, |u j - u k| := fun j => by
      rw [hT'_eval j, abs_mul, abs_of_nonneg (by positivity), Finset.abs_prod]
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm (m - 1) m,
      prod_erase_eq_sq_prod_Ioi (fun i j => |u i - u j|) (fun i j => abs_sub_comm _ _)]
    congr 2
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => abs_sub_comm _ _
  linarith

private lemma vandermonde_upper_bound {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n)
    {R : ℝ} (hR : 1 ≤ R) (hR_bound : ∀ z : ℂ, ‖P.eval z‖ ≤ 1 → ‖z‖ ≤ R)
    {m : ℕ} (z : Fin m → ℂ) (hz : ∀ j : Fin m, ‖P.eval (z j)‖ ≤ 1) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) ≤ ((m : ℝ) * R ^ n) ^ m := by
  let q : Fin m → ℂ[X] := fun r => X ^ (r.1 % n) * P ^ (r.1 / n)
  have hq_monic : ∀ r : Fin m, (q r).Monic := fun r =>
    (Polynomial.monic_X_pow _).mul (hPm.pow _)
  have hq_deg : ∀ r : Fin m, (q r).natDegree = r.1 := fun r => by
    dsimp only [q]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ hPm.ne_zero), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_pow, hPd, mul_comm (r.1 / n) n, Nat.mod_add_div]
  let V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde z
  let U : Matrix (Fin m) (Fin m) ℂ := fun s r => (q r).coeff s.1
  have hU_tri : U.IsUpperTriangular := by
    intro s r hlt
    dsimp only [U]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq_deg r]; exact hlt)
  have hU_diag : ∀ r : Fin m, U r r = 1 := fun r => by
    dsimp only [U]
    rw [← hq_deg r, ← Polynomial.leadingCoeff, (hq_monic r).leadingCoeff]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [hU_diag]
  let A : Matrix (Fin m) (Fin m) ℂ := V * U
  have hA_det : A.det = V.det := by
    rw [Matrix.det_mul, hU_det, mul_one]
  have hA_entry : ∀ j r : Fin m, A j r = (q r).eval (z j) := by
    intro j r
    change (V * U) j r = (q r).eval (z j)
    rw [Matrix.mul_apply]
    simp only [V, U, Matrix.vandermonde_apply]
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (hq_deg r) r.2)]
    rw [← Fin.sum_univ_eq_sum_range (fun k => (q r).coeff k * z j ^ k) m]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hA_norm : ∀ j r : Fin m, ‖A j r‖ ≤ R ^ n := by
    intro j r
    rw [hA_entry j r]
    dsimp only [q]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
      norm_mul, norm_pow, norm_pow]
    have hzR : ‖z j‖ ≤ R := hR_bound (z j) (hz j)
    have h1 : ‖z j‖ ^ (r.1 % n) ≤ R ^ n :=
      (pow_le_pow_left₀ (norm_nonneg _) hzR _).trans
        (pow_le_pow_right₀ hR (le_of_lt (Nat.mod_lt r.1 (by omega))))
    have h2 : ‖P.eval (z j)‖ ^ (r.1 / n) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (hz j)
    calc ‖z j‖ ^ (r.1 % n) * ‖P.eval (z j)‖ ^ (r.1 / n)
        ≤ R ^ n * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = R ^ n := mul_one _
  have hdet_le : ‖A.det‖ ≤ ((m : ℝ) * R ^ n) ^ m := by
    rw [Matrix.det_apply]
    calc ‖∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ j : Fin m, A (σ j) j‖
        ≤ ∑ σ : Equiv.Perm (Fin m), ‖Equiv.Perm.sign σ • ∏ j : Fin m, A (σ j) j‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ j : Fin m, ‖A (σ j) j‖ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
      _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ _j : Fin m, R ^ n :=
          Finset.sum_le_sum fun σ _ => Finset.prod_le_prod (fun j _ => norm_nonneg _)
            (fun j _ => hA_norm (σ j) j)
      _ = (m.factorial : ℝ) * (R ^ n) ^ m := by
          simp [Fintype.card_perm]
      _ ≤ (m : ℝ) ^ m * (R ^ n) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.factorial_le_pow m
      _ = ((m : ℝ) * R ^ n) ^ m := by rw [mul_pow]
  have hV_norm : ‖V.det‖ = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ := by
    rw [Matrix.det_vandermonde, norm_prod]
    exact Finset.prod_congr rfl fun i _ => norm_prod _ _
  rw [← hV_norm, ← hA_det]
  exact hdet_le

private lemma polya_projection_measure_le_four {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let K : Set ℝ := Complex.re '' {z : ℂ | ‖P.eval z‖ ≤ 1}
    MeasurableSet K ∧ volume K ≤ ENNReal.ofReal 4 := by
  intro K
  let E : Set ℂ := {z : ℂ | ‖P.eval z‖ ≤ 1}
  obtain ⟨R₀, hR₀_pos, hR₀_bound⟩ := poly_norm_bound_of_eval_le hPm (by omega) 1 (by norm_num)
  let R : ℝ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_bound : ∀ z : ℂ, ‖P.eval z‖ ≤ 1 → ‖z‖ ≤ R := fun z hz =>
    (hR₀_bound z hz).trans (le_max_right _ _)
  have hE_closed : IsClosed E := isClosed_le P.continuous.norm continuous_const
  have hE_sub : E ⊆ Metric.closedBall (0 : ℂ) R := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR_bound z hz
  have hE_compact : IsCompact E := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hE_closed hE_sub
  have hK_compact : IsCompact K := hE_compact.image Complex.continuous_re
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  refine ⟨hK_meas, ?_⟩
  have hK_sub : K ⊆ Set.Icc (-R) R := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans (hR_bound z hz)
    exact abs_le.mp h1
  have hK_fin : volume K ≠ ⊤ := ne_of_lt hK_compact.measure_lt_top
  let L : ℝ := (volume K).toReal
  have hL_eq : volume K = ENNReal.ofReal L := (ENNReal.ofReal_toReal hK_fin).symm
  rw [hL_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hgt
  push Not at hgt
  have hL_pos : 0 < L := by linarith
  let φ : ℝ → ℝ := fun x => (volume (K ∩ Set.Iic x)).toReal
  have hφ_fin : ∀ x : ℝ, volume (K ∩ Set.Iic x) ≠ ⊤ := fun x =>
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hK_compact.measure_lt_top)
  have hφ_mono : Monotone φ := fun x y hxy =>
    ENNReal.toReal_mono (hφ_fin y) (measure_mono (Set.inter_subset_inter_right K (Set.Iic_subset_Iic.mpr hxy)))
  have hφ_lip : ∀ x y : ℝ, |φ x - φ y| ≤ |x - y| := by
    have hle : ∀ a b : ℝ, a ≤ b → φ b - φ a ≤ b - a := by
      intro a b hab
      have hunion : K ∩ Set.Iic b = (K ∩ Set.Iic a) ∪ (K ∩ Set.Ioc a b) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro ⟨htK, htb⟩
          rcases le_or_gt t a with hta | hta
          · exact Or.inl ⟨htK, hta⟩
          · exact Or.inr ⟨htK, hta, htb⟩
        · rintro (⟨htK, hta⟩ | ⟨htK, _, htb⟩)
          · exact ⟨htK, hta.trans hab⟩
          · exact ⟨htK, htb⟩
      have hdisj : Disjoint (K ∩ Set.Iic a) (K ∩ Set.Ioc a b) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        exact not_lt.mpr ht1.2 ht2.2.1
      have hmeas_add : volume (K ∩ Set.Iic b) =
          volume (K ∩ Set.Iic a) + volume (K ∩ Set.Ioc a b) := by
        rw [hunion, measure_union hdisj (hK_meas.inter measurableSet_Ioc)]
      have hfin_Ioc : volume (K ∩ Set.Ioc a b) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hK_compact.measure_lt_top)
      have htoReal : φ b = φ a + (volume (K ∩ Set.Ioc a b)).toReal := by
        dsimp only [φ]
        rw [hmeas_add, ENNReal.toReal_add (hφ_fin a) hfin_Ioc]
      have hIoc_le : (volume (K ∩ Set.Ioc a b)).toReal ≤ b - a := by
        have h1 : volume (K ∩ Set.Ioc a b) ≤ volume (Set.Ioc a b) :=
          measure_mono Set.inter_subset_right
        rw [Real.volume_Ioc] at h1
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h2
      linarith
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (hφ_mono hxy)), abs_of_nonpos (sub_nonpos.mpr hxy),
        neg_sub, neg_sub]
      exact hle x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (hφ_mono hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hle y x hyx
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (hφ_lip y x) hy⟩
  have hφ_lo : φ (-R - 1) = 0 := by
    dsimp only [φ]
    have hemp : K ∩ Set.Iic (-R - 1) = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      intro htK htle; linarith [(hK_sub htK).1]
    rw [hemp, measure_empty, ENNReal.toReal_zero]
  have hφ_hi : φ (R + 1) = L := by
    dsimp only [φ, L]
    have heq : K ∩ Set.Iic (R + 1) = K :=
      Set.inter_eq_left.mpr fun t ht => le_trans (hK_sub ht).2 (by linarith)
    rw [heq]
  have hφ_surj : ∀ t ∈ Set.Ioo (0 : ℝ) L, ∃ x ∈ K, φ x = t := by
    intro t ht
    let S : Set ℝ := {y : ℝ | t ≤ φ y}
    have hS_ne : S.Nonempty := ⟨R + 1, by show t ≤ φ (R + 1); rw [hφ_hi]; exact le_of_lt ht.2⟩
    have hS_bdd : BddBelow S := ⟨-R - 1, fun y hy => by
      by_contra hlt; push Not at hlt
      have h1 : φ y ≤ φ (-R - 1) := hφ_mono (le_of_lt hlt)
      rw [hφ_lo] at h1
      linarith [ht.1, show t ≤ φ y from hy]⟩
    let x := sInf S
    have hS_closed : IsClosed S := isClosed_le continuous_const hφ_cont
    have hx_mem : x ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hφx : φ x = t := by
      refine le_antisymm ?_ hx_mem
      by_contra hgt_t; push Not at hgt_t
      have hδ : 0 < φ x - t := by linarith
      obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuous_iff.mp hφ_cont x ((φ x - t) / 2) (by linarith)
      have hlt_x : t ≤ φ (x - δ / 2) := by
        have hd := hδ_cont (x - δ / 2) (by
          rw [Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
          linarith)
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have hle_inf : x ≤ x - δ / 2 := csInf_le hS_bdd hlt_x
      linarith
    have hxK : x ∈ K := by
      by_contra hxnot
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl x hxnot
      have heq_inter : K ∩ Set.Iic (x - δ / 2) = K ∩ Set.Iic x := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · rintro ⟨hyK, hyle⟩; exact ⟨hyK, by linarith⟩
        · rintro ⟨hyK, hyle⟩
          refine ⟨hyK, ?_⟩
          by_contra hgt_y; push Not at hgt_y
          have hyball : y ∈ Metric.ball x δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith
          exact hball hyball hyK
      have hφ_prev : φ (x - δ / 2) = t := by
        rw [← hφx]; dsimp only [φ]; rw [heq_inter]
      have hle_inf : x ≤ x - δ / 2 := csInf_le hS_bdd (le_of_eq hφ_prev.symm)
      linarith
    exact ⟨x, hxK, hφx⟩
  have hpow_bound : ∀ m : ℕ, 1 ≤ m → (L / 4) ^ (m - 1) ≤ ((m : ℝ) * R ^ n) ^ 2 := by
    intro m hm
    obtain ⟨hu_bounds, hcheb⟩ := chebyshev_vandermonde_lower_bound m hm
    let u : Fin m → ℝ := fun j => Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))
    let t : Fin m → ℝ := fun j => (L / 2) * (1 + u j)
    have ht_mem : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) L := fun j => by
      dsimp only [t]
      constructor <;> nlinarith [(hu_bounds j).1, (hu_bounds j).2]
    have hex_z : ∀ j : Fin m, ∃ z : ℂ, ‖P.eval z‖ ≤ 1 ∧ φ z.re = t j := by
      intro j
      obtain ⟨x, ⟨z, hzE, rfl⟩, hφz⟩ := hφ_surj (t j) (ht_mem j)
      exact ⟨z, hzE, hφz⟩
    choose z hzE hφz using hex_z
    have hdist : ∀ i j : Fin m, (L / 2) * |u j - u i| ≤ ‖z j - z i‖ := by
      intro i j
      have h1 : (L / 2) * |u j - u i| = |t j - t i| := by
        dsimp only [t]
        rw [show (L / 2) * (1 + u j) - (L / 2) * (1 + u i) = (L / 2) * (u j - u i) by ring,
          abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L / 2)]
      rw [h1, ← hφz j, ← hφz i]
      calc |φ (z j).re - φ (z i).re|
          ≤ |(z j).re - (z i).re| := hφ_lip _ _
        _ = |(z j - z i).re| := by simp
        _ ≤ ‖z j - z i‖ := Complex.abs_re_le_norm _
    have hprod_le :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) ≤
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ :=
      Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => by positivity)
        fun i _ => Finset.prod_le_prod (fun j _ => by positivity) fun j _ => hdist i j
    have hprod_factor :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) ^ 2 =
          (L / 2) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 := by
      have hinner : ∀ i : Fin m,
          (∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) =
            (L / 2) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, |u j - u i| := fun i => by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul,
        mul_comm _ 2, fin_sum_card_Ioi_mul_two m]
    have hupper := vandermonde_upper_bound hn hPm hPd hR1 hR_bound z hzE
    have hsq_le :
        (L / 2) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 ≤
          (((m : ℝ) * R ^ n) ^ 2) ^ m := by
      have h1 : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) ^ 2 ≤
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          hprod_le 2
      have h2 : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) ^ 2 ≤
          (((m : ℝ) * R ^ n) ^ m) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          hupper 2
      rw [← hprod_factor]
      calc (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) ^ 2
          ≤ (((m : ℝ) * R ^ n) ^ m) ^ 2 := h1.trans h2
        _ = (((m : ℝ) * R ^ n) ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm m 2]
    have hL4_pow : ((L / 4) ^ (m - 1)) ^ m ≤ (((m : ℝ) * R ^ n) ^ 2) ^ m := by
      rw [← pow_mul, mul_comm (m - 1) m]
      have hdiv : (L / 4) ^ (m * (m - 1)) * (2 : ℝ) ^ (m * (m - 1)) = (L / 2) ^ (m * (m - 1)) := by
        rw [← mul_pow]; congr 1; ring
      calc (L / 4) ^ (m * (m - 1))
          ≤ (L / 4) ^ (m * (m - 1)) *
              ((2 : ℝ) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2) :=
            le_mul_of_one_le_right (by positivity) hcheb
        _ = (L / 2) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 := by
            rw [← mul_assoc, hdiv]
        _ ≤ (((m : ℝ) * R ^ n) ^ 2) ^ m := hsq_le
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0)).mp hL4_pow
  set δ : ℝ := L / 4 - 1
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set M : ℝ := R ^ n
  have hM : 1 ≤ M := one_le_pow₀ hR1
  obtain ⟨m, hm⟩ := exists_nat_gt (max 6 (48 * M ^ 2 / δ ^ 3))
  have hm6 : (6 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm_big : 48 * M ^ 2 / δ ^ 3 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm4 : 4 ≤ m := by
    exact_mod_cast (show (4 : ℝ) ≤ (m : ℝ) by linarith)
  have hbinom : (((m - 1).choose 3 : ℕ) : ℝ) * δ ^ 3 ≤ (1 + δ) ^ (m - 1) := by
    rw [add_comm, add_pow]
    have h3 : 3 ∈ Finset.range ((m - 1) + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => δ ^ j * (1 : ℝ) ^ ((m - 1) - j) * ((m - 1).choose j : ℝ))
      (fun j _ => by positivity) h3
    simp only [one_pow, mul_one] at hle ⊢
    linarith
  have hchoose : (((m - 1).choose 3 : ℕ) : ℝ) * 6 = ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ) := by
    have hnat : (m - 1).choose 3 * 6 = (m - 1) * (m - 2) * (m - 3) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (m - 1) 3
      have h2 : (m - 1).descFactorial 3 = (m - 1) * (m - 2) * (m - 3) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
        have ha : m - 1 - 1 = m - 2 := by omega
        have hb : m - 1 - 2 = m - 3 := by omega
        rw [ha, hb]; ring
      have h3 : (3 : ℕ).factorial = 6 := by decide
      rw [h1, h3] at h2
      linarith
    exact_mod_cast hnat
  have hm_cast1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hm_cast2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
  have hm_cast3 : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_ofNat]
  have hcub : ((m : ℝ) ^ 3 / 48) * δ ^ 3 ≤ (L / 4) ^ (m - 1) := by
    have h1 : (m : ℝ) / 2 ≤ (m : ℝ) - 3 := by linarith
    have h2 : (m : ℝ) / 2 ≤ (m : ℝ) - 2 := by linarith
    have h3 : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
    have hprod_ge : (m : ℝ) ^ 3 / 8 ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
      have hpos : 0 ≤ (m : ℝ) / 2 := by linarith
      have ha : ((m : ℝ) / 2) * ((m : ℝ) / 2) ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) :=
        mul_le_mul h3 h2 hpos (by linarith)
      have hb : (((m : ℝ) / 2) * ((m : ℝ) / 2)) * ((m : ℝ) / 2) ≤
          (((m : ℝ) - 1) * ((m : ℝ) - 2)) * ((m : ℝ) - 3) :=
        mul_le_mul ha h1 hpos (by nlinarith)
      linarith
    rw [hm_cast1, hm_cast2, hm_cast3] at hchoose
    have hch_ge : (m : ℝ) ^ 3 / 48 ≤ (((m - 1).choose 3 : ℕ) : ℝ) := by linarith
    have hL4_eq : L / 4 = 1 + δ := by dsimp only [δ]; ring
    rw [hL4_eq]
    exact (mul_le_mul_of_nonneg_right hch_ge (by positivity)).trans hbinom
  have hup := hpow_bound m (by omega)
  have hM_mul : 48 * M ^ 2 < (m : ℝ) * δ ^ 3 := by
    rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 3)] at hm_big
  have hcontra : ((m : ℝ) * M) ^ 2 < ((m : ℝ) ^ 3 / 48) * δ ^ 3 := by
    have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  linarith


-- Section 5: Universal 4 * pi * n lemniscate length bound (Polya 1928)

private lemma universal_lemniscate_bound {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) :
    Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (4 * Real.pi * (n : ℝ)) := by
  obtain ⟨hint_h, hint_θ, hofReal_eq⟩ := crofton_lemniscate_eq_hausdorff hn hQm hQd
  dsimp only at hint_h hint_θ hofReal_eq
  have hinner_le : ∀ θ : ℝ,
      (∫ h : ℝ, (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)) ≤
      (2 * n : ℝ) * 4 := by
    intro θ
    let u : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    let L : ℂ[X] := C u * X
    have hL_deg : L.natDegree = 1 := by
      dsimp only [L]
      rw [Polynomial.natDegree_C_mul hu_ne, Polynomial.natDegree_X]
    have hL_lead : L.leadingCoeff = u := by
      dsimp only [L]
      rw [Polynomial.leadingCoeff_C_mul_X]
    let P : ℂ[X] := C (u⁻¹ ^ n) * Q.comp L
    have hP_deg : P.natDegree = n := by
      dsimp only [P]
      have hcomp_deg : (Q.comp L).natDegree = n := by
        rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
      rw [Polynomial.natDegree_C_mul (pow_ne_zero n (inv_ne_zero hu_ne)), hcomp_deg]
    have hP_monic : P.Monic := by
      dsimp only [P]
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hQm.leadingCoeff, one_mul,
        hL_lead, hQd, ← mul_pow, inv_mul_cancel₀ hu_ne, one_pow]
    obtain ⟨hK_meas, hK_vol⟩ := polya_projection_measure_le_four (by omega) hP_monic hP_deg
    let K : Set ℝ := Complex.re '' {z : ℂ | ‖P.eval z‖ ≤ 1}
    have hK_fin : volume K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK_vol
    have hpt : ∀ h : ℝ,
        (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ) ≤
        K.indicator (fun _ => (2 * n : ℝ)) h := by
      intro h
      by_cases hhK : h ∈ K
      · rw [Set.indicator_of_mem hhK]
        have hfin_card := lemniscate_line_roots_finite_and_card_le (by omega) hQm hQd θ h
        exact_mod_cast hfin_card.2
      · rw [Set.indicator_of_notMem hhK]
        have hemp : {x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hx
          apply hhK
          let z : ℂ := (h : ℂ) - (x : ℂ) * Complex.I
          refine ⟨z, ?_, by simp [z]⟩
          show ‖P.eval z‖ ≤ 1
          have huz : u * z = Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) := by
            dsimp only [u, z]; ring_nf; rw [Complex.I_sq]; ring
          have hPz : P.eval z = u⁻¹ ^ n * Q.eval (u * z) := by
            simp [P, L, Polynomial.eval_comp]
          rw [hPz, norm_mul, norm_pow, norm_inv, hu_norm, inv_one, one_pow, one_mul, huz, hx]
        rw [hemp, Set.ncard_empty]; simp
    have hind_int : Integrable (K.indicator (fun _ => (2 * n : ℝ))) volume :=
      (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
    calc ∫ h : ℝ, (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)
        ≤ ∫ h : ℝ, K.indicator (fun _ => (2 * n : ℝ)) h :=
          integral_mono (hint_h θ) hind_int hpt
      _ = (volume K).toReal * (2 * n : ℝ) := by
          rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ 4 * (2 * n : ℝ) := by
          gcongr
          exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hK_vol
      _ = (2 * n : ℝ) * 4 := by ring
  have houter_le :
      (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ,
        (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)) ≤
      2 * (4 * Real.pi * (n : ℝ)) := by
    calc ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ,
          (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)
        ≤ ∫ _θ in Ioo (0 : ℝ) Real.pi, ((2 * n : ℝ) * 4) :=
          setIntegral_mono_on hint_θ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun θ _ => hinner_le θ
      _ = Real.pi * ((2 * n : ℝ) * 4) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal Real.pi_pos.le]
      _ = 2 * (4 * Real.pi * (n : ℝ)) := by ring
  have h2_le : 2 * Erdos114.lemniscateLength Q ≤ 2 * ENNReal.ofReal (4 * Real.pi * (n : ℝ)) := by
    rw [← hofReal_eq]
    calc ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ,
          (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ))
        ≤ ENNReal.ofReal (2 * (4 * Real.pi * (n : ℝ))) := ENNReal.ofReal_le_ofReal houter_le
      _ = 2 * ENNReal.ofReal (4 * Real.pi * (n : ℝ)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp h2_le

end
end OMA.Erdos114CroftonLemniscate

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro n hn p hpm hpd
  exact OMA.Erdos114CroftonLemniscate.universal_lemniscate_bound (by omega) hpm hpd
