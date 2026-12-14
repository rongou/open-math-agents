import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1.H2 (same statement and proof as step
R1.H2.R1.H1.R1.H1.R1.H2):
the lemniscate {z : C | ‖z^n - 1‖ = 1} has 1D Hausdorff measure at least
2^(1/n) * sqrt(pi) * Gamma(1/(2n)) / Gamma((1 + 1/n)/2).
-/

namespace OMA.Erdos114ModelLength

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

-- Section 1: 1D Hausdorff measure lower bound for injective C^1 curves in C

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

private def petalRadius (n : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ))

private def petalCurve (n : ℕ) (t : ℝ) : ℂ :=
  (petalRadius n t : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

private def petalDeriv (n : ℕ) (t : ℝ) : ℂ :=
  (petalRadius n t : ℂ) *
    ((-(Real.sin ((n : ℝ) * t) / Real.cos ((n : ℝ) * t)) : ℝ) + Complex.I) *
      Complex.exp ((t : ℂ) * Complex.I)

private def rotFactor (n k : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) * Complex.I)

private lemma cos_mul_pos_of_mem {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) :
    0 < Real.cos ((n : ℝ) * t) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have h1 := mul_lt_mul_of_pos_left ht.1 hn_pos
    have h2 : (n : ℝ) * (-(Real.pi / (2 * (n : ℝ)))) = -(Real.pi / 2) := by
      field_simp
    linarith
  · have h1 := mul_lt_mul_of_pos_left ht.2 hn_pos
    have h2 : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by
      field_simp
    linarith

private lemma petalRadius_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) :
    0 < petalRadius n t := by
  unfold petalRadius
  exact Real.rpow_pos_of_pos (mul_pos two_pos (cos_mul_pos_of_mem hn ht)) _

private lemma rotFactor_mul_petalCurve_mem_lemniscate {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) :
    rotFactor n k * petalCurve n t ∈ Erdos114.lemniscate (X ^ n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos_pos : 0 < Real.cos ((n : ℝ) * t) := cos_mul_pos_of_mem hn ht
  simp only [Erdos114.lemniscate, Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_one]
  rw [mul_pow]
  have hrot : (rotFactor n k) ^ n = 1 := by
    unfold rotFactor
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn0]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hrot, one_mul]
  unfold petalCurve
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
  have hrpow : (petalRadius n t) ^ n = 2 * Real.cos ((n : ℝ) * t) := by
    unfold petalRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h1 : 1 / (n : ℝ) * (n : ℝ) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  rw [hrpow]
  have hexp_eq :
      ((2 * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) * Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I)) - 1 =
      Complex.exp (((2 * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
    have hnt : (n : ℂ) * ((t : ℂ) * Complex.I) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hnt, Complex.exp_mul_I, Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      have h2 := Real.cos_two_mul ((n : ℝ) * t)
      nlinarith
    · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      have h2 := Real.sin_two_mul ((n : ℝ) * t)
      nlinarith
  rw [hexp_eq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma rotFactor_petalCurve_injective {n : ℕ} (hn : 1 ≤ n)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < n) (hk₂ : k₂ < n)
    {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))))
    (ht₂ : t₂ ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))))
    (heq : rotFactor n k₁ * petalCurve n t₁ = rotFactor n k₂ * petalCurve n t₂) :
    k₁ = k₂ ∧ t₁ = t₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₁ : 0 < petalRadius n t₁ := petalRadius_pos hn ht₁
  have hr₂ : 0 < petalRadius n t₂ := petalRadius_pos hn ht₂
  let θ₁ : ℝ := 2 * Real.pi * (k₁ : ℝ) / (n : ℝ) + t₁
  let θ₂ : ℝ := 2 * Real.pi * (k₂ : ℝ) / (n : ℝ) + t₂
  have hrewrite : ∀ k t, rotFactor n k * petalCurve n t =
      (petalRadius n t : ℂ) * Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) + t : ℝ) : ℂ) * Complex.I) := by
    intro k t
    unfold rotFactor petalCurve
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrewrite, hrewrite] at heq
  have hnorm := congrArg norm heq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁, abs_of_pos hr₂,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
  have hrc : (petalRadius n t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr₁)
  rw [← hnorm] at heq
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    mul_left_cancel₀ hrc heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hm_real : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] at h1
    have h2 : (2 * Real.pi : ℂ).re = 2 * Real.pi := by norm_cast
    rw [h2] at h1
    linarith
  have hθ_lo : ∀ (k : ℕ) (t : ℝ), t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))) →
      -(Real.pi / (2 * (n : ℝ))) < 2 * Real.pi * (k : ℝ) / (n : ℝ) + t := by
    intro k t ht
    have hk0 : 0 ≤ 2 * Real.pi * (k : ℝ) / (n : ℝ) := by positivity
    linarith [ht.1]
  have hθ_hi : ∀ k < n, ∀ t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))),
      2 * Real.pi * (k : ℝ) / (n : ℝ) + t < 2 * Real.pi - Real.pi / (2 * (n : ℝ)) := by
    intro k hk t ht
    have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : k + 1 ≤ n := hk
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast
      linarith
    have h1 : 2 * Real.pi * (k : ℝ) / (n : ℝ) ≤ 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ) := by
      gcongr
    have h2 : 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ) = 2 * Real.pi - 2 * Real.pi / (n : ℝ) := by
      field_simp
    have hpi : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
    have h3 : 2 * Real.pi / (n : ℝ) = 4 * (Real.pi / (2 * (n : ℝ))) := by ring
    linarith [ht.2]
  have hlo₁ := hθ_lo k₁ t₁ ht₁
  have hlo₂ := hθ_lo k₂ t₂ ht₂
  have hhi₁ := hθ_hi k₁ hk₁ t₁ ht₁
  have hhi₂ := hθ_hi k₂ hk₂ t₂ ht₂
  have hm0 : m = 0 := by
    have hlt1 : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      change θ₁ < 2 * Real.pi - Real.pi / (2 * (n : ℝ)) at hhi₁
      change -(Real.pi / (2 * (n : ℝ))) < θ₂ at hlo₂
      linarith
    have hgt1 : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by
      change θ₂ < 2 * Real.pi - Real.pi / (2 * (n : ℝ)) at hhi₂
      change -(Real.pi / (2 * (n : ℝ))) < θ₁ at hlo₁
      linarith
    have hm_lt : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have hm_lt_int : m < 1 := by exact_mod_cast hm_lt
    have hm_gt_int : -1 < m := by exact_mod_cast hm_gt
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul, add_zero] at hm_real
  have hkd : 2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) / (n : ℝ) = t₂ - t₁ := by
    have h1 : 2 * Real.pi * (k₁ : ℝ) / (n : ℝ) + t₁ = 2 * Real.pi * (k₂ : ℝ) / (n : ℝ) + t₂ := hm_real
    have hring : 2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) / (n : ℝ) =
        2 * Real.pi * (k₁ : ℝ) / (n : ℝ) - 2 * Real.pi * (k₂ : ℝ) / (n : ℝ) := by ring
    linarith
  have htd_lt : |t₂ - t₁| < Real.pi / (n : ℝ) := by
    rw [abs_lt]
    have h2 : Real.pi / (n : ℝ) = 2 * (Real.pi / (2 * (n : ℝ))) := by ring
    constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    have hdiff : 1 ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have h1 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have h2 : 2 * Real.pi / (n : ℝ) ≤ |2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) / (n : ℝ)| := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos hn_pos]
      have := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 2 * Real.pi / (n : ℝ))
      have hrew : 2 * Real.pi / (n : ℝ) * |(k₁ : ℝ) - (k₂ : ℝ)| =
          2 * Real.pi * |(k₁ : ℝ) - (k₂ : ℝ)| / (n : ℝ) := by ring
      linarith
    rw [hkd] at h2
    have hpi_n : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
    have h2pi : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by ring
    linarith
  subst hk_eq
  refine ⟨rfl, ?_⟩
  have : 2 * Real.pi * (k₁ : ℝ) / (n : ℝ) + t₁ = 2 * Real.pi * (k₁ : ℝ) / (n : ℝ) + t₂ := hm_real
  linarith

private lemma hasDerivAt_petalCurve {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) :
    HasDerivAt (petalCurve n) (petalDeriv n t) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos_pos : 0 < Real.cos ((n : ℝ) * t) := cos_mul_pos_of_mem hn ht
  have hc2_pos : 0 < 2 * Real.cos ((n : ℝ) * t) := mul_pos two_pos hcos_pos
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.cos ((n : ℝ) * s))
      (-2 * (n : ℝ) * Real.sin ((n : ℝ) * t)) t := by
    have ha : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    have hb := ((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t ha).const_mul 2
    exact hb.congr_deriv (by ring)
  have hr_deriv : HasDerivAt (petalRadius n)
      (-(petalRadius n t * (Real.sin ((n : ℝ) * t) / Real.cos ((n : ℝ) * t)))) t := by
    have h2 := h1.rpow_const (p := 1 / (n : ℝ)) (Or.inl (ne_of_gt hc2_pos))
    refine h2.congr_deriv ?_
    unfold petalRadius
    have hrpow_split : (2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) =
        (2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / (2 * Real.cos ((n : ℝ) * t)) := by
      rw [Real.rpow_sub hc2_pos, Real.rpow_one]
    rw [hrpow_split]
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hcos0 : Real.cos ((n : ℝ) * t) ≠ 0 := ne_of_gt hcos_pos
    field_simp [hn0, hcos0]
  have hr_c : HasDerivAt (fun s : ℝ => (petalRadius n s : ℂ))
      ((-(petalRadius n t * (Real.sin ((n : ℝ) * t) / Real.cos ((n : ℝ) * t))) : ℝ) : ℂ) t :=
    hr_deriv.ofReal_comp
  have hexp_c : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa [mul_comm] using hlin.cexp
  refine (hr_c.mul hexp_c).congr_deriv ?_
  unfold petalDeriv
  push_cast
  ring

private lemma norm_petalDeriv {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) :
    ‖petalDeriv n t‖ = (2 : ℝ) ^ (1 / (n : ℝ)) * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
  have hcos_pos : 0 < Real.cos ((n : ℝ) * t) := cos_mul_pos_of_mem hn ht
  have hr_pos : 0 < petalRadius n t := petalRadius_pos hn ht
  unfold petalDeriv
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_mid : ‖((-(Real.sin ((n : ℝ) * t) / Real.cos ((n : ℝ) * t)) : ℝ) : ℂ) + Complex.I‖ =
      1 / Real.cos ((n : ℝ) * t) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, add_zero, zero_add, mul_one]
    have hsq : (-(Real.sin ((n : ℝ) * t) / Real.cos ((n : ℝ) * t))) *
        (-(Real.sin ((n : ℝ) * t) / Real.cos ((n : ℝ) * t))) + 1 =
        (1 / Real.cos ((n : ℝ) * t)) ^ 2 := by
      have hcos0 : Real.cos ((n : ℝ) * t) ≠ 0 := ne_of_gt hcos_pos
      have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) * t)
      field_simp [hcos0]
      nlinarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hnorm_mid]
  unfold petalRadius
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hcos_pos)]
  rw [Real.rpow_sub hcos_pos, Real.rpow_one]
  ring

private lemma continuousOn_petalDeriv {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : a < Real.pi / (2 * (n : ℝ))) :
    ContinuousOn (petalDeriv n) (Icc (-a) a) := by
  have hsub : Icc (-a) a ⊆ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold petalDeriv petalRadius
  refine ContinuousOn.mul ?_ (by fun_prop)
  refine ContinuousOn.mul ?_ ?_
  · refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.rpow_const ?_ fun t ht => Or.inl (ne_of_gt (mul_pos two_pos (cos_mul_pos_of_mem hn (hsub ht))))
    fun_prop
  · refine ContinuousOn.add ?_ continuousOn_const
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.neg ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ne_of_gt (cos_mul_pos_of_mem hn (hsub ht))

-- Section 3: Integral evaluation and limit to Beta / Gamma

private lemma beta_integral_real_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1) =
      Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) / Real.Gamma ((1 + 1 / (n : ℝ)) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hβ : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hbeta := ProbabilityTheory.beta_eq_betaIntegralReal (1 / (2 * (n : ℝ))) (1 / 2) hα hβ
  have hreal_eq : (Complex.betaIntegral ((1 / (2 * (n : ℝ)) : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)).re =
      ∫ x in (0 : ℝ)..1, x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1) := by
    unfold Complex.betaIntegral
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        ((x : ℂ) ^ (((1 / (2 * (n : ℝ)) : ℝ) : ℂ) - 1) *
          (1 - (x : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) - 1)) =
        (((x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) : ℝ) : ℂ) := by
      have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
        rw [ae_iff]
        simp
      filter_upwards [hne1] with x hx1 hx
      rw [uIoc_of_le zero_le_one] at hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow h1x,
        ← Complex.ofReal_mul]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [← hreal_eq, ← hbeta]
  unfold ProbabilityTheory.beta
  rw [Real.Gamma_one_half_eq, mul_comm]
  congr 2
  field_simp
  ring

private lemma intervalIntegrable_beta_real {n : ℕ} (hn : 1 ≤ n) :
    IntervalIntegrable (fun x : ℝ => x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1))
      volume 0 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc := Complex.betaIntegral_convergent
    (u := ((1 / (2 * (n : ℝ)) : ℝ) : ℂ)) (v := ((1 / 2 : ℝ) : ℂ))
    (by simp [hn_pos]) (by simp)
  have hre : IntervalIntegrable
      (fun x : ℝ => ((x : ℂ) ^ (((1 / (2 * (n : ℝ)) : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) - 1)).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hc.1, Complex.reCLM.integrable_comp hc.2⟩
  have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    rw [ae_iff]
    simp
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      ((x : ℂ) ^ (((1 / (2 * (n : ℝ)) : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) - 1)).re =
      x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1) := by
    filter_upwards [hne1] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow h1x,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  exact hre.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)

private lemma model_length_ge_subinterval {n : ℕ} (hn : 1 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc12 : c₁ < c₂) (hc₂ : c₂ < 1) :
    ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) *
      ∫ x in c₁..c₂, x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) ≤
      Erdos114.lemniscateLength (X ^ n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := Real.arccos (Real.sqrt c₁)
  let ε : ℝ := Real.arccos (Real.sqrt c₂)
  have hsq1_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have hsq2_pos : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr (hc₁.trans hc12)
  have hsq1_lt : Real.sqrt c₁ < Real.sqrt c₂ := Real.sqrt_lt_sqrt (le_of_lt hc₁) hc12
  have hsq2_lt : Real.sqrt c₂ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt (hc₁.trans hc12)) hc₂
  have hε_pos : 0 < ε := by
    have h := Real.arccos_lt_arccos (by linarith) hsq2_lt (by norm_num)
    rw [Real.arccos_one] at h
    exact h
  have hε_lt_θ : ε < θ :=
    Real.arccos_lt_arccos (by linarith) hsq1_lt (le_of_lt hsq2_lt)
  have hθ_lt : θ < Real.pi / 2 := by
    have h := Real.arccos_lt_arccos (by norm_num) hsq1_pos (by linarith)
    rw [Real.arccos_zero] at h
    exact h
  have hcos_θ : Real.cos θ = Real.sqrt c₁ :=
    Real.cos_arccos (by linarith) (by linarith)
  have hcos_ε : Real.cos ε = Real.sqrt c₂ :=
    Real.cos_arccos (by linarith) (by linarith)
  let a : ℝ := θ / (n : ℝ)
  have ha_pos : 0 < a := div_pos (hε_pos.trans hε_lt_θ) hn_pos
  have ha_lt : a < Real.pi / (2 * (n : ℝ)) := by
    unfold a
    rw [show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring]
    exact div_lt_div_of_pos_right hθ_lt hn_pos
  have hsub_open : Icc (-a) a ⊆ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Step 1: n disjoint rotated copies of γ '' Icc (-a) a inside lemniscate (X^n - 1)
  let S : Set ℂ := petalCurve n '' Icc (-a) a
  have hcont_γ : ContinuousOn (petalCurve n) (Icc (-a) a) :=
    fun t ht => (hasDerivAt_petalCurve hn (hsub_open ht)).continuousAt.continuousWithinAt
  have hS_compact : IsCompact S := isCompact_Icc.image_of_continuousOn hcont_γ
  have hrot_meas : ∀ k ∈ Finset.range n, MeasurableSet ((fun z => rotFactor n k * z) '' S) := by
    intro k _
    exact (hS_compact.image (continuous_const.mul continuous_id)).measurableSet
  have hrot_disj : PairwiseDisjoint (Finset.range n : Set ℕ)
      (fun k => (fun z => rotFactor n k * z) '' S) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩ ⟨_, ⟨t₂, ht₂, rfl⟩, heq⟩
    have hi' : i < n := Finset.mem_range.mp hi
    have hj' : j < n := Finset.mem_range.mp hj
    exact hij (rotFactor_petalCurve_injective hn hi' hj' (hsub_open ht₁) (hsub_open ht₂) heq.symm).1
  have hrot_sub : (⋃ k ∈ Finset.range n, (fun z => rotFactor n k * z) '' S) ⊆
      Erdos114.lemniscate (X ^ n - 1) := by
    refine iUnion₂_subset fun k _ => ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact rotFactor_mul_petalCurve_mem_lemniscate hn k (hsub_open ht)
  have hrot_eq : ∀ k : ℕ, (μH[1] : Measure ℂ) ((fun z => rotFactor n k * z) '' S) =
      (μH[1] : Measure ℂ) S := by
    intro k
    have hiso : Isometry (fun z : ℂ => rotFactor n k * z) := by
      intro x y
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
      have hnorm1 : ‖rotFactor n k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [hnorm1, one_mul]
    exact hiso.hausdorffMeasure_image (Or.inl zero_le_one) S
  have hlem_ge_nS : (n : ℝ≥0∞) * (μH[1] : Measure ℂ) S ≤ Erdos114.lemniscateLength (X ^ n - 1) := by
    unfold Erdos114.lemniscateLength
    calc (n : ℝ≥0∞) * (μH[1] : Measure ℂ) S
        = ∑ _k ∈ Finset.range n, (μH[1] : Measure ℂ) S := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range n, (μH[1] : Measure ℂ) ((fun z => rotFactor n k * z) '' S) :=
            Finset.sum_congr rfl fun k _ => (hrot_eq k).symm
      _ = (μH[1] : Measure ℂ) (⋃ k ∈ Finset.range n, (fun z => rotFactor n k * z) '' S) :=
            (measure_biUnion_finset hrot_disj hrot_meas).symm
      _ ≤ (μH[1] : Measure ℂ) (Erdos114.lemniscate (X ^ n - 1)) := measure_mono hrot_sub
  -- Step 2: Lower bound μH[1] S by the curve integral over [-a, a]
  have hinj_γ : InjOn (petalCurve n) (Icc (-a) a) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h0 : rotFactor n 0 * petalCurve n t₁ = rotFactor n 0 * petalCurve n t₂ := by
      rw [heq]
    exact (rotFactor_petalCurve_injective hn (by omega) (by omega)
      (hsub_open ht₁) (hsub_open ht₂) h0).2
  have hS_ge : ENNReal.ofReal (∫ t in (-a)..a, ‖petalDeriv n t‖) ≤ (μH[1] : Measure ℂ) S :=
    le_hausdorffMeasure_one_image_Icc (by linarith) hinj_γ
      (fun t ht => hasDerivAt_petalCurve hn (hsub_open ht))
      (continuousOn_petalDeriv hn ha_lt)
  -- Step 3: Evaluate the real integral and bound from below by the Beta integral on [c₁, c₂]
  have hint_eq : ∫ t in (-a)..a, ‖petalDeriv n t‖ =
      (2 : ℝ) ^ (1 / (n : ℝ)) * ∫ t in (-a)..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    exact norm_petalDeriv hn (hsub_open ht)
  have hcont_cos_rpow : ContinuousOn (fun u : ℝ => (Real.cos u) ^ (1 / (n : ℝ) - 1)) (Icc (-θ) θ) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl (ne_of_gt ?_)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont_t : ContinuousOn (fun t : ℝ => (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1)) (Icc (-a) a) := by
    refine hcont_cos_rpow.comp (by fun_prop) fun t ht => ?_
    have hna : (n : ℝ) * a = θ := by unfold a; field_simp
    constructor <;> nlinarith [ht.1, ht.2]
  have hsplit : ∫ t in (-a)..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) =
      2 * ∫ t in (0 : ℝ)..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1))
        volume (-a) 0 := (hcont_t.mono (by rw [uIcc_of_le (by linarith)]; intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ => (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1))
        volume 0 a := (hcont_t.mono (by rw [uIcc_of_le (by linarith)]; intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have heven : ∫ t in (-a)..(0 : ℝ), (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) =
        ∫ t in (0 : ℝ)..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun t : ℝ => (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1)) (a := -a) (b := 0)
      simp only [neg_zero, neg_neg, mul_neg, Real.cos_neg] at hcomp
      exact hcomp
    linarith
  have hscale : (n : ℝ) * ∫ t in (0 : ℝ)..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) =
      ∫ u in (0 : ℝ)..θ, (Real.cos u) ^ (1 / (n : ℝ) - 1) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => (Real.cos u) ^ (1 / (n : ℝ) - 1)) (a := 0) (b := a) (c := (n : ℝ))
      (ne_of_gt hn_pos)
    have hna : (n : ℝ) * a = θ := by unfold a; field_simp
    rw [mul_zero, hna, smul_eq_mul] at hcomp
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn0] at hcomp ⊢
    linarith
  have hsub_ge : ∫ u in ε..θ, (Real.cos u) ^ (1 / (n : ℝ) - 1) ≤
      ∫ u in (0 : ℝ)..θ, (Real.cos u) ^ (1 / (n : ℝ) - 1) := by
    have hi0ε : IntervalIntegrable (fun u : ℝ => (Real.cos u) ^ (1 / (n : ℝ) - 1)) volume 0 ε :=
      (hcont_cos_rpow.mono (by rw [uIcc_of_le (le_of_lt hε_pos)]; intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).intervalIntegrable
    have hiεθ : IntervalIntegrable (fun u : ℝ => (Real.cos u) ^ (1 / (n : ℝ) - 1)) volume ε θ :=
      (hcont_cos_rpow.mono (by rw [uIcc_of_le (le_of_lt hε_lt_θ)]; intro u hu; exact ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi0ε hiεθ]
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..ε, (Real.cos u) ^ (1 / (n : ℝ) - 1) := by
      refine intervalIntegral.integral_nonneg (le_of_lt hε_pos) fun u hu => ?_
      exact Real.rpow_nonneg (le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩)) _
    linarith
  -- Step 4: Substitution x = (cos u)^2 on [ε, θ]
  have hsubst : 2 * ∫ u in ε..θ, (Real.cos u) ^ (1 / (n : ℝ) - 1) =
      ∫ x in c₁..c₂, x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1) := by
    let φ : ℝ → ℝ := fun u => (Real.cos u) ^ 2
    let φ' : ℝ → ℝ := fun u => -2 * Real.cos u * Real.sin u
    let F : ℝ → ℝ := fun x => x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)
    have hφ_deriv : ∀ u ∈ uIcc ε θ, HasDerivAt φ (φ' u) u := by
      intro u _
      refine ((Real.hasDerivAt_cos u).pow 2).congr_deriv ?_
      dsimp only [φ']
      ring
    have hφ'_cont : ContinuousOn φ' (uIcc ε θ) := by unfold φ'; fun_prop
    have hF_cont : ContinuousOn F (φ '' uIcc ε θ) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (ne_of_gt ?_)
        rcases hx with ⟨u, hu, rfl⟩
        rw [uIcc_of_le (le_of_lt hε_lt_θ)] at hu
        exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      · refine ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (ne_of_gt ?_)
        rcases hx with ⟨u, hu, rfl⟩
        rw [uIcc_of_le (le_of_lt hε_lt_θ)] at hu
        have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
        have h1 : 1 - (Real.cos u) ^ 2 = (Real.sin u) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq u]
        rw [show 1 - φ u = (Real.sin u) ^ 2 from h1]
        exact sq_pos_of_pos hsin_pos
    have hcov := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hF_cont
    have hφ_ε : φ ε = c₂ := by
      unfold φ
      rw [hcos_ε, Real.sq_sqrt (le_of_lt (hc₁.trans hc12))]
    have hφ_θ : φ θ = c₁ := by
      unfold φ
      rw [hcos_θ, Real.sq_sqrt (le_of_lt hc₁)]
    rw [hφ_ε, hφ_θ, intervalIntegral.integral_symm c₁ c₂] at hcov
    have hlhs : ∫ u in ε..θ, F (φ u) * φ' u =
        -(2 * ∫ u in ε..θ, (Real.cos u) ^ (1 / (n : ℝ) - 1)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (le_of_lt hε_lt_θ)] at hu
      have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
      dsimp only [F, φ, φ']
      have h1 : 1 - (Real.cos u) ^ 2 = (Real.sin u) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq u]
      rw [h1]
      have hc_rpow : ((Real.cos u) ^ 2) ^ (1 / (2 * (n : ℝ)) - 1) =
          (Real.cos u) ^ (1 / (n : ℝ) - 2) := by
        rw [← Real.rpow_natCast (Real.cos u) 2, ← Real.rpow_mul (le_of_lt hcos_pos)]
        congr 1
        push_cast
        ring
      have hs_rpow : ((Real.sin u) ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sin u)⁻¹ := by
        rw [← Real.rpow_natCast (Real.sin u) 2, ← Real.rpow_mul (le_of_lt hsin_pos)]
        norm_num
        exact Real.rpow_neg_one (Real.sin u)
      rw [hc_rpow, hs_rpow]
      have hcos_mul : (Real.cos u) ^ (1 / (n : ℝ) - 2) * Real.cos u =
          (Real.cos u) ^ (1 / (n : ℝ) - 1) := by
        have h1' : (Real.cos u) ^ (1 / (n : ℝ) - 2) * (Real.cos u) ^ (1 : ℝ) =
            (Real.cos u) ^ ((1 / (n : ℝ) - 2) + 1) := (Real.rpow_add hcos_pos _ _).symm
        rw [Real.rpow_one] at h1'
        rw [h1']
        congr 1
        ring
      have hsin0 : Real.sin u ≠ 0 := ne_of_gt hsin_pos
      calc (Real.cos u) ^ (1 / (n : ℝ) - 2) * (Real.sin u)⁻¹ * (-2 * Real.cos u * Real.sin u)
          = -2 * ((Real.cos u) ^ (1 / (n : ℝ) - 2) * Real.cos u) * ((Real.sin u)⁻¹ * Real.sin u) := by ring
        _ = -(2 * (Real.cos u) ^ (1 / (n : ℝ) - 1)) := by
            rw [hcos_mul, inv_mul_cancel₀ hsin0, mul_one]
            ring
    change ∫ u in ε..θ, F (φ u) * φ' u = -∫ x in c₁..c₂, F x at hcov
    change 2 * ∫ u in ε..θ, (Real.cos u) ^ (1 / (n : ℝ) - 1) = ∫ x in c₁..c₂, F x
    linarith
  -- Step 5: Combine everything
  have hreal_le : (2 : ℝ) ^ (1 / (n : ℝ)) *
      ∫ x in c₁..c₂, x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1) ≤
      (n : ℝ) * ∫ t in (-a)..a, ‖petalDeriv n t‖ := by
    rw [hint_eq, hsplit, ← hsubst]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / (n : ℝ)) := by positivity
    have hl : (n : ℝ) * ((2 : ℝ) ^ (1 / (n : ℝ)) *
        (2 * ∫ t in (0 : ℝ)..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1))) =
        (2 : ℝ) ^ (1 / (n : ℝ)) * (2 * ((n : ℝ) *
          ∫ t in (0 : ℝ)..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1))) := by ring
    rw [hl, hscale]
    nlinarith
  calc ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) *
        ∫ x in c₁..c₂, x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1))
      ≤ ENNReal.ofReal ((n : ℝ) * ∫ t in (-a)..a, ‖petalDeriv n t‖) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (∫ t in (-a)..a, ‖petalDeriv n t‖) :=
        ENNReal.ofReal_mul (Nat.cast_nonneg n)
    _ = (n : ℝ≥0∞) * ENNReal.ofReal (∫ t in (-a)..a, ‖petalDeriv n t‖) := by
        rw [ENNReal.ofReal_natCast]
    _ ≤ (n : ℝ≥0∞) * (μH[1] : Measure ℂ) S := by gcongr
    _ ≤ Erdos114.lemniscateLength (X ^ n - 1) := hlem_ge_nS

theorem erdos114_model_length_lower_bound :
    ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * Real.sqrt Real.pi *
        Real.Gamma (1 / (2 * (n : ℝ))) / Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) ≤
        Erdos114.lemniscateLength (X ^ n - 1) := by
  intro n hn
  let f : ℝ → ℝ := fun x => x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)
  have hf_int : IntervalIntegrable f volume 0 1 := intervalIntegrable_beta_real hn
  have hprim : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, f x) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hf_int (left_mem_uIcc)
    simpa [uIcc_of_le zero_le_one] using h
  let c₁ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 3)
  let c₂ : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 3)
  have hc₁_mem : ∀ m : ℕ, c₁ m ∈ Icc (0 : ℝ) 1 := fun m => by
    unfold c₁
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  have hc₂_mem : ∀ m : ℕ, c₂ m ∈ Icc (0 : ℝ) 1 := fun m => by
    unfold c₂
    have h1 := hc₁_mem m
    constructor <;> linarith [h1.1, h1.2]
  have hc₁_tendsto : Tendsto c₁ atTop (𝓝[Icc 0 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hc₁_mem⟩
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hshift : Tendsto (fun m : ℕ => 1 / (((m + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      h.comp (tendsto_add_atTop_nat 2)
    refine hshift.congr fun m => ?_
    unfold c₁
    push_cast
    ring_nf
  have hc₂_tendsto : Tendsto c₂ atTop (𝓝[Icc 0 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hc₂_mem⟩
    have h0 : Tendsto c₁ atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hc₁_tendsto
    have hsub : Tendsto (fun m => (1 : ℝ) - c₁ m) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at hsub
    exact hsub
  have hlim_c₁ : Tendsto (fun m => ∫ x in (0 : ℝ)..(c₁ m), f x) atTop (𝓝 0) := by
    have h := (hprim 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hc₁_tendsto
    rw [intervalIntegral.integral_same] at h
    exact h
  have hlim_c₂ : Tendsto (fun m => ∫ x in (0 : ℝ)..(c₂ m), f x) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) :=
    (hprim 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hc₂_tendsto
  have hlim_diff : Tendsto (fun m => ∫ x in (c₁ m)..(c₂ m), f x) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
    have hsub_lim : Tendsto (fun m => (∫ x in (0 : ℝ)..(c₂ m), f x) - (∫ x in (0 : ℝ)..(c₁ m), f x))
        atTop (𝓝 ((∫ x in (0 : ℝ)..1, f x) - 0)) := hlim_c₂.sub hlim_c₁
    rw [sub_zero] at hsub_lim
    refine hsub_lim.congr fun m => ?_
    have hi1 : IntervalIntegrable f volume 0 (c₁ m) :=
      hf_int.mono_set (by rw [uIcc_of_le (hc₁_mem m).1, uIcc_of_le zero_le_one]; intro x hx; exact ⟨hx.1, hx.2.trans (hc₁_mem m).2⟩)
    have hi2 : IntervalIntegrable f volume (c₁ m) (c₂ m) :=
      hf_int.mono_set (by
        have hlt : c₁ m ≤ c₂ m := by
          unfold c₁ c₂
          have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have h1 : 1 / ((m : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm
          linarith
        rw [uIcc_of_le hlt, uIcc_of_le zero_le_one]
        intro x hx
        exact ⟨(hc₁_mem m).1.trans hx.1, hx.2.trans (hc₂_mem m).2⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  have hlim_enn : Tendsto
      (fun m => ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * ∫ x in (c₁ m)..(c₂ m), f x))
      atTop
      (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..1, f x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim_diff.const_mul _)
  have hle_all : ∀ m : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * ∫ x in (c₁ m)..(c₂ m), f x) ≤
        Erdos114.lemniscateLength (X ^ n - 1) := by
    intro m
    have hc1_pos : 0 < c₁ m := by unfold c₁; positivity
    have hc12 : c₁ m < c₂ m := by
      unfold c₁ c₂
      have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 : 1 / ((m : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm
      linarith
    have hc2_lt : c₂ m < 1 := by unfold c₂; linarith
    exact model_length_ge_subinterval hn hc1_pos hc12 hc2_lt
  have hle_lim : ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..1, f x) ≤
      Erdos114.lemniscateLength (X ^ n - 1) :=
    le_of_tendsto hlim_enn (Eventually.of_forall hle_all)
  have hbeta := beta_integral_real_eq hn
  change ∫ x in (0 : ℝ)..1, f x = _ at hbeta
  rw [hbeta] at hle_lim
  convert hle_lim using 2
  ring

end

end OMA.Erdos114ModelLength

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1.H2 :=
  OMA.Erdos114ModelLength.erdos114_model_length_lower_bound
