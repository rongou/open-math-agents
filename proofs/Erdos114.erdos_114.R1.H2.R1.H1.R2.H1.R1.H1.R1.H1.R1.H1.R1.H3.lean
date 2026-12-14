import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3`:
1. Exact model lemniscate length `(lemniscateLength (X ^ n - 1)).toReal =
   2 ^ (1 / n) * √π * Γ(1 / (2 * n)) / Γ((1 + 1 / n) / 2)` (combining the 1D Hausdorff
   measure lower bound and matching upper bound).
2. Hypergeometric connection asymptotic (`lem:hypergeometric-connection`):
   for `0 < x < 1`, `a = (1 + x) / 2`, `b = (1 - x) / 2`, as `u → 1⁻`,
   `(1 - u) ^ (-x) * (2 ^ x * √π * Γ(x / 2) / Γ(a)) - 2π * ₂F₁(a, a; 1; u) → -2π Γ(-x) / Γ(b)^2`.
-/


/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1.H2:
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


-- Section 4: Matching 1D Hausdorff measure upper bound for model lemniscate

namespace OMA.Erdos114ModelLength

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

private lemma hausdorffMeasure_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → ℂ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Icc a b)) :
    (μH[1] : Measure ℂ) (f '' Icc a b) ≤
      ENNReal.ofReal (∫ t in a..b, ‖f' t‖) := by
  have hnorm_cont : ContinuousOn (fun t => ‖f' t‖) (Icc a b) := hcont.norm
  have hint : IntervalIntegrable (fun t => ‖f' t‖) volume a b :=
    hnorm_cont.intervalIntegrable_of_Icc hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hsing : (f '' Icc a a) = {f a} := by simp
    rw [hsing, intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact le_of_eq (hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _))
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  have hbound : ∀ ε : ℝ, 0 < ε →
      (μH[1] : Measure ℂ) (f '' Icc a b) ≤
        ENNReal.ofReal ((∫ t in a..b, ‖f' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have hunif : UniformContinuousOn f' (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos hba_pos hδ_pos) hM
      exact_mod_cast this
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ hM_real_pos]
      have h1 := (div_lt_iff₀ hδ_pos).mp hM
      linarith
    have hcover : f '' Icc a b =
        ⋃ j ∈ Finset.range M, f '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
      rw [Icc_eq_biUnion_grid hab hM_pos, Set.image_iUnion₂]
    rw [hcover]
    have hsub_le : ∀ j ∈ Finset.range M,
        (μH[1] : Measure ℂ) (f '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖f' t‖) +
            2 * ε * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj_lt : j < M := Finset.mem_range.mp hj
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have ht_le : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hsub : Icc t₀ t₁ ⊆ Icc a b := gridPt_Icc_subset hab hM_pos hj_lt
      have ht₀_mem : t₀ ∈ Icc a b := hsub ⟨le_refl t₀, ht_le⟩
      have hdiff_eq : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have hderiv_le : ∀ t ∈ Icc t₀ t₁, ‖f' t‖ ≤ ‖f' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2]
        have hclose : ‖f' t - f' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht₀_mem hdist
        have := norm_sub_norm_le (f' t) (f' t₀)
        linarith
      have hlip_bound : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖f x - f y‖ ≤ (‖f' t₀‖ + ε) * ‖x - y‖ := by
        intro x hx y hy
        exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht => (hderiv t (hsub ht)).hasDerivWithinAt)
          hderiv_le (convex_Icc t₀ t₁) hy hx
      have hK_nn : 0 ≤ ‖f' t₀‖ + ε := by positivity
      have hlip : LipschitzOnWith (Real.toNNReal (‖f' t₀‖ + ε)) f (Icc t₀ t₁) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [Real.coe_toNNReal _ hK_nn, dist_eq_norm, dist_eq_norm]
        exact hlip_bound x hx y hy
      have hH_le := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc] at hH_le
      change (μH[1] : Measure ℂ) (f '' Icc t₀ t₁) ≤ ENNReal.ofReal (‖f' t₀‖ + ε) * ENNReal.ofReal (t₁ - t₀) at hH_le
      rw [← ENNReal.ofReal_mul hK_nn] at hH_le
      have hpt_le : ∀ t ∈ Icc t₀ t₁, ‖f' t₀‖ - ε ≤ ‖f' t‖ := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2]
        have hclose : ‖f' t - f' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht₀_mem hdist
        have := norm_sub_norm_le (f' t₀) (f' t)
        rw [norm_sub_rev] at hclose
        linarith
      have hint_sub : IntervalIntegrable (fun t => ‖f' t‖) volume t₀ t₁ :=
        (hnorm_cont.mono hsub).intervalIntegrable_of_Icc ht_le
      have hint_ge : (‖f' t₀‖ - ε) * (t₁ - t₀) ≤ ∫ t in t₀..t₁, ‖f' t‖ := by
        have hconst := intervalIntegral.integral_mono_on ht_le intervalIntegrable_const hint_sub hpt_le
        rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
        linarith
      refine hH_le.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hdiff_eq] at hint_ge ⊢
      linarith
    calc (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, f '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (f '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range M,
            ENNReal.ofReal ((∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖f' t‖) +
              2 * ε * ((b - a) / (M : ℝ))) :=
          Finset.sum_le_sum hsub_le
      _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
            ((∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖f' t‖) +
              2 * ε * ((b - a) / (M : ℝ)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j hj
          have ht_le : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
          have hnn : 0 ≤ ∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖f' t‖ :=
            intervalIntegral.integral_nonneg ht_le fun t _ => norm_nonneg _
          positivity
      _ = ENNReal.ofReal ((∫ t in a..b, ‖f' t‖) + 2 * ε * (b - a)) := by
          congr 1
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hsum_int :
              ∑ j ∈ Finset.range M, ∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖f' t‖ =
                ∫ t in a..b, ‖f' t‖ := by
            have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := gridPt a b M)
              (f := fun t => ‖f' t‖) (n := M) fun k hk =>
                (hnorm_cont.mono (gridPt_Icc_subset hab hM_pos hk)).intervalIntegrable_of_Icc
                  (gridPt_mono hab M (Nat.le_succ k))
            rw [gridPt_zero, gridPt_end a b hM_pos] at h1
            exact h1
          rw [hsum_int]
          field_simp [hM_real_pos.ne']
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal ((∫ t in a..b, ‖f' t‖) + 2 * (1 / ((m : ℝ) + 1)) * (b - a)))
      atTop (𝓝 (ENNReal.ofReal (∫ t in a..b, ‖f' t‖))) := by
    have h1 : Tendsto (fun m : ℕ => (∫ t in a..b, ‖f' t‖) + 2 * (1 / ((m : ℝ) + 1)) * (b - a))
        atTop (𝓝 ((∫ t in a..b, ‖f' t‖) + 2 * 0 * (b - a))) := by
      refine tendsto_const_nhds.add ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [mul_zero, zero_mul, add_zero] at h1
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  exact ge_of_tendsto hlim (Eventually.of_forall fun m => hbound (1 / ((m : ℝ) + 1)) (by positivity))

private lemma lemniscate_subset_union_petals {n : ℕ} (hn : 1 ≤ n) :
    Erdos114.lemniscate (X ^ n - 1) ⊆
      ({0} : Set ℂ) ∪
        ⋃ k ∈ Finset.range n,
          (fun z => rotFactor n k * z) ''
            (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) := by
  intro z hz
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  right
  simp only [Erdos114.lemniscate, Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_one] at hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set θ := z.arg
  have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
  have hnorm_sq : ‖z ^ n - 1‖ ^ 2 = 1 := by rw [hz, one_pow]
  have hzn : z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
    conv_lhs => rw [hz_polar]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hre : (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * θ) := by
    rw [hzn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  have hnorm_zn : ‖z ^ n‖ = ‖z‖ ^ n := norm_pow z n
  have hexpand : ‖z ^ n - 1‖ ^ 2 = ‖z ^ n‖ ^ 2 - 2 * (z ^ n).re + 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp [Complex.normSq_one]
    ring
  rw [hexpand, hnorm_zn, hre] at hnorm_sq
  have hrn_pos : 0 < ‖z‖ ^ n := pow_pos hr_pos n
  have hrn_eq : ‖z‖ ^ n = 2 * Real.cos ((n : ℝ) * θ) := by
    have : ‖z‖ ^ n * (‖z‖ ^ n - 2 * Real.cos ((n : ℝ) * θ)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  have hcos_pos : 0 < Real.cos ((n : ℝ) * θ) := by linarith
  set m : ℤ := round ((n : ℝ) * θ / (2 * Real.pi))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm_abs : |(n : ℝ) * θ / (2 * Real.pi) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
  set φ : ℝ := (n : ℝ) * θ - 2 * Real.pi * (m : ℝ)
  have hφ_abs : |φ| ≤ Real.pi := by
    have h1 : φ = 2 * Real.pi * ((n : ℝ) * θ / (2 * Real.pi) - (m : ℝ)) := by
      unfold φ; field_simp [Real.pi_ne_zero]
    rw [h1, abs_mul, abs_of_pos h2pi_pos]
    nlinarith
  have hcos_φ : Real.cos φ = Real.cos ((n : ℝ) * θ) := by
    have h1 : (n : ℝ) * θ = φ + (m : ℝ) * (2 * Real.pi) := by unfold φ; ring
    rw [h1, Real.cos_add_int_mul_two_pi]
  have hcos_φ_pos : 0 < Real.cos φ := by rw [hcos_φ]; exact hcos_pos
  have hφ_mem : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hle := abs_le.mp hφ_abs
    constructor
    · by_contra h
      push Not at h
      have hneg : Real.cos φ ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
    · by_contra h
      push Not at h
      have hneg : Real.cos φ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hle.2, Real.pi_pos])
      linarith
  set k : ℕ := (m % (n : ℤ)).toNat
  have hk_lt : k < n := by
    have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
    have hmod_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
    omega
  set t : ℝ := φ / (n : ℝ)
  have ht_mem : t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))) := by
    constructor
    · unfold t
      rw [show -(Real.pi / (2 * (n : ℝ))) = (-(Real.pi / 2)) / (n : ℝ) by ring]
      exact div_lt_div_of_pos_right hφ_mem.1 hn_pos
    · unfold t
      rw [show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring]
      exact div_lt_div_of_pos_right hφ_mem.2 hn_pos
  refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, petalCurve n t, ⟨t, ht_mem, rfl⟩, ?_⟩
  have hnt : (n : ℝ) * t = φ := by unfold t; field_simp [hn_pos.ne']
  have hrad : petalRadius n t = ‖z‖ := by
    unfold petalRadius
    rw [hnt, hcos_φ, ← hrn_eq, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [h1, Real.rpow_one]
  unfold rotFactor petalCurve
  rw [hrad]
  have hmul : Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) *
      ((‖z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * Complex.exp ((((2 * Real.pi * (k : ℝ) / (n : ℝ) + t : ℝ) : ℂ)) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  dsimp only
  rw [hmul]
  conv_rhs => rw [hz_polar]
  congr 1
  have hm_eq : (m : ℤ) = (k : ℤ) + (n : ℤ) * (m / (n : ℤ)) := by
    have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
    have hk_eq : (k : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
    rw [hk_eq]
    linarith [Int.emod_add_mul_ediv m (n : ℤ)]
  set q : ℤ := -(m / (n : ℤ))
  have hangle : (2 * Real.pi * (k : ℝ) / (n : ℝ) + t) = θ + (q : ℝ) * (2 * Real.pi) := by
    have hm_real : (m : ℝ) = (k : ℝ) + (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hm_eq
    have hq_real : (q : ℝ) = -((m / (n : ℤ) : ℤ) : ℝ) := by unfold q; push_cast; ring
    have hφ_def : φ = (n : ℝ) * θ - 2 * Real.pi * (m : ℝ) := rfl
    unfold t
    rw [hφ_def, hm_real, hq_real]
    field_simp [hn_pos.ne']
    ring
  rw [hangle]
  push_cast
  rw [add_mul, Complex.exp_add]
  have hper : Complex.exp (((q : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I) = 1 := by
    have : ((q : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I = (q : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, mul_one]

private lemma model_petal_integral_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha_pos : 0 < a) (ha_lt : a < Real.pi / (2 * (n : ℝ))) :
    ∫ t in (-a)..a, ‖petalDeriv n t‖ ≤
      (1 / (n : ℝ)) * ((2 : ℝ) ^ (1 / (n : ℝ)) *
        ∫ x in (0 : ℝ)..1, x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_open : Icc (-a) a ⊆ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnorm_cont : ContinuousOn (fun t => ‖petalDeriv n t‖) (Icc (-a) a) :=
    (continuousOn_petalDeriv hn ha_lt).norm
  have heven : ∀ t ∈ Icc (-a) a, ‖petalDeriv n (-t)‖ = ‖petalDeriv n t‖ := by
    intro t ht
    have ht' : -t ∈ Icc (-a) a := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [norm_petalDeriv hn (hsub_open ht), norm_petalDeriv hn (hsub_open ht')]
    simp [mul_neg, Real.cos_neg]
  have hsplit : ∫ t in (-a)..a, ‖petalDeriv n t‖ = 2 * ∫ t in (0 : ℝ)..a, ‖petalDeriv n t‖ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hnorm_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hnorm_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc ha_pos.le)
    have hneg : ∫ t in (-a)..(0 : ℝ), ‖petalDeriv n t‖ = ∫ t in (0 : ℝ)..a, ‖petalDeriv n t‖ := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun t => ‖petalDeriv n t‖) (a := (0 : ℝ)) (b := a)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ha_pos.le] at ht
      exact heven t ⟨by linarith [ht.1], ht.2⟩
    linarith
  set fbeta : ℝ → ℝ := fun x => x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)
  have hbeta_int : IntervalIntegrable fbeta volume 0 1 := intervalIntegrable_beta_real hn
  have hsub_int : ∀ ε : ℝ, 0 < ε → ε < a →
      2 * ∫ t in ε..a, ‖petalDeriv n t‖ =
        (1 / (n : ℝ)) * ((2 : ℝ) ^ (1 / (n : ℝ)) *
          ∫ x in (Real.cos ((n : ℝ) * a) ^ 2)..(Real.cos ((n : ℝ) * ε) ^ 2), fbeta x) := by
    intro ε hε hεa
    set g : ℝ → ℝ := fun t => Real.cos ((n : ℝ) * t) ^ 2
    have hg_deriv : ∀ t ∈ uIcc ε a,
        HasDerivAt g (-2 * (n : ℝ) * Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => Real.cos ((n : ℝ) * s))
          (-Real.sin ((n : ℝ) * t) * (n : ℝ)) t := by
        have hmul : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (n : ℝ)
        exact (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t hmul
      have h2 := h1.pow 2
      push_cast at h2
      have hval : 2 * Real.cos ((n : ℝ) * t) ^ (2 - 1) * (-Real.sin ((n : ℝ) * t) * (n : ℝ)) =
          -2 * (n : ℝ) * Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t) := by ring
      rw [hval] at h2
      exact h2
    have hg'_cont : ContinuousOn
        (fun t => -2 * (n : ℝ) * Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t)) (uIcc ε a) := by
      fun_prop
    have hfbeta_cont : ContinuousOn fbeta (g '' uIcc ε a) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl ?_
        rcases hx with ⟨t, ht, rfl⟩
        rw [uIcc_of_le hεa.le] at ht
        have hc : 0 < Real.cos ((n : ℝ) * t) :=
          cos_mul_pos_of_mem hn (hsub_open ⟨by linarith [ht.1], ht.2⟩)
        exact ne_of_gt (sq_pos_of_pos hc)
      · refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx => Or.inl ?_
        rcases hx with ⟨t, ht, rfl⟩
        rw [uIcc_of_le hεa.le] at ht
        have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos (lt_of_lt_of_le hε ht.1)
        have hnt_lt : (n : ℝ) * t < Real.pi / 2 := by
          have := mul_lt_mul_of_pos_left (lt_of_le_of_lt ht.2 ha_lt) hn_pos
          have hpi : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by field_simp
          linarith
        have hsin_pos : 0 < Real.sin ((n : ℝ) * t) :=
          Real.sin_pos_of_pos_of_lt_pi hnt_pos (by linarith)
        have h1 : 1 - Real.cos ((n : ℝ) * t) ^ 2 = Real.sin ((n : ℝ) * t) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)]
        rw [h1]
        exact ne_of_gt (sq_pos_of_pos hsin_pos)
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := a)
      hg_deriv hg'_cont hfbeta_cont
    change ∫ t in ε..a, fbeta (g t) * (-2 * (n : ℝ) * Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      ∫ x in g ε..g a, fbeta x at hcomp
    have hmatch : ∀ t ∈ uIcc ε a,
        fbeta (g t) * (-2 * (n : ℝ) * Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
          -((2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 * (n : ℝ)) * ‖petalDeriv n t‖) := by
      intro t ht
      rw [uIcc_of_le hεa.le] at ht
      have ht_open : t ∈ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))) :=
        hsub_open ⟨by linarith [ht.1], ht.2⟩
      have hcos_pos : 0 < Real.cos ((n : ℝ) * t) := cos_mul_pos_of_mem hn ht_open
      have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos (lt_of_lt_of_le hε ht.1)
      have hnt_lt : (n : ℝ) * t < Real.pi / 2 := by
        have := mul_lt_mul_of_pos_left (lt_of_le_of_lt ht.2 ha_lt) hn_pos
        have hpi : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by field_simp
        linarith
      have hsin_pos : 0 < Real.sin ((n : ℝ) * t) :=
        Real.sin_pos_of_pos_of_lt_pi hnt_pos (by linarith)
      rw [norm_petalDeriv hn ht_open]
      unfold fbeta g
      have h1 : 1 - Real.cos ((n : ℝ) * t) ^ 2 = Real.sin ((n : ℝ) * t) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)]
      rw [h1]
      have hcos_rpow : (Real.cos ((n : ℝ) * t) ^ 2) ^ (1 / (2 * (n : ℝ)) - 1) =
          Real.cos ((n : ℝ) * t) ^ (1 / (n : ℝ) - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hcos_pos.le]
        congr 1; push_cast; field_simp
      have hsin_rpow : (Real.sin ((n : ℝ) * t) ^ 2) ^ ((1 / 2 : ℝ) - 1) =
          (Real.sin ((n : ℝ) * t))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsin_pos.le]
        norm_num
        exact Real.rpow_neg_one _
      rw [hcos_rpow, hsin_rpow]
      have h2_cancel : (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ (1 / (n : ℝ)) = 1 := by
        rw [← Real.rpow_add two_pos]; simp
      have hcos_mul : Real.cos ((n : ℝ) * t) ^ (1 / (n : ℝ) - 2) * Real.cos ((n : ℝ) * t) =
          Real.cos ((n : ℝ) * t) ^ (1 / (n : ℝ) - 1) := by
        rw [← Real.rpow_add_one hcos_pos.ne']
        congr 1; ring
      have hsin_cancel : (Real.sin ((n : ℝ) * t))⁻¹ * Real.sin ((n : ℝ) * t) = 1 :=
        inv_mul_cancel₀ hsin_pos.ne'
      calc Real.cos ((n : ℝ) * t) ^ (1 / (n : ℝ) - 2) * (Real.sin ((n : ℝ) * t))⁻¹ *
              (-2 * (n : ℝ) * Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t))
          = -(2 * (n : ℝ)) *
              (Real.cos ((n : ℝ) * t) ^ (1 / (n : ℝ) - 2) * Real.cos ((n : ℝ) * t)) *
              ((Real.sin ((n : ℝ) * t))⁻¹ * Real.sin ((n : ℝ) * t)) := by ring
        _ = -(2 * (n : ℝ)) * Real.cos ((n : ℝ) * t) ^ (1 / (n : ℝ) - 1) * 1 := by
              rw [hcos_mul, hsin_cancel]
        _ = -((2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ (1 / (n : ℝ)) *
              (2 * (n : ℝ)) * Real.cos ((n : ℝ) * t) ^ (1 / (n : ℝ) - 1)) := by
              rw [h2_cancel]; ring
        _ = -((2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 * (n : ℝ)) *
              ((2 : ℝ) ^ (1 / (n : ℝ)) * Real.cos ((n : ℝ) * t) ^ (1 / (n : ℝ) - 1))) := by ring
    rw [intervalIntegral.integral_congr hmatch, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at hcomp
    have hsymm : ∫ x in g a..g ε, fbeta x = -(∫ x in g ε..g a, fbeta x) :=
      intervalIntegral.integral_symm _ _
    have h2_inv : (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 : ℝ) ^ (1 / (n : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    have heq : (2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 * (n : ℝ)) * ∫ t in ε..a, ‖petalDeriv n t‖ =
        ∫ x in g a..g ε, fbeta x := by linarith
    calc 2 * ∫ t in ε..a, ‖petalDeriv n t‖
        = (1 / (n : ℝ)) * ((2 : ℝ) ^ (1 / (n : ℝ)) *
            ((2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 * (n : ℝ)) * ∫ t in ε..a, ‖petalDeriv n t‖)) := by
            have h2c : (2 : ℝ) ^ (1 / (n : ℝ)) * (2 : ℝ) ^ (-(1 / (n : ℝ))) = 1 := by
              rw [mul_comm]; exact h2_inv
            calc 2 * ∫ t in ε..a, ‖petalDeriv n t‖
                = 1 * 1 * (2 * ∫ t in ε..a, ‖petalDeriv n t‖) := by ring
              _ = ((2 : ℝ) ^ (1 / (n : ℝ)) * (2 : ℝ) ^ (-(1 / (n : ℝ)))) * ((1 / (n : ℝ)) * (n : ℝ)) *
                    (2 * ∫ t in ε..a, ‖petalDeriv n t‖) := by rw [h2c, one_div_mul_cancel hn_pos.ne']
              _ = (1 / (n : ℝ)) * ((2 : ℝ) ^ (1 / (n : ℝ)) *
                    ((2 : ℝ) ^ (-(1 / (n : ℝ))) * (2 * (n : ℝ)) * ∫ t in ε..a, ‖petalDeriv n t‖)) := by ring
      _ = (1 / (n : ℝ)) * ((2 : ℝ) ^ (1 / (n : ℝ)) * ∫ x in g a..g ε, fbeta x) := by
            rw [heq]
  have hε_le : ∀ ε : ℝ, 0 < ε → ε < a →
      2 * ∫ t in ε..a, ‖petalDeriv n t‖ ≤
        (1 / (n : ℝ)) * ((2 : ℝ) ^ (1 / (n : ℝ)) * ∫ x in (0 : ℝ)..1, fbeta x) := by
    intro ε hε hεa
    rw [hsub_int ε hε hεa]
    gcongr
    set c₁ := Real.cos ((n : ℝ) * a) ^ 2
    set c₂ := Real.cos ((n : ℝ) * ε) ^ 2
    have hc1_nn : 0 ≤ c₁ := sq_nonneg _
    have hc2_le1 : c₂ ≤ 1 := by
      have := Real.cos_le_one ((n : ℝ) * ε)
      have := Real.neg_one_le_cos ((n : ℝ) * ε)
      nlinarith
    have hc12 : c₁ ≤ c₂ := by
      have h1 : (n : ℝ) * ε ≤ (n : ℝ) * a := mul_le_mul_of_nonneg_left hεa.le hn_pos.le
      have h2 : (n : ℝ) * a < Real.pi / 2 := by
        have := mul_lt_mul_of_pos_left ha_lt hn_pos
        have hpi : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by field_simp
        linarith
      have hcos_ge : Real.cos ((n : ℝ) * a) ≤ Real.cos ((n : ℝ) * ε) :=
        Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ h1
      have hcos_a_nn : 0 ≤ Real.cos ((n : ℝ) * a) :=
        (cos_mul_pos_of_mem hn (hsub_open ⟨by linarith, le_refl a⟩)).le
      nlinarith
    have hi1 : IntervalIntegrable fbeta volume 0 c₁ :=
      hbeta_int.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (by rw [uIcc_of_le zero_le_one]; exact ⟨hc1_nn, hc12.trans hc2_le1⟩))
    have hi2 : IntervalIntegrable fbeta volume c₁ c₂ :=
      hbeta_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨hc1_nn, hc12.trans hc2_le1⟩)
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hc1_nn.trans hc12, hc2_le1⟩))
    have hi3 : IntervalIntegrable fbeta volume c₂ 1 :=
      hbeta_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨hc1_nn.trans hc12, hc2_le1⟩) right_mem_uIcc)
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..c₁, fbeta x :=
      intervalIntegral.integral_nonneg hc1_nn fun x hx => mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (by linarith [hx.2, hc12.trans hc2_le1]) _)
    have hnn3 : 0 ≤ ∫ x in c₂..1, fbeta x :=
      intervalIntegral.integral_nonneg hc2_le1 fun x hx => mul_nonneg (Real.rpow_nonneg (by linarith [hx.1, hc1_nn.trans hc12]) _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    linarith
  have hcont_int : ContinuousOn (fun u => ∫ t in u..a, ‖petalDeriv n t‖) (Icc 0 a) := by
    have h1 : ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, ‖petalDeriv n t‖) (Icc 0 a) := by
      rw [← uIcc_of_le ha_pos.le]
      exact intervalIntegral.continuousOn_primitive_interval'
        ((hnorm_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (μ := volume) ha_pos.le)
        left_mem_uIcc
    have h2 : ∀ u ∈ Icc (0 : ℝ) a,
        ∫ t in u..a, ‖petalDeriv n t‖ =
          (∫ t in (0 : ℝ)..a, ‖petalDeriv n t‖) - ∫ t in (0 : ℝ)..u, ‖petalDeriv n t‖ := by
      intro u hu
      have hi1 := (hnorm_cont.mono (Icc_subset_Icc (by linarith) hu.2)).intervalIntegrable_of_Icc (μ := volume) hu.1
      have hi2 := (hnorm_cont.mono (Icc_subset_Icc (by linarith [hu.1]) (le_refl a))).intervalIntegrable_of_Icc (μ := volume) hu.2
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact (continuousOn_const.sub h1).congr h2
  have hseq : Tendsto (fun m : ℕ => a / ((m : ℝ) + 2)) atTop (𝓝[Icc 0 a] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m => ⟨by positivity, ?_⟩⟩
    · have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        have hfun : (fun m : ℕ => 1 / ((m : ℝ) + 2)) = (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ (fun m => m + 1) := by
          ext m; simp only [Function.comp_apply]; push_cast; ring
        rw [hfun]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun m : ℕ => a * (1 / ((m : ℝ) + 2))) atTop (𝓝 (a * 0)) :=
        tendsto_const_nhds.mul hinv
      simpa [div_eq_mul_inv] using h1
    · exact div_le_self ha_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hlim := ((hcont_int 0 (left_mem_Icc.mpr ha_pos.le)).tendsto.comp hseq).const_mul 2
  rw [hsplit]
  exact le_of_tendsto hlim (Eventually.of_forall fun m =>
    hε_le (a / ((m : ℝ) + 2)) (by positivity) (div_lt_self ha_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])))

theorem erdos114_model_length_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    Erdos114.lemniscateLength (X ^ n - 1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * Real.sqrt Real.pi *
        Real.Gamma (1 / (2 * (n : ℝ))) / Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set fbeta : ℝ → ℝ := fun x => x ^ (1 / (2 * (n : ℝ)) - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)
  set I0 : ℝ := ∫ x in (0 : ℝ)..1, fbeta x
  have hI0_eq : I0 = Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2) := beta_integral_real_eq hn1
  let a : ℕ → ℝ := fun m => (Real.pi / (2 * (n : ℝ))) * (1 - 1 / ((m : ℝ) + 2))
  have ha_pos : ∀ m, 0 < a m := fun m => by
    unfold a
    have h1 : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact mul_pos (by positivity) (by linarith)
  have ha_lt : ∀ m, a m < Real.pi / (2 * (n : ℝ)) := fun m => by
    unfold a
    have h1 : 0 < 1 / ((m : ℝ) + 2) := by positivity
    nlinarith [show (0 : ℝ) < Real.pi / (2 * (n : ℝ)) by positivity]
  have ha_mono : Monotone a := by
    intro i j hij
    unfold a
    have h1 : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
    nlinarith [show (0 : ℝ) < Real.pi / (2 * (n : ℝ)) by positivity]
  have hIoo_eq : Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))) =
      ⋃ m : ℕ, Icc (-(a m)) (a m) := by
    ext t
    simp only [mem_Ioo, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      set L := Real.pi / (2 * (n : ℝ))
      have hL : 0 < L := by positivity
      have hgap : 0 < L - |t| := by
        rw [sub_pos, abs_lt]; exact ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (L / (L - |t|))
      refine ⟨m, ?_⟩
      have hm2 : L / (L - |t|) < (m : ℝ) + 2 := by linarith
      have hfrac : L / ((m : ℝ) + 2) < L - |t| := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hgap).mp hm2
        linarith
      have hle : |t| ≤ a m := by
        unfold a
        have : L * (1 - 1 / ((m : ℝ) + 2)) = L - L / ((m : ℝ) + 2) := by ring
        rw [this]; linarith
      exact abs_le.mp hle
    · rintro ⟨m, h1, h2⟩
      exact ⟨by linarith [ha_lt m], by linarith [ha_lt m]⟩
  have hpetal_bound : (μH[1] : Measure ℂ)
      (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) ≤
      ENNReal.ofReal ((1 / (n : ℝ)) * ((2 : ℝ) ^ (1 / (n : ℝ)) * I0)) := by
    rw [hIoo_eq, Set.image_iUnion]
    have hmono : Monotone (fun m => petalCurve n '' Icc (-(a m)) (a m)) :=
      fun i j hij => Set.image_mono (Icc_subset_Icc (neg_le_neg (ha_mono hij)) (ha_mono hij))
    rw [hmono.measure_iUnion]
    refine iSup_le fun m => ?_
    have hsub_open : Icc (-(a m)) (a m) ⊆ Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))) :=
      fun t ht => ⟨by linarith [ht.1, ha_lt m], by linarith [ht.2, ha_lt m]⟩
    have hle1 := hausdorffMeasure_one_image_Icc_le (by linarith [ha_pos m])
      (fun t ht => hasDerivAt_petalCurve hn1 (hsub_open ht))
      (continuousOn_petalDeriv hn1 (ha_lt m))
    exact hle1.trans (ENNReal.ofReal_le_ofReal (model_petal_integral_le hn1 (ha_pos m) (ha_lt m)))
  have hrot_eq : ∀ k : ℕ, (μH[1] : Measure ℂ)
      ((fun z => rotFactor n k * z) ''
        (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))))) =
      (μH[1] : Measure ℂ)
        (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) := by
    intro k
    have hiso : Isometry (fun z : ℂ => rotFactor n k * z) := by
      intro x y
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
      have hnorm1 : ‖rotFactor n k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [hnorm1, one_mul]
    exact hiso.hausdorffMeasure_image (Or.inl zero_le_one) _
  unfold Erdos114.lemniscateLength
  calc (μH[1] : Measure ℂ) (Erdos114.lemniscate (X ^ n - 1))
      ≤ (μH[1] : Measure ℂ) (({0} : Set ℂ) ∪
          ⋃ k ∈ Finset.range n,
            (fun z => rotFactor n k * z) ''
              (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))))) :=
        measure_mono (lemniscate_subset_union_petals hn1)
    _ ≤ (μH[1] : Measure ℂ) ({0} : Set ℂ) +
          (μH[1] : Measure ℂ) (⋃ k ∈ Finset.range n,
            (fun z => rotFactor n k * z) ''
              (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))))) :=
        measure_union_le _ _
    _ = (μH[1] : Measure ℂ) (⋃ k ∈ Finset.range n,
          (fun z => rotFactor n k * z) ''
            (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))))) := by
        rw [hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _), zero_add]
    _ ≤ ∑ k ∈ Finset.range n, (μH[1] : Measure ℂ)
          ((fun z => rotFactor n k * z) ''
            (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ))))) :=
        measure_biUnion_finset_le _ _
    _ = (n : ℝ≥0∞) * (μH[1] : Measure ℂ)
          (petalCurve n '' Ioo (-(Real.pi / (2 * (n : ℝ)))) (Real.pi / (2 * (n : ℝ)))) := by
        simp only [hrot_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal ((1 / (n : ℝ)) * ((2 : ℝ) ^ (1 / (n : ℝ)) * I0)) :=
        mul_le_mul_right hpetal_bound _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * I0) := by
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        field_simp [hn_pos.ne']
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * Real.sqrt Real.pi *
          Real.Gamma (1 / (2 * (n : ℝ))) / Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by
        rw [hI0_eq]; congr 1; ring

theorem erdos114_model_length_toReal (n : ℕ) (hn : 2 ≤ n) :
    (Erdos114.lemniscateLength (X ^ n - 1)).toReal =
      (2 : ℝ) ^ (1 / (n : ℝ)) * Real.sqrt Real.pi *
        Real.Gamma (1 / (2 * (n : ℝ))) / Real.Gamma ((1 + 1 / (n : ℝ)) / 2) := by
  have heq : Erdos114.lemniscateLength (X ^ n - 1) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 / (n : ℝ)) * Real.sqrt Real.pi *
        Real.Gamma (1 / (2 * (n : ℝ))) / Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) :=
    le_antisymm (erdos114_model_length_upper_bound n hn) (erdos114_model_length_lower_bound n (by omega))
  rw [heq, ENNReal.toReal_ofReal]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg _))
      (Real.Gamma_pos_of_pos (by positivity)).le)
    (Real.Gamma_pos_of_pos (by positivity)).le

end

end OMA.Erdos114ModelLength


namespace OMA.Erdos114Hypergeometric

open MeasureTheory Filter Topology Set
open scoped Real ENNReal NNReal

noncomputable section

private lemma pochhammer_div_factorial_eq_ring_choose (a : ℝ) (j : ℕ) :
    (∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ) =
      Ring.choose (a + (j : ℝ) - 1) j := by
  rw [Ring.choose_eq_smul, smul_eq_mul, inv_eq_one_div, one_div_mul_eq_div]
  congr 1
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
  have harg : a + (j : ℝ) - 1 - (j : ℝ) + 1 = a := by ring
  rw [harg]
  clear harg
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, ih]

private lemma hasSum_one_sub_rpow_neg (a : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun j : ℕ => ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) * y ^ j)
      ((1 - y) ^ (-a)) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a
  have hy_mem : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
    exact hy
  have hsum := hps.hasSum hy_mem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hsum
  have h1y : 0 ≤ 1 - y := by linarith [(abs_lt.mp hy).2]
  have hpow : 1 / (1 - y) ^ a = (1 - y) ^ (-a) := by
    rw [Real.rpow_neg h1y, one_div]
  rw [hpow] at hsum
  refine hsum.congr_fun fun j => ?_
  rw [pochhammer_div_factorial_eq_ring_choose, mul_comm]

private lemma beta_integral_real_general {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in (0 : ℝ)..1, t ^ (p - 1) * (1 - t) ^ (q - 1) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  have hbeta := ProbabilityTheory.beta_eq_betaIntegralReal p q hp hq
  have hreal_eq : (Complex.betaIntegral (p : ℂ) (q : ℂ)).re =
      ∫ t in (0 : ℝ)..1, t ^ (p - 1) * (1 - t) ^ (q - 1) := by
    unfold Complex.betaIntegral
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
        ((t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)) =
        (((t ^ (p - 1) * (1 - t) ^ (q - 1)) : ℝ) : ℂ) := by
      have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
        rw [ae_iff]; simp
      filter_upwards [hne1] with t _ ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow h1t,
        ← Complex.ofReal_mul]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [← hreal_eq, ← hbeta]
  rfl

private lemma intervalIntegrable_beta_general {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntervalIntegrable (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) volume 0 1 := by
  have hc := Complex.betaIntegral_convergent (u := (p : ℂ)) (v := (q : ℂ))
    (by simp [hp]) (by simp [hq])
  have hre : IntervalIntegrable
      (fun t : ℝ => ((t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hc.1, Complex.reCLM.integrable_comp hc.2⟩
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ((t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)).re =
      t ^ (p - 1) * (1 - t) ^ (q - 1) := by
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne1] with t _ ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow h1t,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  exact hre.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)

private lemma gamma_add_nat_eq_pochhammer {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Real.Gamma (a + (j : ℝ)) = (∏ i ∈ Finset.range j, (a + (i : ℝ))) * Real.Gamma a := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity), ih]
    ring

private lemma pochhammer_div_factorial_eq_beta {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ) :
    (∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ) =
      (1 / (Real.Gamma a * Real.Gamma (1 - a))) *
        ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-a) * t ^ j := by
  have hb0 : 0 < 1 - a := sub_pos.mpr ha1
  have hGamma_a : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hGamma_b : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos hb0
  have hint_eq : ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-a) * t ^ j =
      ∫ t in (0 : ℝ)..1, t ^ (a + (j : ℝ) - 1) * (1 - t) ^ ((1 - a) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1 : (1 - a) - 1 = -a := by ring
    rw [h1, mul_right_comm, ← Real.rpow_natCast t j, ← Real.rpow_add ht.1]
    congr 2; ring
  rw [hint_eq, beta_integral_real_general (by positivity) hb0]
  have hsum_arg : a + (j : ℝ) + (1 - a) = (j : ℝ) + 1 := by ring
  rw [hsum_arg, Real.Gamma_nat_eq_factorial, gamma_add_nat_eq_pochhammer ha0 j]
  field_simp [hGamma_a.ne', hGamma_b.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

private lemma hypergeometric_eq_euler_integral {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j =
      (1 / (Real.Gamma a * Real.Gamma (1 - a))) *
        ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-a) * (1 - u * t) ^ (-a) := by
  have hb0 : 0 < 1 - a := sub_pos.mpr ha1
  have hGamma_a : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hGamma_b : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos hb0
  set c : ℕ → ℝ := fun j => (∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)
  have hc_nn : ∀ j, 0 ≤ c j := fun j =>
    div_nonneg (Finset.prod_nonneg fun i _ => by positivity) (Nat.cast_nonneg _)
  set F : ℕ → ℝ → ℝ := fun j t => c j * (t ^ (a - 1) * (1 - t) ^ (-a) * t ^ j) * u ^ j
  set G : ℝ → ℝ := fun t => t ^ (a - 1) * (1 - t) ^ (-a) * (1 - u * t) ^ (-a)
  have hF_nn : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ F j t := by
    intro j t ht
    exact mul_nonneg (mul_nonneg (hc_nn j)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)) (pow_nonneg ht.1.le _))) (pow_nonneg hu0.le _)
  have hG_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ G t := by
    intro t ht
    have h1ut : 0 < 1 - u * t := by nlinarith [ht.1, ht.2]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)) (Real.rpow_nonneg h1ut.le _)
  have hF_meas : ∀ j, Measurable (F j) := by
    intro j; unfold F; fun_prop
  have hG_sum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun j => F j t) (G t) := by
    intro t ht
    have hut_abs : |u * t| < 1 := by
      rw [abs_of_pos (mul_pos hu0 ht.1)]; nlinarith [ht.1, ht.2]
    have h1 := (hasSum_one_sub_rpow_neg a hut_abs).mul_left (t ^ (a - 1) * (1 - t) ^ (-a))
    refine h1.congr_fun fun j => ?_
    unfold F c; rw [mul_pow]; ring
  have hG_int : IntegrableOn G (Ioo (0 : ℝ) 1) := by
    have hbeta : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ ((1 - a) - 1)) (Ioo 0 1) := by
      have hi := intervalIntegrable_beta_general ha0 hb0
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
      exact hi
    refine (hbeta.const_mul ((1 - u) ^ (-a))).mono' (by unfold G; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (hG_nn t ht)]
    unfold G
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have hrpow : (1 - u * t) ^ (-a) ≤ (1 - u) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos h1u (by nlinarith [ht.2]) (by linarith)
    have hpre_nn : 0 ≤ t ^ (a - 1) * (1 - t) ^ (-a) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    have h1a : (1 - a) - 1 = -a := by ring
    rw [h1a]; nlinarith
  have hlint : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (G t) =
      ∑' j : ℕ, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (F j t) := by
    have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ENNReal.ofReal (G t) = ∑' j : ℕ, ENNReal.ofReal (F j t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ((ENNReal.ofReal_tsum_of_nonneg (fun j => hF_nn j t ht) (hG_sum t ht).summable).symm.trans
        (congrArg ENNReal.ofReal (hG_sum t ht).tsum_eq)).symm
    rw [lintegral_congr_ae hae, lintegral_tsum fun j => (hF_meas j).ennreal_ofReal.aemeasurable]
  have hG_eq : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (G t) = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, G t) :=
    (ofReal_integral_eq_lintegral_ofReal hG_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hG_nn t ht)).symm
  have hF_int : ∀ j, IntegrableOn (F j) (Ioo (0 : ℝ) 1) := by
    intro j
    have hbeta := intervalIntegrable_beta_general (p := a + (j : ℝ)) (q := 1 - a) (by positivity) hb0
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbeta
    refine IntegrableOn.congr_fun (hbeta.const_mul (c j * u ^ j)) (fun t ht => ?_) measurableSet_Ioo
    unfold F
    have h1a : (1 - a) - 1 = -a := by ring
    rw [h1a, ← Real.rpow_natCast t j]
    have hpow : t ^ (a - 1) * t ^ (j : ℝ) = t ^ (a + (j : ℝ) - 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    calc c j * u ^ j * (t ^ (a + (j : ℝ) - 1) * (1 - t) ^ (-a))
        = c j * (t ^ (a - 1) * t ^ (j : ℝ) * (1 - t) ^ (-a)) * u ^ j := by rw [hpow]; ring
      _ = c j * (t ^ (a - 1) * (1 - t) ^ (-a) * t ^ (j : ℝ)) * u ^ j := by ring
  have hF_eq : ∀ j, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (F j t) =
      ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, F j t) := fun j =>
    (ofReal_integral_eq_lintegral_ofReal (hF_int j)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hF_nn j t ht)).symm
  have hterm_eq : ∀ j, ∫ t in Ioo (0 : ℝ) 1, F j t =
      (Real.Gamma a * Real.Gamma (1 - a)) * (c j ^ 2 * u ^ j) := by
    intro j
    have h1 : ∫ t in Ioo (0 : ℝ) 1, F j t =
        (c j * u ^ j) * ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-a) * t ^ j := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      unfold F; ring
    rw [h1]
    have hp := pochhammer_div_factorial_eq_beta ha0 ha1 j
    change c j = (1 / (Real.Gamma a * Real.Gamma (1 - a))) * _ at hp
    have hprod_ne : Real.Gamma a * Real.Gamma (1 - a) ≠ 0 := mul_ne_zero hGamma_a.ne' hGamma_b.ne'
    have hint_val : ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-a) * t ^ j =
        (Real.Gamma a * Real.Gamma (1 - a)) * c j := by
      rw [hp]; field_simp [hprod_ne]
    rw [hint_val]; ring
  rw [hG_eq] at hlint
  simp_rw [hF_eq, hterm_eq] at hlint
  have hterm_nn : ∀ j, 0 ≤ (Real.Gamma a * Real.Gamma (1 - a)) * (c j ^ 2 * u ^ j) := fun j =>
    mul_nonneg (mul_pos hGamma_a hGamma_b).le (mul_nonneg (sq_nonneg _) (pow_nonneg hu0.le _))
  have hsummable : Summable (fun j => (Real.Gamma a * Real.Gamma (1 - a)) * (c j ^ 2 * u ^ j)) := by
    refine summable_of_sum_le (c := ∫ t in Ioo (0 : ℝ) 1, G t) hterm_nn fun s => ?_
    have hle : ENNReal.ofReal (∑ j ∈ s, (Real.Gamma a * Real.Gamma (1 - a)) * (c j ^ 2 * u ^ j)) ≤
        ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, G t) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hterm_nn j), hlint]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo hG_nn)).mp hle
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsummable] at hlint
  have hreal_eq : ∫ t in Ioo (0 : ℝ) 1, G t =
      ∑' j : ℕ, (Real.Gamma a * Real.Gamma (1 - a)) * (c j ^ 2 * u ^ j) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioo hG_nn)
      (tsum_nonneg hterm_nn)).mp hlint
  rw [tsum_mul_left] at hreal_eq
  have hprod_ne : Real.Gamma a * Real.Gamma (1 - a) ≠ 0 := mul_ne_zero hGamma_a.ne' hGamma_b.ne'
  change ∑' j : ℕ, c j ^ 2 * u ^ j = (1 / (Real.Gamma a * Real.Gamma (1 - a))) * ∫ t in Ioo (0 : ℝ) 1, G t
  rw [hreal_eq]
  field_simp [hprod_ne]

private lemma euler_linear_transform {x u : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    let a := (1 + x) / 2
    let b := (1 - x) / 2
    ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-a) * (1 - u * t) ^ (-a) =
      (1 - u) ^ (-x) *
        ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - u * v) ^ (-b) := by
  intro a b
  have ha0 : 0 < a := by unfold a; linarith
  have ha1 : a < 1 := by unfold a; linarith
  have hb0 : 0 < b := by unfold b; linarith
  have hb1 : b < 1 := by unfold b; linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  set fa : ℝ → ℝ := fun t => t ^ (a - 1) * (1 - t) ^ (-a) * (1 - u * t) ^ (-a)
  set fb : ℝ → ℝ := fun v => v ^ (b - 1) * (1 - v) ^ (-b) * (1 - u * v) ^ (-b)
  have hfa_int : IntervalIntegrable fa volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hbeta := intervalIntegrable_beta_general ha0 (sub_pos.mpr ha1)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbeta
    refine (hbeta.const_mul ((1 - u) ^ (-a))).mono' (by unfold fa; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1ut : 0 < 1 - u * t := by nlinarith [ht.2]
    have hnn : 0 ≤ fa t := mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)) (Real.rpow_nonneg h1ut.le _)
    rw [Real.norm_of_nonneg hnn]
    unfold fa
    have hrpow : (1 - u * t) ^ (-a) ≤ (1 - u) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos h1u (by nlinarith [ht.2]) (by linarith)
    have hpre : 0 ≤ t ^ (a - 1) * (1 - t) ^ (-a) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    have h1a : 1 - a - 1 = -a := by ring
    rw [h1a]; nlinarith
  have hfb_int : IntervalIntegrable fb volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hbeta := intervalIntegrable_beta_general hb0 (sub_pos.mpr hb1)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbeta
    refine (hbeta.const_mul ((1 - u) ^ (-b))).mono' (by unfold fb; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have h1uv : 0 < 1 - u * v := by nlinarith [hv.2]
    have hnn : 0 ≤ fb v := mul_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)) (Real.rpow_nonneg h1uv.le _)
    rw [Real.norm_of_nonneg hnn]
    unfold fb
    have hrpow : (1 - u * v) ^ (-b) ≤ (1 - u) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos h1u (by nlinarith [hv.2]) (by linarith)
    have hpre : 0 ≤ v ^ (b - 1) * (1 - v) ^ (-b) :=
      mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)
    have h1b : 1 - b - 1 = -b := by ring
    rw [h1b]; nlinarith
  set φ : ℝ → ℝ := fun v => (1 - v) / (1 - u * v)
  have hsub_eq : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ t in φ (1 - ε)..φ ε, fa t = (1 - u) ^ (-x) * ∫ v in ε..(1 - ε), fb v := by
    intro ε hε hε2
    have hle : ε ≤ 1 - ε := by linarith
    have hden_pos : ∀ v ∈ uIcc ε (1 - ε), 0 < 1 - u * v := by
      intro v hv; rw [uIcc_of_le hle] at hv; nlinarith [hv.2]
    have hφ_deriv : ∀ v ∈ uIcc ε (1 - ε),
        HasDerivAt φ (-(1 - u) / (1 - u * v) ^ 2) v := by
      intro v hv
      have hd1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := (hasDerivAt_id v).const_sub 1
      have hd2 : HasDerivAt (fun w : ℝ => 1 - u * w) (-u) v := by
        simpa using ((hasDerivAt_id v).const_mul u).const_sub 1
      have hd := hd1.div hd2 (hden_pos v hv).ne'
      have hval : (-1 * (1 - u * v) - (1 - v) * -u) / (1 - u * v) ^ 2 = -(1 - u) / (1 - u * v) ^ 2 := by ring
      rw [hval] at hd
      exact hd
    have hφ'_cont : ContinuousOn (fun v => -(1 - u) / (1 - u * v) ^ 2) (uIcc ε (1 - ε)) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_
      exact pow_ne_zero 2 (hden_pos v hv).ne'
    have hfa_cont : ContinuousOn fa (φ '' uIcc ε (1 - ε)) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
        rcases ht with ⟨v, hv, rfl⟩
        rw [uIcc_of_le hle] at hv
        exact (div_pos (by linarith [hv.2]) (hden_pos v (by rw [uIcc_of_le hle]; exact hv))).ne'
      · refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht => Or.inl ?_
        rcases ht with ⟨v, hv, rfl⟩
        have hd := hden_pos v hv
        rw [uIcc_of_le hle] at hv
        have h1 : 1 - φ v = (1 - u) * v / (1 - u * v) := by
          unfold φ; rw [one_sub_div hd.ne']; ring
        rw [h1]
        exact (div_pos (mul_pos h1u (lt_of_lt_of_le hε hv.1)) hd).ne'
      · refine ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          fun t ht => Or.inl ?_
        rcases ht with ⟨v, hv, rfl⟩
        have hd := hden_pos v hv
        have h1 : 1 - u * φ v = (1 - u) / (1 - u * v) := by
          unfold φ; rw [mul_div_assoc', one_sub_div hd.ne']; ring
        rw [h1]
        exact (div_pos h1u hd).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := 1 - ε)
      hφ_deriv hφ'_cont hfa_cont
    change ∫ v in ε..(1 - ε), fa (φ v) * (-(1 - u) / (1 - u * v) ^ 2) =
      ∫ t in φ ε..φ (1 - ε), fa t at hcomp
    have hmatch : ∀ v ∈ uIcc ε (1 - ε),
        fa (φ v) * (-(1 - u) / (1 - u * v) ^ 2) = -((1 - u) ^ (-x) * fb v) := by
      intro v hv
      have hd : 0 < 1 - u * v := hden_pos v hv
      rw [uIcc_of_le hle] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hε hv.1
      have h1v_pos : 0 < 1 - v := by linarith [hv.2]
      have h1 : 1 - φ v = (1 - u) * v / (1 - u * v) := by
        unfold φ; rw [one_sub_div hd.ne']; ring
      have h2 : 1 - u * φ v = (1 - u) / (1 - u * v) := by
        unfold φ; rw [mul_div_assoc', one_sub_div hd.ne']; ring
      unfold fa fb
      rw [h1, h2]
      dsimp only [φ]
      rw [Real.div_rpow h1v_pos.le hd.le,
        Real.div_rpow (mul_pos h1u hv_pos).le hd.le,
        Real.mul_rpow h1u.le hv_pos.le,
        Real.div_rpow h1u.le hd.le]
      have hpow_u : (1 - u) ^ (-a) * (1 - u) ^ (-a) * (1 - u) = (1 - u) ^ (-x) := by
        rw [← Real.rpow_add h1u, ← Real.rpow_add_one h1u.ne']
        congr 1; unfold a; ring
      have hpow_d : ((1 - u * v) ^ (a - 1))⁻¹ * ((1 - u * v) ^ (-a))⁻¹ *
          ((1 - u * v) ^ (-a))⁻¹ * ((1 - u * v) ^ 2)⁻¹ = (1 - u * v) ^ (-b) := by
        rw [← Real.rpow_neg hd.le, ← Real.rpow_neg hd.le, ← Real.rpow_natCast (1 - u * v) 2,
          ← Real.rpow_neg hd.le, ← Real.rpow_add hd, ← Real.rpow_add hd, ← Real.rpow_add hd]
        congr 1; unfold a b; push_cast; ring
      have ha_eq : -a = b - 1 := by unfold a b; ring
      have hb_eq : a - 1 = -b := by unfold a b; ring
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, neg_div, div_eq_mul_inv]
      calc (1 - v) ^ (a - 1) * ((1 - u * v) ^ (a - 1))⁻¹ *
              ((1 - u) ^ (-a) * v ^ (-a) * ((1 - u * v) ^ (-a))⁻¹) *
              ((1 - u) ^ (-a) * ((1 - u * v) ^ (-a))⁻¹) *
              -((1 - u) * ((1 - u * v) ^ 2)⁻¹)
          = -(((1 - u) ^ (-a) * (1 - u) ^ (-a) * (1 - u)) *
              (v ^ (-a) * (1 - v) ^ (a - 1) *
                (((1 - u * v) ^ (a - 1))⁻¹ * ((1 - u * v) ^ (-a))⁻¹ *
                  ((1 - u * v) ^ (-a))⁻¹ * ((1 - u * v) ^ 2)⁻¹))) := by ring
        _ = -((1 - u) ^ (-x) * (v ^ (b - 1) * (1 - v) ^ (-b) * (1 - u * v) ^ (-b))) := by
              rw [hpow_u, hpow_d, ha_eq, hb_eq]
    rw [intervalIntegral.integral_congr hmatch, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at hcomp
    have hsymm : ∫ t in φ (1 - ε)..φ ε, fa t = -(∫ t in φ ε..φ (1 - ε), fa t) :=
      intervalIntegral.integral_symm _ _
    linarith
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 3)
  have hε_pos : ∀ m, 0 < ε m := fun m => by unfold ε; positivity
  have hε_lt : ∀ m, ε m < 1 / 2 := fun m => by
    unfold ε
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : ε = (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ (fun n => n + 2) := by
      ext m; simp only [Function.comp_apply, ε]; push_cast; ring
    rw [h1]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have hprim_a : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, fa s) (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hfa_int left_mem_uIcc
  have hprim_b : ContinuousOn (fun v => ∫ s in (0 : ℝ)..v, fb s) (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hfb_int left_mem_uIcc
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => ?_
    exact ne_of_gt (by nlinarith [hv.2])
  have hφ0 : φ 0 = 1 := by unfold φ; simp
  have hφ1 : φ 1 = 0 := by unfold φ; simp
  have hφ_mem : ∀ v ∈ Icc (0 : ℝ) 1, φ v ∈ Icc (0 : ℝ) 1 := by
    intro v hv
    have hd : 0 < 1 - u * v := by nlinarith [hv.2]
    refine ⟨div_nonneg (sub_nonneg.mpr hv.2) hd.le, ?_⟩
    rw [div_le_one hd]; nlinarith [hv.1]
  have hLHS_lim : Tendsto (fun m => ∫ t in φ (1 - ε m)..φ (ε m), fa t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, fa t)) := by
    have heq : ∀ m, ∫ t in φ (1 - ε m)..φ (ε m), fa t =
        (∫ t in (0 : ℝ)..φ (ε m), fa t) - ∫ t in (0 : ℝ)..φ (1 - ε m), fa t := by
      intro m
      have h1 : φ (1 - ε m) ∈ Icc (0 : ℝ) 1 := hφ_mem _ ⟨by linarith [hε_lt m], by linarith [hε_pos m]⟩
      have h2 : φ (ε m) ∈ Icc (0 : ℝ) 1 := hφ_mem _ ⟨(hε_pos m).le, by linarith [hε_lt m]⟩
      have hi1 := hfa_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact h1))
      have hi2 := hfa_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact h1)
        (by rw [uIcc_of_le zero_le_one]; exact h2))
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    simp_rw [heq]
    have h1 : Tendsto (fun m => φ (ε m)) atTop (𝓝[Icc 0 1] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m => hφ_mem _ ⟨(hε_pos m).le, by linarith [hε_lt m]⟩⟩
      rw [← hφ0]
      exact (hφ_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
          (Eventually.of_forall fun m => ⟨(hε_pos m).le, by linarith [hε_lt m]⟩))
    have h2 : Tendsto (fun m => φ (1 - ε m)) atTop (𝓝[Icc 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m => hφ_mem _ ⟨by linarith [hε_lt m], by linarith [hε_pos m]⟩⟩
      rw [← hφ1]
      have h1ε : Tendsto (fun m => 1 - ε m) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hε_lim
      exact (hφ_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1ε
          (Eventually.of_forall fun m => ⟨by linarith [hε_lt m], by linarith [hε_pos m]⟩))
    have hlim1 := (hprim_a 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp h1
    have hlim2 := (hprim_a 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp h2
    simpa [intervalIntegral.integral_same] using hlim1.sub hlim2
  have hRHS_lim : Tendsto (fun m => (1 - u) ^ (-x) * ∫ v in ε m..(1 - ε m), fb v) atTop
      (𝓝 ((1 - u) ^ (-x) * ∫ v in (0 : ℝ)..1, fb v)) := by
    have heq : ∀ m, ∫ v in ε m..(1 - ε m), fb v =
        (∫ v in (0 : ℝ)..(1 - ε m), fb v) - ∫ v in (0 : ℝ)..(ε m), fb v := by
      intro m
      have h1 : ε m ∈ Icc (0 : ℝ) 1 := ⟨(hε_pos m).le, by linarith [hε_lt m]⟩
      have h2 : 1 - ε m ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hε_lt m], by linarith [hε_pos m]⟩
      have hi1 := hfb_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact h1))
      have hi2 := hfb_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact h1)
        (by rw [uIcc_of_le zero_le_one]; exact h2))
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    simp_rw [heq]
    have h1 : Tendsto (fun m => 1 - ε m) atTop (𝓝[Icc 0 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.sub hε_lim)
        (Eventually.of_forall fun m => ⟨by linarith [hε_lt m], by linarith [hε_pos m]⟩)
    have h2 : Tendsto ε atTop (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
        (Eventually.of_forall fun m => ⟨(hε_pos m).le, by linarith [hε_lt m]⟩)
    have hlim1 := (hprim_b 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp h1
    have hlim2 := (hprim_b 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp h2
    have hsub : Tendsto (fun m => (∫ v in (0 : ℝ)..(1 - ε m), fb v) - ∫ v in (0 : ℝ)..(ε m), fb v) atTop (𝓝 (∫ v in (0 : ℝ)..1, fb v)) := by
      simpa [intervalIntegral.integral_same] using hlim1.sub hlim2
    exact hsub.const_mul _
  have hinterval_eq : ∫ t in (0 : ℝ)..1, fa t = (1 - u) ^ (-x) * ∫ v in (0 : ℝ)..1, fb v :=
    tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun m => (hsub_eq (ε m) (hε_pos m) (hε_lt m)).symm)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hinterval_eq
  exact hinterval_eq

private lemma model_length_eq_two_pi_gamma {x : ℝ} (hx : 0 < x) :
    let a := (1 + x) / 2
    (2 : ℝ) ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma a =
      2 * Real.pi * (Real.Gamma x / Real.Gamma a ^ 2) := by
  intro a
  have hdup := Real.Gamma_mul_Gamma_add_half (x / 2)
  have h1 : x / 2 + 1 / 2 = a := by unfold a; ring
  have h2 : 2 * (x / 2) = x := by ring
  rw [h1, h2] at hdup
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos (by unfold a; linarith)).ne'
  have h2pow : (2 : ℝ) ^ x * (2 : ℝ) ^ (1 - x) = 2 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hGa]
  rw [mul_assoc ((2 : ℝ) ^ x * Real.sqrt Real.pi)]
  calc (2 : ℝ) ^ x * Real.sqrt Real.pi * (Real.Gamma (x / 2) * Real.Gamma a)
      = (2 : ℝ) ^ x * Real.sqrt Real.pi * (Real.Gamma x * (2 : ℝ) ^ (1 - x) * Real.sqrt Real.pi) := by
          rw [hdup]
    _ = ((2 : ℝ) ^ x * (2 : ℝ) ^ (1 - x)) * (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.Gamma x := by ring
    _ = 2 * Real.pi * Real.Gamma x := by rw [h2pow, hsqpi]

private lemma rpow_neg_sub_add_one_le {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    0 ≤ s ^ (-b) - (1 + s) ^ (-b) ∧ s ^ (-b) - (1 + s) ^ (-b) ≤ b * s ^ (-b - 1) := by
  constructor
  · have hle : (1 + s) ^ (-b) ≤ s ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)
    linarith
  · have hcont : ContinuousOn (fun y : ℝ => y ^ (-b)) (Icc s (1 + s)) :=
      ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (lt_of_lt_of_le hs hy.1).ne'
    have hderiv : ∀ y ∈ Ioo s (1 + s), HasDerivAt (fun z : ℝ => z ^ (-b)) ((-b) * y ^ (-b - 1)) y := by
      intro y hy
      exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans hs hy.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-b))
      (fun y => (-b) * y ^ (-b - 1)) (by linarith : s < 1 + s) hcont hderiv
    have hsub : (1 + s) ^ (-b) - s ^ (-b) = (-b) * c ^ (-b - 1) := by
      have : 1 + s - s = 1 := by ring
      rw [this, div_one] at hslope
      exact hslope.symm
    have hle : c ^ (-b - 1) ≤ s ^ (-b - 1) :=
      Real.rpow_le_rpow_of_nonpos hs hc.1.le (by linarith)
    nlinarith

private lemma integrableOn_limit_integrand {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let b := (1 - x) / 2
    IntegrableOn (fun s : ℝ => s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b))) (Ioi 0) := by
  intro b
  have hb0 : 0 < b := by unfold b; linarith
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun s : ℝ => s ^ (x - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine h1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hdiff := rpow_neg_sub_add_one_le hb0 hs.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _) hdiff.1)]
    have h1 : s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b)) ≤ s ^ (-b) * s ^ (-b) := by
      have hpos : 0 ≤ (1 + s) ^ (-b) := Real.rpow_nonneg (by linarith [hs.1]) _
      nlinarith [Real.rpow_nonneg hs.1.le (-b)]
    have h2 : s ^ (-b) * s ^ (-b) = s ^ (x - 1) := by
      rw [← Real.rpow_add hs.1]; congr 1; unfold b; ring
    linarith
  · have h1 : IntegrableOn (fun s : ℝ => b * s ^ (x - 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : x - 2 < -1) zero_lt_one).const_mul b
    refine h1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hdiff := rpow_neg_sub_add_one_le hb0 hs0
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) hdiff.1)]
    have h1 : s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b)) ≤ s ^ (-b) * (b * s ^ (-b - 1)) :=
      mul_le_mul_of_nonneg_left hdiff.2 (Real.rpow_nonneg hs0.le _)
    have h2 : s ^ (-b) * (b * s ^ (-b - 1)) = b * s ^ (x - 2) := by
      rw [mul_left_comm, ← Real.rpow_add hs0]; congr 2; unfold b; ring
    linarith

private lemma integrableOn_beta_Ioi {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let b := (1 - x) / 2
    IntegrableOn (fun s : ℝ => s ^ (-b) * (1 + s) ^ (-b - 1)) (Ioi 0) := by
  intro b
  have hb0 : 0 < b := by unfold b; linarith
  have hb_lt : b < 1 / 2 := by unfold b; linarith
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun s : ℝ => s ^ (-b)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine h1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnn : 0 ≤ s ^ (-b) * (1 + s) ^ (-b - 1) :=
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (by linarith [hs.1]) _)
    rw [Real.norm_of_nonneg hnn]
    have hle1 : (1 + s) ^ (-b - 1) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos (zero_lt_one : (0 : ℝ) < 1)
        (by linarith [hs.1] : (1 : ℝ) ≤ 1 + s) (by linarith : -b - 1 ≤ 0)
      simpa using h
    nlinarith [Real.rpow_nonneg hs.1.le (-b)]
  · have h1 : IntegrableOn (fun s : ℝ => s ^ (x - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : x - 2 < -1) zero_lt_one
    refine h1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hnn : 0 ≤ s ^ (-b) * (1 + s) ^ (-b - 1) :=
      mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_of_nonneg hnn]
    have hle : (1 + s) ^ (-b - 1) ≤ s ^ (-b - 1) :=
      Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by linarith)
    have h2 : s ^ (-b) * s ^ (-b - 1) = s ^ (x - 2) := by
      rw [← Real.rpow_add hs0]; congr 1; unfold b; ring
    nlinarith [Real.rpow_nonneg hs0.le (-b)]

private lemma tendsto_intervalIntegral_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun m : ℕ => ∫ s in (1 / ((m : ℝ) + 2))..((m : ℝ) + 2), f s)
      atTop (𝓝 (∫ s in Ioi (0 : ℝ), f s)) := by
  let a : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  let b : ℕ → ℝ := fun m => (m : ℝ) + 2
  have ha_le_b : ∀ m, a m ≤ b m := fun m => by
    unfold a b
    have h1 : 1 / ((m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have heq : ∀ m, ∫ s in a m..b m, f s =
      ∫ s in Ioi (0 : ℝ), (Ioc (a m) (b m)).indicator f s := by
    intro m
    have hsub : Ioc (a m) (b m) ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans (by unfold a; positivity) hs.1
    rw [intervalIntegral.integral_of_le (ha_le_b m), setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub]
  change Tendsto (fun m : ℕ => ∫ s in a m..b m, f s) atTop (𝓝 (∫ s in Ioi (0 : ℝ), f s))
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun s => ‖f s‖)
    (fun m => (hf.aestronglyMeasurable.indicator measurableSet_Ioc))
    hf.norm
    (fun m => Eventually.of_forall fun s => by
      by_cases hs : s ∈ Ioc (a m) (b m)
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, norm_zero]; exact norm_nonneg _)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hev : ∀ᶠ m : ℕ in atTop, s ∈ Ioc (a m) (b m) := by
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / s)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt s
    filter_upwards [eventually_ge_atTop (max M₁ M₂)] with m hm
    have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) hm
    constructor
    · unfold a
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / s < (m : ℝ) + 2 := by
        have : (M₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm1
        linarith
      have h2 := (div_lt_iff₀ hs).mp h1
      linarith
    · unfold b
      have : (M₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
      linarith
  exact tendsto_const_nhds.congr' (hev.mono fun m hm => by simp [hm])

private lemma limit_integral_beta_eval {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let a := (1 + x) / 2
    let b := (1 - x) / 2
    ∫ s in Ioi (0 : ℝ), s ^ (-b) * (1 + s) ^ (-b - 1) =
      Real.Gamma a * Real.Gamma (1 - x) / Real.Gamma (b + 1) := by
  intro a b
  have ha0 : 0 < a := by unfold a; linarith
  have hb0 : 0 < b := by unfold b; linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  set fbeta : ℝ → ℝ := fun w => w ^ ((1 - x) - 1) * (1 - w) ^ (a - 1)
  have hbeta_int : IntervalIntegrable fbeta volume 0 1 := intervalIntegrable_beta_general h1x ha0
  have hsub : ∀ m : ℕ,
      ∫ s in (1 / ((m : ℝ) + 2))..((m : ℝ) + 2), s ^ (-b) * (1 + s) ^ (-b - 1) =
        ∫ w in (1 / (1 + ((m : ℝ) + 2)))..(1 / (1 + 1 / ((m : ℝ) + 2))), fbeta w := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 2)
    set R : ℝ := (m : ℝ) + 2
    have hε : 0 < ε := by unfold ε; positivity
    have hεR : ε ≤ R := by
      have h1 : ε ≤ 1 := by unfold ε; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      unfold R; linarith [Nat.cast_nonneg (α := ℝ) m]
    set ψ : ℝ → ℝ := fun s => 1 / (1 + s)
    have hψ_deriv : ∀ s ∈ uIcc ε R, HasDerivAt ψ (-1 / (1 + s) ^ 2) s := by
      intro s hs
      rw [uIcc_of_le hεR] at hs
      have h1s : 0 < 1 + s := by linarith [hs.1]
      have hd : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id s).const_add 1
      have hd' := (hasDerivAt_const s (1 : ℝ)).div hd h1s.ne'
      have hval : (0 * (1 + s) - 1 * 1) / (1 + s) ^ 2 = -1 / (1 + s) ^ 2 := by ring
      rw [hval] at hd'
      exact hd'
    have hψ'_cont : ContinuousOn (fun s => -1 / (1 + s) ^ 2) (uIcc ε R) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => ?_
      rw [uIcc_of_le hεR] at hs
      exact pow_ne_zero 2 (by linarith [hs.1])
    have hfbeta_cont : ContinuousOn fbeta (ψ '' uIcc ε R) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rpow_const continuousOn_id fun w hw => Or.inl ?_
        rcases hw with ⟨s, hs, rfl⟩
        rw [uIcc_of_le hεR] at hs
        exact (div_pos one_pos (by linarith [hs.1])).ne'
      · refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun w hw => Or.inl ?_
        rcases hw with ⟨s, hs, rfl⟩
        rw [uIcc_of_le hεR] at hs
        have h1s : 0 < 1 + s := by linarith [hs.1]
        have h1 : 1 - ψ s = s / (1 + s) := by unfold ψ; rw [one_sub_div h1s.ne']; ring
        rw [h1]
        exact (div_pos (lt_of_lt_of_le hε hs.1) h1s).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := R)
      hψ_deriv hψ'_cont hfbeta_cont
    change ∫ s in ε..R, fbeta (ψ s) * (-1 / (1 + s) ^ 2) = ∫ w in ψ ε..ψ R, fbeta w at hcomp
    have hmatch : ∀ s ∈ uIcc ε R,
        fbeta (ψ s) * (-1 / (1 + s) ^ 2) = -(s ^ (-b) * (1 + s) ^ (-b - 1)) := by
      intro s hs
      rw [uIcc_of_le hεR] at hs
      have hs0 : 0 < s := lt_of_lt_of_le hε hs.1
      have h1s : 0 < 1 + s := by linarith
      have h1 : 1 - ψ s = s / (1 + s) := by unfold ψ; rw [one_sub_div h1s.ne']; ring
      unfold fbeta
      rw [h1]
      dsimp only [ψ]
      rw [Real.div_rpow zero_le_one h1s.le, Real.one_rpow,
        Real.div_rpow hs0.le h1s.le, one_div]
      have ha_eq : a - 1 = -b := by unfold a b; ring
      rw [ha_eq]
      have hpow : ((1 + s) ^ (1 - x - 1))⁻¹ * ((1 + s) ^ (-b))⁻¹ * ((1 + s) ^ 2)⁻¹ =
          (1 + s) ^ (-b - 1) := by
        rw [← Real.rpow_neg h1s.le, ← Real.rpow_neg h1s.le, ← Real.rpow_natCast (1 + s) 2,
          ← Real.rpow_neg h1s.le, ← Real.rpow_add h1s, ← Real.rpow_add h1s]
        congr 1; unfold b; push_cast; ring
      calc ((1 + s) ^ (1 - x - 1))⁻¹ * (s ^ (-b) / (1 + s) ^ (-b)) * (-1 / (1 + s) ^ 2)
          = -(s ^ (-b) * (((1 + s) ^ (1 - x - 1))⁻¹ * ((1 + s) ^ (-b))⁻¹ * ((1 + s) ^ 2)⁻¹)) := by
              rw [div_eq_mul_inv, neg_div, one_div]; ring
        _ = -(s ^ (-b) * (1 + s) ^ (-b - 1)) := by rw [hpow]
    rw [intervalIntegral.integral_congr hmatch, intervalIntegral.integral_neg] at hcomp
    have hsymm : ∫ w in ψ R..ψ ε, fbeta w = -(∫ w in ψ ε..ψ R, fbeta w) :=
      intervalIntegral.integral_symm _ _
    linarith
  have hLHS := tendsto_intervalIntegral_Ioi (integrableOn_beta_Ioi hx0 hx1)
  have hprim : ContinuousOn (fun w => ∫ t in (0 : ℝ)..w, fbeta t) (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hbeta_int left_mem_uIcc
  have hlo_lim : Tendsto (fun m : ℕ => 1 / (1 + ((m : ℝ) + 2))) atTop (𝓝[Icc 0 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m => ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]⟩⟩
    have h1 : (fun m : ℕ => 1 / (1 + ((m : ℝ) + 2))) = (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ (fun m => m + 2) := by
      ext m; simp only [Function.comp_apply]; push_cast; ring
    rw [h1]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have hhi_lim : Tendsto (fun m : ℕ => 1 / (1 + 1 / ((m : ℝ) + 2))) atTop (𝓝[Icc 0 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m => ⟨by positivity, by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
      linarith⟩⟩
    have hε : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : (fun m : ℕ => 1 / ((m : ℝ) + 2)) = (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ (fun m => m + 1) := by
        ext m; simp only [Function.comp_apply]; push_cast; ring
      rw [h1]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).add hε).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa only [one_div, add_zero, inv_one] using hinv
  have hRHS : Tendsto (fun m : ℕ => ∫ w in (1 / (1 + ((m : ℝ) + 2)))..(1 / (1 + 1 / ((m : ℝ) + 2))), fbeta w)
      atTop (𝓝 (∫ w in (0 : ℝ)..1, fbeta w)) := by
    have heq : ∀ m : ℕ,
        ∫ w in (1 / (1 + ((m : ℝ) + 2)))..(1 / (1 + 1 / ((m : ℝ) + 2))), fbeta w =
          (∫ w in (0 : ℝ)..(1 / (1 + 1 / ((m : ℝ) + 2))), fbeta w) -
            ∫ w in (0 : ℝ)..(1 / (1 + ((m : ℝ) + 2))), fbeta w := by
      intro m
      have h1 : 1 / (1 + ((m : ℝ) + 2)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]⟩
      have h2 : 1 / (1 + 1 / ((m : ℝ) + 2)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) by positivity]⟩
      have hi1 := hbeta_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact h1))
      have hi2 := hbeta_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact h1)
        (by rw [uIcc_of_le zero_le_one]; exact h2))
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    simp_rw [heq]
    have hlim1 := (hprim 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hhi_lim
    have hlim2 := (hprim 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hlo_lim
    simpa [intervalIntegral.integral_same] using hlim1.sub hlim2
  have heq_val : ∫ s in Ioi (0 : ℝ), s ^ (-b) * (1 + s) ^ (-b - 1) = ∫ w in (0 : ℝ)..1, fbeta w :=
    tendsto_nhds_unique hLHS (hRHS.congr fun m => (hsub m).symm)
  rw [heq_val, beta_integral_real_general h1x ha0]
  have harg : 1 - x + a = b + 1 := by unfold a b; ring
  rw [harg, mul_comm (Real.Gamma (1 - x))]

private lemma limit_integral_eval {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let a := (1 + x) / 2
    let b := (1 - x) / 2
    ∫ s in Ioi (0 : ℝ), s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b)) =
      -(Real.Gamma a * Real.Gamma (-x) / Real.Gamma b) := by
  intro a b
  have ha0 : 0 < a := by unfold a; linarith
  have hb0 : 0 < b := by unfold b; linarith
  set H : ℝ → ℝ := fun s => s ^ x - s ^ (1 - b) * (1 + s) ^ (-b)
  set f₁ : ℝ → ℝ := fun s => s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b))
  set f₂ : ℝ → ℝ := fun s => s ^ (-b) * (1 + s) ^ (-b - 1)
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt H (x * f₁ s - b * f₂ s) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => t ^ x) (x * s ^ (x - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hd2 : HasDerivAt (fun t : ℝ => t ^ (1 - b)) ((1 - b) * s ^ (1 - b - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hd3 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-b)) ((-b) * (1 + s) ^ (-b - 1)) s := by
      have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id s).const_add 1
      have hcomp := (Real.hasDerivAt_rpow_const (p := -b) (Or.inl h1s.ne')).comp s hadd
      simpa only [Function.comp_def, mul_one] using hcomp
    have hsub := hd1.sub (hd2.mul hd3)
    have hval : x * s ^ (x - 1) -
        ((1 - b) * s ^ (1 - b - 1) * (1 + s) ^ (-b) +
          s ^ (1 - b) * (-b * (1 + s) ^ (-b - 1))) = x * f₁ s - b * f₂ s := by
      unfold f₁ f₂
      have h1 : s ^ (x - 1) = s ^ (-b) * s ^ (-b) := by
        rw [← Real.rpow_add hs]; congr 1; unfold b; ring
      have h2 : s ^ (1 - b - 1) = s ^ (-b) := by congr 1; ring
      have h3 : s ^ (1 - b) * (1 + s) ^ (-b - 1) =
          s ^ (-b) * (1 + s) ^ (-b) - s ^ (-b) * (1 + s) ^ (-b - 1) := by
        have hs_eq : s ^ (1 - b) = s * s ^ (-b) := by
          rw [mul_comm, ← Real.rpow_add_one hs.ne']; congr 1; ring
        have h1s_eq : (1 + s) * (1 + s) ^ (-b - 1) = (1 + s) ^ (-b) := by
          rw [mul_comm, ← Real.rpow_add_one h1s.ne']; congr 1; ring
        calc s ^ (1 - b) * (1 + s) ^ (-b - 1)
            = s ^ (-b) * ((1 + s) * (1 + s) ^ (-b - 1) - (1 + s) ^ (-b - 1)) := by rw [hs_eq]; ring
          _ = s ^ (-b) * (1 + s) ^ (-b) - s ^ (-b) * (1 + s) ^ (-b - 1) := by rw [h1s_eq]; ring
      have hx_eq : x = 1 - 2 * b := by unfold b; ring
      rw [h1, h2, hx_eq]
      calc (1 - 2 * b) * (s ^ (-b) * s ^ (-b)) -
              ((1 - b) * s ^ (-b) * (1 + s) ^ (-b) + s ^ (1 - b) * (-b * (1 + s) ^ (-b - 1)))
          = (1 - 2 * b) * (s ^ (-b) * s ^ (-b)) - (1 - b) * s ^ (-b) * (1 + s) ^ (-b) +
              b * (s ^ (1 - b) * (1 + s) ^ (-b - 1)) := by ring
        _ = (1 - 2 * b) * (s ^ (-b) * s ^ (-b)) - (1 - b) * s ^ (-b) * (1 + s) ^ (-b) +
              b * (s ^ (-b) * (1 + s) ^ (-b) - s ^ (-b) * (1 + s) ^ (-b - 1)) := by rw [h3]
        _ = (1 - 2 * b) * (s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b))) - b * (s ^ (-b) * (1 + s) ^ (-b - 1)) := by ring
    rw [hval] at hsub
    exact hsub
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  let R : ℕ → ℝ := fun m => (m : ℝ) + 2
  have hftc : ∀ m : ℕ,
      H (R m) - H (ε m) =
        x * (∫ s in ε m..R m, f₁ s) - b * (∫ s in ε m..R m, f₂ s) := by
    intro m
    have hε : 0 < ε m := by unfold ε; positivity
    have hεR : ε m ≤ R m := by
      have h1 : ε m ≤ 1 := by unfold ε; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      unfold R; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcont1 : ContinuousOn f₁ (uIcc (ε m) (R m)) := by
      rw [uIcc_of_le hεR]
      refine ContinuousOn.mul ?_ (ContinuousOn.sub ?_ ?_)
      · exact ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (lt_of_lt_of_le hε hs.1).ne'
      · exact ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (lt_of_lt_of_le hε hs.1).ne'
      · exact ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun s hs =>
          Or.inl (by linarith [lt_of_lt_of_le hε hs.1])
    have hcont2 : ContinuousOn f₂ (uIcc (ε m) (R m)) := by
      rw [uIcc_of_le hεR]
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (lt_of_lt_of_le hε hs.1).ne'
      · exact ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun s hs =>
          Or.inl (by linarith [lt_of_lt_of_le hε hs.1])
    have hi1 : IntervalIntegrable f₁ volume (ε m) (R m) := hcont1.intervalIntegrable
    have hi2 : IntervalIntegrable f₂ volume (ε m) (R m) := hcont2.intervalIntegrable
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by rw [uIcc_of_le hεR] at hs; exact lt_of_lt_of_le hε hs.1))
      ((hi1.const_mul x).sub (hi2.const_mul b))
    rw [intervalIntegral.integral_sub (hi1.const_mul x) (hi2.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hEq
    exact hEq.symm
  have hHε : Tendsto (fun m => H (ε m)) atTop (𝓝 0) := by
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h1 : ε = (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ (fun m => m + 1) := by
        ext m; simp only [Function.comp_apply, ε]; push_cast; ring
      rw [h1]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun m => (ε m) ^ x) atTop (𝓝 ((0 : ℝ) ^ x)) :=
      (Real.continuous_rpow_const hx0.le).continuousAt.tendsto.comp hε_lim
    rw [Real.zero_rpow hx0.ne'] at h1
    have h2 : Tendsto (fun m => (ε m) ^ (1 - b)) atTop (𝓝 ((0 : ℝ) ^ (1 - b))) :=
      (Real.continuous_rpow_const (by unfold b; linarith)).continuousAt.tendsto.comp hε_lim
    rw [Real.zero_rpow (by unfold b; linarith)] at h2
    have h3 : Tendsto (fun m => (1 + ε m) ^ (-b)) atTop (𝓝 ((1 + 0) ^ (-b))) :=
      (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num))).tendsto.comp hε_lim
    simpa [H] using h1.sub (h2.mul h3)
  have hHR : Tendsto (fun m => H (R m)) atTop (𝓝 0) := by
    have hR_lim : Tendsto R atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hbound_lim : Tendsto (fun m => b * (R m) ^ (x - 1)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (sub_pos.mpr hx1)).comp hR_lim
      have h2 : ∀ m, (R m) ^ (-(1 - x)) = (R m) ^ (x - 1) := fun m => by congr 1; ring
      simpa [h2] using h1.const_mul b
    refine squeeze_zero (fun m => ?_) (fun m => ?_) hbound_lim
    · have hR0 : 0 < R m := by unfold R; positivity
      have hdiff := rpow_neg_sub_add_one_le hb0 hR0
      have hH_eq : H (R m) = (R m) ^ (1 - b) * ((R m) ^ (-b) - (1 + R m) ^ (-b)) := by
        unfold H
        have : (R m) ^ (1 - b) * (R m) ^ (-b) = (R m) ^ x := by
          rw [← Real.rpow_add hR0]; congr 1; unfold b; ring
        linarith
      rw [hH_eq]
      exact mul_nonneg (Real.rpow_nonneg hR0.le _) hdiff.1
    · have hR0 : 0 < R m := by unfold R; positivity
      have hdiff := rpow_neg_sub_add_one_le hb0 hR0
      have hH_eq : H (R m) = (R m) ^ (1 - b) * ((R m) ^ (-b) - (1 + R m) ^ (-b)) := by
        unfold H
        have : (R m) ^ (1 - b) * (R m) ^ (-b) = (R m) ^ x := by
          rw [← Real.rpow_add hR0]; congr 1; unfold b; ring
        linarith
      rw [hH_eq]
      calc (R m) ^ (1 - b) * ((R m) ^ (-b) - (1 + R m) ^ (-b))
          ≤ (R m) ^ (1 - b) * (b * (R m) ^ (-b - 1)) :=
            mul_le_mul_of_nonneg_left hdiff.2 (Real.rpow_nonneg hR0.le _)
        _ = b * (R m) ^ (x - 1) := by
            rw [mul_left_comm, ← Real.rpow_add hR0]; congr 2; unfold b; ring
  have hLHS : Tendsto (fun m => H (R m) - H (ε m)) atTop (𝓝 0) := by
    simpa using hHR.sub hHε
  have hRHS : Tendsto (fun m => x * (∫ s in ε m..R m, f₁ s) - b * (∫ s in ε m..R m, f₂ s)) atTop
      (𝓝 (x * (∫ s in Ioi (0 : ℝ), f₁ s) - b * (∫ s in Ioi (0 : ℝ), f₂ s))) :=
    ((tendsto_intervalIntegral_Ioi (integrableOn_limit_integrand hx0 hx1)).const_mul x).sub
      ((tendsto_intervalIntegral_Ioi (integrableOn_beta_Ioi hx0 hx1)).const_mul b)
  have hzero : 0 = x * (∫ s in Ioi (0 : ℝ), f₁ s) - b * (∫ s in Ioi (0 : ℝ), f₂ s) :=
    tendsto_nhds_unique hLHS (hRHS.congr fun m => (hftc m).symm)
  have hf2_val := limit_integral_beta_eval hx0 hx1
  change ∫ s in Ioi (0 : ℝ), f₂ s = Real.Gamma a * Real.Gamma (1 - x) / Real.Gamma (b + 1) at hf2_val
  rw [hf2_val, Real.Gamma_add_one hb0.ne'] at hzero
  have hGamma_neg : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
    have h1 : 1 - x = (-x) + 1 := by ring
    rw [h1, Real.Gamma_add_one (by linarith)]
  rw [hGamma_neg] at hzero
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb0).ne'
  have hcancel : b * (Real.Gamma a * (-x * Real.Gamma (-x)) / (b * Real.Gamma b)) =
      -x * (Real.Gamma a * Real.Gamma (-x) / Real.Gamma b) := by
    field_simp [hb0.ne', hGb]
  rw [hcancel] at hzero
  exact mul_left_cancel₀ hx0.ne' (by linarith : x * (∫ s in Ioi (0 : ℝ), f₁ s) =
    x * (-(Real.Gamma a * Real.Gamma (-x) / Real.Gamma b)))

private lemma hT2_pointwise_bound {x u s : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hu : u ∈ Ioo (1 / 2 : ℝ) 1) (hs0 : 0 < s) :
    let b : ℝ := (1 - x) / 2
    ‖(Ioo (0 : ℝ) (1 / (2 * (1 - u)))).indicator
      (fun s => (1 - (1 - u) * s) ^ (b - 1) * s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b))) s‖ ≤
      (1 / 2 : ℝ) ^ (b - 1) * (s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b))) := by
  intro b
  have hb0 : 0 < b := by unfold b; linarith
  have hb1 : b < 1 := by unfold b; linarith
  by_cases hmem : s ∈ Ioo (0 : ℝ) (1 / (2 * (1 - u)))
  · rw [Set.indicator_of_mem hmem]
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hv_ge : 1 / 2 ≤ 1 - (1 - u) * s := by
      have h1 := (lt_div_iff₀ (mul_pos two_pos h1u)).mp hmem.2
      linarith
    have hpow1 : (1 - (1 - u) * s) ^ (b - 1) ≤ (1 / 2 : ℝ) ^ (b - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hv_ge (by linarith)
    have hus_pos : 0 < 1 + u * s := by nlinarith [hs0, hu.1]
    have hus_le : 1 + u * s ≤ 1 + s := by nlinarith [hs0, hu.2]
    have hpow2 : (1 + s) ^ (-b) ≤ (1 + u * s) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hus_pos hus_le (by linarith)
    have hdiff_nn : 0 ≤ s ^ (-b) - (1 + u * s) ^ (-b) := by
      have hle_s : s ≤ 1 + u * s := by linarith [hv_ge]
      have : (1 + u * s) ^ (-b) ≤ s ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos hs0 hle_s (by linarith)
      linarith
    have hnn : 0 ≤ (1 - (1 - u) * s) ^ (b - 1) * s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hs0.le _)) hdiff_nn
    rw [Real.norm_of_nonneg hnn]
    have hdiff_le : s ^ (-b) - (1 + u * s) ^ (-b) ≤ s ^ (-b) - (1 + s) ^ (-b) := by linarith
    have hs_nn : 0 ≤ s ^ (-b) := Real.rpow_nonneg hs0.le _
    have h2_nn : 0 ≤ (1 / 2 : ℝ) ^ (b - 1) := Real.rpow_nonneg (by norm_num) _
    have hmul1 : s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b)) ≤ s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b)) :=
      mul_le_mul_of_nonneg_left hdiff_le hs_nn
    calc (1 - (1 - u) * s) ^ (b - 1) * s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b))
        = (1 - (1 - u) * s) ^ (b - 1) * (s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b))) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (b - 1) * (s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b))) :=
          mul_le_mul hpow1 hmul1 (mul_nonneg hs_nn hdiff_nn) h2_nn
  · rw [Set.indicator_of_notMem hmem, norm_zero]
    have hdiff := rpow_neg_sub_add_one_le hb0 hs0
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (Real.rpow_nonneg hs0.le _) hdiff.1)

theorem hypergeometric_connection_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let a : ℝ := (1 + x) / 2
    let b : ℝ := (1 - x) / 2
    Tendsto (fun u : ℝ =>
      (1 - u) ^ (-x) * ((2 : ℝ) ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma a) -
      2 * Real.pi * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j)
      (nhdsWithin 1 (Iio 1))
      (nhds (-2 * Real.pi * Real.Gamma (-x) / Real.Gamma b ^ 2)) := by
  intro a b
  have ha0 : 0 < a := by unfold a; linarith
  have ha1 : a < 1 := by unfold a; linarith
  have hb0 : 0 < b := by unfold b; linarith
  have hb1 : b < 1 := by unfold b; linarith
  have h1a : 1 - a = b := by unfold a b; ring
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb0
  have hprod_ne : Real.Gamma a * Real.Gamma b ≠ 0 := mul_ne_zero hGa.ne' hGb.ne'
  -- Express Γ(x) / Γ(a)^2 as (1 / (Γ(a) Γ(b))) * ∫_{0}^1 v^(b-1) (1-v)^(-2b) dv
  have hgauss_int : Real.Gamma x / Real.Gamma a ^ 2 =
      (1 / (Real.Gamma a * Real.Gamma b)) *
        ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - v) ^ (-b) := by
    have hbeta := beta_integral_real_general hb0 hx0
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hbeta
    have heq : ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - v) ^ (-b) =
        ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (x - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      rw [mul_assoc, ← Real.rpow_add (sub_pos.mpr hv.2)]
      congr 2; unfold b; ring
    rw [heq, hbeta]
    have hbx : b + x = a := by unfold a b; ring
    rw [hbx]
    field_simp [hGa.ne', hGb.ne']
  -- Integrability of the u = 1 integrand on (0, 1)
  have h1_int : IntegrableOn (fun v : ℝ => v ^ (b - 1) * (1 - v) ^ (-b) * (1 - v) ^ (-b)) (Ioo 0 1) := by
    have hb := intervalIntegrable_beta_general hb0 hx0
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hb
    refine hb.congr_fun (fun v hv => ?_) measurableSet_Ioo
    have hexp : x - 1 = -b + -b := by unfold b; ring
    rw [mul_assoc, ← Real.rpow_add (sub_pos.mpr hv.2), hexp]
  -- Define T₁(u) and T₂(u)
  let T₁ : ℝ → ℝ := fun u =>
    (1 - u) ^ (-x) * ∫ v in Ioo (0 : ℝ) (1 / 2),
      v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))
  let T₂ : ℝ → ℝ := fun u =>
    (1 - u) ^ (-x) * ∫ v in Ioo (1 / 2 : ℝ) 1,
      v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))
  -- Eventually for u ∈ Ioo (1/2) 1, the target expression equals (2π / (Γ a * Γ b)) * (T₁ u + T₂ u)
  have hev_Ioo : ∀ᶠ u : ℝ in nhdsWithin 1 (Iio 1), u ∈ Ioo (1 / 2 : ℝ) 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with u hu1 hu2
    exact ⟨hu1, hu2⟩
  have hev_eq : ∀ᶠ u : ℝ in nhdsWithin 1 (Iio 1),
      (1 - u) ^ (-x) * ((2 : ℝ) ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma a) -
      2 * Real.pi * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j =
      (2 * Real.pi / (Real.Gamma a * Real.Gamma b)) * (T₁ u + T₂ u) := by
    filter_upwards [hev_Ioo] with u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hu1 : u < 1 := hu.2
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    rw [model_length_eq_two_pi_gamma hx0, hgauss_int,
      hypergeometric_eq_euler_integral ha0 ha1 hu0 hu1, h1a,
      euler_linear_transform hx0 hx1 hu0 hu1]
    have hfb_int : IntegrableOn (fun v : ℝ => v ^ (b - 1) * (1 - v) ^ (-b) * (1 - u * v) ^ (-b)) (Ioo 0 1) := by
      have hbeta := intervalIntegrable_beta_general hb0 (sub_pos.mpr hb1)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbeta
      refine (hbeta.const_mul ((1 - u) ^ (-b))).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have h1uv : 0 < 1 - u * v := by nlinarith [hv.2]
      have hnn : 0 ≤ v ^ (b - 1) * (1 - v) ^ (-b) * (1 - u * v) ^ (-b) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)) (Real.rpow_nonneg h1uv.le _)
      rw [Real.norm_of_nonneg hnn]
      have hrpow : (1 - u * v) ^ (-b) ≤ (1 - u) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos h1u (by nlinarith [hv.2]) (by linarith)
      have hpre : 0 ≤ v ^ (b - 1) * (1 - v) ^ (-b) :=
        mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)
      have h1b : 1 - b - 1 = -b := by ring
      rw [h1b]; nlinarith
    have hdiff_int : IntegrableOn (fun v : ℝ => v ^ (b - 1) * (1 - v) ^ (-b) *
        ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))) (Ioo 0 1) := by
      refine IntegrableOn.congr_fun (h1_int.sub hfb_int) (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioo
    have hsub_int : (∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - v) ^ (-b)) -
        (∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - u * v) ^ (-b)) =
        ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b)) := by
      rw [← integral_sub h1_int hfb_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ => by ring
    have hsplit : ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b)) =
        (∫ v in Ioo (0 : ℝ) (1 / 2), v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))) +
        (∫ v in Ioo (1 / 2 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))) := by
      have hunion : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 := by
        ext v; simp only [mem_Ioo, mem_union, mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; by_cases hv : v < 1 / 2; exact Or.inl ⟨h1, hv⟩; exact Or.inr ⟨not_lt.mp hv, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, by linarith⟩; exact ⟨by linarith, h2⟩
      have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) := by
        rw [Set.disjoint_left]; intro v h1 h2; linarith [h1.2, h2.1]
      rw [hunion, setIntegral_union hdisj measurableSet_Ico
        (hdiff_int.mono_set (Ioo_subset_Ioo_right (by norm_num)))
        (hdiff_int.mono_set fun v hv => ⟨by linarith [hv.1], hv.2⟩),
        integral_Ico_eq_integral_Ioo]
    dsimp only [T₁, T₂]
    have hcomb : (1 - u) ^ (-x) * (2 * Real.pi * ((1 / (Real.Gamma a * Real.Gamma b)) *
        ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - v) ^ (-b))) -
      2 * Real.pi * ((1 / (Real.Gamma a * Real.Gamma b)) *
        ((1 - u) ^ (-x) * ∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - u * v) ^ (-b))) =
      (2 * Real.pi / (Real.Gamma a * Real.Gamma b)) *
        ((1 - u) ^ (-x) * ((∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - v) ^ (-b)) -
          (∫ v in Ioo (0 : ℝ) 1, v ^ (b - 1) * (1 - v) ^ (-b) * (1 - u * v) ^ (-b)))) := by
      ring
    rw [hcomb, hsub_int, hsplit]
    ring
  -- Show T₁(u) → 0 as u → 1⁻
  have hT₁ : Tendsto T₁ (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    set C : ℝ := (1 / 2 : ℝ) ^ (-b) * (b * (1 / 2 : ℝ) ^ (-b - 1)) *
      ∫ v in Ioo (0 : ℝ) (1 / 2), v ^ (b - 1)
    have hv_int : IntegrableOn (fun v : ℝ => v ^ (b - 1)) (Ioo 0 (1 / 2)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hbound_lim : Tendsto (fun u : ℝ => C * (1 - u) ^ (1 - x)) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
      have h1u : Tendsto (fun u : ℝ => 1 - u) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
        have h : Tendsto (fun u : ℝ => 1 - u) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hpow : Tendsto (fun u : ℝ => (1 - u) ^ (1 - x)) (nhdsWithin 1 (Iio 1)) (𝓝 ((0 : ℝ) ^ (1 - x))) :=
        (Real.continuous_rpow_const (sub_pos.mpr hx1).le).continuousAt.tendsto.comp h1u
      rw [Real.zero_rpow (sub_pos.mpr hx1).ne'] at hpow
      simpa using hpow.const_mul C
    refine squeeze_zero' ?_ ?_ hbound_lim
    · filter_upwards [hev_Ioo] with u hu
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      refine mul_nonneg (Real.rpow_nonneg h1u.le _) (setIntegral_nonneg measurableSet_Ioo fun v hv => ?_)
      have h1v : 0 < 1 - v := by linarith [hv.2]
      have hle : (1 - u * v) ^ (-b) ≤ (1 - v) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos h1v (by nlinarith [hv.1, hu.2]) (by linarith)
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg h1v.le _)) (by linarith)
    · filter_upwards [hev_Ioo] with u hu
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have hdiff_int_le : ∫ v in Ioo (0 : ℝ) (1 / 2),
          v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b)) ≤
          ∫ v in Ioo (0 : ℝ) (1 / 2),
            ((1 / 2 : ℝ) ^ (-b) * (b * (1 / 2 : ℝ) ^ (-b - 1)) * (1 - u)) * v ^ (b - 1) := by
        have hdom_int : IntegrableOn (fun v : ℝ =>
            ((1 / 2 : ℝ) ^ (-b) * (b * (1 / 2 : ℝ) ^ (-b - 1)) * (1 - u)) * v ^ (b - 1)) (Ioo 0 (1 / 2)) :=
          hv_int.const_mul _
        have hlhs_int : IntegrableOn (fun v : ℝ =>
            v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))) (Ioo 0 (1 / 2)) := by
          refine hdom_int.mono' (by fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          have h1v : 1 / 2 < 1 - v := by linarith [hv.2]
          have h1uv : 1 - v < 1 - u * v := by nlinarith [hv.1, hu.2]
          have hle1 : (1 - u * v) ^ (-b) ≤ (1 - v) ^ (-b) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) h1uv.le (by linarith)
          have hnn : 0 ≤ v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b)) :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (by linarith) _)) (by linarith)
          rw [Real.norm_of_nonneg hnn]
          have hmvt : (1 - v) ^ (-b) - (1 - u * v) ^ (-b) ≤ b * (1 / 2 : ℝ) ^ (-b - 1) * (1 - u) := by
            have hcont : ContinuousOn (fun y : ℝ => y ^ (-b)) (Icc (1 - v) (1 - u * v)) :=
              ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (by linarith [hy.1])
            have hderiv : ∀ y ∈ Ioo (1 - v) (1 - u * v),
                HasDerivAt (fun z : ℝ => z ^ (-b)) ((-b) * y ^ (-b - 1)) y :=
              fun y hy => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hy.1]))
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-b))
              (fun y => (-b) * y ^ (-b - 1)) h1uv hcont hderiv
            have hsub : (1 - v) ^ (-b) - (1 - u * v) ^ (-b) = b * c ^ (-b - 1) * ((1 - u) * v) := by
              have hne : (1 - u * v) - (1 - v) ≠ 0 := by linarith
              have := (div_eq_iff hne).mp hslope.symm
              nlinarith
            have hc_le : c ^ (-b - 1) ≤ (1 / 2 : ℝ) ^ (-b - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hc.1]) (by linarith)
            have hv_le1 : (1 - u) * v ≤ 1 - u := by nlinarith [hv.2]
            rw [hsub]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hc_le hb0.le) hv_le1
              (mul_nonneg h1u.le hv.1.le) (mul_nonneg hb0.le (Real.rpow_nonneg (by norm_num) _))
          have h1v_pow : (1 - v) ^ (-b) ≤ (1 / 2 : ℝ) ^ (-b) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1v.le (by linarith)
          have hv_pow : 0 ≤ v ^ (b - 1) := Real.rpow_nonneg hv.1.le _
          have hdiff_nn : 0 ≤ (1 - v) ^ (-b) - (1 - u * v) ^ (-b) := by linarith
          have h1v_nn : 0 ≤ (1 - v) ^ (-b) := Real.rpow_nonneg (by linarith) _
          have h2_nn : 0 ≤ (1 / 2 : ℝ) ^ (-b) := Real.rpow_nonneg (by norm_num) _
          calc v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))
              ≤ v ^ (b - 1) * (1 / 2 : ℝ) ^ (-b) * (b * (1 / 2 : ℝ) ^ (-b - 1) * (1 - u)) := by
                nlinarith [mul_le_mul h1v_pow hmvt hdiff_nn h2_nn]
            _ = (1 / 2 : ℝ) ^ (-b) * (b * (1 / 2 : ℝ) ^ (-b - 1)) * (1 - u) * v ^ (b - 1) := by ring
        refine setIntegral_mono_on hlhs_int hdom_int measurableSet_Ioo fun v hv => ?_
        have h1v : 1 / 2 < 1 - v := by linarith [hv.2]
        have h1uv : 1 - v < 1 - u * v := by nlinarith [hv.1, hu.2]
        have hmvt : (1 - v) ^ (-b) - (1 - u * v) ^ (-b) ≤ b * (1 / 2 : ℝ) ^ (-b - 1) * (1 - u) := by
          have hcont : ContinuousOn (fun y : ℝ => y ^ (-b)) (Icc (1 - v) (1 - u * v)) :=
            ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (by linarith [hy.1])
          have hderiv : ∀ y ∈ Ioo (1 - v) (1 - u * v),
              HasDerivAt (fun z : ℝ => z ^ (-b)) ((-b) * y ^ (-b - 1)) y :=
            fun y hy => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hy.1]))
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-b))
            (fun y => (-b) * y ^ (-b - 1)) h1uv hcont hderiv
          have hsub : (1 - v) ^ (-b) - (1 - u * v) ^ (-b) = b * c ^ (-b - 1) * ((1 - u) * v) := by
            have hne : (1 - u * v) - (1 - v) ≠ 0 := by linarith
            have := (div_eq_iff hne).mp hslope.symm
            nlinarith
          have hc_le : c ^ (-b - 1) ≤ (1 / 2 : ℝ) ^ (-b - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hc.1]) (by linarith)
          have hv_le1 : (1 - u) * v ≤ 1 - u := by nlinarith [hv.2]
          rw [hsub]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc_le hb0.le) hv_le1
            (mul_nonneg h1u.le hv.1.le) (mul_nonneg hb0.le (Real.rpow_nonneg (by norm_num) _))
        have h1v_pow : (1 - v) ^ (-b) ≤ (1 / 2 : ℝ) ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h1v.le (by linarith)
        have hle1 : (1 - u * v) ^ (-b) ≤ (1 - v) ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h1uv.le (by linarith)
        have hv_pow : 0 ≤ v ^ (b - 1) := Real.rpow_nonneg hv.1.le _
        have h2_nn : 0 ≤ (1 / 2 : ℝ) ^ (-b) := Real.rpow_nonneg (by norm_num) _
        calc v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))
            ≤ v ^ (b - 1) * (1 / 2 : ℝ) ^ (-b) * (b * (1 / 2 : ℝ) ^ (-b - 1) * (1 - u)) := by
              nlinarith [mul_le_mul h1v_pow hmvt (by linarith) h2_nn]
          _ = (1 / 2 : ℝ) ^ (-b) * (b * (1 / 2 : ℝ) ^ (-b - 1)) * (1 - u) * v ^ (b - 1) := by ring
      rw [integral_const_mul] at hdiff_int_le
      dsimp only [T₁]
      calc (1 - u) ^ (-x) * ∫ v in Ioo (0 : ℝ) (1 / 2),
              v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))
          ≤ (1 - u) ^ (-x) * (((1 / 2 : ℝ) ^ (-b) * (b * (1 / 2 : ℝ) ^ (-b - 1)) * (1 - u)) *
              ∫ v in Ioo (0 : ℝ) (1 / 2), v ^ (b - 1)) :=
            mul_le_mul_of_nonneg_left hdiff_int_le (Real.rpow_nonneg h1u.le _)
        _ = C * ((1 - u) ^ (-x) * (1 - u)) := by unfold C; ring
        _ = C * (1 - u) ^ (1 - x) := by
            rw [← Real.rpow_add_one h1u.ne']; congr 2; ring
  -- Show T₂(u) → ∫ s in Ioi 0, s^(-b) * (s^(-b) - (1+s)^(-b)) via affine substitution + DCT
  set F_s : ℝ → ℝ → ℝ := fun u s =>
    (Ioo (0 : ℝ) (1 / (2 * (1 - u)))).indicator
      (fun s => (1 - (1 - u) * s) ^ (b - 1) * s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b))) s
  have hT₂_eq : ∀ᶠ u : ℝ in nhdsWithin 1 (Iio 1), T₂ u = ∫ s in Ioi (0 : ℝ), F_s u s := by
    filter_upwards [hev_Ioo] with u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    dsimp only [T₂]
    -- Rewrite ∫ v in Ioo (1/2) 1 as intervalIntegral, apply affine substitutions
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    set g : ℝ → ℝ := fun v => v ^ (b - 1) * (1 - v) ^ (-b) * ((1 - v) ^ (-b) - (1 - u * v) ^ (-b))
    have hsub1 : ∫ v in (1 / 2 : ℝ)..1, g v = ∫ w in (0 : ℝ)..(1 / 2), g (1 - w) := by
      have h := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at h
      exact h.symm
    have hsub2 : ∫ w in (0 : ℝ)..(1 / 2), g (1 - w) =
        (1 - u) * ∫ s in (0 : ℝ)..(1 / (2 * (1 - u))), g (1 - (1 - u) * s) := by
      have h := intervalIntegral.integral_comp_mul_left (fun w => g (1 - w)) (a := (0 : ℝ))
        (b := 1 / (2 * (1 - u))) h1u.ne'
      have hmul : (1 - u) * (1 / (2 * (1 - u))) = 1 / 2 := by field_simp [h1u.ne']
      rw [mul_zero, hmul, smul_eq_mul] at h
      rw [h]
      field_simp [h1u.ne']
    rw [hsub1, hsub2, ← mul_assoc, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 - u))),
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    have hsub_set : Ioo (0 : ℝ) (1 / (2 * (1 - u))) ⊆ Ioi (0 : ℝ) := fun s hs => hs.1
    rw [← Set.inter_eq_right.mpr hsub_set, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    dsimp only [F_s]
    by_cases hs : s ∈ Ioo (0 : ℝ) (1 / (2 * (1 - u)))
    · simp only [Set.indicator_of_mem hs]
      unfold g
      have h1u_s : 1 - (1 - (1 - u) * s) = (1 - u) * s := by ring
      have h1uv_s : 1 - u * (1 - (1 - u) * s) = (1 - u) * (1 + u * s) := by ring
      rw [h1u_s, h1uv_s, Real.mul_rpow h1u.le hs.1.le,
        Real.mul_rpow h1u.le (by nlinarith [hs.1, hu.1] : 0 ≤ 1 + u * s)]
      have hpow_cancel : (1 - u) ^ (-x) * (1 - u) * (1 - u) ^ (-b) * (1 - u) ^ (-b) = 1 := by
        rw [← Real.rpow_add_one h1u.ne', ← Real.rpow_add h1u, ← Real.rpow_add h1u]
        have hexp : -x + 1 + -b + -b = 0 := by unfold b; ring
        rw [hexp, Real.rpow_zero]
      calc (1 - u) ^ (-x) * (1 - u) * ((1 - (1 - u) * s) ^ (b - 1) * ((1 - u) ^ (-b) * s ^ (-b)) *
              ((1 - u) ^ (-b) * s ^ (-b) - (1 - u) ^ (-b) * (1 + u * s) ^ (-b)))
          = ((1 - u) ^ (-x) * (1 - u) * (1 - u) ^ (-b) * (1 - u) ^ (-b)) *
              ((1 - (1 - u) * s) ^ (b - 1) * s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b))) := by ring
        _ = (1 - (1 - u) * s) ^ (b - 1) * s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b)) := by
              rw [hpow_cancel, one_mul]
    · simp only [Set.indicator_of_notMem hs]
  have hT₂ : Tendsto T₂ (nhdsWithin 1 (Iio 1))
      (𝓝 (∫ s in Ioi (0 : ℝ), s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b)))) := by
    refine Tendsto.congr' (hT₂_eq.mono fun u hu => hu.symm) ?_
    set bound : ℝ → ℝ := fun s => (1 / 2 : ℝ) ^ (b - 1) * (s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b)))
    have hbound_int : IntegrableOn bound (Ioi 0) :=
      (integrableOn_limit_integrand hx0 hx1).const_mul _
    refine tendsto_integral_filter_of_dominated_convergence bound
      (hev_Ioo.mono fun u _ => by
        dsimp only [F_s]
        exact (Measurable.indicator (by fun_prop) measurableSet_Ioo).aestronglyMeasurable)
      (hev_Ioo.mono fun u hu => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact hT2_pointwise_bound hx0 hx1 hu hs)
      hbound_int
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hev_mem : ∀ᶠ u : ℝ in nhdsWithin 1 (Iio 1), s ∈ Ioo (0 : ℝ) (1 / (2 * (1 - u))) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds (show 1 - 1 / (2 * s) < 1 by linarith [show (0 : ℝ) < 1 / (2 * s) by positivity])]
        with u hu1 hu2
      have hu1' : 1 - 1 / (2 * s) < u := hu1
      have hu2' : u < 1 := hu2
      refine ⟨hs0, ?_⟩
      have h1u : 0 < 1 - u := sub_pos.mpr hu2'
      rw [lt_div_iff₀ (mul_pos two_pos h1u)]
      have h1 : 1 - u < 1 / (2 * s) := by linarith
      have h2 := (lt_div_iff₀ (mul_pos two_pos hs0)).mp h1
      linarith
    have hcont_pt : Tendsto
        (fun u : ℝ => (1 - (1 - u) * s) ^ (b - 1) * s ^ (-b) * (s ^ (-b) - (1 + u * s) ^ (-b)))
        (nhdsWithin 1 (Iio 1))
        (𝓝 (s ^ (-b) * (s ^ (-b) - (1 + s) ^ (-b)))) := by
      have h1 : Tendsto (fun u : ℝ => (1 - (1 - u) * s) ^ (b - 1)) (nhdsWithin 1 (Iio 1)) (𝓝 ((1 - (1 - 1) * s) ^ (b - 1))) :=
        ((ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))).tendsto).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun u : ℝ => (1 + u * s) ^ (-b)) (nhdsWithin 1 (Iio 1)) (𝓝 ((1 + 1 * s) ^ (-b))) :=
        ((ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith [hs0]))).tendsto).mono_left nhdsWithin_le_nhds
      simpa using (h1.mul tendsto_const_nhds).mul (tendsto_const_nhds.sub h2)
    refine hcont_pt.congr' (hev_mem.mono fun u hu => ?_)
    dsimp only [F_s]
    rw [Set.indicator_of_mem hu]
  -- Combine T₁ → 0 and T₂ → -(Γ a * Γ (-x) / Γ b)
  have hsum_lim := (hT₁.add hT₂).const_mul (2 * Real.pi / (Real.Gamma a * Real.Gamma b))
  rw [zero_add, limit_integral_eval hx0 hx1] at hsum_lim
  have hfinal_val : 2 * Real.pi / (Real.Gamma a * Real.Gamma b) *
      -(Real.Gamma a * Real.Gamma (-x) / Real.Gamma b) =
      -2 * Real.pi * Real.Gamma (-x) / Real.Gamma b ^ 2 := by
    field_simp [hGa.ne', hGb.ne']
  rw [hfinal_val] at hsum_lim
  exact hsum_lim.congr' (hev_eq.mono fun u hu => hu.symm)

end

end OMA.Erdos114Hypergeometric


theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n hn
  dsimp only
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    exact_mod_cast (by omega : 1 < n)
  have hlen := OMA.Erdos114ModelLength.erdos114_model_length_toReal n hn2
  have hhyp := OMA.Erdos114Hypergeometric.hypergeometric_connection_tendsto hx0 hx1
  dsimp only at hhyp
  have harg : 1 / (n : ℝ) / 2 = 1 / (2 * (n : ℝ)) := by ring
  rw [harg] at hhyp
  simpa only [hlen] using hhyp
