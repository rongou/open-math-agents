import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2` (`lem:new-crofton`):
for every monic degree-`n` polynomial `F_t` (`3 <= n`),
`2 * n * R^(1/n) - (muH[1] {w | Re(e^{it} F_t(w)) = -1/2 /\ |Im(e^{it} F_t(w))| <= R}).toReal`
converges as `R -> infty` to `(1/2) * int_0^pi int_R (n - N(F_t, t, theta, h)) dh dtheta`.
-/

namespace NewCroftonH2Helpers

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

-- ============================================================================

end HausdorffBasics

section ElemAndPolyHelpers

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology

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

end ElementaryIntegrals

private noncomputable def arm_σ (b : Bool) : ℝ := if b then -1 else 1

private noncomputable def arm_φ₀ (n : ℕ) (j : Bool × Fin n) : ℝ :=
  ((if j.1 then 1 else 0 : ℝ) + 2 * (j.2 : ℝ)) * Real.pi / (n : ℝ)

private noncomputable def arm_ω (n : ℕ) (j : Bool × Fin n) : ℂ :=
  Complex.exp ((arm_φ₀ n j : ℂ) * Complex.I)

private lemma arm_σ_sq (b : Bool) : arm_σ b ^ 2 = 1 := by
  cases b <;> norm_num [arm_σ]

private lemma arm_σ_abs (b : Bool) : |arm_σ b| = 1 := by
  cases b <;> norm_num [arm_σ]

private lemma arm_σ_ne_zero (b : Bool) : (arm_σ b : ℂ) ≠ 0 := by
  cases b <;> simp [arm_σ]

private lemma norm_arm_σ (b : Bool) : ‖(arm_σ b : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, arm_σ_abs]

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

private lemma hasStrictDerivAt_poly_eval (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w => Q.eval w) (Q.derivative.eval z) z := by
  have ha := (AnalyticOnNhd.eval_polynomial Q z trivial).hasStrictDerivAt
  rwa [Polynomial.deriv] at ha


end ElemAndPolyHelpers

section ExteriorAndRayCrofton

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology

noncomputable def rayDir (t : ℝ) (b : Bool) : ℂ :=
  Complex.exp (-(t : ℂ) * Complex.I) * Complex.I * (arm_σ b : ℂ)

noncomputable def rayPhi (t : ℝ) (n : ℕ) (j : Bool × Fin n) : ℝ :=
  (-t + Real.pi / 2 + (if j.1 then Real.pi else 0) + 2 * (j.2 : ℝ) * Real.pi) / (n : ℝ)

noncomputable def rayOmega (t : ℝ) (n : ℕ) (j : Bool × Fin n) : ℂ :=
  Complex.exp ((rayPhi t n j : ℂ) * Complex.I)

lemma rayDir_ne_zero (t : ℝ) (b : Bool) : rayDir t b ≠ 0 := by
  dsimp [rayDir]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) (arm_σ_ne_zero b)

lemma norm_rayDir (t : ℝ) (b : Bool) : ‖rayDir t b‖ = 1 := by
  dsimp [rayDir]
  rw [norm_mul, norm_mul,
    show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_I, norm_arm_σ, mul_one, mul_one]

lemma rayDir_false_inj (t : ℝ) : Function.Injective (fun s : ℝ => rayDir t false * (s : ℂ)) := by
  intro s₁ s₂ h
  exact Complex.ofReal_injective (mul_left_cancel₀ (rayDir_ne_zero t false) h)

lemma rayDir_eq_false_mul (t : ℝ) (b : Bool) (s : ℝ) :
    rayDir t b * (s : ℂ) = rayDir t false * ((arm_σ b * s : ℝ) : ℂ) := by
  dsimp [rayDir, arm_σ]
  cases b <;> simp <;> ring

lemma norm_rayOmega (t : ℝ) (n : ℕ) (j : Bool × Fin n) : ‖rayOmega t n j‖ = 1 := by
  dsimp [rayOmega]; exact Complex.norm_exp_ofReal_mul_I _

lemma rayOmega_pow (t : ℝ) {n : ℕ} (hn : 1 ≤ n) (j : Bool × Fin n) :
    (rayOmega t n j) ^ n = rayDir t j.1 := by
  dsimp [rayOmega, rayPhi, rayDir]
  rw [← Complex.exp_nat_mul]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (n : ℂ) * ((((-t + Real.pi / 2 + (if j.1 then Real.pi else 0) +
      2 * (j.2 : ℝ) * Real.pi) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (-(t : ℂ) * Complex.I) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
      ((if j.1 then Real.pi else 0 : ℝ) : ℂ) * Complex.I + (j.2 : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hn_ne]
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hexp_half : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hexp_half]
  cases h : j.1 <;> simp [arm_σ, h]

lemma rayOmega_inj (t : ℝ) {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    Function.Injective (fun k : Fin n => rayOmega t n (b, k)) := by
  intro k₁ k₂ h
  dsimp [rayOmega] at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have h1 : rayPhi t n (b, k₁) - rayPhi t n (b, k₂) = 2 * (m : ℝ) * Real.pi := by
    have hre := congr_arg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.add_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at hre
    linarith
  have h2 : ((k₁ : ℝ) - (k₂ : ℝ)) = (m : ℝ) * (n : ℝ) := by
    dsimp [rayPhi] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h3 : (2 * ((k₁ : ℝ) - (k₂ : ℝ)) * Real.pi) / (n : ℝ) = 2 * (m : ℝ) * Real.pi := by rw [← h1]; ring
    field_simp [hn_pos.ne', Real.pi_ne_zero] at h3 ⊢
    linarith
  have hbd : |(m : ℝ)| < 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hk1 : (k₁ : ℝ) < (n : ℝ) := by exact_mod_cast k₁.isLt
    have hk2 : (k₂ : ℝ) < (n : ℝ) := by exact_mod_cast k₂.isLt
    have hdiff : |(k₁ : ℝ) - (k₂ : ℝ)| < (n : ℝ) := by
      rw [abs_lt]; constructor <;> linarith [show (0 : ℝ) ≤ k₁ by positivity, show (0 : ℝ) ≤ k₂ by positivity]
    rw [h2, abs_mul, abs_of_pos hn_pos, ← lt_div_iff₀ hn_pos, div_self hn_pos.ne'] at hdiff
    exact hdiff
  have hm0 : m = 0 := by
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp hbd).1
    have hm2 : m < 1 := by exact_mod_cast (abs_lt.mp hbd).2
    omega
  rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at h2
  exact Fin.ext (Nat.cast_injective h2)

lemma X_pow_sub_rayDir_eq_prod (t : ℝ) {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    (X ^ n - C (rayDir t b) : ℂ[X]) = ∏ k : Fin n, (X - C (rayOmega t n (b, k))) := by
  let p : ℂ[X] := X ^ n - C (rayDir t b)
  have hp_mon : p.Monic := monic_X_pow_sub_C _ (by omega)
  have hp_deg : p.natDegree = n := natDegree_X_pow_sub_C
  have hp_sp : p.Splits := IsAlgClosed.splits p
  have hp_card : p.roots.card = n := by rw [← hp_deg]; exact hp_sp.natDegree_eq_card_roots.symm
  let S : Finset ℂ := Finset.univ.map ⟨fun k : Fin n => rayOmega t n (b, k), rayOmega_inj t hn b⟩
  have hS_card : S.card = n := by simp [S]
  have hS_sub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ S
    · simp only [S, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hz
      obtain ⟨k, rfl⟩ := hz
      have hz_root : p.IsRoot (rayOmega t n (b, k)) := by simp [p, rayOmega_pow t hn]
      have hz_mem : rayOmega t n (b, k) ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hz_root
      have hcnt1 : S.val.count (rayOmega t n (b, k)) = 1 :=
        Multiset.count_eq_one_of_mem S.nodup (by simp [S])
      have hcnt2 : 1 ≤ p.roots.count (rayOmega t n (b, k)) := Multiset.count_pos.mpr hz_mem
      omega
    · have hcnt0 : S.val.count z = 0 := Multiset.count_eq_zero.mpr hz
      omega
  have hroots_eq : p.roots = S.val := by
    symm; exact Multiset.eq_of_le_of_card_le hS_sub (by rw [hp_card]; exact hS_card.ge)
  have hprod := hp_sp.eq_prod_roots_of_monic hp_mon
  change p = _
  rw [hprod, hroots_eq]
  simp only [S, Finset.map_val, Multiset.map_map, Function.comp_def]
  change (Multiset.map (fun k : Fin n => X - C (rayOmega t n (b, k))) Finset.univ.val).prod = _
  rfl

lemma finite_preimage_eval {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]} (hq : q.Monic) (hdeg : q.natDegree = n)
    {S : Set ℂ} (hS : S.Finite) : {z : ℂ | q.eval z ∈ S}.Finite := by
  have hne : ∀ w : ℂ, (q - C w) ≠ 0 := by
    intro w
    have hm : (q - C w).Monic := by
      have hc : (C w).degree < q.degree := by
        rw [degree_eq_natDegree hq.ne_zero, hdeg]
        exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
      exact hq.sub_of_left hc
    exact hm.ne_zero
  refine (hS.biUnion fun w _ => (q - C w).roots.toFinset.finite_toSet).subset ?_
  intro z hz
  refine Set.mem_biUnion hz ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hne (q.eval z))]
  simp [IsRoot]

lemma poly_deriv_ne_zero_of_gt {Q : ℂ[X]} {M_cv : ℝ}
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv) {z : ℂ}
    (hz : M_cv < ‖Q.eval z‖) : Q.derivative.eval z ≠ 0 :=
  fun h0 => not_le_of_gt hz (hQcv z h0)

private lemma lift_unique_right_gt {Q : ℂ[X]} {M_cv : ℝ}
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv)
    {a b r₀ : ℝ} (hr₀ : r₀ ∈ Icc a b)
    {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_gt : ∀ r ∈ Icc a b, M_cv < ‖γ r‖)
    {z₁ z₂ : ℝ → ℂ} (hz₁c : ContinuousOn z₁ (Icc a b)) (hz₂c : ContinuousOn z₂ (Icc a b))
    (hz₁e : ∀ r ∈ Icc a b, Q.eval (z₁ r) = γ r) (hz₂e : ∀ r ∈ Icc a b, Q.eval (z₂ r) = γ r)
    (heq₀ : z₁ r₀ = z₂ r₀) : ∀ r ∈ Icc r₀ b, z₁ r = z₂ r := by
  let T : Set ℝ := {t ∈ Icc r₀ b | ∀ u ∈ Icc r₀ t, z₁ u = z₂ u}
  have hr₀_mem : r₀ ∈ T := ⟨⟨le_rfl, hr₀.2⟩, fun u hu => by
    have : u = r₀ := le_antisymm hu.2 hu.1
    subst this; exact heq₀⟩
  have hT_ne : T.Nonempty := ⟨r₀, hr₀_mem⟩
  have hT_bdd : BddAbove T := ⟨b, fun _ ht => ht.1.2⟩
  let t : ℝ := sSup T
  have ht_ge : r₀ ≤ t := le_csSup hT_bdd hr₀_mem
  have ht_le : t ≤ b := csSup_le hT_ne fun _ ht => ht.1.2
  have ht_icc : t ∈ Icc a b := ⟨le_trans hr₀.1 ht_ge, ht_le⟩
  have ht_eq : z₁ t = z₂ t := by
    rcases eq_or_lt_of_le ht_ge with htr | hlt
    · rw [← htr]; exact heq₀
    · let u : ℕ → ℝ := fun k => t - (t - r₀) / ((k + 2 : ℕ) : ℝ)
      have hu_mem : ∀ k : ℕ, u k ∈ Icc a b := fun k => by
        have hpos : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
        have hle1 : (t - r₀) / ((k + 2 : ℕ) : ℝ) ≤ t - r₀ :=
          div_le_self (sub_pos.mpr hlt).le (by exact_mod_cast (by omega : 1 ≤ k + 2))
        have hlt_u : u k < t := by dsimp [u]; linarith [div_pos (sub_pos.mpr hlt) hpos]
        exact ⟨le_trans hr₀.1 (by dsimp [u]; linarith), le_trans hlt_u.le ht_le⟩
      have hu_eq : ∀ k : ℕ, z₁ (u k) = z₂ (u k) := fun k => by
        have hpos : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
        have hlt_u : u k < t := by dsimp [u]; linarith [div_pos (sub_pos.mpr hlt) hpos]
        obtain ⟨s, hsT, hsu⟩ := exists_lt_of_lt_csSup hT_ne hlt_u
        have hle1 : (t - r₀) / ((k + 2 : ℕ) : ℝ) ≤ t - r₀ :=
          div_le_self (sub_pos.mpr hlt).le (by exact_mod_cast (by omega : 1 ≤ k + 2))
        exact hsT.2 (u k) ⟨by dsimp [u]; linarith, hsu.le⟩
      have hu_lim : Tendsto u atTop (𝓝[Icc a b] t) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hu_mem⟩
        have h0 : Tendsto (fun k : ℕ => (t - r₀) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2) |> tendsto_inv_atTop_zero.comp
          simpa [div_eq_mul_inv] using hinv.const_mul (t - r₀)
        simpa [u] using tendsto_const_nhds.sub h0
      have h1 : Tendsto (fun k => z₁ (u k)) atTop (𝓝 (z₁ t)) := (hz₁c t ht_icc).tendsto.comp hu_lim
      have h2 : Tendsto (fun k => z₂ (u k)) atTop (𝓝 (z₂ t)) := (hz₂c t ht_icc).tendsto.comp hu_lim
      exact tendsto_nhds_unique (h1.congr fun k => hu_eq k) h2
  have ht_all : t ∈ T := by
    refine ⟨⟨ht_ge, ht_le⟩, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hut
    · exact ht_eq
    · obtain ⟨s, hsT, hsu⟩ := exists_lt_of_lt_csSup hT_ne hut
      exact hsT.2 u ⟨hu.1, hsu.le⟩
  have htb : t = b := by
    by_contra hne
    have hltb : t < b := lt_of_le_of_ne ht_le hne
    have hne0 : Q.derivative.eval (z₁ t) ≠ 0 :=
      poly_deriv_ne_zero_of_gt hQcv (by rw [hz₁e t ht_icc]; exact hγ_gt t ht_icc)
    let hStrict := hasStrictDerivAt_poly_eval Q (z₁ t)
    let e := (hStrict.hasStrictFDerivAt_equiv hne0).toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc1 : z₁ t ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    have hop : e.source ∈ 𝓝 (z₁ t) := e.open_source.mem_nhds hsrc1
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hop
    have hcont1 : ∀ᶠ u in 𝓝[Icc a b] t, z₁ u ∈ Metric.ball (z₁ t) δ :=
      (hz₁c t ht_icc) (Metric.ball_mem_nhds (z₁ t) hδ_pos)
    have hcont2 : ∀ᶠ u in 𝓝[Icc a b] t, z₂ u ∈ Metric.ball (z₁ t) δ := by
      rw [ht_eq]; exact (hz₂c t ht_icc) (Metric.ball_mem_nhds (z₂ t) hδ_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcont1 hcont2
    obtain ⟨δ₁, hδ₁, h1⟩ := hcont1
    obtain ⟨δ₂, hδ₂, h2⟩ := hcont2
    let δ₀ : ℝ := min (min δ₁ δ₂) (b - t) / 2
    have hδ₀ : 0 < δ₀ := by positivity
    let t₁ : ℝ := t + δ₀
    have ht₁_mem : t₁ ∈ T := by
      refine ⟨⟨by linarith, by dsimp [t₁, δ₀]; linarith [min_le_right (min δ₁ δ₂) (b - t)]⟩, ?_⟩
      intro u hu
      rcases le_or_gt u t with hut | htu
      · exact ht_all.2 u ⟨hu.1, hut⟩
      · have hu_icc : u ∈ Icc a b := ⟨le_trans hr₀.1 hu.1, by
          dsimp [t₁, δ₀] at hu; linarith [hu.2, min_le_right (min δ₁ δ₂) (b - t)]⟩
        have hdist : dist u t < min δ₁ δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
          dsimp [t₁, δ₀] at hu ⊢; linarith [hu.2, min_le_left (min δ₁ δ₂) (b - t)]
        have hz1_src : z₁ u ∈ e.source := hball (h1 (lt_of_lt_of_le hdist (min_le_left _ _)) hu_icc)
        have hz2_src : z₂ u ∈ e.source := hball (h2 (lt_of_lt_of_le hdist (min_le_right _ _)) hu_icc)
        have heval : (e : ℂ → ℂ) (z₁ u) = (e : ℂ → ℂ) (z₂ u) := by
          change Q.eval (z₁ u) = Q.eval (z₂ u); rw [hz₁e u hu_icc, hz₂e u hu_icc]
        exact e.injOn hz1_src hz2_src heval
    have hle_t : t₁ ≤ t := le_csSup hT_bdd ht₁_mem
    dsimp [t₁] at hle_t; linarith
  rw [htb] at ht_all
  exact ht_all.2

private lemma lift_unique_Icc_gt {Q : ℂ[X]} {M_cv : ℝ}
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv)
    {a b r₀ : ℝ} (hr₀ : r₀ ∈ Icc a b)
    {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_gt : ∀ r ∈ Icc a b, M_cv < ‖γ r‖)
    {z₁ z₂ : ℝ → ℂ} (hz₁c : ContinuousOn z₁ (Icc a b)) (hz₂c : ContinuousOn z₂ (Icc a b))
    (hz₁e : ∀ r ∈ Icc a b, Q.eval (z₁ r) = γ r) (hz₂e : ∀ r ∈ Icc a b, Q.eval (z₂ r) = γ r)
    (heq₀ : z₁ r₀ = z₂ r₀) : EqOn z₁ z₂ (Icc a b) := by
  intro r hr
  rcases le_or_gt r₀ r with hge | hlt
  · exact lift_unique_right_gt hQcv hr₀ hγ_cont hγ_gt hz₁c hz₂c hz₁e hz₂e heq₀ r ⟨hge, hr.2⟩
  · have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hneg_r₀ : -r₀ ∈ Icc (-b) (-a) := ⟨by linarith [hr₀.2], by linarith [hr₀.1]⟩
    have hright := lift_unique_right_gt hQcv hneg_r₀
      (hγ_cont.comp continuous_neg.continuousOn hmap) (fun s hs => hγ_gt (-s) (hmap hs))
      (hz₁c.comp continuous_neg.continuousOn hmap) (hz₂c.comp continuous_neg.continuousOn hmap)
      (fun s hs => hz₁e (-s) (hmap hs)) (fun s hs => hz₂e (-s) (hmap hs))
      (by simp [heq₀]) (-r) ⟨by linarith, by linarith [hr.1]⟩
    simpa using hright

private lemma exists_ext_branch_from_root {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {R₀ M_cv : ℝ} (hM_lt : M_cv < R₀) (hR₀_pos : 0 < R₀)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv)
    {σ : ℂ} (hσ : ‖σ‖ = 1) {z₀ : ℂ} (hz₀ : Q.eval z₀ = σ * (R₀ : ℂ)) :
    ∃ z : ℝ → ℂ, ContinuousOn z (Ici R₀) ∧ AnalyticOnNhd ℝ z (Ioi R₀) ∧
      z R₀ = z₀ ∧ (∀ r ∈ Ici R₀, Q.eval (z r) = σ * (r : ℂ)) ∧
      (∀ r ∈ Ioi R₀, HasDerivAt z (σ / Q.derivative.eval (z r)) r) := by
  let γ : ℝ → ℂ := fun r => σ * (r : ℂ)
  have hγ_cont : Continuous γ := continuous_const.mul Complex.continuous_ofReal
  have hγ_gt : ∀ {a b : ℝ}, M_cv < a → 0 ≤ a → ∀ r ∈ Icc a b, M_cv < ‖γ r‖ := by
    intro a b ha ha0 r hr
    dsimp [γ]
    rw [norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_of_nonneg (ha0.trans hr.1)]
    exact lt_of_lt_of_le ha hr.1
  let S_good : Set ℝ := {b : ℝ | R₀ ≤ b ∧ ∃ z : ℝ → ℂ, ContinuousOn z (Icc R₀ b) ∧
    z R₀ = z₀ ∧ ∀ r ∈ Icc R₀ b, Q.eval (z r) = σ * (r : ℂ)}
  have hR₀_mem : R₀ ∈ S_good := ⟨le_rfl, fun _ => z₀, continuousOn_const, rfl, fun r hr => by
    have : r = R₀ := le_antisymm hr.2 hr.1
    subst this; exact hz₀⟩
  have h_unbdd : ¬ BddAbove S_good := by
    intro hbdd
    let b_ast : ℝ := sSup S_good
    have hb_ge : R₀ ≤ b_ast := le_csSup hbdd hR₀_mem
    obtain ⟨M, _, hM⟩ := monic_eval_norm_le_bound hn hQm hQd b_ast
    have hK : IsCompact (Metric.closedBall (0 : ℂ) M) := isCompact_closedBall 0 M
    have hseq : ∀ k : ℕ, ∃ b ∈ S_good, b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b ∧ b ≤ b_ast := by
      intro k
      have hpos : 0 < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      obtain ⟨b, hbS, hblt⟩ :=
        exists_lt_of_lt_csSup ⟨R₀, hR₀_mem⟩ (by linarith : b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b_ast)
      exact ⟨b, hbS, hblt, le_csSup hbdd hbS⟩
    let b_seq : ℕ → ℝ := fun k => (hseq k).choose
    have hb_mem : ∀ k : ℕ, b_seq k ∈ S_good := fun k => (hseq k).choose_spec.1
    have hb_gt : ∀ k : ℕ, b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b_seq k := fun k => (hseq k).choose_spec.2.1
    have hb_le : ∀ k : ℕ, b_seq k ≤ b_ast := fun k => (hseq k).choose_spec.2.2
    let z_seq : ℕ → ℝ → ℂ := fun k => (hb_mem k).2.choose
    have hz_prop : ∀ k : ℕ, ContinuousOn (z_seq k) (Icc R₀ (b_seq k)) ∧ z_seq k R₀ = z₀ ∧
        ∀ r ∈ Icc R₀ (b_seq k), Q.eval (z_seq k r) = σ * (r : ℂ) :=
      fun k => (hb_mem k).2.choose_spec
    let w_seq : ℕ → ℂ := fun k => z_seq k (b_seq k)
    have hw_mem : ∀ k : ℕ, w_seq k ∈ Metric.closedBall (0 : ℂ) M := by
      intro k
      rw [mem_closedBall_zero_iff]
      apply hM
      have hev := (hz_prop k).2.2 (b_seq k) ⟨(hb_mem k).1, le_rfl⟩
      rw [hev, norm_mul, hσ, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_trans hR₀_pos.le (hb_mem k).1)]
      exact hb_le k
    obtain ⟨w_ast, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hw_mem
    have hb_lim : Tendsto b_seq atTop (𝓝 b_ast) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun k => (hb_gt k).le) hb_le
      have h0 : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa [one_div] using hinv
      simpa using tendsto_const_nhds.sub h0
    have hQ_ast : Q.eval w_ast = σ * (b_ast : ℂ) := by
      have h1 : Tendsto (fun k => Q.eval (w_seq (φ k))) atTop (𝓝 (Q.eval w_ast)) :=
        Q.continuous.continuousAt.tendsto.comp hφ_lim
      have h2 : Tendsto (fun k => Q.eval (w_seq (φ k))) atTop (𝓝 (σ * (b_ast : ℂ))) := by
        have heq : (fun k => Q.eval (w_seq (φ k))) = fun k => σ * (b_seq (φ k) : ℂ) := by
          ext k; exact (hz_prop (φ k)).2.2 (b_seq (φ k)) ⟨(hb_mem (φ k)).1, le_rfl⟩
        rw [heq]
        exact (hγ_cont.continuousAt.tendsto).comp (hb_lim.comp hφ_mono.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    have hne0 : Q.derivative.eval w_ast ≠ 0 := by
      apply poly_deriv_ne_zero_of_gt hQcv
      rw [hQ_ast, norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    let hStrict := hasStrictDerivAt_poly_eval Q w_ast
    let e := (hStrict.hasStrictFDerivAt_equiv hne0).toOpenPartialHomeomorph (fun w => Q.eval w)
    have hw_src : w_ast ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    have hγ_tgt : σ * (b_ast : ℂ) ∈ e.target := by
      rw [← hQ_ast]; exact HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target _
    have htgt_pre : γ ⁻¹' e.target ∈ 𝓝 b_ast :=
      hγ_cont.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hγ_tgt)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp htgt_pre
    have hev_src : ∀ᶠ k in atTop, w_seq (φ k) ∈ e.source := hφ_lim (e.open_source.mem_nhds hw_src)
    have hev_near : ∀ᶠ k in atTop, b_ast - δ / 2 < b_seq (φ k) :=
      (hb_lim.comp hφ_mono.tendsto_atTop) (Ioi_mem_nhds (by linarith))
    obtain ⟨k₀, hk₀_src, hk₀_near⟩ := (hev_src.and hev_near).exists
    let bk : ℝ := b_seq (φ k₀)
    let zk : ℝ → ℂ := z_seq (φ k₀)
    let b_new : ℝ := b_ast + δ / 2
    have hbk_le : bk ≤ b_new := by dsimp [bk, b_new]; linarith [hb_le (φ k₀)]
    have hmap_tgt : MapsTo γ (Icc bk b_new) e.target := by
      intro t ht
      apply hδ_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, hk₀_near], by dsimp [b_new] at ht; linarith [ht.2]⟩
    have hsymm_bk : e.symm (σ * (bk : ℂ)) = zk bk := by
      have hq : Q.eval (zk bk) = σ * (bk : ℂ) := (hz_prop (φ k₀)).2.2 bk ⟨(hb_mem (φ k₀)).1, le_rfl⟩
      change e (zk bk) = σ * (bk : ℂ) at hq
      rw [← hq]; exact e.left_inv hk₀_src
    let z_new : ℝ → ℂ := fun t => if t ≤ bk then zk t else e.symm (γ t)
    have hcont_left : ContinuousOn z_new (Icc R₀ bk) :=
      (hz_prop (φ k₀)).1.congr fun t ht => by dsimp [z_new, zk]; exact if_pos ht.2
    have hcont_right : ContinuousOn z_new (Icc bk b_new) := by
      have hcomp : ContinuousOn (fun t => e.symm (γ t)) (Icc bk b_new) :=
        e.continuousOn_symm.comp hγ_cont.continuousOn hmap_tgt
      refine hcomp.congr fun t ht => ?_
      dsimp [z_new]
      by_cases hle : t ≤ bk
      · have htb : t = bk := le_antisymm hle ht.1
        subst htb; rw [if_pos le_rfl]; exact hsymm_bk.symm
      · rw [if_neg hle]
    have hunion : Icc R₀ b_new = Icc R₀ bk ∪ Icc bk b_new := by
      ext t; simp only [mem_Icc, mem_union]; constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt t bk with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h.le, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hbk_le⟩
        · exact ⟨(hb_mem (φ k₀)).1.trans h1, h2⟩
    have hcont_new : ContinuousOn z_new (Icc R₀ b_new) := by
      rw [hunion]; exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
    have hz_new_mem : b_new ∈ S_good := by
      refine ⟨by dsimp [b_new]; linarith, z_new, hcont_new, ?_, ?_⟩
      · dsimp [z_new, zk]; rw [if_pos (hb_mem (φ k₀)).1]; exact (hz_prop (φ k₀)).2.1
      · intro t ht
        dsimp [z_new]
        split_ifs with hle
        · exact (hz_prop (φ k₀)).2.2 t ⟨ht.1, hle⟩
        · have ht_mem : t ∈ Icc bk b_new := ⟨le_of_not_ge hle, ht.2⟩
          exact e.right_inv (hmap_tgt ht_mem)
    have hle_ast : b_new ≤ b_ast := le_csSup hbdd hz_new_mem
    dsimp [b_new] at hle_ast; linarith
  have hex_ge : ∀ r : ℝ, R₀ ≤ r → ∃ b ∈ S_good, r < b := fun r _ => not_bddAbove_iff.mp h_unbdd r
  let z : ℝ → ℂ := fun r => if hr : R₀ ≤ r then (hex_ge r hr).choose_spec.1.2.choose r else 0
  have hz_agree : ∀ b ∈ S_good, ∀ zb : ℝ → ℂ, ContinuousOn zb (Icc R₀ b) → zb R₀ = z₀ →
      (∀ r ∈ Icc R₀ b, Q.eval (zb r) = σ * (r : ℂ)) → EqOn z zb (Icc R₀ b) := by
    intro b hb zb hzc hzR hze r hr
    have hrR : R₀ ≤ r := hr.1
    have hb' := (hex_ge r hrR).choose_spec.1
    let b' := (hex_ge r hrR).choose
    let z' := hb'.2.choose
    have hz'p := hb'.2.choose_spec
    have hrb' : r < b' := (hex_ge r hrR).choose_spec.2
    have hmin_eq : z r = z' r := dif_pos hrR
    rw [hmin_eq]
    let m := min b b'
    have hrm : r ∈ Icc R₀ m := ⟨hrR, le_min hr.2 hrb'.le⟩
    have hRm : R₀ ∈ Icc R₀ m := ⟨le_rfl, le_min hb.1 hb'.1⟩
    exact lift_unique_Icc_gt hQcv hRm hγ_cont.continuousOn (hγ_gt hM_lt hR₀_pos.le)
      (hz'p.1.mono (Icc_subset_Icc_right (min_le_right _ _)))
      (hzc.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (fun u hu => hz'p.2.2 u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)
      (fun u hu => hze u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩)
      (by rw [hz'p.2.1, hzR]) hrm
  have hz_eval : ∀ r ∈ Ici R₀, Q.eval (z r) = σ * (r : ℂ) := by
    intro r hr
    have hrR : R₀ ≤ r := hr
    have hb' := (hex_ge r hrR).choose_spec.1
    have hrb' : r < (hex_ge r hrR).choose := (hex_ge r hrR).choose_spec.2
    have hsp := hb'.2.choose_spec
    change Q.eval (if hr' : R₀ ≤ r then (hex_ge r hr').choose_spec.1.2.choose r else 0) = _
    rw [dif_pos hrR]
    exact hsp.2.2 r ⟨hrR, hrb'.le⟩
  have hz_R₀ : z R₀ = z₀ :=
    hz_agree R₀ hR₀_mem (fun _ => z₀) continuousOn_const rfl (fun r hr => by
      have : r = R₀ := le_antisymm hr.2 hr.1; subst this; exact hz₀) (left_mem_Icc.mpr le_rfl)
  have hz_cont_icc : ∀ b : ℝ, R₀ ≤ b → ContinuousOn z (Icc R₀ b) := by
    intro b hb
    obtain ⟨b', hb'S, hlt'⟩ := hex_ge b hb
    let z' := hb'S.2.choose
    have hz'p := hb'S.2.choose_spec
    exact (hz'p.1.mono (Icc_subset_Icc_right hlt'.le)).congr
      fun r hr => hz_agree b' hb'S z' hz'p.1 hz'p.2.1 hz'p.2.2 ⟨hr.1, hr.2.trans hlt'.le⟩
  have hz_cont : ContinuousOn z (Ici R₀) := by
    intro r hr
    have hr_ici : R₀ ≤ r := mem_Ici.mp hr
    have hnhds : Icc R₀ (r + 1) ∈ nhdsWithin r (Ici R₀) := by
      refine mem_nhdsWithin.mpr ⟨Iio (r + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one r), ?_⟩
      rintro u ⟨hu1, hu2⟩; exact ⟨hu2, le_of_lt hu1⟩
    exact ((hz_cont_icc (r + 1) (by linarith)) r ⟨hr_ici, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hz_an_der : ∀ r₀ ∈ Ioi R₀, AnalyticAt ℝ z r₀ ∧
      HasDerivAt z (σ / Q.derivative.eval (z r₀)) r₀ := by
    intro r₀ hr₀
    have hr₀_ici : r₀ ∈ Ici R₀ := mem_Ici.mpr (mem_Ioi.mp hr₀).le
    have hne0 : Q.derivative.eval (z r₀) ≠ 0 := by
      apply poly_deriv_ne_zero_of_gt hQcv
      rw [hz_eval r₀ hr₀_ici, norm_mul, hσ, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_trans hR₀_pos.le hr₀.le)]
      exact lt_trans hM_lt hr₀
    have ha_poly : AnalyticAt ℂ (fun w => Q.eval w) (z r₀) :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q (z r₀) trivial
    have hder_ne : deriv (fun w => Q.eval w) (z r₀) ≠ 0 := by rwa [Polynomial.deriv]
    let g := ha_poly.hasStrictDerivAt.localInverse (fun w => Q.eval w)
      (deriv (fun w => Q.eval w) (z r₀)) (z r₀) hder_ne
    have hg_an : AnalyticAt ℝ g (σ * (r₀ : ℂ)) := by
      have ha1 := (ha_poly.analyticAt_localInverse hder_ne).restrictScalars (𝕜 := ℝ)
      rwa [hz_eval r₀ hr₀_ici] at ha1
    have hγ_an : AnalyticAt ℝ γ r₀ := analyticAt_const.mul (Complex.ofRealCLM.analyticAt r₀)
    have hcomp_an : AnalyticAt ℝ (g ∘ γ) r₀ := by
      change AnalyticAt ℝ g (γ r₀) at hg_an
      exact hg_an.comp hγ_an
    have hz_contAt : ContinuousAt z r₀ := (hz_cont r₀ hr₀_ici).continuousAt (Ici_mem_nhds hr₀)
    have hev_left : ∀ᶠ r in 𝓝 r₀, z r = g (γ r) := by
      have hev_w : ∀ᶠ w in 𝓝 (z r₀), g (Q.eval w) = w := ha_poly.hasStrictDerivAt.eventually_left_inverse hder_ne
      have hev_r : ∀ᶠ r in 𝓝 r₀, g (Q.eval (z r)) = z r := hz_contAt.eventually hev_w
      have hev_ge : ∀ᶠ r in 𝓝 r₀, R₀ ≤ r := Ici_mem_nhds hr₀
      filter_upwards [hev_r, hev_ge] with r hr_inv hrR
      rw [← hr_inv, hz_eval r hrR]
    have hz_an : AnalyticAt ℝ z r₀ := hcomp_an.congr (hev_left.mono fun r hr => hr.symm)
    have hg_der : HasDerivAt g (Q.derivative.eval (z r₀))⁻¹ (σ * (r₀ : ℂ)) := by
      have hinv := (ha_poly.hasStrictDerivAt.to_localInverse hder_ne).hasDerivAt
      rw [hz_eval r₀ hr₀_ici] at hinv
      exact hinv.congr_deriv (by rw [Polynomial.deriv])
    have hγ_der : HasDerivAt γ σ r₀ := by simpa using (Complex.ofRealCLM.hasDerivAt).const_mul σ
    have hcomp_der : HasDerivAt (g ∘ γ) (σ / Q.derivative.eval (z r₀)) r₀ := by
      have hd := hg_der.scomp r₀ hγ_der
      refine hd.congr_deriv ?_
      rw [smul_eq_mul, div_eq_mul_inv]
    exact ⟨hz_an, hcomp_der.congr_of_eventuallyEq hev_left⟩
  exact ⟨z, hz_cont, fun r hr => (hz_an_der r hr).1, hz_R₀, hz_eval, fun r hr => (hz_an_der r hr).2⟩

set_option maxHeartbeats 1600000 in
private lemma poly_inj_near_rayOmega (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (b : Bool) (k : Fin n) :
    ∃ ε₁ > (0 : ℝ), ∃ R₁ ≥ (2 : ℝ), ∀ r ≥ R₁,
      Set.InjOn (fun z => Q.eval z)
        (Metric.ball (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k)) (ε₁ * r ^ (1 / (n : ℝ)))) := by
  have hn1 : 1 ≤ n := by omega
  let ω := rayOmega t n (b, k)
  have hω_norm : ‖ω‖ = 1 := norm_rayOmega t n (b, k)
  have hval_ω : (∑ i ∈ Finset.range n, ω ^ i * ω ^ (n - 1 - i)) = (n : ℂ) * ω ^ (n - 1) := by
    have hterm : ∀ i ∈ Finset.range n, ω ^ i * ω ^ (n - 1 - i) = ω ^ (n - 1) := by
      intro i hi; rw [Finset.mem_range] at hi; rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htel : ∀ (m : ℕ) (a b : ℂ), a ^ m - b ^ m = (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) := by
    intro m a b
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]; simp only [Nat.succ_sub_one]
      have h1 : (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - i) =
          b * ((a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi; rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ]; ring
      rw [mul_add, h1, ← ih, show m - m = 0 by omega, pow_zero, mul_one, pow_succ, pow_succ]; ring
  have hpow_sub : ∀ (m : ℕ), m ≤ n → ∀ {a b : ℂ}, ‖a‖ ≤ 2 → ‖b‖ ≤ 2 →
      ‖a ^ m - b ^ m‖ ≤ (n : ℝ) * (2 : ℝ) ^ n * ‖a - b‖ := by
    intro m hm a b ha hb
    rw [htel m a b, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)‖
        ≤ ∑ i ∈ Finset.range m, ‖a ^ i * b ^ (m - 1 - i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range m, (2 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖a‖ ^ i * ‖b‖ ^ (m - 1 - i)
              ≤ (2 : ℝ) ^ i * (2 : ℝ) ^ (m - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha i)
                  (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (i + (m - 1 - i)) := (pow_add 2 i _).symm
            _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by rw [Finset.mem_range] at hi; omega)
      _ = (m : ℝ) * (2 : ℝ) ^ n := by simp
      _ ≤ (n : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  let D_ε : ℝ := 4 * ((n : ℝ) + 1) ^ 2 * (4 : ℝ) ^ n
  have hD_ε : 0 < D_ε := by positivity
  let ε₁ : ℝ := min (1 / D_ε) (1 / 2)
  have hε₁ : 0 < ε₁ := by positivity
  let C_R : ℝ := ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1)
  have hC_R : 0 ≤ C_R := Finset.sum_nonneg fun _ _ => by positivity
  let R₁ : ℝ := max 2 ((C_R + 1) ^ n)
  refine ⟨ε₁, hε₁, R₁, le_max_left _ _, fun r hr z₁ hz₁ z₂ hz₂ heq => ?_⟩
  have hr_pos : 0 < r := by linarith [le_max_left (2 : ℝ) ((C_R + 1) ^ n)]
  have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
  have hrn_ge1 : 1 ≤ r ^ (1 / (n : ℝ)) :=
    Real.one_le_rpow (by linarith [le_max_left (2 : ℝ) ((C_R + 1) ^ n)]) (by positivity)
  by_contra hne
  let v₁ : ℂ := z₁ / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  let v₂ : ℂ := z₂ / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  have hv₁_ball : ‖v₁ - ω‖ < ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz₁
    have heqv : v₁ - ω = (z₁ - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω) / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) := by
      have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
      dsimp [v₁]; field_simp [hrn0]
    rwa [heqv, norm_div, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, div_lt_iff₀ hrn_pos]
  have hv₂_ball : ‖v₂ - ω‖ < ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz₂
    have heqv : v₂ - ω = (z₂ - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω) / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) := by
      have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
      dsimp [v₂]; field_simp [hrn0]
    rwa [heqv, norm_div, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, div_lt_iff₀ hrn_pos]
  have hv_sum : (n : ℝ) / 2 < ‖∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i)‖ := by
    have hv₁_2 : ‖v₁‖ ≤ 2 := by
      have := norm_le_norm_sub_add v₁ ω; linarith [hv₁_ball, hω_norm, min_le_right (1 / D_ε) (1 / 2 : ℝ)]
    have hv₂_2 : ‖v₂‖ ≤ 2 := by
      have := norm_le_norm_sub_add v₂ ω; linarith [hv₂_ball, hω_norm, min_le_right (1 / D_ε) (1 / 2 : ℝ)]
    have hω_2 : ‖ω‖ ≤ 2 := by linarith [hω_norm]
    have hdiff_bd : ‖(∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i)) - (n : ℂ) * ω ^ (n - 1)‖ ≤ 1 / 2 := by
      rw [← hval_ω, ← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ Finset.range n, (v₁ ^ i * v₂ ^ (n - 1 - i) - ω ^ i * ω ^ (n - 1 - i))‖
          ≤ ∑ i ∈ Finset.range n, ‖v₁ ^ i * v₂ ^ (n - 1 - i) - ω ^ i * ω ^ (n - 1 - i)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range n, 2 * (n : ℝ) * (4 : ℝ) ^ n * ε₁ := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            have hsplit_i : v₁ ^ i * v₂ ^ (n - 1 - i) - ω ^ i * ω ^ (n - 1 - i) =
                (v₁ ^ i - ω ^ i) * v₂ ^ (n - 1 - i) + ω ^ i * (v₂ ^ (n - 1 - i) - ω ^ (n - 1 - i)) := by ring
            rw [hsplit_i]
            have hb1 : ‖v₁ ^ i - ω ^ i‖ ≤ (n : ℝ) * (2 : ℝ) ^ n * ε₁ :=
              (hpow_sub i (by omega) hv₁_2 hω_2).trans (mul_le_mul_of_nonneg_left hv₁_ball.le (by positivity))
            have hb2 : ‖v₂ ^ (n - 1 - i) - ω ^ (n - 1 - i)‖ ≤ (n : ℝ) * (2 : ℝ) ^ n * ε₁ :=
              (hpow_sub (n - 1 - i) (by omega) hv₂_2 hω_2).trans (mul_le_mul_of_nonneg_left hv₂_ball.le (by positivity))
            have hv2p : ‖v₂ ^ (n - 1 - i)‖ ≤ (2 : ℝ) ^ n := by
              rw [norm_pow]
              exact (pow_le_pow_left₀ (norm_nonneg _) hv₂_2 _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
            have h24 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
            have h2le4 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
            have ht1 : ‖(v₁ ^ i - ω ^ i) * v₂ ^ (n - 1 - i)‖ ≤ (n : ℝ) * (4 : ℝ) ^ n * ε₁ := by
              rw [norm_mul]
              calc ‖v₁ ^ i - ω ^ i‖ * ‖v₂ ^ (n - 1 - i)‖
                  ≤ ((n : ℝ) * (2 : ℝ) ^ n * ε₁) * (2 : ℝ) ^ n :=
                    mul_le_mul hb1 hv2p (norm_nonneg _) (by positivity)
                _ = (n : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * ε₁ := by ring
                _ = (n : ℝ) * (4 : ℝ) ^ n * ε₁ := by rw [h24]
            have ht2 : ‖ω ^ i * (v₂ ^ (n - 1 - i) - ω ^ (n - 1 - i))‖ ≤ (n : ℝ) * (4 : ℝ) ^ n * ε₁ := by
              rw [norm_mul, norm_pow, hω_norm, one_pow, one_mul]
              exact hb2.trans (by gcongr)
            exact (norm_add_le _ _).trans (by linarith)
        _ = 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n * ε₁ := by simp; ring
        _ ≤ 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n * (1 / D_ε) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ hD_ε]; dsimp [D_ε]
            nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ n by positivity, Nat.cast_nonneg (α := ℝ) n]
    have htri := norm_le_norm_sub_add ((n : ℂ) * ω ^ (n - 1)) (∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i))
    rw [norm_mul, Complex.norm_natCast, norm_pow, hω_norm, one_pow, mul_one, norm_sub_rev] at htri
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hz₁_bd : ‖z₁‖ ≤ 2 * r ^ (1 / (n : ℝ)) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz₁
    have h1 := norm_le_norm_sub_add z₁ (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω)
    have h2 : ‖((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω‖ = r ^ (1 / (n : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, hω_norm, mul_one]
    have h3 : ε₁ * r ^ (1 / (n : ℝ)) ≤ (1 / 2) * r ^ (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hrn_pos.le
    linarith
  have hz₂_bd : ‖z₂‖ ≤ 2 * r ^ (1 / (n : ℝ)) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz₂
    have h1 := norm_le_norm_sub_add z₂ (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω)
    have h2 : ‖((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω‖ = r ^ (1 / (n : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, hω_norm, mul_one]
    have h3 : ε₁ * r ^ (1 / (n : ℝ)) ≤ (1 / 2) * r ^ (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hrn_pos.le
    linarith
  have hpow_n_ge : ((n : ℝ) / 2) * (r ^ (1 / (n : ℝ))) ^ (n - 1) * ‖z₁ - z₂‖ < ‖z₁ ^ n - z₂ ^ n‖ := by
    have hscale : ∑ i ∈ Finset.range n, z₁ ^ i * z₂ ^ (n - 1 - i) =
        ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1) * ∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
      dsimp [v₁, v₂]
      have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, show i + (n - 1 - i) = n - 1 by omega,
        mul_div_cancel₀ _ (pow_ne_zero (n - 1) hrn0)]
    rw [htel n z₁ z₂, norm_mul, hscale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le]
    have hpos_d : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos_r : 0 < (r ^ (1 / (n : ℝ))) ^ (n - 1) := pow_pos hrn_pos _
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hv_sum hpos_r) hpos_d).trans_eq (by ring)
  have hrem_le : ‖(∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m) -
      (∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m)‖ ≤
      C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ := by
    rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range n, ‖Q.coeff m * z₁ ^ m - Q.coeff m * z₂ ^ m‖
        = ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖z₁ ^ m - z₂ ^ m‖ := by
          apply Finset.sum_congr rfl; intro m _; rw [← mul_sub, norm_mul]
      _ ≤ ∑ m ∈ Finset.range n, (‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1)) *
            (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ := by
          refine Finset.sum_le_sum fun m hm => ?_; rw [Finset.mem_range] at hm
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          rw [htel m z₁ z₂, norm_mul]
          have hsum_m : ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖ ≤
              (m : ℝ) * (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := by
            calc ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖
                ≤ ∑ i ∈ Finset.range m, ‖z₁‖ ^ i * ‖z₂‖ ^ (m - 1 - i) := by
                  refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
              _ ≤ ∑ _ ∈ Finset.range m, (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := by
                  refine Finset.sum_le_sum fun i hi => ?_; rw [Finset.mem_range] at hi
                  calc ‖z₁‖ ^ i * ‖z₂‖ ^ (m - 1 - i)
                      ≤ (2 * r ^ (1 / (n : ℝ))) ^ i * (2 * r ^ (1 / (n : ℝ))) ^ (m - 1 - i) :=
                        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₁_bd i)
                          (pow_le_pow_left₀ (norm_nonneg _) hz₂_bd (m - 1 - i))
                          (pow_nonneg (norm_nonneg _) _) (by positivity)
                    _ = (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := by
                        rw [← pow_add, show i + (m - 1 - i) = m - 1 by omega]
              _ = (m : ℝ) * (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := by simp
          have hpow_m : (r ^ (1 / (n : ℝ))) ^ (m - 1) ≤ (r ^ (1 / (n : ℝ))) ^ (n - 2) :=
            pow_le_pow_right₀ hrn_ge1 (by omega)
          have h2m : (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) = 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (m - 1) :=
            mul_pow _ _ _
          have hstep1 : ‖Q.coeff m‖ * ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖ ≤
              ‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (n - 2) := by
            calc ‖Q.coeff m‖ * ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖
                ≤ ‖Q.coeff m‖ * ((m : ℝ) * (2 * r ^ (1 / (n : ℝ))) ^ (m - 1)) :=
                  mul_le_mul_of_nonneg_left hsum_m (norm_nonneg _)
              _ = ‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (m - 1) := by rw [h2m]; ring
              _ ≤ ‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (n - 2) :=
                  mul_le_mul_of_nonneg_left hpow_m (by positivity)
          calc ‖Q.coeff m‖ * (‖z₁ - z₂‖ * ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖)
              = (‖Q.coeff m‖ * ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖) * ‖z₁ - z₂‖ := by ring
            _ ≤ (‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (n - 2)) * ‖z₁ - z₂‖ :=
                mul_le_mul_of_nonneg_right hstep1 (norm_nonneg _)
      _ = C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ := by dsimp only [C_R]; rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hC_R_le : C_R + 1 ≤ r ^ (1 / (n : ℝ)) := by
    have h1 : (C_R + 1 : ℝ) ^ n ≤ r := le_trans (le_max_right _ _) hr
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h2
  have hrem_lt_main : C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ <
      ((n : ℝ) / 2) * (r ^ (1 / (n : ℝ))) ^ (n - 1) * ‖z₁ - z₂‖ := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_succ : (r ^ (1 / (n : ℝ))) ^ (n - 1) = (r ^ (1 / (n : ℝ))) ^ (n - 2) * r ^ (1 / (n : ℝ)) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    rw [hpow_succ]
    have hpos_d : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos_p : 0 < (r ^ (1 / (n : ℝ))) ^ (n - 2) := pow_pos hrn_pos _
    have hC_lt_halfn : C_R < ((n : ℝ) / 2) * r ^ (1 / (n : ℝ)) := by
      have hhalf : (1 : ℝ) ≤ (n : ℝ) / 2 := by linarith
      calc C_R < C_R + 1 := lt_add_one C_R
        _ ≤ r ^ (1 / (n : ℝ)) := hC_R_le
        _ = 1 * r ^ (1 / (n : ℝ)) := (one_mul _).symm
        _ ≤ ((n : ℝ) / 2) * r ^ (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hhalf hrn_pos.le
    calc C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖
        < (((n : ℝ) / 2) * r ^ (1 / (n : ℝ))) * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hC_lt_halfn hpos_p) hpos_d
      _ = ((n : ℝ) / 2) * ((r ^ (1 / (n : ℝ))) ^ (n - 2) * r ^ (1 / (n : ℝ))) * ‖z₁ - z₂‖ := by ring
  have hQ_eq : (z₁ ^ n - z₂ ^ n) + ((∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m) -
      (∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m)) = 0 := by
    have h1 : Q.eval z₁ = z₁ ^ n + ∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]; simp [add_comm]
    have h2 : Q.eval z₂ = z₂ ^ n + ∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]; simp [add_comm]
    have h3 : Q.eval z₁ = Q.eval z₂ := heq; rw [h1, h2] at h3; linear_combination h3
  have hnorm_eq : ‖z₁ ^ n - z₂ ^ n‖ =
      ‖(∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m) - (∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m)‖ := by
    have hneg : z₁ ^ n - z₂ ^ n = -((∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m) -
        (∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m)) := eq_neg_of_add_eq_zero_left hQ_eq
    rw [hneg, norm_neg]
  linarith only [hpow_n_ge, hrem_le, hrem_lt_main, hnorm_eq]

set_option maxHeartbeats 800000 in
private lemma ext_branch_asymptotic (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {R₀ : ℝ} (hR₀ : 2 ≤ R₀)
    (b : Bool) {z : ℝ → ℂ} (hz_cont : ContinuousOn z (Ici R₀))
    (hz_eval : ∀ r ∈ Ici R₀, Q.eval (z r) = rayDir t b * (r : ℂ)) :
    (∃ k : Fin n, Tendsto (fun r : ℝ => z r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ))
        atTop (𝓝 (rayOmega t n (b, k)))) ∧
      (∃ Rbd ≥ R₀, ∀ r ≥ Rbd, ‖z r‖ ≤ 2 * r ^ (1 / (n : ℝ))) ∧
      (Q.coeff (n - 1) = 0 → ∃ k : Fin n, ∃ C ≥ (0 : ℝ), ∃ Rbd ≥ R₀,
        ∀ r ≥ Rbd, ‖z r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k)‖ ≤
          C * r ^ (-1 / (n : ℝ))) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let B : ℝ := ∑ m ∈ Finset.range n, ‖Q.coeff m‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let R_bd : ℝ := max R₀ ((2 * B + 1) ^ n)
  have hR_bd : R₀ ≤ R_bd := le_max_left _ _
  have hz_bd : ∀ r ≥ R_bd, ‖z r‖ ≤ 2 * r ^ (1 / (n : ℝ)) := by
    intro r hr
    by_contra hgt; push Not at hgt
    have hr_pos : 0 < r := by linarith [hR₀, hR_bd]
    have hr1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith [hR₀, hR_bd]) (by positivity)
    have hzr_ge1 : 1 ≤ ‖z r‖ := by linarith
    have hzr_ge2B : 2 * B ≤ ‖z r‖ := by
      have hpow_le : 2 * B + 1 ≤ r ^ (1 / (n : ℝ)) := by
        have h1 : (2 * B + 1 : ℝ) ^ n ≤ r := le_trans (le_max_right _ _) hr
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (n : ℝ))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h2
      linarith
    have hsplit : Q.eval (z r) = z r ^ n + ∑ m ∈ Finset.range n, Q.coeff m * z r ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]; simp [add_comm]
    have hrem : ‖∑ m ∈ Finset.range n, Q.coeff m * z r ^ m‖ ≤ B * ‖z r‖ ^ (n - 1) := by
      calc ‖∑ m ∈ Finset.range n, Q.coeff m * z r ^ m‖
          ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖z r‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖z r‖ ^ (n - 1) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hzr_ge1 (by rw [Finset.mem_range] at hm; omega)) (norm_nonneg _)
        _ = B * ‖z r‖ ^ (n - 1) := by rw [← Finset.sum_mul]
    have hlow : (1 / 2 : ℝ) * ‖z r‖ ^ n ≤ ‖Q.eval (z r)‖ := by
      have heq : z r ^ n - (-(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m)) = Q.eval (z r) := by
        rw [sub_neg_eq_add, hsplit]
      have hBhalf : B * ‖z r‖ ^ (n - 1) ≤ (1 / 2 : ℝ) * ‖z r‖ ^ n := by
        have hpn : ‖z r‖ ^ n = ‖z r‖ ^ (n - 1) * ‖z r‖ := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
        rw [hpn]; have hB_le : B ≤ (1 / 2 : ℝ) * ‖z r‖ := by linarith
        calc B * ‖z r‖ ^ (n - 1) ≤ ((1 / 2 : ℝ) * ‖z r‖) * ‖z r‖ ^ (n - 1) :=
              mul_le_mul_of_nonneg_right hB_le (pow_nonneg (norm_nonneg (z r)) (n - 1))
          _ = (1 / 2 : ℝ) * (‖z r‖ ^ (n - 1) * ‖z r‖) := by ring
      have hsub : ‖z r ^ n‖ - ‖-(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m)‖ ≤ ‖Q.eval (z r)‖ := by
        have htri : ‖z r ^ n‖ ≤ ‖Q.eval (z r)‖ + ‖-(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m)‖ := by
          rw [show z r ^ n = Q.eval (z r) + -(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m) by linear_combination -hsplit]
          exact norm_add_le _ _
        linarith
      rw [norm_neg, norm_pow] at hsub
      linarith
    have hpow_gt : (2 ^ n : ℝ) * r < ‖z r‖ ^ n := by
      have hlt' : (2 * r ^ (1 / (n : ℝ))) ^ n < ‖z r‖ ^ n :=
        pow_lt_pow_left₀ hgt (by positivity) (by omega)
      have hpow_r : (r ^ (1 / (n : ℝ))) ^ n = r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
          one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      rwa [mul_pow, hpow_r] at hlt'
    have h2n : (2 : ℝ) < (1 / 2 : ℝ) * (2 ^ n : ℝ) := by
      have : (8 : ℝ) ≤ (2 ^ n : ℝ) := by
        exact_mod_cast (by norm_num : (8 : ℕ) ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) hn)
      linarith
    have hev : ‖Q.eval (z r)‖ = r := by
      rw [hz_eval r (le_trans hR_bd hr), norm_mul, norm_rayDir, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
    have hpow_ge : (2 : ℝ) * r < (1 / 2 : ℝ) * ‖z r‖ ^ n := by
      calc (2 : ℝ) * r < ((1 / 2 : ℝ) * (2 ^ n : ℝ)) * r := mul_lt_mul_of_pos_right h2n hr_pos
        _ = (1 / 2 : ℝ) * ((2 ^ n : ℝ) * r) := by ring
        _ < (1 / 2 : ℝ) * ‖z r‖ ^ n := mul_lt_mul_of_pos_left hpow_gt (by norm_num)
    linarith
  let u : ℝ → ℂ := fun r => z r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  have hu_pow_sub : ∀ r ≥ R_bd, (u r) ^ n - rayDir t b =
      -(∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m) / (r : ℂ) := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hR₀, hR_bd]
    have hpow_r : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ n = (r : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have hsplit : Q.eval (z r) = z r ^ n + ∑ m ∈ Finset.range n, Q.coeff m * z r ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]; simp [add_comm]
    have heq_r : z r ^ n - rayDir t b * (r : ℂ) = -(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m) := by
      have := hz_eval r (le_trans hR_bd hr); rw [hsplit] at this; linear_combination this
    dsimp [u]; rw [div_pow, hpow_r]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have heq_sub : z r ^ n / (r : ℂ) - rayDir t b = (z r ^ n - rayDir t b * (r : ℂ)) / (r : ℂ) := by
      field_simp [hrc]
    rw [heq_sub, heq_r, neg_div]
  have hu_pow_rate : ∃ C₁ ≥ (0 : ℝ), ∀ r ≥ R_bd,
      ‖(u r) ^ n - rayDir t b‖ ≤ C₁ * r ^ (-1 / (n : ℝ)) := by
    refine ⟨B * 2 ^ (n - 1), by positivity, fun r hr => ?_⟩
    have hr_pos : 0 < r := by linarith [hR₀, hR_bd]
    have hr1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith [hR₀, hR_bd]) (by positivity)
    rw [hu_pow_sub r hr, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hnum : ‖∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m‖ ≤ B * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1) := by
      calc ‖∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m‖
          ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖z r‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact (pow_le_pow_left₀ (norm_nonneg _) (hz_bd r hr) m).trans
              (pow_le_pow_right₀ (by linarith [hr1]) (by rw [Finset.mem_range] at hm; omega))
        _ = B * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1) := by rw [← Finset.sum_mul]
    have hdiv_r : (r ^ (1 / (n : ℝ))) ^ (n - 1) / r = r ^ (-1 / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_sub_one hr_pos.ne']
      congr 1; push_cast [hn1]; field_simp [hn_pos.ne']; ring
    calc ‖∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m‖ / r
        ≤ B * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1) / r := div_le_div_of_nonneg_right hnum hr_pos.le
      _ = (B * 2 ^ (n - 1)) * ((r ^ (1 / (n : ℝ))) ^ (n - 1) / r) := by rw [mul_pow]; ring
      _ = (B * 2 ^ (n - 1)) * r ^ (-1 / (n : ℝ)) := by rw [hdiv_r]
  obtain ⟨C₁, hC₁, hrate1⟩ := hu_pow_rate
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  let d_sep : ℝ := pairs.inf' hpairs_ne fun p => ‖rayOmega t n (b, p.1) - rayOmega t n (b, p.2)‖
  have hd_sep : 0 < d_sep := by
    rw [Finset.lt_inf'_iff]; intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => hne (rayOmega_inj t hn1 b heq))
  let δ : ℝ := d_sep / 2
  let ε₀ : ℝ := min (δ / 2) (1 / 4)
  have hε₀ : 0 < ε₀ := by positivity
  have hu_fact : ∀ r : ℝ, (u r) ^ n - rayDir t b = ∏ k : Fin n, (u r - rayOmega t n (b, k)) := by
    intro r
    have hev := congr_arg (eval (u r)) (X_pow_sub_rayDir_eq_prod t hn1 b)
    simpa [eval_sub, eval_pow, eval_X, eval_C, eval_prod] using hev
  have hu_near_any : ∃ R₂ ≥ R_bd + 1, ∀ r ≥ R₂, ∃ k : Fin n, ‖u r - rayOmega t n (b, k)‖ < ε₀ := by
    let M₁ : ℝ := (C₁ + 1) / ε₀ ^ n
    have hM₁ : 0 < M₁ := by positivity
    let R₂ : ℝ := max (R_bd + 1) (M₁ ^ n + 1)
    refine ⟨R₂, le_max_left _ _, fun r hr => ?_⟩
    have hr_bd : R_bd ≤ r := by linarith [le_max_left (R_bd + 1) (M₁ ^ n + 1)]
    have hr_pos : 0 < r := by linarith [hR₀, hR_bd]
    have hprod_lt : ∏ k : Fin n, ‖u r - rayOmega t n (b, k)‖ < ε₀ ^ n := by
      have h1 : ∏ k : Fin n, ‖u r - rayOmega t n (b, k)‖ = ‖(u r) ^ n - rayDir t b‖ := by
        rw [hu_fact r, norm_prod]
      rw [h1]
      have h2 : M₁ ^ n < r := by linarith [le_max_right (R_bd + 1) (M₁ ^ n + 1)]
      have h3 : M₁ < r ^ (1 / (n : ℝ)) := by
        have h4 := Real.rpow_lt_rpow (by positivity) h2 (by positivity : 0 < 1 / (n : ℝ))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h4
      have h4 : r ^ (-1 / (n : ℝ)) < M₁⁻¹ := by
        rw [show (-1 / (n : ℝ)) = -(1 / (n : ℝ)) by ring, Real.rpow_neg hr_pos.le]
        exact inv_strictAnti₀ hM₁ h3
      have h5 : C₁ * r ^ (-1 / (n : ℝ)) < (C₁ + 1) * M₁⁻¹ := by
        calc C₁ * r ^ (-1 / (n : ℝ)) ≤ C₁ * M₁⁻¹ := mul_le_mul_of_nonneg_left h4.le hC₁
          _ < (C₁ + 1) * M₁⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hM₁)
      have h6 : (C₁ + 1) * M₁⁻¹ = ε₀ ^ n := by dsimp [M₁]; field_simp [(by positivity : C₁ + 1 ≠ 0)]
      exact (hrate1 r hr_bd).trans_lt (h5.trans_eq h6)
    by_contra hnone; push Not at hnone
    have hge_pow : ε₀ ^ n ≤ ∏ k : Fin n, ‖u r - rayOmega t n (b, k)‖ := by
      have : (ε₀ ^ n : ℝ) = ∏ _ : Fin n, ε₀ := by simp
      rw [this]; exact Finset.prod_le_prod (fun _ _ => hε₀.le) (fun k _ => hnone k)
    exact not_lt_of_ge hge_pow hprod_lt
  obtain ⟨R₂, hR₂_bd, hnear⟩ := hu_near_any
  obtain ⟨k₀, hk₀⟩ := hnear R₂ le_rfl
  have hk₀_all : ∀ r ≥ R₂, ‖u r - rayOmega t n (b, k₀)‖ < ε₀ := by
    by_contra hbad; push Not at hbad
    let S_esc : Set ℝ := {r : ℝ | R₂ ≤ r ∧ ε₀ ≤ ‖u r - rayOmega t n (b, k₀)‖}
    have hSne : S_esc.Nonempty := hbad
    have hSbdd : BddBelow S_esc := ⟨R₂, fun _ hr => hr.1⟩
    let r₁ : ℝ := sInf S_esc
    have hr₁_ge : R₂ ≤ r₁ := le_csInf hSne fun _ hr => hr.1
    have hu_cont : ContinuousOn u (Ici R₀) := by
      refine hz_cont.div ?_ fun r hr =>
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp hr]) _).ne'
      exact Complex.continuous_ofReal.continuousOn.comp
        ((continuousOn_id.rpow_const fun r hr => Or.inl (by linarith [mem_Ici.mp hr] : r ≠ 0))) (mapsTo_univ _ _)
    have hr₁_ici : r₁ ∈ Ici R₀ := mem_Ici.mpr (by linarith [hR_bd, hR₂_bd, hr₁_ge])
    have hr₀_lt_r₁ : R₀ < r₁ := by
      linarith [hR_bd, hR₂_bd, hr₁_ge]
    have hu_cont_r₁ : ContinuousAt (fun r => ‖u r - rayOmega t n (b, k₀)‖) r₁ :=
      ((hu_cont r₁ hr₁_ici).continuousAt (Ici_mem_nhds hr₀_lt_r₁)).sub continuousAt_const |>.norm
    have hr₁_ge_eps : ε₀ ≤ ‖u r₁ - rayOmega t n (b, k₀)‖ := by
      by_contra hlt; push Not at hlt
      obtain ⟨η, _, hball⟩ := Metric.mem_nhds_iff.mp (hu_cont_r₁ (Iio_mem_nhds hlt))
      obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hSne (by linarith : r₁ < r₁ + η)
      have hdist : dist r r₁ < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hSbdd hr_mem))]; linarith
      exact not_le_of_gt (hball hdist) hr_mem.2
    have hr₁_le_eps : ‖u r₁ - rayOmega t n (b, k₀)‖ ≤ ε₀ := by
      by_cases hgt : R₂ < r₁
      · have hlt : ∀ r ∈ Ico R₂ r₁, ‖u r - rayOmega t n (b, k₀)‖ < ε₀ := fun r hr => by
          by_contra hge; push Not at hge; exact not_lt_of_ge (csInf_le hSbdd ⟨hr.1, hge⟩) hr.2
        let seq : ℕ → ℝ := fun m => r₁ - (r₁ - R₂) / ((m + 2 : ℕ) : ℝ)
        have hseq_lim : Tendsto seq atTop (𝓝 r₁) := by
          have h0 : Tendsto (fun m : ℕ => (r₁ - R₂) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have hinv := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
            simpa [div_eq_mul_inv] using hinv.const_mul (r₁ - R₂)
          simpa [seq] using tendsto_const_nhds.sub h0
        have hval_lim : Tendsto (fun m => ‖u (seq m) - rayOmega t n (b, k₀)‖) atTop
            (𝓝 ‖u r₁ - rayOmega t n (b, k₀)‖) := hu_cont_r₁.tendsto.comp hseq_lim
        refine le_of_tendsto hval_lim (Eventually.of_forall fun m => (hlt (seq m) ⟨?_, ?_⟩).le)
        · have hle1 : (r₁ - R₂) / ((m + 2 : ℕ) : ℝ) ≤ r₁ - R₂ :=
            div_le_self (sub_pos.mpr hgt).le (by exact_mod_cast (by omega : 1 ≤ m + 2))
          dsimp [seq]; linarith
        · have hpos : 0 < (r₁ - R₂) / ((m + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr hgt) (by positivity)
          dsimp [seq]; linarith
      · have hr₁_eq : r₁ = R₂ := le_antisymm (not_lt.mp hgt) hr₁_ge
        rw [hr₁_eq]; exact hk₀.le
    obtain ⟨k₁, hk₁⟩ := hnear r₁ hr₁_ge
    have hk_ne : k₁ ≠ k₀ := by rintro rfl; linarith
    have hp_mem : (k₀, k₁) ∈ pairs :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ k₀, Finset.mem_univ k₁, hk_ne.symm⟩
    have hsep : d_sep ≤ ‖rayOmega t n (b, k₀) - rayOmega t n (b, k₁)‖ :=
      Finset.inf'_le _ hp_mem
    have htri : ‖rayOmega t n (b, k₀) - rayOmega t n (b, k₁)‖ ≤
        ‖u r₁ - rayOmega t n (b, k₀)‖ + ‖u r₁ - rayOmega t n (b, k₁)‖ := by
      calc ‖rayOmega t n (b, k₀) - rayOmega t n (b, k₁)‖
          = ‖(u r₁ - rayOmega t n (b, k₁)) - (u r₁ - rayOmega t n (b, k₀))‖ := by ring_nf
        _ ≤ ‖u r₁ - rayOmega t n (b, k₁)‖ + ‖u r₁ - rayOmega t n (b, k₀)‖ := norm_sub_le _ _
        _ = ‖u r₁ - rayOmega t n (b, k₀)‖ + ‖u r₁ - rayOmega t n (b, k₁)‖ := add_comm _ _
    have hlt_sep : ‖rayOmega t n (b, k₀) - rayOmega t n (b, k₁)‖ < d_sep := by
      dsimp [ε₀, δ] at hr₁_le_eps hk₁; linarith [min_le_left (d_sep / 2 / 2) (1 / 4 : ℝ)]
    linarith
  have hoth_ge : ∀ r ≥ R₂, ∀ k : Fin n, k ≠ k₀ → δ ≤ ‖u r - rayOmega t n (b, k)‖ := by
    intro r hr k hk
    have hp_mem : (k₀, k) ∈ pairs :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ k₀, Finset.mem_univ k, hk.symm⟩
    have hsep : d_sep ≤ ‖rayOmega t n (b, k₀) - rayOmega t n (b, k)‖ :=
      Finset.inf'_le _ hp_mem
    have htri : ‖rayOmega t n (b, k₀) - rayOmega t n (b, k)‖ ≤
        ‖u r - rayOmega t n (b, k₀)‖ + ‖u r - rayOmega t n (b, k)‖ := by
      calc ‖rayOmega t n (b, k₀) - rayOmega t n (b, k)‖
          = ‖(u r - rayOmega t n (b, k)) - (u r - rayOmega t n (b, k₀))‖ := by ring_nf
        _ ≤ ‖u r - rayOmega t n (b, k)‖ + ‖u r - rayOmega t n (b, k₀)‖ := norm_sub_le _ _
        _ = ‖u r - rayOmega t n (b, k₀)‖ + ‖u r - rayOmega t n (b, k)‖ := add_comm _ _
    have hlt_eps : ‖u r - rayOmega t n (b, k₀)‖ < ε₀ := hk₀_all r hr
    dsimp [ε₀, δ] at hlt_eps ⊢; linarith [min_le_left (d_sep / 2 / 2) (1 / 4 : ℝ)]
  have hu_rate_k₀ : ∃ C₂ ≥ (0 : ℝ), ∀ r ≥ R₂, ‖u r - rayOmega t n (b, k₀)‖ ≤ C₂ * r ^ (-1 / (n : ℝ)) := by
    refine ⟨C₁ / δ ^ (n - 1), by positivity, fun r hr => ?_⟩
    have hprod_oth : δ ^ (n - 1) ≤ ∏ k ∈ Finset.univ.erase k₀, ‖u r - rayOmega t n (b, k)‖ := by
      have hcard : (Finset.univ.erase k₀).card = n - 1 := by simp
      calc δ ^ (n - 1) = ∏ _ ∈ Finset.univ.erase k₀, δ := by rw [Finset.prod_const, hcard]
        _ ≤ ∏ k ∈ Finset.univ.erase k₀, ‖u r - rayOmega t n (b, k)‖ :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun k hk =>
              hoth_ge r hr k (Finset.ne_of_mem_erase hk)
    have hsplit_p : ‖u r - rayOmega t n (b, k₀)‖ * ∏ k ∈ Finset.univ.erase k₀, ‖u r - rayOmega t n (b, k)‖ =
        ‖(u r) ^ n - rayDir t b‖ := by
      rw [hu_fact r, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hmul_le : ‖u r - rayOmega t n (b, k₀)‖ * δ ^ (n - 1) ≤ C₁ * r ^ (-1 / (n : ℝ)) := by
      calc ‖u r - rayOmega t n (b, k₀)‖ * δ ^ (n - 1)
          ≤ ‖u r - rayOmega t n (b, k₀)‖ * ∏ k ∈ Finset.univ.erase k₀, ‖u r - rayOmega t n (b, k)‖ :=
            mul_le_mul_of_nonneg_left hprod_oth (norm_nonneg _)
        _ = ‖(u r) ^ n - rayDir t b‖ := hsplit_p
        _ ≤ C₁ * r ^ (-1 / (n : ℝ)) := hrate1 r (by linarith [hR₂_bd, hr])
    rw [show C₁ / δ ^ (n - 1) * r ^ (-1 / (n : ℝ)) = (C₁ * r ^ (-1 / (n : ℝ))) / δ ^ (n - 1) by ring,
      le_div_iff₀ (pow_pos (half_pos hd_sep) _)]
    exact hmul_le
  obtain ⟨C₂, hC₂, hu_rate⟩ := hu_rate_k₀
  have hu_tend : Tendsto u atTop (𝓝 (rayOmega t n (b, k₀))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hlim0 : Tendsto (fun r : ℝ => C₂ * r ^ (-1 / (n : ℝ))) atTop (𝓝 0) := by
      have hpow0 := tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (n : ℝ))
      have heq : (fun r : ℝ => C₂ * r ^ (-1 / (n : ℝ))) = fun r => C₂ * r ^ (-(1 / (n : ℝ))) := by
        ext r; congr 2; ring
      rw [heq]; simpa [mul_zero] using hpow0.const_mul C₂
    obtain ⟨R₃, hR₃⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
    refine ⟨max R₂ R₃, fun r hr => ?_⟩
    rw [dist_eq_norm]
    have h1 := hu_rate r (le_trans (le_max_left _ _) hr)
    have h2 := hR₃ r (le_trans (le_max_right _ _) hr)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₂
      (Real.rpow_nonneg (by linarith [hR₀, hR_bd, hR₂_bd, le_max_left R₂ R₃, hr]) _))] at h2
    exact lt_of_le_of_lt h1 h2
  refine ⟨⟨k₀, hu_tend⟩, ⟨R_bd, hR_bd, hz_bd⟩, fun hQc => ?_⟩
  let B' : ℝ := ∑ m ∈ Finset.range (n - 1), ‖Q.coeff m‖
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu_pow_rate2 : ∀ r ≥ R_bd,
      ‖(u r) ^ n - rayDir t b‖ ≤ (B' * 2 ^ (n - 2)) * r ^ (-2 / (n : ℝ)) := by
    intro r hr; have hr_pos : 0 < r := by linarith [hR₀, hR_bd]
    have hsum_eq : ∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m =
        ∑ m ∈ Finset.range (n - 1), Q.coeff m * (z r) ^ m := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, Finset.sum_range_succ, hQc, zero_mul, add_zero]
    rw [hu_pow_sub r hr, hsum_eq, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hnum : ‖∑ m ∈ Finset.range (n - 1), Q.coeff m * (z r) ^ m‖ ≤
        B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
      calc ‖∑ m ∈ Finset.range (n - 1), Q.coeff m * (z r) ^ m‖
          ≤ ∑ m ∈ Finset.range (n - 1), ‖Q.coeff m‖ * ‖z r‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ ∑ m ∈ Finset.range (n - 1), ‖Q.coeff m‖ * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hr1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith [hR₀, hR_bd]) (by positivity)
            exact (pow_le_pow_left₀ (norm_nonneg _) (hz_bd r hr) m).trans
              (pow_le_pow_right₀ (by linarith [hr1]) (by rw [Finset.mem_range] at hm; omega))
        _ = B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by rw [← Finset.sum_mul]
    have hdiv_r : (r ^ (1 / (n : ℝ))) ^ (n - 2) / r = r ^ (-2 / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_sub_one hr_pos.ne']
      congr 1; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; field_simp [hn_pos.ne']; ring
    calc ‖∑ m ∈ Finset.range (n - 1), Q.coeff m * (z r) ^ m‖ / r
        ≤ B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) / r := div_le_div_of_nonneg_right hnum hr_pos.le
      _ = (B' * 2 ^ (n - 2)) * ((r ^ (1 / (n : ℝ))) ^ (n - 2) / r) := by rw [mul_pow]; ring
      _ = (B' * 2 ^ (n - 2)) * r ^ (-2 / (n : ℝ)) := by rw [hdiv_r]
  refine ⟨k₀, (B' * 2 ^ (n - 2)) / δ ^ (n - 1), by positivity, R₂, by linarith [hR_bd, hR₂_bd], fun r hr => ?_⟩
  have hr_pos : 0 < r := by linarith [hR₀, hR_bd, hR₂_bd]
  have hprod_oth : δ ^ (n - 1) ≤ ∏ k ∈ Finset.univ.erase k₀, ‖u r - rayOmega t n (b, k)‖ := by
    have hcard : (Finset.univ.erase k₀).card = n - 1 := by simp
    calc δ ^ (n - 1) = ∏ _ ∈ Finset.univ.erase k₀, δ := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ k ∈ Finset.univ.erase k₀, ‖u r - rayOmega t n (b, k)‖ :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun k hk =>
            hoth_ge r hr k (Finset.ne_of_mem_erase hk)
  have hsplit_p : ‖u r - rayOmega t n (b, k₀)‖ * ∏ k ∈ Finset.univ.erase k₀, ‖u r - rayOmega t n (b, k)‖ =
      ‖(u r) ^ n - rayDir t b‖ := by
    rw [hu_fact r, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hu2 : ‖u r - rayOmega t n (b, k₀)‖ ≤ ((B' * 2 ^ (n - 2)) / δ ^ (n - 1)) * r ^ (-2 / (n : ℝ)) := by
    rw [show ((B' * 2 ^ (n - 2)) / δ ^ (n - 1)) * r ^ (-2 / (n : ℝ)) =
        ((B' * 2 ^ (n - 2)) * r ^ (-2 / (n : ℝ))) / δ ^ (n - 1) by ring,
      le_div_iff₀ (pow_pos (half_pos hd_sep) _)]
    have h1 := mul_le_mul_of_nonneg_left hprod_oth (norm_nonneg (u r - rayOmega t n (b, k₀)))
    rw [hsplit_p] at h1
    exact h1.trans (hu_pow_rate2 r (by linarith [hR₂_bd, hr]))
  have hzr_eq : z r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k₀) =
      ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * (u r - rayOmega t n (b, k₀)) := by
    have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr_pos _).ne'
    dsimp [u]; field_simp [hrn0]
  rw [hzr_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
  have hmul_r : r ^ (1 / (n : ℝ)) * (((B' * 2 ^ (n - 2)) / δ ^ (n - 1)) * r ^ (-2 / (n : ℝ))) =
      ((B' * 2 ^ (n - 2)) / δ ^ (n - 1)) * r ^ (-1 / (n : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hr_pos]; congr 2; ring
  exact (mul_le_mul_of_nonneg_left hu2 (Real.rpow_nonneg hr_pos.le _)).trans_eq hmul_r

private structure ExtBranchData (n : ℕ) (t R₀ : ℝ) (Q : ℂ[X]) where
  z : (Bool × Fin n) → ℝ → ℂ
  cont : ∀ j, ContinuousOn (z j) (Ici R₀)
  analytic : ∀ j, AnalyticOnNhd ℝ (z j) (Ioi R₀)
  eval_eq : ∀ j, ∀ r ∈ Ici R₀, Q.eval (z j r) = rayDir t j.1 * (r : ℂ)
  hasDeriv : ∀ j, ∀ r ∈ Ioi R₀, HasDerivAt (z j) (rayDir t j.1 / Q.derivative.eval (z j r)) r
  tendsto_omega : ∀ j, Tendsto (fun r : ℝ => z j r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ))
    atTop (𝓝 (rayOmega t n j))
  norm_bd : ∀ j, ∃ Rbd ≥ R₀, ∀ r ≥ Rbd, ‖z j r‖ ≤ 2 * r ^ (1 / (n : ℝ))
  rate_zero : Q.coeff (n - 1) = 0 → ∀ j, ∃ C ≥ (0 : ℝ), ∃ Rbd ≥ R₀,
    ∀ r ≥ Rbd, ‖z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n j‖ ≤ C * r ^ (-1 / (n : ℝ))
  disjoint : ∀ j₁ j₂ : Bool × Fin n, ∀ r₁ ∈ Ici R₀, ∀ r₂ ∈ Ici R₀,
    z j₁ r₁ = z j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂
  roots_eq : ∀ b : Bool, ∀ r ∈ Ioi R₀,
    (Q - C (rayDir t b * (r : ℂ))).roots = (Finset.univ.image (fun k : Fin n => z (b, k) r)).val
  preimage_iff : ∀ b : Bool, ∀ r ∈ Ioi R₀, ∀ w : ℂ,
    Q.eval w = rayDir t b * (r : ℂ) ↔ ∃ k : Fin n, w = z (b, k) r

private noncomputable def extBranchDeriv {n : ℕ} {t R₀ : ℝ} {Q : ℂ[X]}
    (bQ : ExtBranchData n t R₀ Q) (j : Bool × Fin n) (r : ℝ) : ℂ :=
  rayDir t j.1 / Q.derivative.eval (bQ.z j r)

private lemma mkExtBranchData_for_bool (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {R₀ M_cv : ℝ} (hR₀ : 2 ≤ R₀) (hM_lt : M_cv < R₀)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv) (b : Bool) :
    ∃ z : Fin n → ℝ → ℂ,
      (∀ k, ContinuousOn (z k) (Ici R₀)) ∧
      (∀ k, AnalyticOnNhd ℝ (z k) (Ioi R₀)) ∧
      (∀ k, ∀ r ∈ Ici R₀, Q.eval (z k r) = rayDir t b * (r : ℂ)) ∧
      (∀ k, ∀ r ∈ Ioi R₀, HasDerivAt (z k) (rayDir t b / Q.derivative.eval (z k r)) r) ∧
      (∀ k, Tendsto (fun r : ℝ => z k r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)) atTop (𝓝 (rayOmega t n (b, k)))) ∧
      (∀ k, ∃ Rbd ≥ R₀, ∀ r ≥ Rbd, ‖z k r‖ ≤ 2 * r ^ (1 / (n : ℝ))) ∧
      (Q.coeff (n - 1) = 0 → ∀ k, ∃ C ≥ (0 : ℝ), ∃ Rbd ≥ R₀,
        ∀ r ≥ Rbd, ‖z k r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k)‖ ≤ C * r ^ (-1 / (n : ℝ))) ∧
      (∀ k₁ k₂, ∀ r ∈ Ici R₀, z k₁ r = z k₂ r → k₁ = k₂) := by
  have hn1 : 1 ≤ n := by omega
  have hR₀_pos : 0 < R₀ := by linarith
  let p0 : ℂ[X] := Q - C (rayDir t b * (R₀ : ℂ))
  have hp0_mon : p0.Monic := by
    have hdegC : (C (rayDir t b * (R₀ : ℂ))).degree < Q.degree := by
      rw [degree_eq_natDegree hQm.ne_zero, hQd]
      exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
    exact hQm.sub_of_left hdegC
  have hp0_deg : p0.natDegree = n := by
    simpa [p0, hQd] using (natDegree_sub_C : (Q - C (rayDir t b * (R₀ : ℂ))).natDegree = Q.natDegree)
  have hp0_nodup : p0.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro a; by_contra hgt; push Not at hgt
    have h2 : 2 ≤ p0.rootMultiplicity a := by rwa [← Polynomial.count_roots]
    have hdvd : (X - C a) ^ 2 ∣ p0 := (pow_dvd_pow (X - C a) h2).trans (pow_rootMultiplicity_dvd p0 a)
    obtain ⟨q, hq⟩ := hdvd
    have hder0 : p0.derivative.eval a = 0 := by rw [hq, derivative_mul, derivative_pow]; simp
    have hroot : p0.IsRoot a := by rw [hq]; simp
    have hev : Q.eval a = rayDir t b * (R₀ : ℂ) := by
      have h1 : p0.eval a = 0 := hroot; simp only [p0, eval_sub, eval_C] at h1; exact sub_eq_zero.mp h1
    have hderQ : Q.derivative.eval a = 0 := by simpa [p0] using hder0
    have hgtM : M_cv < ‖Q.eval a‖ := by
      rw [hev, norm_mul, norm_rayDir, one_mul, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]; exact hM_lt
    exact poly_deriv_ne_zero_of_gt hQcv hgtM hderQ
  have hp0_sp : p0.Splits := IsAlgClosed.splits p0
  have hp0_card : p0.roots.card = n := by rw [← hp0_deg]; exact hp0_sp.natDegree_eq_card_roots.symm
  let L : List ℂ := p0.roots.toList
  have hlen : L.length = n := by rw [Multiset.length_toList, hp0_card]
  let z₀ : Fin n → ℂ := fun i => L[i.cast hlen.symm]
  have hz₀_mem : ∀ i : Fin n, z₀ i ∈ p0.roots := fun i => by
    have hm : L[i.cast hlen.symm] ∈ L := List.getElem_mem _; rwa [← Multiset.mem_toList]
  have hz₀_eval : ∀ i : Fin n, Q.eval (z₀ i) = rayDir t b * (R₀ : ℂ) := fun i => by
    have hr := (mem_roots hp0_mon.ne_zero).mp (hz₀_mem i)
    simp only [IsRoot, p0, eval_sub, eval_C] at hr; exact sub_eq_zero.mp hr
  have hz₀_inj : Function.Injective z₀ := by
    intro i j hij
    have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by simpa [L, Multiset.coe_toList] using hp0_nodup)
    exact Fin.ext ((hL_nodup.getElem_inj_iff).mp hij)
  have hbr : ∀ i : Fin n, ∃ z : ℝ → ℂ, ContinuousOn z (Ici R₀) ∧ AnalyticOnNhd ℝ z (Ioi R₀) ∧
      z R₀ = z₀ i ∧ (∀ r ∈ Ici R₀, Q.eval (z r) = rayDir t b * (r : ℂ)) ∧
      (∀ r ∈ Ioi R₀, HasDerivAt z (rayDir t b / Q.derivative.eval (z r)) r) := fun i =>
    exists_ext_branch_from_root hn1 hQm hQd hM_lt hR₀_pos hQcv (norm_rayDir t b) (hz₀_eval i)
  let z_init : Fin n → ℝ → ℂ := fun i => (hbr i).choose
  have hz_init_prop : ∀ i : Fin n, ContinuousOn (z_init i) (Ici R₀) ∧
      AnalyticOnNhd ℝ (z_init i) (Ioi R₀) ∧ z_init i R₀ = z₀ i ∧
      (∀ r ∈ Ici R₀, Q.eval (z_init i r) = rayDir t b * (r : ℂ)) ∧
      (∀ r ∈ Ioi R₀, HasDerivAt (z_init i) (rayDir t b / Q.derivative.eval (z_init i r)) r) :=
    fun i => (hbr i).choose_spec
  have hinit_inj : ∀ i₁ i₂ : Fin n, ∀ r ∈ Ici R₀, z_init i₁ r = z_init i₂ r → i₁ = i₂ := by
    intro i₁ i₂ r hr heq
    have hRr : R₀ ≤ r := hr
    have hγ_cont : ContinuousOn (fun s : ℝ => rayDir t b * (s : ℂ)) (Icc R₀ r) :=
      (continuous_const.mul Complex.continuous_ofReal).continuousOn
    have hγ_gt : ∀ s ∈ Icc R₀ r, M_cv < ‖rayDir t b * (s : ℂ)‖ := fun s hs => by
      rw [norm_mul, norm_rayDir, one_mul, Complex.norm_real, Real.norm_of_nonneg (hR₀_pos.le.trans hs.1)]
      exact lt_of_lt_of_le hM_lt hs.1
    have heq2 := lift_unique_Icc_gt hQcv (right_mem_Icc.mpr hRr) hγ_cont hγ_gt
      ((hz_init_prop i₁).1.mono Icc_subset_Ici_self) ((hz_init_prop i₂).1.mono Icc_subset_Ici_self)
      (fun s hs => (hz_init_prop i₁).2.2.2.1 s hs.1) (fun s hs => (hz_init_prop i₂).2.2.2.1 s hs.1)
      heq (left_mem_Icc.mpr hRr)
    rw [(hz_init_prop i₁).2.2.1, (hz_init_prop i₂).2.2.1] at heq2
    exact hz₀_inj heq2
  have hasymp : ∀ i : Fin n, _ := fun i =>
    ext_branch_asymptotic t hn hQm hQd hR₀ b (hz_init_prop i).1 (hz_init_prop i).2.2.2.1
  let κ : Fin n → Fin n := fun i => (hasymp i).1.choose
  have hκ_tend : ∀ i : Fin n, Tendsto (fun r : ℝ => z_init i r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 (rayOmega t n (b, κ i))) := fun i => (hasymp i).1.choose_spec
  have hκ_inj : Function.Injective κ := by
    intro i j hij
    let k := κ i
    have hk_j : κ j = k := hij.symm
    obtain ⟨ε₁, hε₁, R₁, hR₁, hinj⟩ := poly_inj_near_rayOmega t hn hQm hQd b k
    have hi_ball : ∀ᶠ r in atTop,
        z_init i r ∈ Metric.ball (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k)) (ε₁ * r ^ (1 / (n : ℝ))) := by
      have hev := (hκ_tend i) (Metric.ball_mem_nhds (rayOmega t n (b, k)) hε₁)
      filter_upwards [hev, eventually_ge_atTop (max R₁ R₀)] with r hr hrR
      have hr_pos : 0 < r := by linarith [le_max_left R₁ R₀]
      have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hr
      rw [Metric.mem_ball, dist_eq_norm]
      have heqv : z_init i r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k) =
          ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
            (z_init i r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) - rayOmega t n (b, k)) := by
        have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
        field_simp [hrn0]
      rw [heqv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, mul_comm (r ^ (1 / (n : ℝ)))]
      exact mul_lt_mul_of_pos_right hr hrn_pos
    have hj_ball : ∀ᶠ r in atTop,
        z_init j r ∈ Metric.ball (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k)) (ε₁ * r ^ (1 / (n : ℝ))) := by
      have hev := (hk_j ▸ hκ_tend j) (Metric.ball_mem_nhds (rayOmega t n (b, k)) hε₁)
      filter_upwards [hev, eventually_ge_atTop (max R₁ R₀)] with r hr hrR
      have hr_pos : 0 < r := by linarith [le_max_left R₁ R₀]
      have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hr
      rw [Metric.mem_ball, dist_eq_norm]
      have heqv : z_init j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k) =
          ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
            (z_init j r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) - rayOmega t n (b, k)) := by
        have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
        field_simp [hrn0]
      rw [heqv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, mul_comm (r ^ (1 / (n : ℝ)))]
      exact mul_lt_mul_of_pos_right hr hrn_pos
    obtain ⟨r, hri, hrj, hrR⟩ := (hi_ball.and (hj_ball.and (eventually_ge_atTop (max R₁ R₀)))).exists
    have heval_eq : Q.eval (z_init i r) = Q.eval (z_init j r) := by
      rw [(hz_init_prop i).2.2.2.1 r (le_trans (le_max_right R₁ R₀) hrR),
        (hz_init_prop j).2.2.2.1 r (le_trans (le_max_right R₁ R₀) hrR)]
    have hz_eq := hinj r (le_trans (le_max_left R₁ R₀) hrR) hri hrj heval_eq
    exact hinit_inj i j r (le_trans (le_max_right R₁ R₀) hrR) hz_eq
  have hκ_bij : Function.Bijective κ := (Fintype.bijective_iff_injective_and_card κ).mpr ⟨hκ_inj, rfl⟩
  let eκ := Equiv.ofBijective κ hκ_bij
  let z : Fin n → ℝ → ℂ := fun k => z_init (eκ.symm k)
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k => (hz_init_prop (eκ.symm k)).1
  · exact fun k => (hz_init_prop (eκ.symm k)).2.1
  · exact fun k r hr => (hz_init_prop (eκ.symm k)).2.2.2.1 r hr
  · exact fun k r hr => (hz_init_prop (eκ.symm k)).2.2.2.2 r hr
  · intro k; have hk : κ (eκ.symm k) = k := eκ.apply_symm_apply k; simpa [z, hk] using hκ_tend (eκ.symm k)
  · intro k; obtain ⟨Rbd, hRbd, hbd⟩ := (hasymp (eκ.symm k)).2.1; exact ⟨Rbd, hRbd, hbd⟩
  · intro hQc k
    obtain ⟨k', C, hC, Rbd, hRbd, hrate⟩ := (hasymp (eκ.symm k)).2.2 hQc
    have hk_eq : k' = k := by
      have h1 : Tendsto (fun r : ℝ => z k r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)) atTop
          (𝓝 (rayOmega t n (b, k))) := by
        have hk : κ (eκ.symm k) = k := eκ.apply_symm_apply k; simpa [z, hk] using hκ_tend (eκ.symm k)
      have h2 : Tendsto (fun r : ℝ => z k r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)) atTop
          (𝓝 (rayOmega t n (b, k'))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hlim0 : Tendsto (fun r : ℝ => C * r ^ (-1 / (n : ℝ))) atTop (𝓝 0) := by
          have hpow0 := tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (n : ℝ))
          have heq : (fun r : ℝ => C * r ^ (-1 / (n : ℝ))) = fun r => C * r ^ (-(1 / (n : ℝ))) := by
            ext r; congr 2; ring
          rw [heq]; simpa [mul_zero] using hpow0.const_mul C
        obtain ⟨R₃, hR₃⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
        refine ⟨max Rbd R₃, fun r hr => ?_⟩
        have hrRbd : Rbd ≤ r := le_trans (le_max_left _ _) hr
        have hrR₃ : R₃ ≤ r := le_trans (le_max_right _ _) hr
        have hr_pos : 0 < r := by linarith [hR₀, hRbd, hrRbd]
        have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
        rw [dist_eq_norm]
        have hdiv_eq : z k r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) - rayOmega t n (b, k') =
            (z k r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n (b, k')) /
              ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) := by
          have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
          field_simp [hrn0]
        rw [hdiv_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le]
        have h1_le : C * r ^ (-1 / (n : ℝ)) / r ^ (1 / (n : ℝ)) ≤ C * r ^ (-1 / (n : ℝ)) :=
          div_le_self (mul_nonneg hC (Real.rpow_nonneg hr_pos.le _))
            (Real.one_le_rpow (by linarith [hR₀, hRbd, hrRbd]) (by positivity))
        have h2_lt := hR₃ r hrR₃
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg hr_pos.le _))] at h2_lt
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hrate r hrRbd) hrn_pos.le) (lt_of_le_of_lt h1_le h2_lt)
      exact rayOmega_inj t hn1 b (tendsto_nhds_unique h2 h1)
    subst hk_eq; exact ⟨C, hC, Rbd, hRbd, hrate⟩
  · intro k₁ k₂ r hr heq; exact eκ.symm.injective (hinit_inj (eκ.symm k₁) (eκ.symm k₂) r hr heq)

private noncomputable def mkExtBranchData (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {R₀ M_cv : ℝ} (hR₀ : 2 ≤ R₀) (hM_lt : M_cv < R₀)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv) : ExtBranchData n t R₀ Q := by
  classical
  have hR₀_pos : 0 < R₀ := by linarith
  let zf : Fin n → ℝ → ℂ := (mkExtBranchData_for_bool t hn hQm hQd hR₀ hM_lt hQcv false).choose
  have hfp := (mkExtBranchData_for_bool t hn hQm hQd hR₀ hM_lt hQcv false).choose_spec
  let zt : Fin n → ℝ → ℂ := (mkExtBranchData_for_bool t hn hQm hQd hR₀ hM_lt hQcv true).choose
  have htp := (mkExtBranchData_for_bool t hn hQm hQd hR₀ hM_lt hQcv true).choose_spec
  let z : (Bool × Fin n) → ℝ → ℂ := fun j => if j.1 then zt j.2 else zf j.2
  have hz_disj : ∀ j₁ j₂ : Bool × Fin n, ∀ r₁ ∈ Ici R₀, ∀ r₂ ∈ Ici R₀,
      z j₁ r₁ = z j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂ := by
    intro j₁ j₂ r₁ hr₁ r₂ hr₂ heq
    have hev1 : Q.eval (z j₁ r₁) = rayDir t j₁.1 * (r₁ : ℂ) := by
      cases hb : j₁.1
      · dsimp [z]; rw [hb, if_neg Bool.false_ne_true]; exact hfp.2.2.1 j₁.2 r₁ hr₁
      · dsimp [z]; rw [hb, if_pos rfl]; exact htp.2.2.1 j₁.2 r₁ hr₁
    have hev2 : Q.eval (z j₂ r₂) = rayDir t j₂.1 * (r₂ : ℂ) := by
      cases hb : j₂.1
      · dsimp [z]; rw [hb, if_neg Bool.false_ne_true]; exact hfp.2.2.1 j₂.2 r₂ hr₂
      · dsimp [z]; rw [hb, if_pos rfl]; exact htp.2.2.1 j₂.2 r₂ hr₂
    have heq_ray : rayDir t j₁.1 * (r₁ : ℂ) = rayDir t j₂.1 * (r₂ : ℂ) := by
      rw [← hev1, heq, hev2]
    conv_lhs at heq_ray => rw [rayDir_eq_false_mul]
    conv_rhs at heq_ray => rw [rayDir_eq_false_mul]
    have hre : arm_σ j₁.1 * r₁ = arm_σ j₂.1 * r₂ := rayDir_false_inj t heq_ray
    have hb_eq : j₁.1 = j₂.1 := by
      cases h1 : j₁.1 <;> cases h2 : j₂.1
      · rfl
      · simp [arm_σ, h1, h2] at hre; linarith [mem_Ici.mp hr₁, mem_Ici.mp hr₂]
      · simp [arm_σ, h1, h2] at hre; linarith [mem_Ici.mp hr₁, mem_Ici.mp hr₂]
      · rfl
    have hr_eq : r₁ = r₂ := by
      rw [hb_eq] at hre
      cases h2 : j₂.1 <;> simp [arm_σ, h2] at hre <;> linarith
    subst hr_eq
    have hk_eq : j₁.2 = j₂.2 := by
      cases h1 : j₁.1
      · have h2 : j₂.1 = false := by rw [← hb_eq, h1]
        simp only [z, h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
        exact hfp.2.2.2.2.2.2.2 j₁.2 j₂.2 r₁ hr₁ heq
      · have h2 : j₂.1 = true := by rw [← hb_eq, h1]
        simp only [z, h1, h2, ↓reduceIte] at heq
        exact htp.2.2.2.2.2.2.2 j₁.2 j₂.2 r₁ hr₁ heq
    exact ⟨Prod.ext hb_eq hk_eq, rfl⟩
  have hroots : ∀ b : Bool, ∀ r ∈ Ioi R₀,
      (Q - C (rayDir t b * (r : ℂ))).roots = (Finset.univ.image (fun k : Fin n => z (b, k) r)).val := by
    intro b r hr
    let p : ℂ[X] := Q - C (rayDir t b * (r : ℂ))
    have hp_mon : p.Monic := by
      have hdegC : (C (rayDir t b * (r : ℂ))).degree < Q.degree := by
        rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]
        exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
      exact hQm.sub_of_left hdegC
    have hp_deg : p.natDegree = n := by
      simpa [p, hQd] using (natDegree_sub_C : (Q - C (rayDir t b * (r : ℂ))).natDegree = Q.natDegree)
    have hp_sp : p.Splits := IsAlgClosed.splits p
    have hp_card : p.roots.card = n := by rw [← hp_deg]; exact hp_sp.natDegree_eq_card_roots.symm
    let S : Finset ℂ := Finset.univ.image (fun k : Fin n => z (b, k) r)
    have hr_ici : r ∈ Ici R₀ := mem_Ici.mpr (mem_Ioi.mp hr).le
    have hS_inj : Function.Injective (fun k : Fin n => z (b, k) r) := fun k₁ k₂ h =>
      ((hz_disj (b, k₁) (b, k₂) r hr_ici r hr_ici h).1 |> congr_arg Prod.snd)
    have hS_card : S.card = n := by dsimp [S]; rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
    have hS_sub : S.val ≤ p.roots := by
      rw [Multiset.le_iff_count]; intro w
      by_cases hw : w ∈ S
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw; obtain ⟨k, rfl⟩ := hw
        have hw_root : p.IsRoot (z (b, k) r) := by
          simp only [IsRoot, p, eval_sub, eval_C]
          have hev : Q.eval (z (b, k) r) = rayDir t b * (r : ℂ) := by
            dsimp [z]; cases b <;> [exact hfp.2.2.1 k r hr_ici; exact htp.2.2.1 k r hr_ici]
          rw [hev, sub_self]
        have hw_mem : z (b, k) r ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hw_root
        have hcnt1 : S.val.count (z (b, k) r) = 1 := Multiset.count_eq_one_of_mem S.nodup (by simp [S])
        have hcnt2 : 1 ≤ p.roots.count (z (b, k) r) := Multiset.count_pos.mpr hw_mem
        omega
      · have hcnt0 : S.val.count w = 0 := Multiset.count_eq_zero.mpr hw; omega
    symm; exact Multiset.eq_of_le_of_card_le hS_sub (by rw [hp_card]; exact hS_card.ge)
  refine
    { z := z
      cont := fun ⟨b, k⟩ => by dsimp [z]; cases b <;> [exact hfp.1 k; exact htp.1 k]
      analytic := fun ⟨b, k⟩ => by dsimp [z]; cases b <;> [exact hfp.2.1 k; exact htp.2.1 k]
      eval_eq := fun ⟨b, k⟩ r hr => by dsimp [z]; cases b <;> [exact hfp.2.2.1 k r hr; exact htp.2.2.1 k r hr]
      hasDeriv := fun ⟨b, k⟩ r hr => by dsimp [z]; cases b <;> [exact hfp.2.2.2.1 k r hr; exact htp.2.2.2.1 k r hr]
      tendsto_omega := fun ⟨b, k⟩ => by dsimp [z]; cases b <;> [exact hfp.2.2.2.2.1 k; exact htp.2.2.2.2.1 k]
      norm_bd := fun ⟨b, k⟩ => by dsimp [z]; cases b <;> [exact hfp.2.2.2.2.2.1 k; exact htp.2.2.2.2.2.1 k]
      rate_zero := fun hQc ⟨b, k⟩ => by dsimp [z]; cases b <;> [exact hfp.2.2.2.2.2.2.1 hQc k; exact htp.2.2.2.2.2.2.1 hQc k]
      disjoint := hz_disj
      roots_eq := hroots
      preimage_iff := fun b r hr w => by
        let p : ℂ[X] := Q - C (rayDir t b * (r : ℂ))
        have hp_mon : p.Monic := by
          have hdegC : (C (rayDir t b * (r : ℂ))).degree < Q.degree := by
            rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]
            exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
          exact hQm.sub_of_left hdegC
        have hr_mem : Q.eval w = rayDir t b * (r : ℂ) ↔ w ∈ p.roots := by
          rw [mem_roots hp_mon.ne_zero]; simp [IsRoot, p, sub_eq_zero]
        rw [hr_mem, hroots b r hr]
        simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]
        exact exists_congr fun _ => eq_comm }

private noncomputable def mkExtBranchData_X_pow (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {R₀ : ℝ} (hR₀ : 2 ≤ R₀) :
    ExtBranchData n t R₀ (X ^ n) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let z : (Bool × Fin n) → ℝ → ℂ := fun j r => ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n j
  have hz_eval : ∀ j, ∀ r ∈ Ici R₀, (X ^ n : ℂ[X]).eval (z j r) = rayDir t j.1 * (r : ℂ) := by
    intro j r hr
    have hr_pos : 0 < r := by linarith [mem_Ici.mp hr]
    dsimp [z]
    rw [eval_pow, eval_X, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one, rayOmega_pow t hn1]
    ring
  have hz_disj : ∀ j₁ j₂ : Bool × Fin n, ∀ r₁ ∈ Ici R₀, ∀ r₂ ∈ Ici R₀,
      z j₁ r₁ = z j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂ := by
    intro j₁ j₂ r₁ hr₁ r₂ hr₂ heq
    have hr₁_pos : 0 < r₁ := by linarith [mem_Ici.mp hr₁]
    have hr₂_pos : 0 < r₂ := by linarith [mem_Ici.mp hr₂]
    have hnorm : r₁ ^ (1 / (n : ℝ)) = r₂ ^ (1 / (n : ℝ)) := by
      have h := congr_arg norm heq
      dsimp [z] at h
      simpa [norm_mul, norm_rayOmega, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr₁_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hr₂_pos.le _)] using h
    have hr_eq : r₁ = r₂ := by
      have hpow := congr_arg (· ^ n) hnorm
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hr₁_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hr₂_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
    subst hr_eq
    have hrn0 : ((r₁ ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr₁_pos _).ne'
    have homega : rayOmega t n j₁ = rayOmega t n j₂ := mul_left_cancel₀ hrn0 heq
    have hb_eq : j₁.1 = j₂.1 := by
      have hpow := congr_arg (· ^ n) homega
      rw [rayOmega_pow t hn1, rayOmega_pow t hn1] at hpow
      rcases Bool.eq_false_or_eq_true j₁.1 with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true j₂.1 with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at hpow; exfalso
        have := mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) hpow
        simp [arm_σ] at this; norm_num at this
      · rw [h1, h2] at hpow; exfalso
        have := mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) hpow
        simp [arm_σ] at this; norm_num at this
      · rw [h1, h2]
    have hk_eq : j₁.2 = j₂.2 := by
      have hj1 : j₁ = (j₁.1, j₁.2) := Prod.mk.eta.symm
      have hj2 : j₂ = (j₁.1, j₂.2) := Prod.ext hb_eq.symm rfl
      rw [hj1, hj2] at homega
      exact rayOmega_inj t hn1 j₁.1 homega
    exact ⟨Prod.ext hb_eq hk_eq, rfl⟩
  have hroots : ∀ b : Bool, ∀ r ∈ Ioi R₀,
      ((X ^ n : ℂ[X]) - C (rayDir t b * (r : ℂ))).roots =
        (Finset.univ.image (fun k : Fin n => z (b, k) r)).val := by
    intro b r hr
    let p : ℂ[X] := (X ^ n : ℂ[X]) - C (rayDir t b * (r : ℂ))
    have hp_mon : p.Monic := monic_X_pow_sub_C _ (by omega)
    have hp_deg : p.natDegree = n := natDegree_X_pow_sub_C
    have hp_sp : p.Splits := IsAlgClosed.splits p
    have hp_card : p.roots.card = n := by rw [← hp_deg]; exact hp_sp.natDegree_eq_card_roots.symm
    let S : Finset ℂ := Finset.univ.image (fun k : Fin n => z (b, k) r)
    have hr_ici : r ∈ Ici R₀ := mem_Ici.mpr (mem_Ioi.mp hr).le
    have hS_inj : Function.Injective (fun k : Fin n => z (b, k) r) := fun k₁ k₂ h =>
      ((hz_disj (b, k₁) (b, k₂) r hr_ici r hr_ici h).1 |> congr_arg Prod.snd)
    have hS_card : S.card = n := by dsimp [S]; rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
    have hS_sub : S.val ≤ p.roots := by
      rw [Multiset.le_iff_count]; intro w
      by_cases hw : w ∈ S
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw; obtain ⟨k, rfl⟩ := hw
        have hw_root : p.IsRoot (z (b, k) r) := by
          simp only [IsRoot, p, eval_sub, eval_C]; rw [hz_eval (b, k) r hr_ici, sub_self]
        have hw_mem : z (b, k) r ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hw_root
        have hcnt1 : S.val.count (z (b, k) r) = 1 := Multiset.count_eq_one_of_mem S.nodup (by simp [S])
        have hcnt2 : 1 ≤ p.roots.count (z (b, k) r) := Multiset.count_pos.mpr hw_mem
        omega
      · have hcnt0 : S.val.count w = 0 := Multiset.count_eq_zero.mpr hw; omega
    symm; exact Multiset.eq_of_le_of_card_le hS_sub (by rw [hp_card]; exact hS_card.ge)
  refine
    { z := z
      cont := fun j => by
        refine (Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)).mul continuousOn_const
        exact continuousOn_id.rpow_const fun r hr => Or.inl (by linarith [mem_Ici.mp hr] : r ≠ 0)
      analytic := fun j r hr => by
        have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
        have ha_rpow : AnalyticAt ℝ (fun x : ℝ => x ^ (1 / (n : ℝ))) r :=
          ((analyticAt_log hr_pos).mul analyticAt_const).rexp'.congr
            (Filter.Eventually.mono (Ioi_mem_nhds hr_pos) fun x hx => (Real.rpow_def_of_pos hx (1 / (n : ℝ))).symm)
        exact ((Complex.ofRealCLM.analyticAt _).comp ha_rpow).mul analyticAt_const
      eval_eq := hz_eval
      hasDeriv := fun j r hr => by
        have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
        have hd_rpow : HasDerivAt (fun x : ℝ => x ^ (1 / (n : ℝ)))
            ((1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1)) r := by
          simpa [one_mul] using (hasDerivAt_id r).rpow_const (Or.inl hr_pos.ne')
        have hd_c : HasDerivAt (z j) (((((1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ)) * rayOmega t n j) r :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd_rpow).mul_const _
        refine hd_c.congr_deriv ?_
        have hpow_m : (r ^ (1 / (n : ℝ))) ^ (n - 1) = r ^ (1 - 1 / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_pos.ne']
        have homega_ne : rayOmega t n j ≠ 0 := by
          intro h0; have := norm_rayOmega t n j; rw [h0, norm_zero] at this; norm_num at this
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdiv_rpow : (r ^ (1 / (n : ℝ) - 1) : ℝ) = (r ^ (1 - 1 / (n : ℝ)))⁻¹ := by
          rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
        dsimp [z]
        rw [Polynomial.derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, mul_pow,
          ← Complex.ofReal_pow, hpow_m, ← rayOmega_pow t hn1 j]
        have hpow_n : (rayOmega t n j) ^ n = (rayOmega t n j) ^ (n - 1) * rayOmega t n j := by
          rw [← pow_succ, Nat.sub_add_cancel hn1]
        rw [hpow_n, hdiv_rpow, Complex.ofReal_mul, Complex.ofReal_inv]
        push_cast
        field_simp [hn_ne, pow_ne_zero (n - 1) homega_ne,
          (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr_pos _).ne')]
      tendsto_omega := fun j => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by linarith) _).ne'
        dsimp [z]; field_simp [hrn0]
      norm_bd := fun j => ⟨R₀, le_rfl, fun r hr => by
        have hr_pos : 0 < r := by linarith
        dsimp [z]
        rw [norm_mul, norm_rayOmega, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
        linarith [Real.rpow_nonneg hr_pos.le (1 / (n : ℝ))]⟩
      rate_zero := fun _ j => ⟨0, le_rfl, R₀, le_rfl, fun r hr => by simp [z]⟩
      disjoint := hz_disj
      roots_eq := hroots
      preimage_iff := fun b r hr w => by
        let p : ℂ[X] := (X ^ n : ℂ[X]) - C (rayDir t b * (r : ℂ))
        have hp_mon : p.Monic := monic_X_pow_sub_C _ (by omega)
        have hr_mem : (X ^ n : ℂ[X]).eval w = rayDir t b * (r : ℂ) ↔ w ∈ p.roots := by
          rw [mem_roots hp_mon.ne_zero]; simp [IsRoot, p, sub_eq_zero]
        rw [hr_mem, hroots b r hr]
        simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]
        exact exists_congr fun _ => eq_comm }

private lemma extBranch_deriv_ne_zero {n : ℕ} {t R₀ M_cv : ℝ} {Q : ℂ[X]} (bQ : ExtBranchData n t R₀ Q)
    (hM_lt : M_cv < R₀) (hR₀_pos : 0 < R₀)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv)
    (j : Bool × Fin n) {r : ℝ} (hr : r ∈ Ioi R₀) : Q.derivative.eval (bQ.z j r) ≠ 0 := by
  apply poly_deriv_ne_zero_of_gt hQcv
  have hr_ici : r ∈ Ici R₀ := mem_Ici.mpr (mem_Ioi.mp hr).le
  rw [bQ.eval_eq j r hr_ici, norm_mul, norm_rayDir, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_trans hR₀_pos.le (mem_Ioi.mp hr).le)]
  exact lt_trans hM_lt hr

private lemma extBranch_deriv_asymptotic (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {R₀ : ℝ} (hR₀ : 2 ≤ R₀)
    (bQ : ExtBranchData n t R₀ Q) (j : Bool × Fin n) :
    Tendsto (fun r : ℝ => (n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bQ j r)
      atTop (𝓝 (rayOmega t n j)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let B' : ℝ := ∑ m ∈ Finset.range (n - 1), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖
  have hQ_deriv_split : ∀ w : ℂ, Q.derivative.eval w = (n : ℂ) * w ^ (n - 1) +
      ∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
    intro w
    have hdeg_d : Q.derivative.natDegree = n - 1 := by
      rw [Polynomial.natDegree_derivative, hQd]
    have hlead_d : Q.derivative.coeff (n - 1) = (n : ℂ) := by
      rw [coeff_derivative, show (n - 1) + 1 = n by omega,
        show Q.coeff n = 1 from hQd ▸ hQm.coeff_natDegree, one_mul]
      exact_mod_cast (by omega : (n - 1) + 1 = n)
    rw [eval_eq_sum_range, hdeg_d, Finset.sum_range_succ, hlead_d]
    have hsum : ∑ m ∈ Finset.range (n - 1), Q.derivative.coeff m * w ^ m =
        ∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
      apply Finset.sum_congr rfl; intro m _; rw [coeff_derivative]; push_cast; ring
    rw [hsum, add_comm]
  obtain ⟨Rbd, hRbd, hz_bd⟩ := bQ.norm_bd j
  have hder_ratio : Tendsto (fun r : ℝ =>
      Q.derivative.eval (bQ.z j r) / ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1)))
      atTop (𝓝 ((rayOmega t n j) ^ (n - 1))) := by
    let u : ℝ → ℂ := fun r => bQ.z j r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)
    have hmain : Tendsto (fun r : ℝ => (u r) ^ (n - 1)) atTop (𝓝 ((rayOmega t n j) ^ (n - 1))) :=
      (bQ.tendsto_omega j).pow (n - 1)
    have hrem_tend : Tendsto (fun r : ℝ =>
        (∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m) /
          ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle_rem : ∀ᶠ r in atTop,
          ‖(∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m) /
            ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1))‖ ≤
            (B' * 2 ^ (n - 2) / (n : ℝ)) * r ^ (-1 / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop Rbd] with r hr
        have hr_pos : 0 < r := by linarith
        have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
        have hrn1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
        rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le]
        have hnum : ‖∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m‖ ≤
            B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
          calc ‖∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m‖
              ≤ ∑ m ∈ Finset.range (n - 1), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖ * ‖bQ.z j r‖ ^ m := by
                refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
                simp only [norm_mul, norm_pow]; rw [Complex.norm_natCast]; push_cast; rfl
            _ ≤ ∑ m ∈ Finset.range (n - 1), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖ * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
                refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact (pow_le_pow_left₀ (norm_nonneg _) (hz_bd r hr) m).trans
                  (pow_le_pow_right₀ (by linarith [hrn1]) (by rw [Finset.mem_range] at hm; omega))
            _ = B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by rw [← Finset.sum_mul]
        have hpow_div : (r ^ (1 / (n : ℝ))) ^ (n - 2) / (r ^ (1 / (n : ℝ))) ^ (n - 1) = r ^ (-1 / (n : ℝ)) := by
          have h1 : (r ^ (1 / (n : ℝ))) ^ (n - 1) = (r ^ (1 / (n : ℝ))) ^ (n - 2) * r ^ (1 / (n : ℝ)) := by
            conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
          rw [h1, div_mul_eq_div_div, div_self (pow_ne_zero _ hrn_pos.ne'), one_div, ← Real.rpow_neg hr_pos.le]
          congr 1; ring
        calc ‖∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m‖ /
              ((n : ℝ) * (r ^ (1 / (n : ℝ))) ^ (n - 1))
            ≤ (B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2)) / ((n : ℝ) * (r ^ (1 / (n : ℝ))) ^ (n - 1)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (B' * 2 ^ (n - 2) / (n : ℝ)) *
                ((r ^ (1 / (n : ℝ))) ^ (n - 2) / (r ^ (1 / (n : ℝ))) ^ (n - 1)) := by rw [mul_pow]; ring
          _ = (B' * 2 ^ (n - 2) / (n : ℝ)) * r ^ (-1 / (n : ℝ)) := by rw [hpow_div]
      have h0 : Tendsto (fun r : ℝ => (B' * 2 ^ (n - 2) / (n : ℝ)) * r ^ (-1 / (n : ℝ))) atTop (𝓝 0) := by
        have hpow0 := tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (n : ℝ))
        have heq : (fun r : ℝ => (B' * 2 ^ (n - 2) / (n : ℝ)) * r ^ (-1 / (n : ℝ))) =
            fun r => (B' * 2 ^ (n - 2) / (n : ℝ)) * r ^ (-(1 / (n : ℝ))) := by ext r; congr 2; ring
        rw [heq]; simpa [mul_zero] using hpow0.const_mul (B' * 2 ^ (n - 2) / (n : ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => norm_nonneg _) hle_rem
    have hsplit_eq : ∀ᶠ r in atTop,
        Q.derivative.eval (bQ.z j r) / ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1)) =
          (u r) ^ (n - 1) +
            (∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m) /
              ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1)) := by
      filter_upwards [eventually_ge_atTop Rbd] with r hr
      have hr_pos : 0 < r := by linarith
      have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr_pos _).ne'
      rw [hQ_deriv_split, add_div]; congr 1; dsimp [u]; rw [div_pow]
      field_simp [hn_ne, pow_ne_zero (n - 1) hrn0]
    simpa using (hmain.add hrem_tend).congr' (hsplit_eq.mono fun _ h => h.symm)
  have hinv_tend : Tendsto (fun r : ℝ =>
      rayDir t j.1 / (Q.derivative.eval (bQ.z j r) /
        ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1))))
      atTop (𝓝 (rayDir t j.1 / (rayOmega t n j) ^ (n - 1))) := by
    refine tendsto_const_nhds.div hder_ratio ?_
    exact pow_ne_zero _ fun h => by
      have hn1_norm := norm_rayOmega t n j; rw [h, norm_zero] at hn1_norm; norm_num at hn1_norm
  have hlim_eq : rayDir t j.1 / (rayOmega t n j) ^ (n - 1) = rayOmega t n j := by
    rw [← rayOmega_pow t hn1 j]
    have hne : rayOmega t n j ≠ 0 := fun h => by
      have hn1_norm := norm_rayOmega t n j; rw [h, norm_zero] at hn1_norm; norm_num at hn1_norm
    have hpow_n : (rayOmega t n j) ^ n = (rayOmega t n j) ^ (n - 1) * rayOmega t n j := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    rw [hpow_n]; field_simp [pow_ne_zero (n - 1) hne]
  rw [hlim_eq] at hinv_tend
  refine hinv_tend.congr' ?_
  filter_upwards [eventually_ge_atTop R₀] with r hr
  have hr_pos : 0 < r := by linarith
  have hpow_r : (r ^ (1 / (n : ℝ))) ^ (n - 1) = r ^ (1 - 1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1
    rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_pos.ne']
  dsimp [extBranchDeriv]; rw [← Complex.ofReal_pow, hpow_r, div_div_eq_mul_div, mul_div_assoc', mul_comm (rayDir t j.1)]

private lemma extBranch_diff_tendsto_zero (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {G F : ℂ[X]}
    (hGc : G.coeff (n - 1) = 0) (hFc : F.coeff (n - 1) = 0) {R₀ : ℝ} (hR₀ : 2 ≤ R₀)
    (bG : ExtBranchData n t R₀ G) (bF : ExtBranchData n t R₀ F) (j : Bool × Fin n) :
    (∃ C ≥ (0 : ℝ), ∃ Rbd ≥ R₀, ∀ r ≥ Rbd, ‖bG.z j r - bF.z j r‖ ≤ C * r ^ (-1 / (n : ℝ))) ∧
      Tendsto (fun r : ℝ => bG.z j r - bF.z j r) atTop (𝓝 0) := by
  obtain ⟨CG, hCG, RG, hRG, hrateG⟩ := bG.rate_zero hGc j
  obtain ⟨CF, hCF, RF, hRF, hrateF⟩ := bF.rate_zero hFc j
  let Rbd := max R₀ (max RG RF)
  have hrate : ∀ r ≥ Rbd, ‖bG.z j r - bF.z j r‖ ≤ (CG + CF) * r ^ (-1 / (n : ℝ)) := by
    intro r hr
    have h1 := hrateG r (le_trans (le_trans (le_max_left _ _) (le_max_right R₀ _)) hr)
    have h2 := hrateF r (le_trans (le_trans (le_max_right _ _) (le_max_right R₀ _)) hr)
    calc ‖bG.z j r - bF.z j r‖
        = ‖(bG.z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n j) -
            (bF.z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n j)‖ := by ring_nf
      _ ≤ ‖bG.z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n j‖ +
            ‖bF.z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * rayOmega t n j‖ := norm_sub_le _ _
      _ ≤ CG * r ^ (-1 / (n : ℝ)) + CF * r ^ (-1 / (n : ℝ)) := add_le_add h1 h2
      _ = (CG + CF) * r ^ (-1 / (n : ℝ)) := by ring
  refine ⟨⟨CG + CF, add_nonneg hCG hCF, Rbd, le_max_left _ _, hrate⟩, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim0 : Tendsto (fun r : ℝ => (CG + CF) * r ^ (-1 / (n : ℝ))) atTop (𝓝 0) := by
    have hpow0 := tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (n : ℝ))
    have heq : (fun r : ℝ => (CG + CF) * r ^ (-1 / (n : ℝ))) = fun r => (CG + CF) * r ^ (-(1 / (n : ℝ))) := by
      ext r; congr 2; ring
    rw [heq]; simpa [mul_zero] using hpow0.const_mul (CG + CF)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop Rbd] with r hr; exact hrate r hr

private lemma extBranch_deriv_diff_bound (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {G F : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n) (hGc : G.coeff (n - 1) = 0)
    {R₀ M_cvG M_cvF : ℝ} (hR₀ : 2 ≤ R₀) (hMG : M_cvG < R₀) (hMF : M_cvF < R₀)
    (hGcv : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ M_cvG)
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ M_cvF)
    (bG : ExtBranchData n t R₀ G) (bF : ExtBranchData n t R₀ F) (j : Bool × Fin n) :
    ∃ C ≥ (0 : ℝ), ∀ r ∈ Ioi R₀,
      ‖extBranchDeriv bG j r - extBranchDeriv bF j r‖ ≤ C * r ^ (-1 - 1 / (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hR₀_pos : 0 < R₀ := by linarith
  obtain ⟨Cd, hCd, Rd, hRd, hdiff_rate⟩ := (extBranch_diff_tendsto_zero t hn hGc hFc hR₀ bG bF j).1
  obtain ⟨RG, hRG, hbdG⟩ := bG.norm_bd j
  obtain ⟨RF, hRF, hbdF⟩ := bF.norm_bd j
  have hasympG : ∀ᶠ r in atTop,
      ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bG j r - rayOmega t n j‖ < 1 / 2 :=
    ((extBranch_deriv_asymptotic t hn hGm hGd hR₀ bG j).eventually
      (Metric.ball_mem_nhds (rayOmega t n j) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun r hr => by simpa [Metric.mem_ball, dist_eq_norm] using hr
  have hasympF : ∀ᶠ r in atTop,
      ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bF j r - rayOmega t n j‖ < 1 / 2 :=
    ((extBranch_deriv_asymptotic t hn hFm hFd hR₀ bF j).eventually
      (Metric.ball_mem_nhds (rayOmega t n j) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun r hr => by simpa [Metric.mem_ball, dist_eq_norm] using hr
  obtain ⟨Ra, hRa⟩ := eventually_atTop.mp (hasympG.and hasympF)
  let R₁ : ℝ := max (max (R₀ + 1) Rd) (max (max RG RF) Ra)
  have hQ_deriv_split : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
      ∀ w : ℂ, Q.derivative.eval w = (n : ℂ) * w ^ (n - 1) +
        ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
    intro Q hQm hQd hQc w
    have hdeg_d : Q.derivative.natDegree = n - 1 := by
      rw [Polynomial.natDegree_derivative, hQd]
    have hlead_d : Q.derivative.coeff (n - 1) = (n : ℂ) := by
      rw [coeff_derivative, show (n - 1) + 1 = n by omega,
        show Q.coeff n = 1 from hQd ▸ hQm.coeff_natDegree, one_mul]
      exact_mod_cast (by omega : (n - 1) + 1 = n)
    have hn1_eq : n - 1 = (n - 2) + 1 := by omega
    rw [eval_eq_sum_range, hdeg_d, Finset.sum_range_succ, hlead_d, hn1_eq, Finset.sum_range_succ]
    have htop0 : Q.derivative.coeff (n - 2) = 0 := by
      rw [coeff_derivative, show (n - 2) + 1 = n - 1 by omega, hQc, zero_mul]
    rw [htop0, zero_mul, add_zero]
    have hsum : ∑ m ∈ Finset.range (n - 2), Q.derivative.coeff m * w ^ m =
        ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
      apply Finset.sum_congr rfl; intro m _; rw [coeff_derivative]; push_cast; ring
    rw [hsum, add_comm]
  let BG' : ℝ := ∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖G.coeff (m + 1)‖
  let BF' : ℝ := ∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖F.coeff (m + 1)‖
  let C_asymp : ℝ := (9 / 4 : ℝ) / (n : ℝ) ^ 2 *
    ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd + (BG' + BF') * 2 ^ (n - 3))
  have hC_asymp : 0 ≤ C_asymp := by
    have : 0 ≤ BG' := Finset.sum_nonneg fun _ _ => by positivity
    have : 0 ≤ BF' := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hbound_tail : ∀ r ≥ R₁,
      ‖extBranchDeriv bG j r - extBranchDeriv bF j r‖ ≤ C_asymp * r ^ (-1 - 1 / (n : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := by linarith [le_max_left (R₀ + 1) Rd, le_max_left (max (R₀ + 1) Rd) (max (max RG RF) Ra)]
    have hRa_r := hRa r (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr)
    have hG_norm_lt : ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bG j r‖ < 3 / 2 := by
      have h1 := norm_le_norm_sub_add
        ((n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bG j r) (rayOmega t n j)
      rw [norm_rayOmega] at h1; linarith [hRa_r.1]
    have hF_norm_lt : ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bF j r‖ < 3 / 2 := by
      have h1 := norm_le_norm_sub_add
        ((n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bF j r) (rayOmega t n j)
      rw [norm_rayOmega] at h1; linarith [hRa_r.2]
    have hG_inv_bd : ‖G.derivative.eval (bG.z j r)‖⁻¹ ≤ (3 / 2 : ℝ) / ((n : ℝ) * r ^ (1 - 1 / (n : ℝ))) := by
      have h1 : ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bG j r‖ =
          (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) * ‖G.derivative.eval (bG.z j r)‖⁻¹ := by
        dsimp [extBranchDeriv]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), norm_rayDir, one_div]; ring
      rw [h1, mul_comm] at hG_norm_lt
      exact (le_div_iff₀ (by positivity)).mpr hG_norm_lt.le
    have hF_inv_bd : ‖F.derivative.eval (bF.z j r)‖⁻¹ ≤ (3 / 2 : ℝ) / ((n : ℝ) * r ^ (1 - 1 / (n : ℝ))) := by
      have h1 : ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * extBranchDeriv bF j r‖ =
          (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) * ‖F.derivative.eval (bF.z j r)‖⁻¹ := by
        dsimp [extBranchDeriv]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), norm_rayDir, one_div]; ring
      rw [h1, mul_comm] at hF_norm_lt
      exact (le_div_iff₀ (by positivity)).mpr hF_norm_lt.le
    have htel : ∀ (m : ℕ) (a b : ℂ), a ^ m - b ^ m = (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) := by
      intro m a b
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]; simp only [Nat.succ_sub_one]
        have h1 : (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - i) =
            b * ((a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi; rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ]; ring
        rw [mul_add, h1, ← ih, show m - m = 0 by omega, pow_zero, mul_one, pow_succ, pow_succ]; ring
    have hzG := hbdG r (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hr)
    have hzF := hbdF r (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hr)
    have hzd := hdiff_rate r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
    have hmain_num : ‖(n : ℂ) * (bF.z j r) ^ (n - 1) - (n : ℂ) * (bG.z j r) ^ (n - 1)‖ ≤
        ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd) * r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
      rw [← mul_sub, norm_mul, Complex.norm_natCast, htel (n - 1) (bF.z j r) (bG.z j r), norm_mul]
      have hsum_bd : ‖∑ i ∈ Finset.range (n - 1), (bF.z j r) ^ i * (bG.z j r) ^ (n - 1 - 1 - i)‖ ≤
          (n - 1 : ℕ) * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
        calc ‖∑ i ∈ Finset.range (n - 1), (bF.z j r) ^ i * (bG.z j r) ^ (n - 1 - 1 - i)‖
            ≤ ∑ i ∈ Finset.range (n - 1), ‖bF.z j r‖ ^ i * ‖bG.z j r‖ ^ (n - 1 - 1 - i) := by
              refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_); simp [norm_mul, norm_pow]
          _ ≤ ∑ _ ∈ Finset.range (n - 1), (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
              refine Finset.sum_le_sum fun i hi => ?_; rw [Finset.mem_range] at hi
              calc ‖bF.z j r‖ ^ i * ‖bG.z j r‖ ^ (n - 1 - 1 - i)
                  ≤ (2 * r ^ (1 / (n : ℝ))) ^ i * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1 - 1 - i) :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzF i)
                      (pow_le_pow_left₀ (norm_nonneg _) hzG _) (pow_nonneg (norm_nonneg _) _) (by positivity)
                _ = (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
                    rw [← pow_add, show i + (n - 1 - 1 - i) = n - 2 by omega]
          _ = (n - 1 : ℕ) * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by simp
      have hpow_comb : r ^ (-1 / (n : ℝ)) * (r ^ (1 / (n : ℝ))) ^ (n - 2) = r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; push_cast [show 2 ≤ n by omega]; field_simp [hn_pos.ne']; ring
      have hzd' : ‖bF.z j r - bG.z j r‖ ≤ Cd * r ^ (-1 / (n : ℝ)) := by simpa [norm_sub_rev] using hzd
      calc (n : ℝ) * (‖bF.z j r - bG.z j r‖ *
              ‖∑ i ∈ Finset.range (n - 1), (bF.z j r) ^ i * (bG.z j r) ^ (n - 1 - 1 - i)‖)
          ≤ (n : ℝ) * (Cd * r ^ (-1 / (n : ℝ)) * ((n - 1 : ℕ) * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2))) := by gcongr
        _ = ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd) *
              (r ^ (-1 / (n : ℝ)) * (r ^ (1 / (n : ℝ))) ^ (n - 2)) := by rw [mul_pow]; ring
        _ = ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd) * r ^ ((n - 3 : ℤ) / (n : ℝ)) := by rw [hpow_comb]
    have hrem_bd : ∀ (Q : ℂ[X]) (zQ : ℂ), ‖zQ‖ ≤ 2 * r ^ (1 / (n : ℝ)) →
        ‖∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * zQ ^ m‖ ≤
          (∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖) *
            2 ^ (n - 3) * r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
      intro Q zQ hzQ
      have hpow_m : (r ^ (1 / (n : ℝ))) ^ (n - 3) = r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; push_cast [hn]; ring
      calc ‖∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * zQ ^ m‖
          ≤ ∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖ * ‖zQ‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
            simp only [norm_mul, norm_pow]; rw [Complex.norm_natCast]; push_cast; rfl
        _ ≤ ∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖ * (2 * r ^ (1 / (n : ℝ))) ^ (n - 3) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hr_ge1 : (1 : ℝ) ≤ r := by
              have : R₀ + 1 ≤ R₁ := le_trans (le_max_left _ _) (le_max_left _ _)
              linarith
            exact (pow_le_pow_left₀ (norm_nonneg _) hzQ m).trans
              (pow_le_pow_right₀ (by linarith [Real.one_le_rpow hr_ge1 (by positivity : 0 ≤ 1 / (n : ℝ))])
                (by rw [Finset.mem_range] at hm; omega))
        _ = (∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖) *
              2 ^ (n - 3) * r ^ ((n - 3 : ℤ) / (n : ℝ)) := by rw [← Finset.sum_mul, mul_pow, hpow_m]; ring
    have hnum_diff : ‖F.derivative.eval (bF.z j r) - G.derivative.eval (bG.z j r)‖ ≤
        ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd + (BG' + BF') * 2 ^ (n - 3)) *
          r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
      rw [hQ_deriv_split F hFm hFd hFc, hQ_deriv_split G hGm hGd hGc]
      have hrearr : ((n : ℂ) * (bF.z j r) ^ (n - 1) +
            ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) * (bF.z j r) ^ m) -
          ((n : ℂ) * (bG.z j r) ^ (n - 1) +
            ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * G.coeff (m + 1) * (bG.z j r) ^ m) =
          ((n : ℂ) * (bF.z j r) ^ (n - 1) - (n : ℂ) * (bG.z j r) ^ (n - 1)) +
          ((∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) * (bF.z j r) ^ m) -
           (∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * G.coeff (m + 1) * (bG.z j r) ^ m)) := by ring
      rw [hrearr]
      have hremG := hrem_bd G (bG.z j r) hzG
      have hremF := hrem_bd F (bF.z j r) hzF
      have h1 := norm_add_le
        ((n : ℂ) * (bF.z j r) ^ (n - 1) - (n : ℂ) * (bG.z j r) ^ (n - 1))
        ((∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) * (bF.z j r) ^ m) -
         (∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * G.coeff (m + 1) * (bG.z j r) ^ m))
      have h2 := norm_sub_le
        (∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) * (bF.z j r) ^ m)
        (∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * G.coeff (m + 1) * (bG.z j r) ^ m)
      linarith
    have hR0_lt_r : r ∈ Ioi R₀ := by
      have : R₀ + 1 ≤ R₁ := le_trans (le_max_left _ _) (le_max_left _ _)
      exact mem_Ioi.mpr (by linarith)
    have hGne : G.derivative.eval (bG.z j r) ≠ 0 :=
      extBranch_deriv_ne_zero bG hMG hR₀_pos hGcv j hR0_lt_r
    have hFne : F.derivative.eval (bF.z j r) ≠ 0 :=
      extBranch_deriv_ne_zero bF hMF hR₀_pos hFcv j hR0_lt_r
    have hfrac_id : extBranchDeriv bG j r - extBranchDeriv bF j r =
        rayDir t j.1 * (F.derivative.eval (bF.z j r) - G.derivative.eval (bG.z j r)) /
          (G.derivative.eval (bG.z j r) * F.derivative.eval (bF.z j r)) := by
      dsimp [extBranchDeriv]; field_simp [hGne, hFne]
    rw [hfrac_id, norm_div, norm_mul, norm_mul, norm_rayDir, one_mul, div_eq_mul_inv, mul_inv]
    have hpow_comb : r ^ ((n - 3 : ℤ) / (n : ℝ)) *
        ((r ^ (1 - 1 / (n : ℝ)))⁻¹ * (r ^ (1 - 1 / (n : ℝ)))⁻¹) = r ^ (-1 - 1 / (n : ℝ)) := by
      rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
      congr 1; push_cast [hn]; field_simp [hn_pos.ne']; ring
    calc ‖F.derivative.eval (bF.z j r) - G.derivative.eval (bG.z j r)‖ *
          (‖G.derivative.eval (bG.z j r)‖⁻¹ * ‖F.derivative.eval (bF.z j r)‖⁻¹)
        ≤ (((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd + (BG' + BF') * 2 ^ (n - 3)) *
            r ^ ((n - 3 : ℤ) / (n : ℝ))) *
          (((3 / 2 : ℝ) / ((n : ℝ) * r ^ (1 - 1 / (n : ℝ)))) *
            ((3 / 2 : ℝ) / ((n : ℝ) * r ^ (1 - 1 / (n : ℝ))))) := by gcongr
      _ = C_asymp * (r ^ ((n - 3 : ℤ) / (n : ℝ)) *
            ((r ^ (1 - 1 / (n : ℝ)))⁻¹ * (r ^ (1 - 1 / (n : ℝ)))⁻¹)) := by dsimp [C_asymp]; ring
      _ = C_asymp * r ^ (-1 - 1 / (n : ℝ)) := by rw [hpow_comb]
  have hcont_diff : ContinuousOn (fun r => ‖extBranchDeriv bG j r - extBranchDeriv bF j r‖) (Icc R₀ R₁) := by
    have hzG_c : ContinuousOn (fun r => G.derivative.eval (bG.z j r)) (Icc R₀ R₁) :=
      G.derivative.continuous.continuousOn.comp ((bG.cont j).mono fun _ h => h.1) (mapsTo_univ _ _)
    have hzF_c : ContinuousOn (fun r => F.derivative.eval (bF.z j r)) (Icc R₀ R₁) :=
      F.derivative.continuous.continuousOn.comp ((bF.cont j).mono fun _ h => h.1) (mapsTo_univ _ _)
    have hdG_c : ContinuousOn (extBranchDeriv bG j) (Icc R₀ R₁) := by
      refine continuousOn_const.div hzG_c fun r hr => ?_
      apply poly_deriv_ne_zero_of_gt hGcv
      rw [bG.eval_eq j r hr.1, norm_mul, norm_rayDir, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hR₀_pos.le.trans hr.1)]
      exact lt_of_lt_of_le hMG hr.1
    have hdF_c : ContinuousOn (extBranchDeriv bF j) (Icc R₀ R₁) := by
      refine continuousOn_const.div hzF_c fun r hr => ?_
      apply poly_deriv_ne_zero_of_gt hFcv
      rw [bF.eval_eq j r hr.1, norm_mul, norm_rayDir, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hR₀_pos.le.trans hr.1)]
      exact lt_of_lt_of_le hMF hr.1
    exact (hdG_c.sub hdF_c).norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_diff
  let M_icc := max M₀ 0
  let C_tot := max C_asymp (M_icc * R₁ ^ (1 + 1 / (n : ℝ)))
  refine ⟨C_tot, le_trans hC_asymp (le_max_left _ _), fun r hr => ?_⟩
  rcases le_or_gt r R₁ with hr_le | hr_gt
  · have hr_pos : 0 < r := lt_trans hR₀_pos hr
    have hbd_r : ‖extBranchDeriv bG j r - extBranchDeriv bF j r‖ ≤ M_icc := by
      have h1 := hM₀ r ⟨(mem_Ioi.mp hr).le, hr_le⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
    have hrpow_le : r ^ (1 + 1 / (n : ℝ)) ≤ R₁ ^ (1 + 1 / (n : ℝ)) :=
      Real.rpow_le_rpow hr_pos.le hr_le (by positivity)
    have h1_le : 1 ≤ R₁ ^ (1 + 1 / (n : ℝ)) * r ^ (-1 - 1 / (n : ℝ)) := by
      rw [show (-1 - 1 / (n : ℝ)) = -(1 + 1 / (n : ℝ)) by ring, Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hr_pos _)).mpr hrpow_le
    have h2 : M_icc ≤ (M_icc * R₁ ^ (1 + 1 / (n : ℝ))) * r ^ (-1 - 1 / (n : ℝ)) := by
      calc M_icc = M_icc * 1 := (mul_one _).symm
        _ ≤ M_icc * (R₁ ^ (1 + 1 / (n : ℝ)) * r ^ (-1 - 1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le (le_max_right _ _)
        _ = (M_icc * R₁ ^ (1 + 1 / (n : ℝ))) * r ^ (-1 - 1 / (n : ℝ)) := by ring
    exact hbd_r.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr_pos.le _)))
  · exact (hbound_tail r hr_gt.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hR₀_pos.trans hr).le _))

private noncomputable def badThetaRay (t : ℝ) (n : ℕ) : Set ℝ :=
  {θ ∈ Ioo (0 : ℝ) Real.pi | ∃ j : Bool × Fin n, Real.sin (rayPhi t n j - θ) = 0}

private lemma badThetaRay_finite (t : ℝ) (n : ℕ) : (badThetaRay t n).Finite := by
  have hsub : badThetaRay t n ⊆ ⋃ j : Bool × Fin n,
      {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin (rayPhi t n j - θ) = 0} := by
    rintro θ ⟨hθ, j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, hθ, hj⟩
  refine Set.Finite.subset (Set.finite_iUnion fun j => ?_) hsub
  let lo : ℤ := Int.floor (rayPhi t n j / Real.pi - 1)
  let hi : ℤ := Int.ceil (rayPhi t n j / Real.pi)
  refine (Finset.finite_toSet ((Finset.Icc lo hi).image
    fun k : ℤ => rayPhi t n j - (k : ℝ) * Real.pi)).subset ?_
  rintro θ ⟨hθ, hsin⟩
  rw [Real.sin_eq_zero_iff] at hsin; obtain ⟨k, hk⟩ := hsin
  have hθ_eq : θ = rayPhi t n j - (k : ℝ) * Real.pi := by linarith
  have hk_lo : lo ≤ k := by
    have hdiv : rayPhi t n j / Real.pi - 1 < (k : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; linarith [hθ.2]
    exact Int.le_of_lt_add_one (by
      have hfl := Int.floor_le (rayPhi t n j / Real.pi - 1)
      dsimp [lo]
      exact_mod_cast (by linarith : (lo : ℝ) < (k : ℝ) + 1))
  have hk_hi : k ≤ hi := by
    have hdiv : (k : ℝ) < rayPhi t n j / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith [hθ.1]
    dsimp [hi]; exact Int.le_ceil_iff.mpr (by linarith)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨k, ⟨hk_lo, hk_hi⟩, hθ_eq.symm⟩

private lemma one_ext_ray_crofton_eval (t : ℝ) {n : ℕ} (hn : 3 ≤ n) {G F : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n) (hGc : G.coeff (n - 1) = 0)
    {R_start R₀ M_cvG M_cvF : ℝ} (hRs : 2 ≤ R_start) (hRs_lt : R_start < R₀)
    (hMG : M_cvG < R_start) (hMF : M_cvF < R_start)
    (hGcv : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ M_cvG)
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ M_cvF)
    (bG : ExtBranchData n t R_start G) (bF : ExtBranchData n t R_start F)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi \ badThetaRay t n) (j : Bool × Fin n) :
    let fG : ℝ → ℝ := fun r => (bG.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let fF : ℝ → ℝ := fun r => (bF.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let f'G : ℝ → ℝ := fun r => (extBranchDeriv bG j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let f'F : ℝ → ℝ := fun r => (extBranchDeriv bF j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
    (∀ h : ℝ, {r ∈ Ioi R₀ | fG r = h}.Finite ∧ {r ∈ Ioi R₀ | fF r = h}.Finite) ∧
      Integrable (fun h : ℝ =>
        (({r ∈ Ioi R₀ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₀ | fF r = h}).ncard : ℝ)) ∧
      IntegrableOn (fun r : ℝ => |f'G r| - |f'F r|) (Ioi R₀) ∧
      ∫ h : ℝ, ((({r ∈ Ioi R₀ | fG r = h}).ncard : ℝ) -
        (({r ∈ Ioi R₀ | fF r = h}).ncard : ℝ)) =
        ∫ r in Ioi R₀, (|f'G r| - |f'F r|) := by
  intro fG fF f'G f'F
  have hn1 : 1 ≤ n := by omega
  have hRs_pos : 0 < R_start := by linarith
  have hsin_ne : Real.sin (rayPhi t n j - θ) ≠ 0 := fun h => hθ.2 ⟨hθ.1, j, h⟩
  have hrot_analytic : ∀ {Q : ℂ[X]} (bQ : ExtBranchData n t R_start Q) {M_cv : ℝ} (hM : M_cv < R_start),
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv) →
      AnalyticOnNhd ℝ (fun r => (extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im) (Ioi R_start) := by
    intro Q bQ M_cv hM hQcv r hr
    have ha_z : AnalyticAt ℝ (bQ.z j) r := bQ.analytic j r hr
    have ha_Qd : AnalyticAt ℝ (fun w => Q.derivative.eval w) (bQ.z j r) :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (bQ.z j r) trivial).restrictScalars (𝕜 := ℝ)
    have hne0 : Q.derivative.eval (bQ.z j r) ≠ 0 := extBranch_deriv_ne_zero bQ hM hRs_pos hQcv j hr
    have ha_inv : AnalyticAt ℝ (fun s => (Q.derivative.eval (bQ.z j s))⁻¹) r := (ha_Qd.comp ha_z).inv hne0
    have ha_br : AnalyticAt ℝ (fun s => extBranchDeriv bQ j s * Complex.exp (-(θ : ℂ) * Complex.I)) r := by
      have heq : (fun s => extBranchDeriv bQ j s * Complex.exp (-(θ : ℂ) * Complex.I)) =
          fun s => (rayDir t j.1 * (Q.derivative.eval (bQ.z j s))⁻¹) * Complex.exp (-(θ : ℂ) * Complex.I) := by
        ext s; dsimp [extBranchDeriv]; rw [div_eq_mul_inv]
      rw [heq]; exact (analyticAt_const.mul ha_inv).mul analyticAt_const
    exact (Complex.imCLM.analyticAt _).comp ha_br
  have hf_cont : ∀ {Q : ℂ[X]} (bQ : ExtBranchData n t R_start Q),
      ContinuousOn (fun r => (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im) (Ici R_start) := by
    intro Q bQ
    exact Complex.continuous_im.continuousOn.comp ((bQ.cont j).mul continuousOn_const) (mapsTo_univ _ _)
  have hf'_cont : ∀ {Q : ℂ[X]} (bQ : ExtBranchData n t R_start Q) {M_cv : ℝ} (hM : M_cv < R_start),
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv) →
      ContinuousOn (fun r => (extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im) (Ioi R_start) := by
    intro Q bQ M_cv hM hQcv r hr
    exact (hrot_analytic bQ hM hQcv r hr).continuousAt.continuousWithinAt
  have hf_deriv : ∀ {Q : ℂ[X]} (bQ : ExtBranchData n t R_start Q), ∀ r ∈ Ioi R_start,
      HasDerivAt (fun s => (bQ.z j s * Complex.exp (-(θ : ℂ) * Complex.I)).im)
        ((extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im) r := by
    intro Q bQ r hr
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt r ((bQ.hasDeriv j r hr).mul_const _)
  have hlim_der : ∀ {Q : ℂ[X]} (bQ : ExtBranchData n t R_start Q), Q.Monic → Q.natDegree = n →
      Tendsto (fun r : ℝ => (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) *
        (extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im)
        atTop (𝓝 (Real.sin (rayPhi t n j - θ))) := by
    intro Q bQ hQm hQd
    have h1 := (extBranch_deriv_asymptotic t hn hQm hQd hRs bQ j).mul_const (Complex.exp (-(θ : ℂ) * Complex.I))
    have h2 := Complex.continuous_im.continuousAt.tendsto.comp h1
    have hlim_eq : (rayOmega t n j * Complex.exp (-(θ : ℂ) * Complex.I)).im = Real.sin (rayPhi t n j - θ) := by
      dsimp [rayOmega]
      rw [← Complex.exp_add, show (rayPhi t n j : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
        ((rayPhi t n j - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
    rw [hlim_eq] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop R_start] with r _
    simp only [Function.comp_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero, mul_zero]; ring
  have hlim_val : ∀ {Q : ℂ[X]} (bQ : ExtBranchData n t R_start Q),
      Tendsto (fun r : ℝ => (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im / r ^ (1 / (n : ℝ)))
        atTop (𝓝 (Real.sin (rayPhi t n j - θ))) := by
    intro Q bQ
    have h1 := (bQ.tendsto_omega j).mul_const (Complex.exp (-(θ : ℂ) * Complex.I))
    have h2 := Complex.continuous_im.continuousAt.tendsto.comp h1
    have hlim_eq : (rayOmega t n j * Complex.exp (-(θ : ℂ) * Complex.I)).im = Real.sin (rayPhi t n j - θ) := by
      dsimp [rayOmega]
      rw [← Complex.exp_add, show (rayPhi t n j : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
        ((rayPhi t n j - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
    rw [hlim_eq] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop R_start] with r _
    rw [Function.comp_apply, div_mul_eq_mul_div, Complex.div_ofReal_im]
  have hsign_ex : ∃ R₁ : ℝ, R₀ < R₁ ∧
      (((∀ r ∈ Ici R₁, 0 < f'G r ∧ 0 < f'F r) ∧ Tendsto fG atTop atTop ∧ Tendsto fF atTop atTop) ∨
       ((∀ r ∈ Ici R₁, f'G r < 0 ∧ f'F r < 0) ∧ Tendsto fG atTop atBot ∧ Tendsto fF atTop atBot)) := by
    rcases lt_or_gt_of_ne hsin_ne with hneg | hpos
    · have hG := (hlim_der bG hGm hGd) (Iio_mem_nhds (by linarith : Real.sin (rayPhi t n j - θ) < 0))
      have hF := (hlim_der bF hFm hFd) (Iio_mem_nhds (by linarith : Real.sin (rayPhi t n j - θ) < 0))
      obtain ⟨RG, hRG⟩ := eventually_atTop.mp hG
      obtain ⟨RF, hRF⟩ := eventually_atTop.mp hF
      let R₁ : ℝ := max (R₀ + 1) (max RG RF)
      refine ⟨R₁, by dsimp [R₁]; linarith [le_max_left (R₀ + 1) (max RG RF)], Or.inr ⟨fun r hr => ?_, ?_, ?_⟩⟩
      · have hr_pos : 0 < r := by
          rw [mem_Ici] at hr
          have : R₀ + 1 ≤ R₁ := le_max_left _ _
          linarith
        have hmul_pos : 0 < (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) := by positivity
        have h1 := hRG r (le_trans (le_trans (le_max_left _ _) (le_max_right (R₀ + 1) _)) hr)
        have h2 := hRF r (le_trans (le_trans (le_max_right _ _) (le_max_right (R₀ + 1) _)) hr)
        exact ⟨neg_of_mul_neg_right h1 hmul_pos.le, neg_of_mul_neg_right h2 hmul_pos.le⟩
      · have hmul := Tendsto.neg_mul_atTop hneg (hlim_val bG)
            (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (n : ℝ)))
        refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (max R_start 1)] with r hr
        exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith [le_max_right R_start 1]) _).ne'
      · have hmul := Tendsto.neg_mul_atTop hneg (hlim_val bF)
            (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (n : ℝ)))
        refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (max R_start 1)] with r hr
        exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith [le_max_right R_start 1]) _).ne'
    · have hG := (hlim_der bG hGm hGd) (Ioi_mem_nhds (by linarith : 0 < Real.sin (rayPhi t n j - θ)))
      have hF := (hlim_der bF hFm hFd) (Ioi_mem_nhds (by linarith : 0 < Real.sin (rayPhi t n j - θ)))
      obtain ⟨RG, hRG⟩ := eventually_atTop.mp hG
      obtain ⟨RF, hRF⟩ := eventually_atTop.mp hF
      let R₁ : ℝ := max (R₀ + 1) (max RG RF)
      refine ⟨R₁, by dsimp [R₁]; linarith [le_max_left (R₀ + 1) (max RG RF)], Or.inl ⟨fun r hr => ?_, ?_, ?_⟩⟩
      · have hr_pos : 0 < r := by
          rw [mem_Ici] at hr
          have : R₀ + 1 ≤ R₁ := le_max_left _ _
          linarith
        have hmul_pos : 0 < (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) := by positivity
        have h1 := hRG r (le_trans (le_trans (le_max_left _ _) (le_max_right (R₀ + 1) _)) hr)
        have h2 := hRF r (le_trans (le_trans (le_max_right _ _) (le_max_right (R₀ + 1) _)) hr)
        exact ⟨pos_of_mul_pos_right h1 hmul_pos.le, pos_of_mul_pos_right h2 hmul_pos.le⟩
      · have hmul := Tendsto.pos_mul_atTop hpos (hlim_val bG)
            (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (n : ℝ)))
        refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (max R_start 1)] with r hr
        exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith [le_max_right R_start 1]) _).ne'
      · have hmul := Tendsto.pos_mul_atTop hpos (hlim_val bF)
            (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (n : ℝ)))
        refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (max R_start 1)] with r hr
        exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith [le_max_right R_start 1]) _).ne'
  obtain ⟨R₁, hR₁_R₀, htail⟩ := hsign_ex
  have hfin_zeros : ∀ {Q : ℂ[X]} (bQ : ExtBranchData n t R_start Q) {M_cv : ℝ} (hM : M_cv < R_start),
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv) →
      (extBranchDeriv bQ j R₁ * Complex.exp (-(θ : ℂ) * Complex.I)).im ≠ 0 →
      {r ∈ Ioo R₀ R₁ | (extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0}.Finite := by
    intro Q bQ M_cv hM hQcv hne_R1
    by_contra hinf
    have hinf' : Set.Infinite {r ∈ Ioo R₀ R₁ |
        (extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0} := hinf
    have hsubK : {r ∈ Ioo R₀ R₁ |
        (extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0} ⊆ Icc R₀ R₁ :=
      fun _ hr => Ioo_subset_Icc_self hr.1
    obtain ⟨r₀, hr₀_icc, hr₀_acc⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc hsubK
    rw [accPt_iff_frequently_nhdsNE] at hr₀_acc
    have hfreq : ∃ᶠ r in 𝓝[≠] r₀, (extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0 :=
      hr₀_acc.mono fun _ hr => hr.2
    have hpre : IsPreconnected (Ioi R_start) := isPreconnected_Ioi
    have heq0 := (hrot_analytic bQ hM hQcv).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hpre (mem_Ioi.mpr (by linarith [hr₀_icc.1, hRs_lt])) hfreq
    exact hne_R1 (heq0 (mem_Ioi.mpr (by linarith [hR₁_R₀, hRs_lt])))
  have hne_R1_G : f'G R₁ ≠ 0 := by
    rcases htail with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact (hpos R₁ (mem_Ici.mpr le_rfl)).1.ne'
    · exact (hneg R₁ (mem_Ici.mpr le_rfl)).1.ne
  have hne_R1_F : f'F R₁ ≠ 0 := by
    rcases htail with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact (hpos R₁ (mem_Ici.mpr le_rfl)).2.ne'
    · exact (hneg R₁ (mem_Ici.mpr le_rfl)).2.ne
  have hfin_G_zeros := hfin_zeros bG hMG hGcv hne_R1_G
  have hfin_F_zeros := hfin_zeros bF hMF hFcv hne_R1_F
  have hIoc_G := integral_ncard_finite_zeros _ hR₁_R₀.le
    ((hf_cont bG).mono fun _ h => le_trans hRs_lt.le h.1)
    (fun r hr => hf_deriv bG r (lt_trans hRs_lt hr.1))
    ((hf'_cont bG hMG hGcv).mono fun _ h => lt_of_lt_of_le hRs_lt h.1)
    hfin_G_zeros le_rfl
  have hIoc_F := integral_ncard_finite_zeros _ hR₁_R₀.le
    ((hf_cont bF).mono fun _ h => le_trans hRs_lt.le h.1)
    (fun r hr => hf_deriv bF r (lt_trans hRs_lt hr.1))
    ((hf'_cont bF hMF hFcv).mono fun _ h => lt_of_lt_of_le hRs_lt h.1)
    hfin_F_zeros le_rfl
  obtain ⟨Cd, _, hbd_der⟩ := extBranch_deriv_diff_bound t hn hGm hGd hGc hRs hMG hMF hGcv hFm hFd hFc hFcv bG bF j
  have hIoi_int : IntegrableOn (fun r : ℝ => |f'G r| - |f'F r|) (Ioi R₀) := by
    obtain ⟨hrpow_int, _⟩ := integrableOn_Ioi_rpow_neg (by linarith : (0 : ℝ) < R₀)
      (lt_add_of_pos_right 1 (by positivity : (0 : ℝ) < 1 / (n : ℝ)))
    have hrpow_int' : IntegrableOn (fun r : ℝ => Cd * r ^ (-1 - 1 / (n : ℝ))) (Ioi R₀) := by
      have heq : (fun r : ℝ => Cd * r ^ (-1 - 1 / (n : ℝ))) = fun r => Cd * r ^ (-(1 + 1 / (n : ℝ))) := by
        ext r; congr 2; ring
      rw [heq]; exact hrpow_int.const_mul Cd
    refine hrpow_int'.mono' ?_ ?_
    · have hcont_sub : ContinuousOn (fun r : ℝ => |f'G r| - |f'F r|) (Ioi R₀) :=
        ((hf'_cont bG hMG hGcv).mono (Ioi_subset_Ioi hRs_lt.le)).abs.sub
          ((hf'_cont bF hMF hFcv).mono (Ioi_subset_Ioi hRs_lt.le)).abs
      exact hcont_sub.aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun r hr => ?_
      rw [Real.norm_eq_abs]
      have h1 : |(|f'G r| - |f'F r|)| ≤ |f'G r - f'F r| := abs_abs_sub_abs_le_abs_sub _ _
      have h2 : |f'G r - f'F r| ≤ ‖extBranchDeriv bG j r - extBranchDeriv bF j r‖ := by
        have him : f'G r - f'F r = ((extBranchDeriv bG j r - extBranchDeriv bF j r) *
            Complex.exp (-(θ : ℂ) * Complex.I)).im := by dsimp [f'G, f'F]; simp [sub_mul]
        rw [him]
        calc |((extBranchDeriv bG j r - extBranchDeriv bF j r) * Complex.exp (-(θ : ℂ) * Complex.I)).im|
            ≤ ‖(extBranchDeriv bG j r - extBranchDeriv bF j r) * Complex.exp (-(θ : ℂ) * Complex.I)‖ :=
              Complex.abs_im_le_norm _
          _ = ‖extBranchDeriv bG j r - extBranchDeriv bF j r‖ := by
              rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
      exact h1.trans (h2.trans (hbd_der r (lt_trans hRs_lt hr)))
  have hdiff_lim : Tendsto (fun r : ℝ => fG r - fF r) atTop (𝓝 0) := by
    have h1 := (extBranch_diff_tendsto_zero t hn hGc hFc hRs bG bF j).2.mul_const
      (Complex.exp (-(θ : ℂ) * Complex.I))
    have h2 := Complex.continuous_im.continuousAt.tendsto.comp h1
    simpa [Function.comp_def, fG, fF, sub_mul, Complex.sub_im] using h2
  have hpos_lemma : ∀ {gG gF g'G g'F : ℝ → ℝ},
      ContinuousOn gG (Ici R₁) → ContinuousOn gF (Ici R₁) →
      (∀ r ∈ Ici R₁, HasDerivAt gG (g'G r) r ∧ HasDerivAt gF (g'F r) r) →
      (∀ r ∈ Ici R₁, 0 < g'G r ∧ 0 < g'F r) →
      Tendsto gG atTop atTop → Tendsto gF atTop atTop →
      Tendsto (fun r => gG r - gF r) atTop (𝓝 0) →
      IntegrableOn (fun r => g'G r - g'F r) (Ioi R₁) →
      (∀ h : ℝ, {r ∈ Ioi R₁ | gG r = h}.Finite ∧ {r ∈ Ioi R₁ | gF r = h}.Finite) ∧
      Integrable (fun h : ℝ =>
        (({r ∈ Ioi R₁ | gG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | gF r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, ((({r ∈ Ioi R₁ | gG r = h}).ncard : ℝ) -
        (({r ∈ Ioi R₁ | gF r = h}).ncard : ℝ)) =
        ∫ r in Ioi R₁, (g'G r - g'F r) := by
    intro gG gF g'G g'F hgGc hgFc hgd hgs hGt hFt hgdiff hgint
    have hmonoG : StrictMonoOn gG (Ici R₁) := strictMonoOn_of_deriv_pos (convex_Ici R₁) hgGc
      fun r hr => by
        rw [interior_Ici] at hr
        have hr_ici : r ∈ Ici R₁ := mem_Ici.mpr (mem_Ioi.mp hr).le
        rw [(hgd r hr_ici).1.deriv]; exact (hgs r hr_ici).1
    have hmonoF : StrictMonoOn gF (Ici R₁) := strictMonoOn_of_deriv_pos (convex_Ici R₁) hgFc
      fun r hr => by
        rw [interior_Ici] at hr
        have hr_ici : r ∈ Ici R₁ := mem_Ici.mpr (mem_Ioi.mp hr).le
        rw [(hgd r hr_ici).2.deriv]; exact (hgs r hr_ici).2
    have hfib : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici R₁) → StrictMonoOn g (Ici R₁) →
        Tendsto g atTop atTop →
        (∀ h : ℝ, {r ∈ Ioi R₁ | g r = h}.Finite) ∧
        (fun h : ℝ => (({r ∈ Ioi R₁ | g r = h}).ncard : ℝ)) =
          (Ioi (g R₁)).indicator (fun _ => (1 : ℝ)) := by
      intro g hgc hgm hgt
      refine ⟨fun h => Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
        hgm.injOn (mem_Ioi.mp hr1.1).le (mem_Ioi.mp hr2.1).le (hr1.2.trans hr2.2.symm), ?_⟩
      ext h
      by_cases hh : g R₁ < h
      · have hev : ∀ᶠ r in atTop, h ≤ g r := hgt (Ici_mem_atTop h)
        obtain ⟨b, hgb, hRb⟩ := (hev.and (eventually_ge_atTop (R₁ + 1))).exists
        obtain ⟨r, hr_icc, rfl⟩ := intermediate_value_Icc (by linarith : R₁ ≤ b) (hgc.mono fun _ hx => hx.1)
          ⟨hh.le, hgb⟩
        have hr_gt : R₁ < r := lt_of_le_of_ne hr_icc.1 fun heq => by rw [← heq] at hh; exact lt_irrefl _ hh
        have hsing : {x ∈ Ioi R₁ | g x = g r} = {r} := by
          ext x; simp only [mem_setOf_eq, mem_singleton_iff]; constructor
          · intro ⟨hx, heq⟩; exact hgm.injOn (mem_Ioi.mp hx).le hr_icc.1 heq
          · rintro rfl; exact ⟨hr_gt, rfl⟩
        rw [hsing, Set.ncard_singleton, Nat.cast_one, Set.indicator_of_mem (Set.mem_Ioi.mpr hh)]
      · have hemp : {x ∈ Ioi R₁ | g x = h} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hx heq; have h1 : g R₁ < g x := hgm (Set.mem_Ici.mpr le_rfl) (mem_Ioi.mp hx).le hx; rw [heq] at h1; exact hh h1
        rw [hemp, Set.ncard_empty, Nat.cast_zero, Set.indicator_of_notMem (mt Set.mem_Ioi.mp hh)]
    obtain ⟨hfinG_t, hfibG⟩ := hfib hgGc hmonoG hGt
    obtain ⟨hfinF_t, hfibF⟩ := hfib hgFc hmonoF hFt
    have hsub_ind : ∃ I_int : Integrable (fun h : ℝ =>
        (Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h - (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h),
        ∫ h : ℝ, ((Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h -
          (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h) = gF R₁ - gG R₁ := by
      rcases le_or_gt (gG R₁) (gF R₁) with hle | hlt
      · have heq : (fun h : ℝ => (Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h -
            (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h) =
            (Ioc (gG R₁) (gF R₁)).indicator (fun _ => (1 : ℝ)) := by
          ext h; by_cases h1 : gG R₁ < h <;> by_cases h2 : gF R₁ < h
          · simp [h1, h2, not_le.mpr h2]
          · simp [h1, h2, not_lt.mp h2]
          · exact False.elim (h1 (lt_of_le_of_lt hle h2))
          · simp [h1, h2]
        refine ⟨by rw [heq]; exact (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc, ?_⟩
        rw [heq, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le hle]
      · have heq : (fun h : ℝ => (Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h -
            (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h) =
            fun h => -((Ioc (gF R₁) (gG R₁)).indicator (fun _ => (1 : ℝ)) h) := by
          ext h; by_cases h1 : gG R₁ < h <;> by_cases h2 : gF R₁ < h
          · simp [h1, h2, not_le.mpr h1]
          · exact False.elim (h2 (lt_trans hlt h1))
          · simp [h1, h2, not_lt.mp h1]
          · simp [h1, h2]
        refine ⟨by rw [heq]; exact ((integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc).neg, ?_⟩
        rw [heq, integral_neg, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
          mul_one, Real.volume_real_Ioc_of_le hlt.le]; ring
    obtain ⟨hI_int, hI_eval⟩ := hsub_ind
    refine ⟨fun h => ⟨hfinG_t h, hfinF_t h⟩, ?_, ?_⟩
    · simp_rw [congr_fun hfibG, congr_fun hfibF]; exact hI_int
    · simp_rw [congr_fun hfibG, congr_fun hfibF]
      rw [hI_eval]
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun r hr => (hgd r hr).1.sub (hgd r hr).2) hgint hgdiff
      rw [hftc, zero_sub]; dsimp; ring
  have htail_int : (∀ h : ℝ, {r ∈ Ioi R₁ | fG r = h}.Finite ∧ {r ∈ Ioi R₁ | fF r = h}.Finite) ∧
      Integrable (fun h : ℝ =>
        (({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, ((({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) -
        (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) =
        ∫ r in Ioi R₁, (|f'G r| - |f'F r|) := by
    rcases htail with ⟨hpos, hGt, hFt⟩ | ⟨hneg, hGt, hFt⟩
    · have hint_R₁ : IntegrableOn (fun r => f'G r - f'F r) (Ioi R₁) := by
        have heq : EqOn (fun r => f'G r - f'F r) (fun r => |f'G r| - |f'F r|) (Ioi R₁) :=
          fun r hr => by
            have hr_ici : r ∈ Ici R₁ := mem_Ici.mpr (mem_Ioi.mp hr).le
            dsimp only; rw [abs_of_pos (hpos r hr_ici).1, abs_of_pos (hpos r hr_ici).2]
        exact (hIoi_int.mono_set (Ioi_subset_Ioi hR₁_R₀.le)).congr_fun heq.symm measurableSet_Ioi
      obtain ⟨h1, h2, h3⟩ := hpos_lemma
        ((hf_cont bG).mono fun _ h => le_trans hRs_lt.le (le_trans hR₁_R₀.le h))
        ((hf_cont bF).mono fun _ h => le_trans hRs_lt.le (le_trans hR₁_R₀.le h))
        (fun r hr => ⟨hf_deriv bG r (lt_of_lt_of_le hRs_lt (le_trans hR₁_R₀.le hr)),
          hf_deriv bF r (lt_of_lt_of_le hRs_lt (le_trans hR₁_R₀.le hr))⟩)
        hpos hGt hFt hdiff_lim hint_R₁
      refine ⟨h1, h2, h3.trans (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)⟩
      have hr_ici : r ∈ Ici R₁ := mem_Ici.mpr (mem_Ioi.mp hr).le
      rw [abs_of_pos (hpos r hr_ici).1, abs_of_pos (hpos r hr_ici).2]
    · have hint_R₁ : IntegrableOn (fun r => (-f'G r) - (-f'F r)) (Ioi R₁) := by
        have heq : EqOn (fun r => (-f'G r) - (-f'F r)) (fun r => |f'G r| - |f'F r|) (Ioi R₁) :=
          fun r hr => by
            have hr_ici : r ∈ Ici R₁ := mem_Ici.mpr (mem_Ioi.mp hr).le
            dsimp only; rw [abs_of_neg (hneg r hr_ici).1, abs_of_neg (hneg r hr_ici).2]
        exact (hIoi_int.mono_set (Ioi_subset_Ioi hR₁_R₀.le)).congr_fun heq.symm measurableSet_Ioi
      have hGt' : Tendsto (-fG) atTop atTop := tendsto_neg_atBot_atTop.comp hGt
      have hFt' : Tendsto (-fF) atTop atTop := tendsto_neg_atBot_atTop.comp hFt
      have hdiff' : Tendsto (fun r => (-fG) r - (-fF) r) atTop (𝓝 0) := by
        have heq : (fun r => (-fG) r - (-fF) r) = fun r => -(fG r - fF r) := by ext r; simp; ring
        rw [heq]; simpa using hdiff_lim.neg
      obtain ⟨h1, h2, h3⟩ := hpos_lemma
        ((hf_cont bG).neg.mono fun _ h => le_trans hRs_lt.le (le_trans hR₁_R₀.le h))
        ((hf_cont bF).neg.mono fun _ h => le_trans hRs_lt.le (le_trans hR₁_R₀.le h))
        (fun r hr => ⟨(hf_deriv bG r (lt_of_lt_of_le hRs_lt (le_trans hR₁_R₀.le hr))).neg,
          (hf_deriv bF r (lt_of_lt_of_le hRs_lt (le_trans hR₁_R₀.le hr))).neg⟩)
        (fun r hr => ⟨neg_pos.mpr (hneg r hr).1, neg_pos.mpr (hneg r hr).2⟩)
        hGt' hFt' hdiff' hint_R₁
      have hfin_orig : ∀ h : ℝ, {r ∈ Ioi R₁ | fG r = h}.Finite ∧ {r ∈ Ioi R₁ | fF r = h}.Finite := by
        intro h
        have hG_eq : {r ∈ Ioi R₁ | fG r = h} = {r ∈ Ioi R₁ | (-fG) r = -h} := by ext r; simp [neg_inj]
        have hF_eq : {r ∈ Ioi R₁ | fF r = h} = {r ∈ Ioi R₁ | (-fF) r = -h} := by ext r; simp [neg_inj]
        rw [hG_eq, hF_eq]; exact h1 (-h)
      have hncard_comp : (fun h : ℝ =>
          (({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) =
          fun h : ℝ => (({r ∈ Ioi R₁ | (-fG) r = -h}).ncard : ℝ) -
            (({r ∈ Ioi R₁ | (-fF) r = -h}).ncard : ℝ) := by
        ext h; congr 2 <;> [congr 1; congr 1] <;> ext r <;> simp [neg_inj]
      refine ⟨hfin_orig, ?_, ?_⟩
      · rw [hncard_comp]; exact h2.comp_neg
      · rw [hncard_comp, integral_neg_eq_self (fun h : ℝ =>
          (({r ∈ Ioi R₁ | (-fG) r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | (-fF) r = h}).ncard : ℝ)), h3]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr_ici : r ∈ Ici R₁ := mem_Ici.mpr (mem_Ioi.mp hr).le
        rw [abs_of_neg (hneg r hr_ici).1, abs_of_neg (hneg r hr_ici).2]
  have hfin_all : ∀ h : ℝ, {r ∈ Ioi R₀ | fG r = h}.Finite ∧ {r ∈ Ioi R₀ | fF r = h}.Finite := by
    intro h
    have hunionG : {r ∈ Ioi R₀ | fG r = h} = {r ∈ Ioc R₀ R₁ | fG r = h} ∪ {r ∈ Ioi R₁ | fG r = h} := by
      ext r; simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Ioc]; constructor
      · rintro ⟨hr, hfr⟩; rcases le_or_gt r R₁ with hle | hlt
        · exact Or.inl ⟨⟨hr, hle⟩, hfr⟩
        · exact Or.inr ⟨hlt, hfr⟩
      · rintro (⟨⟨hr, _⟩, hfr⟩ | ⟨hr, hfr⟩)
        · exact ⟨hr, hfr⟩
        · exact ⟨lt_trans hR₁_R₀ hr, hfr⟩
    have hunionF : {r ∈ Ioi R₀ | fF r = h} = {r ∈ Ioc R₀ R₁ | fF r = h} ∪ {r ∈ Ioi R₁ | fF r = h} := by
      ext r; simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Ioc]; constructor
      · rintro ⟨hr, hfr⟩; rcases le_or_gt r R₁ with hle | hlt
        · exact Or.inl ⟨⟨hr, hle⟩, hfr⟩
        · exact Or.inr ⟨hlt, hfr⟩
      · rintro (⟨⟨hr, _⟩, hfr⟩ | ⟨hr, hfr⟩)
        · exact ⟨hr, hfr⟩
        · exact ⟨lt_trans hR₁_R₀ hr, hfr⟩
    rw [hunionG, hunionF]
    exact ⟨(hIoc_G.2.2 h).union (htail_int.1 h).1, (hIoc_F.2.2 h).union (htail_int.1 h).2⟩
  have hsplit_ncard : ∀ h : ℝ,
      ((({r ∈ Ioi R₀ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₀ | fF r = h}).ncard : ℝ)) =
        ((({r ∈ Ioc R₀ R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioc R₀ R₁ | fF r = h}).ncard : ℝ)) +
        ((({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) := by
    intro h
    have hspQ : ∀ {g : ℝ → ℝ}, {r ∈ Ioc R₀ R₁ | g r = h}.Finite → {r ∈ Ioi R₁ | g r = h}.Finite →
        ({r ∈ Ioi R₀ | g r = h}).ncard = ({r ∈ Ioc R₀ R₁ | g r = h}).ncard + ({r ∈ Ioi R₁ | g r = h}).ncard := by
      intro g hf1 hf2
      have hunion : {r ∈ Ioi R₀ | g r = h} = {r ∈ Ioc R₀ R₁ | g r = h} ∪ {r ∈ Ioi R₁ | g r = h} := by
        ext r; simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Ioc]; constructor
        · rintro ⟨hr, hfr⟩; rcases le_or_gt r R₁ with hle | hlt
          · exact Or.inl ⟨⟨hr, hle⟩, hfr⟩
          · exact Or.inr ⟨hlt, hfr⟩
        · rintro (⟨⟨hr, _⟩, hfr⟩ | ⟨hr, hfr⟩)
          · exact ⟨hr, hfr⟩
          · exact ⟨lt_trans hR₁_R₀ hr, hfr⟩
      have hdisj : Disjoint {r ∈ Ioc R₀ R₁ | g r = h} {r ∈ Ioi R₁ | g r = h} :=
        Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h1.1.2 h2.1
      rw [hunion, Set.ncard_union_eq hdisj hf1 hf2]
    have hG' : (({r ∈ Ioi R₀ | fG r = h}).ncard : ℝ) =
        (({r ∈ Ioc R₀ R₁ | fG r = h}).ncard : ℝ) + (({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) := by
      rw [hspQ (hIoc_G.2.2 h) (htail_int.1 h).1, Nat.cast_add]
    have hF' : (({r ∈ Ioi R₀ | fF r = h}).ncard : ℝ) =
        (({r ∈ Ioc R₀ R₁ | fF r = h}).ncard : ℝ) + (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ) := by
      rw [hspQ (hIoc_F.2.2 h) (htail_int.1 h).2, Nat.cast_add]
    linarith
  have hfun_eq : (fun h : ℝ =>
      (({r ∈ Ioi R₀ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₀ | fF r = h}).ncard : ℝ)) =
      fun h : ℝ => ((({r ∈ Ioc R₀ R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioc R₀ R₁ | fF r = h}).ncard : ℝ)) +
        ((({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) :=
    funext hsplit_ncard
  refine ⟨hfin_all, ?_, hIoi_int, ?_⟩
  · rw [hfun_eq]; exact (hIoc_G.1.sub hIoc_F.1).add htail_int.2.1
  · have hIoc_sub_int : Integrable (fun h : ℝ =>
        (({r ∈ Ioc R₀ R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioc R₀ R₁ | fF r = h}).ncard : ℝ)) :=
      hIoc_G.1.sub hIoc_F.1
    have hIoc_sub_eq : (∫ h : ℝ, ((({r ∈ Ioc R₀ R₁ | fG r = h}).ncard : ℝ) -
        (({r ∈ Ioc R₀ R₁ | fF r = h}).ncard : ℝ))) =
        (∫ h : ℝ, (({r ∈ Ioc R₀ R₁ | fG r = h}).ncard : ℝ)) -
        (∫ h : ℝ, (({r ∈ Ioc R₀ R₁ | fF r = h}).ncard : ℝ)) :=
      integral_sub hIoc_G.1 hIoc_F.1
    rw [hfun_eq, integral_add hIoc_sub_int htail_int.2.1, hIoc_sub_eq,
      hIoc_G.2.1, hIoc_F.2.1, htail_int.2.2]
    have hIoo_G : IntegrableOn (fun r => |f'G r|) (Ioo R₀ R₁) :=
      ((hf'_cont bG hMG hGcv).mono (fun _ h => lt_of_lt_of_le hRs_lt h.1)).abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hIoo_F : IntegrableOn (fun r => |f'F r|) (Ioo R₀ R₁) :=
      ((hf'_cont bF hMF hFcv).mono (fun _ h => lt_of_lt_of_le hRs_lt h.1)).abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← integral_sub hIoo_G hIoo_F, ← setIntegral_Ioi_split hR₁_R₀.le hIoi_int]

end ExteriorAndRayCrofton

section InteriorCrofton

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology ENNReal

noncomputable def L_set (t : ℝ) (Q : ℂ[X]) (R : ℝ) : Set ℂ :=
  {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).re = 0 ∧
    |(Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).im| ≤ R}

noncomputable def N_set (S : Set ℂ) (θ h : ℝ) : ℝ :=
  (({x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S}).ncard : ℝ)

noncomputable def N_line (t : ℝ) (Q : ℂ[X]) (θ h : ℝ) : ℝ :=
  (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
    (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0}).ncard : ℝ)

lemma mem_L_set_iff {t : ℝ} {Q : ℂ[X]} {R : ℝ} (w : ℂ) :
    w ∈ L_set t Q R ↔ ∃ s ∈ Icc (-R) R, Q.eval w = rayDir t false * (s : ℂ) := by
  dsimp [L_set]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨(Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).im, abs_le.mp him, ?_⟩
    have h1 : Complex.exp ((t : ℂ) * Complex.I) * Q.eval w =
        Complex.I * (((Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).im : ℝ) : ℂ) := by
      apply Complex.ext
      · calc (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).re = 0 := hre
          _ = (Complex.I * (((Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).im : ℝ) : ℂ)).re := by simp
      · simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have hexp : Q.eval w = Complex.exp (-(t : ℂ) * Complex.I) *
        (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w) := by
      rw [← mul_assoc, ← Complex.exp_add]; simp
    conv_lhs => rw [hexp, h1]
    dsimp [rayDir, arm_σ]; simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, mul_one]; ring
  · rintro ⟨s, hs, hq⟩
    have h1 : Complex.exp ((t : ℂ) * Complex.I) * Q.eval w = Complex.I * (s : ℂ) := by
      rw [hq]; dsimp [rayDir, arm_σ]; simp
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; simp
    refine ⟨by rw [h1]; simp, ?_⟩
    rw [h1]; simpa using abs_le.mpr hs

lemma L_set_bounded {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {Q : ℂ[X]} (hQm : Q.Monic)
    (hQd : Q.natDegree = n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M > (0 : ℝ), L_set t Q R ⊆ Metric.closedBall 0 M := by
  obtain ⟨M, hM, hbd⟩ := monic_eval_norm_le_bound hn hQm hQd R
  refine ⟨max M 1, by positivity, fun w hw => ?_⟩
  rw [mem_L_set_iff] at hw
  obtain ⟨s, hs, hq⟩ := hw
  rw [mem_closedBall_zero_iff]
  refine le_trans (hbd w ?_) (le_max_left _ _)
  rw [hq, norm_mul, norm_rayDir, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr hs

lemma line_inter_card_le_n {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {Q : ℂ[X]} (hQm : Q.Monic)
    (hQd : Q.natDegree = n) {θ : ℝ} (hcos : Real.cos (t + (n : ℝ) * θ) ≠ 0) (h : ℝ) :
    {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0}.Finite ∧
      N_line t Q θ h ≤ (n : ℝ) := by
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let b : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((h : ℂ) * Complex.I)
  let L_lin : ℂ[X] := C a * X + C b
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hL_deg : L_lin.natDegree = 1 := by
    have hCa : (C a * X).natDegree = 1 := by
      rw [natDegree_C_mul ha0, natDegree_X]
    have hCb : (C b).degree < (C a * X).degree := by
      rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr ha0) X_ne_zero), hCa]
      exact degree_C_le.trans_lt (by norm_num)
    simpa [L_lin, hCa] using natDegree_add_eq_left_of_degree_lt hCb
  have hL_lead : L_lin.leadingCoeff = a := by
    have h1 : L_lin.coeff 1 = a := by simp [L_lin]
    rw [leadingCoeff, hL_deg, h1]
  let p_C : ℂ[X] := C (Complex.exp ((t : ℂ) * Complex.I)) * Q.comp L_lin
  have hp_deg : p_C.natDegree = n := by
    have hexp0 : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [natDegree_C_mul hexp0, natDegree_comp, hQd, hL_deg, mul_one]
  have hp_coeff_n : p_C.coeff n = Complex.exp (((t + (n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    have hexp0 : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h1 : p_C.coeff n = p_C.leadingCoeff := by rw [leadingCoeff, hp_deg]
    rw [h1, leadingCoeff_C_mul_of_isUnit (Ne.isUnit hexp0), leadingCoeff_comp (by rw [hL_deg]; norm_num),
      hQm.leadingCoeff, one_mul, hL_lead, hQd]
    dsimp [a]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  let p_R : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (p_C.coeff k).re * X ^ k
  have hpR_eval : ∀ x : ℝ, p_R.eval x = (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re := by
    intro x
    have hev : p_C.eval (x : ℂ) = Complex.exp ((t : ℂ) * Complex.I) * Q.eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      simp only [p_C, eval_mul, eval_C, eval_comp, L_lin, eval_add, eval_X, a, b]; ring_nf
    rw [← hev]
    conv_rhs => rw [eval_eq_sum_range, hp_deg, Complex.re_sum]
    dsimp [p_R]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, mul_comm]
  have hpR_coeff_n : p_R.coeff n = Real.cos (t + (n : ℝ) * θ) := by
    dsimp [p_R]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),
      hp_coeff_n, Complex.exp_ofReal_mul_I_re]
  have hpR_ne : p_R ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hpR_coeff_n; exact hcos hpR_coeff_n.symm
  have hpR_deg : p_R.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    dsimp [p_R]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    exact Finset.sum_eq_zero fun k hk => by rw [Finset.mem_range] at hk; rw [if_neg (by omega)]
  have hsub : {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0} ⊆
      (p_R.roots.toFinset : Set ℝ) := by
    intro x hx
    change (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0 at hx
    rw [← hpR_eval x] at hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hpR_ne]
    exact hx
  refine ⟨(p_R.roots.toFinset.finite_toSet).subset hsub, ?_⟩
  dsimp [N_line]
  have hle : ({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0}).ncard ≤
      p_R.roots.toFinset.card := by
    have h1 := Set.ncard_le_ncard hsub (p_R.roots.toFinset.finite_toSet)
    simpa using h1
  have hcard_le : p_R.roots.toFinset.card ≤ n :=
    (Multiset.toFinset_card_le p_R.roots).trans ((Polynomial.card_roots' p_R).trans hpR_deg)
  exact_mod_cast hle.trans hcard_le

set_option maxHeartbeats 800000 in
private lemma regular_Icc_grid_branches_line {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (t₀ : ℝ) {u v : ℝ} (huv : u ≤ v)
    (hreg : ∀ s ∈ Icc u v, ∀ x : ℂ, Q.derivative.IsRoot x → Q.eval x ≠ rayDir t₀ false * (s : ℂ)) :
    ∃ (Ms : ℕ) (γs : Fin Ms → Fin n → ℝ → ℂ) (γs' : Fin Ms → Fin n → ℝ → ℂ) (lo' hi' : Fin Ms → ℝ),
      0 < Ms ∧
      (∀ j₀ : Fin Ms, lo' j₀ < gridPt u v Ms j₀.1 ∧ gridPt u v Ms (j₀.1 + 1) < hi' j₀) ∧
      (∀ j₀ : Fin Ms, ∀ r : Fin n,
        AnalyticOnNhd ℝ (γs j₀ r) (Ioo (lo' j₀) (hi' j₀)) ∧
        AnalyticOnNhd ℝ (γs' j₀ r) (Ioo (lo' j₀) (hi' j₀)) ∧
        (∀ s ∈ Ioo (lo' j₀) (hi' j₀), HasDerivAt (γs j₀ r) (γs' j₀ r s) s) ∧
        (∀ s ∈ Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)),
          Q.eval (γs j₀ r s) = rayDir t₀ false * (s : ℂ) ∧
          Q.derivative.eval (γs j₀ r s) ≠ 0 ∧
          γs' j₀ r s = rayDir t₀ false / Q.derivative.eval (γs j₀ r s))) ∧
      (∀ j₀ : Fin Ms, ∀ s ∈ Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)),
        Function.Injective (fun r : Fin n => γs j₀ r s)) ∧
      (∀ j₀ : Fin Ms, ∀ s ∈ Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)), ∀ w : ℂ,
        Q.eval w = rayDir t₀ false * (s : ℂ) ↔ ∃ r : Fin n, w = γs j₀ r s) := by
  have hlocal : ∀ s₀ : Icc u v, ∃ δ > (0 : ℝ), ∃ (γ : Fin n → ℝ → ℂ) (γ' : Fin n → ℝ → ℂ),
      (∀ r : Fin n,
        AnalyticOnNhd ℝ (γ r) (Metric.ball s₀.1 δ) ∧
        AnalyticOnNhd ℝ (γ' r) (Metric.ball s₀.1 δ) ∧
        (∀ s ∈ Metric.ball s₀.1 δ, HasDerivAt (γ r) (γ' r s) s ∧
          Q.eval (γ r s) = rayDir t₀ false * (s : ℂ) ∧
          Q.derivative.eval (γ r s) ≠ 0 ∧
          γ' r s = rayDir t₀ false / Q.derivative.eval (γ r s))) ∧
      (∀ s ∈ Metric.ball s₀.1 δ, Function.Injective (fun r : Fin n => γ r s)) ∧
      (∀ s ∈ Metric.ball s₀.1 δ, ∀ w : ℂ,
        Q.eval w = rayDir t₀ false * (s : ℂ) ↔ ∃ r : Fin n, w = γ r s) := by
    intro s₀
    let p₀ : ℂ[X] := Q - C (rayDir t₀ false * (s₀.1 : ℂ))
    have hp₀_mon : p₀.Monic := by
      have hc : (C (rayDir t₀ false * (s₀.1 : ℂ))).degree < Q.degree := by
        rw [degree_eq_natDegree hQm.ne_zero, hQd]
        exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
      exact hQm.sub_of_left hc
    have hp₀_deg : p₀.natDegree = n := by
      simpa [p₀, hQd] using (natDegree_sub_C : (Q - C (rayDir t₀ false * (s₀.1 : ℂ))).natDegree = Q.natDegree)
    have hp₀_nodup : p₀.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]; intro a; by_contra hgt; push Not at hgt
      have h2 : 2 ≤ p₀.rootMultiplicity a := by rwa [← Polynomial.count_roots]
      have hdvd : (X - C a) ^ 2 ∣ p₀ := (pow_dvd_pow (X - C a) h2).trans (pow_rootMultiplicity_dvd p₀ a)
      obtain ⟨q, hq⟩ := hdvd
      have hder0 : p₀.derivative.eval a = 0 := by rw [hq, derivative_mul, derivative_pow]; simp
      have hroot : p₀.IsRoot a := by rw [hq]; simp
      have hev : Q.eval a = rayDir t₀ false * (s₀.1 : ℂ) := by
        have h1 : p₀.eval a = 0 := hroot; simp only [p₀, eval_sub, eval_C] at h1; exact sub_eq_zero.mp h1
      have hderQ : Q.derivative.IsRoot a := by simpa [IsRoot, p₀] using hder0
      exact hreg s₀.1 s₀.2 a hderQ hev
    have hp₀_sp : p₀.Splits := IsAlgClosed.splits p₀
    have hp₀_card : p₀.roots.card = n := by rw [← hp₀_deg]; exact hp₀_sp.natDegree_eq_card_roots.symm
    let L : List ℂ := p₀.roots.toList
    have hlen : L.length = n := by rw [Multiset.length_toList, hp₀_card]
    let z₀ : Fin n → ℂ := fun i => L[i.cast hlen.symm]
    have hz₀_mem : ∀ i : Fin n, z₀ i ∈ p₀.roots := fun i => by
      have hm : L[i.cast hlen.symm] ∈ L := List.getElem_mem _; rwa [← Multiset.mem_toList]
    have hz₀_eval : ∀ i : Fin n, Q.eval (z₀ i) = rayDir t₀ false * (s₀.1 : ℂ) := fun i => by
      have hr := (mem_roots hp₀_mon.ne_zero).mp (hz₀_mem i)
      simp only [IsRoot, p₀, eval_sub, eval_C] at hr; exact sub_eq_zero.mp hr
    have hz₀_inj : Function.Injective z₀ := by
      intro i j hij
      have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by simpa [L, Multiset.coe_toList] using hp₀_nodup)
      exact Fin.ext ((hL_nodup.getElem_inj_iff).mp hij)
    have hdz : ∃ ε₀ > (0 : ℝ), ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → 2 * ε₀ ≤ ‖z₀ r₁ - z₀ r₂‖ := by
      rcases eq_or_lt_of_le hn with rfl | hn_gt
      · refine ⟨1, one_pos, fun r₁ r₂ hne => absurd (Subsingleton.elim r₁ r₂) hne⟩
      · let pairs := (Finset.univ : Finset (Fin n)).offDiag
        have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
        let d := pairs.inf' hne fun p => ‖z₀ p.1 - z₀ p.2‖
        have hd : 0 < d := (Finset.lt_inf'_iff hne).mpr fun p hp => norm_pos_iff.mpr
          (sub_ne_zero.mpr fun heq => (Finset.mem_offDiag.mp hp).2.2 (hz₀_inj heq))
        refine ⟨d / 2, half_pos hd, fun r₁ r₂ hne12 => ?_⟩
        rw [show 2 * (d / 2) = d by ring]
        have hp_mem : (r₁, r₂) ∈ pairs :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ r₁, Finset.mem_univ r₂, hne12⟩
        exact Finset.inf'_le _ hp_mem
    obtain ⟨ε₀, hε₀, hsep⟩ := hdz
    have hloc_r : ∀ r : Fin n, ∃ δr > (0 : ℝ), ∃ (γr : ℝ → ℂ) (γr' : ℝ → ℂ),
        AnalyticOnNhd ℝ γr (Metric.ball s₀.1 δr) ∧
        AnalyticOnNhd ℝ γr' (Metric.ball s₀.1 δr) ∧
        (∀ s ∈ Metric.ball s₀.1 δr,
          HasDerivAt γr (γr' s) s ∧ Q.eval (γr s) = rayDir t₀ false * (s : ℂ) ∧
          Q.derivative.eval (γr s) ≠ 0 ∧ γr' s = rayDir t₀ false / Q.derivative.eval (γr s) ∧
          γr s ∈ Metric.ball (z₀ r) ε₀) := by
      intro r
      have hne0 : Q.derivative.eval (z₀ r) ≠ 0 := by
        intro h0; exact hreg s₀.1 s₀.2 (z₀ r) h0 (hz₀_eval r)
      have ha_poly : AnalyticAt ℂ (fun w => Q.eval w) (z₀ r) :=
        AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q (z₀ r) trivial
      have hder_ne : deriv (fun w => Q.eval w) (z₀ r) ≠ 0 := by rwa [Polynomial.deriv]
      let g := ha_poly.hasStrictDerivAt.localInverse (fun w => Q.eval w)
        (deriv (fun w => Q.eval w) (z₀ r)) (z₀ r) hder_ne
      let line : ℝ → ℂ := fun s => rayDir t₀ false * (s : ℂ)
      let γr : ℝ → ℂ := g ∘ line
      let γr' : ℝ → ℂ := fun s => rayDir t₀ false / Q.derivative.eval (γr s)
      have hline_an : ∀ s : ℝ, AnalyticAt ℝ line s := fun s =>
        analyticAt_const.mul (Complex.ofRealCLM.analyticAt s)
      have hg_an0 : AnalyticAt ℝ g (line s₀.1) := by
        have ha1 := (ha_poly.analyticAt_localInverse hder_ne).restrictScalars (𝕜 := ℝ)
        dsimp [line]; rwa [hz₀_eval r] at ha1
      have hγ_an0 : AnalyticAt ℝ γr s₀.1 := hg_an0.comp (hline_an s₀.1)
      have hev_an : ∀ᶠ s in 𝓝 s₀.1, AnalyticAt ℝ γr s := hγ_an0.eventually_analyticAt
      have hev_rinv : ∀ᶠ s in 𝓝 s₀.1, Q.eval (γr s) = line s := by
        have h1 := ha_poly.hasStrictDerivAt.eventually_right_inverse hder_ne
        rw [hz₀_eval r] at h1
        exact (hline_an s₀.1).continuousAt.eventually h1
      have hγ_s₀ : γr s₀.1 = z₀ r := by
        dsimp [γr, line]
        rw [← hz₀_eval r]
        exact (ha_poly.hasStrictDerivAt.eventually_left_inverse hder_ne).self_of_nhds
      have hev_ball : ∀ᶠ s in 𝓝 s₀.1, γr s ∈ Metric.ball (z₀ r) ε₀ := by
        have h1 : Metric.ball (z₀ r) ε₀ ∈ 𝓝 (γr s₀.1) := by
          rw [hγ_s₀]; exact Metric.ball_mem_nhds (z₀ r) hε₀
        exact hγ_an0.continuousAt h1
      have hev_all := hev_an.and (hev_rinv.and hev_ball)
      obtain ⟨δr, hδr, hδr_prop⟩ := Metric.mem_nhds_iff.mp hev_all
      have hγ_chain : ∀ s ∈ Metric.ball s₀.1 δr,
          Q.derivative.eval (γr s) ≠ 0 ∧ HasDerivAt γr (γr' s) s := by
        intro s hs
        have ha_s : AnalyticAt ℝ γr s := (hδr_prop hs).1
        have hder_γ := ha_s.differentiableAt.hasDerivAt
        have hder_Q : HasDerivAt (fun w => Q.eval w) (Q.derivative.eval (γr s)) (γr s) :=
          (hasStrictDerivAt_poly_eval Q (γr s)).hasDerivAt
        have hcomp : HasDerivAt (fun u => Q.eval (γr u))
            (Q.derivative.eval (γr s) * deriv γr s) s :=
          (hder_Q.scomp s hder_γ).congr_deriv (by rw [smul_eq_mul, mul_comm])
        have heq_nhds : (fun u => Q.eval (γr u)) =ᶠ[𝓝 s] line := by
          have hmem : Metric.ball s₀.1 δr ∈ 𝓝 s := Metric.isOpen_ball.mem_nhds hs
          filter_upwards [hmem] with u hu; exact (hδr_prop hu).2.1
        have hline_der : HasDerivAt line (rayDir t₀ false) s := by
          simpa [line] using (Complex.ofRealCLM.hasDerivAt).const_mul (rayDir t₀ false)
        have hder_eq : Q.derivative.eval (γr s) * deriv γr s = rayDir t₀ false :=
          (hcomp.congr_of_eventuallyEq heq_nhds.symm).unique hline_der
        have hne_Qs : Q.derivative.eval (γr s) ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hder_eq; exact rayDir_ne_zero t₀ false hder_eq.symm
        have hderiv_eq : deriv γr s = γr' s := by
          dsimp [γr']; rw [eq_div_iff hne_Qs, mul_comm]; exact hder_eq
        exact ⟨hne_Qs, hderiv_eq ▸ hder_γ⟩
      have hγ'_an : AnalyticOnNhd ℝ γr' (Metric.ball s₀.1 δr) := fun s hs => by
        have ha_s := (hδr_prop hs).1
        have ha_Qd : AnalyticAt ℝ (fun w => Q.derivative.eval w) (γr s) :=
          (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (γr s) trivial).restrictScalars (𝕜 := ℝ)
        exact analyticAt_const.div (ha_Qd.comp ha_s) (hγ_chain s hs).1
      refine ⟨δr, hδr, γr, γr', fun s hs => (hδr_prop hs).1, hγ'_an, fun s hs => ?_⟩
      exact ⟨(hγ_chain s hs).2, (hδr_prop hs).2.1, (hγ_chain s hs).1, rfl, (hδr_prop hs).2.2⟩
    let δ : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun r => (hloc_r r).choose
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun r _ => (hloc_r r).choose_spec.1
    let γ : Fin n → ℝ → ℂ := fun r => (hloc_r r).choose_spec.2.choose
    let γ' : Fin n → ℝ → ℂ := fun r => (hloc_r r).choose_spec.2.choose_spec.choose
    have hγ_sub : ∀ r : Fin n, ∀ s ∈ Metric.ball s₀.1 δ, s ∈ Metric.ball s₀.1 (hloc_r r).choose := by
      intro r s hs
      have hle : δ ≤ (hloc_r r).choose := Finset.inf'_le _ (Finset.mem_univ r)
      exact Metric.ball_subset_ball hle hs
    have hγ_inj : ∀ s ∈ Metric.ball s₀.1 δ, Function.Injective (fun r : Fin n => γ r s) := by
      intro s hs r₁ r₂ heq
      by_contra hne
      have hp1 := (hloc_r r₁).choose_spec.2.choose_spec.choose_spec.2.2 s (hγ_sub r₁ s hs)
      have hp2 := (hloc_r r₂).choose_spec.2.choose_spec.choose_spec.2.2 s (hγ_sub r₂ s hs)
      have hb1 := hp1.2.2.2.2
      have hb2 := hp2.2.2.2.2
      rw [Metric.mem_ball, dist_eq_norm] at hb1 hb2
      dsimp only at heq
      have htri : ‖z₀ r₁ - z₀ r₂‖ ≤ ‖γ r₁ s - z₀ r₁‖ + ‖γ r₂ s - z₀ r₂‖ := by
        calc ‖z₀ r₁ - z₀ r₂‖ = ‖(γ r₂ s - z₀ r₂) - (γ r₁ s - z₀ r₁)‖ := by rw [heq]; ring_nf
          _ ≤ ‖γ r₂ s - z₀ r₂‖ + ‖γ r₁ s - z₀ r₁‖ := norm_sub_le _ _
          _ = ‖γ r₁ s - z₀ r₁‖ + ‖γ r₂ s - z₀ r₂‖ := add_comm _ _
      linarith [hsep r₁ r₂ hne]
    refine ⟨δ, hδ, γ, γ', fun r => ⟨fun s hs =>
        (hloc_r r).choose_spec.2.choose_spec.choose_spec.1 s (hγ_sub r s hs),
        fun s hs => (hloc_r r).choose_spec.2.choose_spec.choose_spec.2.1 s (hγ_sub r s hs),
        fun s hs => let hp := (hloc_r r).choose_spec.2.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)
          ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩⟩, hγ_inj, fun s hs w => ?_⟩
    let p : ℂ[X] := Q - C (rayDir t₀ false * (s : ℂ))
    have hp_mon : p.Monic := by
      have hc : (C (rayDir t₀ false * (s : ℂ))).degree < Q.degree := by
        rw [degree_eq_natDegree hQm.ne_zero, hQd]
        exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
      exact hQm.sub_of_left hc
    have hp_deg : p.natDegree = n := by
      simpa [p, hQd] using (natDegree_sub_C : (Q - C (rayDir t₀ false * (s : ℂ))).natDegree = Q.natDegree)
    have hp_card : p.roots.card = n := by
      rw [← hp_deg]; exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    let S : Finset ℂ := Finset.univ.image (fun r : Fin n => γ r s)
    have hS_card : S.card = n := by
      dsimp [S]; rw [Finset.card_image_of_injective _ (hγ_inj s hs), Finset.card_fin]
    have hS_sub : S.val ≤ p.roots := by
      rw [Multiset.le_iff_count]; intro z
      by_cases hz : z ∈ S
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hz; obtain ⟨r, rfl⟩ := hz
        have hp_r := (hloc_r r).choose_spec.2.choose_spec.choose_spec.2.2 s (hγ_sub r s hs)
        have hroot : p.IsRoot (γ r s) := by simp [IsRoot, p]; exact sub_eq_zero.mpr hp_r.2.1
        have hmem : γ r s ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hroot
        have hcnt1 : S.val.count (γ r s) = 1 := Multiset.count_eq_one_of_mem S.nodup (by simp [S])
        have hcnt2 : 1 ≤ p.roots.count (γ r s) := Multiset.count_pos.mpr hmem
        omega
      · have hcnt0 : S.val.count z = 0 := Multiset.count_eq_zero.mpr hz; omega
    have hroots_eq : p.roots = S.val := by
      symm; exact Multiset.eq_of_le_of_card_le hS_sub (by rw [hp_card]; exact hS_card.ge)
    have hr_mem : Q.eval w = rayDir t₀ false * (s : ℂ) ↔ w ∈ p.roots := by
      rw [mem_roots hp_mon.ne_zero]; simp [IsRoot, p, sub_eq_zero]
    rw [hr_mem, hroots_eq]; simp only [S, Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun _ => eq_comm
  have hcov : Icc u v ⊆ ⋃ s₀ : Icc u v, Metric.ball s₀.1 ((hlocal s₀).choose / 2) := fun s hs =>
    mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hlocal ⟨s, hs⟩).choose_spec.1)⟩
  obtain ⟨fin, hfin_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun s₀ : Icc u v => Metric.ball s₀.1 ((hlocal s₀).choose / 2)) (fun _ => Metric.isOpen_ball) hcov
  have hfin_ne : fin.Nonempty := by
    have hmem := hfin_cov (left_mem_Icc.mpr huv)
    simp only [mem_iUnion] at hmem; obtain ⟨s₀, hs₀, _⟩ := hmem; exact ⟨s₀, hs₀⟩
  let δmin : ℝ := fin.inf' hfin_ne fun s₀ => (hlocal s₀).choose / 2
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hfin_ne).mpr fun s₀ _ =>
    half_pos (hlocal s₀).choose_spec.1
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
    intro j₀; ext s; dsimp [lo', hi']; rw [mem_Ioo, Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hcell_in : ∀ j₀ : Fin Ms,
      Icc (gridPt u v Ms j₀.1) (gridPt u v Ms (j₀.1 + 1)) ⊆ Ioo (lo' j₀) (hi' j₀) := by
    intro j₀ s hs
    rw [hsub_ball j₀, Metric.mem_ball]
    have hs₀_mem : s₀_of j₀ ∈ fin := (hcell_pick j₀).choose_spec.1
    have hpt_ball : gridPt u v Ms j₀.1 ∈ Metric.ball (s₀_of j₀).1 ((hlocal (s₀_of j₀)).choose / 2) :=
      (hcell_pick j₀).choose_spec.2
    have hds : dist s (gridPt u v Ms j₀.1) < δmin := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hlen := gridPt_sub_succ u v Ms j₀.1
      linarith [hs.2, hstep_lt]
    have hdmin_le : δmin ≤ (hlocal (s₀_of j₀)).choose / 2 := Finset.inf'_le _ hs₀_mem
    have htri := dist_triangle s (gridPt u v Ms j₀.1) (s₀_of j₀).1
    rw [Metric.mem_ball] at hpt_ball
    linarith
  let γs : Fin Ms → Fin n → ℝ → ℂ := fun j₀ => (hlocal (s₀_of j₀)).choose_spec.2.choose
  let γs' : Fin Ms → Fin n → ℝ → ℂ := fun j₀ => (hlocal (s₀_of j₀)).choose_spec.2.choose_spec.choose
  refine ⟨Ms, γs, γs', lo', hi', hMs_pos, ?_, ?_, ?_, ?_⟩
  · intro j₀
    have hle : gridPt u v Ms j₀.1 ≤ gridPt u v Ms (j₀.1 + 1) := gridPt_mono huv Ms (Nat.le_succ _)
    exact ⟨(hcell_in j₀ (left_mem_Icc.mpr hle)).1, (hcell_in j₀ (right_mem_Icc.mpr hle)).2⟩
  · intro j₀ r
    have hsp := (hlocal (s₀_of j₀)).choose_spec.2.choose_spec.choose_spec
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs; rw [hsub_ball] at hs; exact (hsp.1 r).1 s hs
    · intro s hs; rw [hsub_ball] at hs; exact (hsp.1 r).2.1 s hs
    · intro s hs; rw [hsub_ball] at hs; exact ((hsp.1 r).2.2 s hs).1
    · intro s hs; have hs' := hcell_in j₀ hs; rw [hsub_ball] at hs'
      exact ((hsp.1 r).2.2 s hs').2
  · intro j₀ s hs; have hs' := hcell_in j₀ hs; rw [hsub_ball] at hs'
    exact (hlocal (s₀_of j₀)).choose_spec.2.choose_spec.choose_spec.2.1 s hs'
  · intro j₀ s hs w; have hs' := hcell_in j₀ hs; rw [hsub_ball] at hs'
    exact (hlocal (s₀_of j₀)).choose_spec.2.choose_spec.choose_spec.2.2 s hs' w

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
        · rintro ⟨⟨h1, h2⟩, hfs⟩; refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hfs⟩; rintro rfl; exact hnot (Set.mem_singleton_iff.mpr hfs.symm)
      exact hne (by rw [heq])
    exact eventuallyEq_iff_exists_mem.mpr ⟨({f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp),
      fun h hh => by by_contra hne; exact hh (hsub1 hne)⟩
  refine ⟨fun h => (hres.2.2 h).subset fun s hs => ⟨⟨hs.1.1, hs.1.2.le⟩, hs.2⟩,
    hres.1.congr hioc_ioo.symm, (integral_congr_ae hioc_ioo).trans hres.2.1⟩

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

set_option maxHeartbeats 1600000 in
lemma interior_crofton {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {R₀ : ℝ} (hR₀ : 2 ≤ R₀) :
    μH[1] (L_set t Q R₀) ≠ ⊤ ∧
      (∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), Integrable (fun h : ℝ => N_set (L_set t Q R₀) θ h)) ∧
      IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N_set (L_set t Q R₀) θ h) (Ioo (0 : ℝ) Real.pi) ∧
      (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (L_set t Q R₀) θ h =
        (μH[1] (L_set t Q R₀)).toReal := by
  have hn1 : 1 ≤ n := by omega
  have hR₀_pos : 0 < R₀ := by linarith
  obtain ⟨M_in, hM_in_pos, hL_sub_ball⟩ := L_set_bounded hn1 t hQm hQd hR₀_pos.le
  have hd_ne : Q.derivative ≠ 0 := by
    intro h0
    have hc : Q.derivative.coeff (n - 1) = (n : ℂ) := by
      have h1 : n - 1 + 1 = n := by omega
      rw [Polynomial.coeff_derivative, h1, show Q.coeff n = 1 from hQd ▸ hQm.coeff_natDegree, one_mul]
      norm_cast
    rw [h0, Polynomial.coeff_zero] at hc; exact Nat.cast_ne_zero.mpr (by omega) hc.symm
  let critV : Set ℂ := Q.eval '' (Q.derivative.roots.toFinset : Set ℂ)
  have hcritV_fin : critV.Finite := (Q.derivative.roots.toFinset.finite_toSet).image _
  let Bset : Set ℝ := {s ∈ Ioo (-R₀) R₀ | rayDir t false * (s : ℂ) ∈ critV}
  have hB_fin : Bset.Finite := by
    have hsub : (fun s : ℝ => rayDir t false * (s : ℂ)) '' Bset ⊆ critV := by
      rintro w ⟨s, ⟨_, hs⟩, rfl⟩; exact hs
    exact Set.Finite.of_finite_image (hcritV_fin.subset hsub) ((rayDir_false_inj t).injOn)
  let B : Finset ℝ := hB_fin.toFinset
  have hB_sub : ∀ x ∈ B, x ∈ Ioo (-R₀) R₀ := fun x hx => (hB_fin.mem_toFinset.mp hx).1
  obtain ⟨m, c, hm, hc0, hcm, hinc, hdisjB, hunion⟩ :=
    partition_Ioo_diff_finset B.card (-R₀) R₀ B rfl (by linarith) hB_sub
  have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
    intro i j hij hjm; induction hij with
    | refl => exact le_rfl
    | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
  have hIoo_sub : ∀ s : Fin m, Ioo (c s.1) (c (s.1 + 1)) ⊆ Ioo (-R₀) R₀ := fun s θ hθ =>
    ⟨lt_of_le_of_lt (hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)) hθ.1,
     lt_of_lt_of_le hθ.2 (hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl)⟩
  have hreg_s : ∀ s : Fin m, ∀ u ∈ Ioo (c s.1) (c (s.1 + 1)),
      ∀ x : ℂ, Q.derivative.IsRoot x → Q.eval x ≠ rayDir t false * (u : ℂ) := by
    intro s u hu x hx hq
    have hmem_crit : rayDir t false * (u : ℂ) ∈ critV := by
      refine ⟨x, ?_, hq⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hd_ne]; exact hx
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
    regular_Icc_grid_branches_line hn1 hQm hQd t (huk_lt k s).le
      (fun u hu => hreg_s s u (hJ_sub k s hu))
  let Ms : ℕ → Fin m → ℕ := fun k s => (hbr_cell k s).choose
  let γs : ∀ k s, Fin (Ms k s) → Fin n → ℝ → ℂ := fun k s => (hbr_cell k s).choose_spec.choose
  let γs' : ∀ k s, Fin (Ms k s) → Fin n → ℝ → ℂ := fun k s => (hbr_cell k s).choose_spec.choose_spec.choose
  let lo_c : ∀ k s, Fin (Ms k s) → ℝ := fun k s => (hbr_cell k s).choose_spec.choose_spec.choose_spec.choose
  let hi_c : ∀ k s, Fin (Ms k s) → ℝ := fun k s =>
    (hbr_cell k s).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hbr_spec := fun k s => (hbr_cell k s).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let ι : ℕ → Type := fun k => (s : Fin m) × (j₀ : Fin (Ms k s)) × Fin n
  haveI : ∀ k, Fintype (ι k) := fun k => inferInstance
  haveI : ∀ k, Finite (ι k) := fun k => inferInstance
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
    fun k idx => (hbr_spec k idx.1).2.1 idx.2.1
  have hΓ_an : ∀ k idx, AnalyticOnNhd ℝ (Γ k idx) (Ioo (lo' k idx) (hi' k idx)) :=
    fun k idx => ((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).1
  have hΓ'_an : ∀ k idx, AnalyticOnNhd ℝ (Γ' k idx) (Ioo (lo' k idx) (hi' k idx)) :=
    fun k idx => ((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).2.1
  have hΓ_der : ∀ k idx, ∀ u ∈ Ioo (lo' k idx) (hi' k idx), HasDerivAt (Γ k idx) (Γ' k idx u) u :=
    fun k idx => ((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).2.2.1
  have hΓ_eval : ∀ k idx, ∀ u ∈ Icc (lo k idx) (hi k idx),
      Q.eval (Γ k idx u) = rayDir t false * (u : ℂ) :=
    fun k idx u hu => (((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).2.2.2 u hu).1
  have hΓ_injOn : ∀ k idx, InjOn (Γ k idx) (Icc (lo k idx) (hi k idx)) := fun k idx u₁ hu₁ u₂ hu₂ heq => by
    have h1 := hΓ_eval k idx u₁ hu₁
    have h2 := hΓ_eval k idx u₂ hu₂
    rw [heq] at h1
    exact rayDir_false_inj t (h1.symm.trans h2)
  let S_k : ℕ → Set ℂ := fun k => {w : ℂ | ∃ s : Fin m, ∃ u ∈ Icc (uk k s) (vk k s),
    Q.eval w = rayDir t false * (u : ℂ)}
  have hSk_sub_L : ∀ k, S_k k ⊆ L_set t Q R₀ := fun k w ⟨s, u, hu, hq⟩ => by
    rw [mem_L_set_iff]
    have hu_ioo := hIoo_sub s (hJ_sub k s hu)
    exact ⟨u, Ioo_subset_Icc_self hu_ioo, hq⟩
  have hSk_mono : Monotone S_k := fun i j hij w ⟨s, u, hu, hq⟩ => ⟨s, u, hJ_mono s hij hu, hq⟩
  let E_in : Set ℂ := {w : ℂ | Q.eval w ∈ (fun u : ℝ => rayDir t false * (u : ℂ)) '' (B ∪ {-R₀, R₀})}
  have hEin_fin : E_in.Finite :=
    finite_preimage_eval hn1 hQm hQd ((B.finite_toSet.union ((Set.finite_singleton R₀).insert (-R₀))).image _)
  have hSk_union : L_set t Q R₀ \ E_in ⊆ ⋃ k : ℕ, S_k k := by
    rintro w ⟨hwL, hwE⟩
    rw [mem_L_set_iff] at hwL
    obtain ⟨u, hu_icc, hq⟩ := hwL
    have hu_ne1 : u ≠ -R₀ := fun h => hwE ⟨u, by simp [h], hq.symm⟩
    have hu_ne2 : u ≠ R₀ := fun h => hwE ⟨u, by simp [h], hq.symm⟩
    have hu_ioo : u ∈ Ioo (-R₀) R₀ := ⟨lt_of_le_of_ne hu_icc.1 hu_ne1.symm, lt_of_le_of_ne hu_icc.2 hu_ne2⟩
    have hu_notB : u ∉ (B : Set ℝ) := fun h => hwE ⟨u, Or.inl h, hq.symm⟩
    have hu_diff : u ∈ Ioo (-R₀) R₀ \ (B : Set ℝ) := ⟨hu_ioo, hu_notB⟩
    rw [hunion] at hu_diff
    rcases mem_iUnion₂.mp hu_diff with ⟨s_nat, hs_lt, hu_s⟩
    rw [Finset.mem_range] at hs_lt
    let s : Fin m := ⟨s_nat, hs_lt⟩
    rw [← hJ_union s] at hu_s
    rcases mem_iUnion.mp hu_s with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, s, u, hk, hq⟩
  have hSk_disj : ∀ k, Pairwise fun idx₁ idx₂ : ι k =>
      Disjoint (Γ k idx₁ '' Ioo (lo k idx₁) (hi k idx₁)) (Γ k idx₂ '' Ioo (lo k idx₂) (hi k idx₂)) := by
    intro k idx₁ idx₂ hne; rw [Set.disjoint_left]
    rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, h2⟩
    have hev1 := hΓ_eval k idx₁ u₁ (Ioo_subset_Icc_self hu₁)
    have hev2 := hΓ_eval k idx₂ u₂ (Ioo_subset_Icc_self hu₂)
    rw [h2] at hev2
    have hu_eq : u₁ = u₂ := rayDir_false_inj t (hev1.symm.trans hev2)
    subst hu_eq
    have hs_eq : idx₁.1 = idx₂.1 := by
      by_contra hs_ne
      have hu1_ioo := hJ_sub k idx₁.1 (gridPt_Icc_subset (huk_lt k idx₁.1).le
        (hbr_spec k idx₁.1).1 idx₁.2.1.isLt (Ioo_subset_Icc_self hu₁))
      have hu2_ioo := hJ_sub k idx₂.1 (gridPt_Icc_subset (huk_lt k idx₂.1).le
        (hbr_spec k idx₂.1).1 idx₂.2.1.isLt (Ioo_subset_Icc_self hu₂))
      have hne_val : idx₁.1.1 ≠ idx₂.1.1 := fun h => hs_ne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have := hmono_c (idx₁.1.1 + 1) idx₂.1.1 (by omega) (by omega); linarith [hu1_ioo.2, hu2_ioo.1]
      · have := hmono_c (idx₂.1.1 + 1) idx₁.1.1 (by omega) (by omega); linarith [hu2_ioo.2, hu1_ioo.1]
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
    · intro u hu; exact hΓ_der k idx u ⟨(hlo_hi_ext k idx).1.trans_le hu.1, hu.2.trans_lt (hlo_hi_ext k idx).2⟩
    · intro u hu; exact ((hΓ'_an k idx u ⟨(hlo_hi_ext k idx).1.trans_le hu.1,
        hu.2.trans_lt (hlo_hi_ext k idx).2⟩).continuousAt).continuousWithinAt
  have hSk_fin : ∀ k, μH[1] (S_k k) ≠ ⊤ := fun k => by
    rw [hSk_meas_eq k]; exact ne_top_of_lt (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top)
  have hSk_toReal : ∀ k, (μH[1] (S_k k)).toReal =
      ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx), ‖Γ' k idx u‖ := fun k => by
    rw [hSk_meas_eq k, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (hlo_lt_hi k idx).le fun _ _ => norm_nonneg _),
      intervalIntegral.integral_of_le (hlo_lt_hi k idx).le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let badθ_k : ℕ → Set ℝ := fun k => {θ ∈ Ioo (0 : ℝ) Real.pi |
    Real.cos (t + (n : ℝ) * θ) = 0 ∨
    ∃ idx : ι k, (Γ' k idx ((lo k idx + hi k idx) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0}
  have hbadθ_k_fin : ∀ k, (badθ_k k).Finite := by
    intro k
    have hcos_fin : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.cos (t + (n : ℝ) * θ) = 0}.Finite := by
      let lo_z : ℤ := Int.floor ((t + (n : ℝ) * 0) / Real.pi - 1 / 2)
      let hi_z : ℤ := Int.ceil ((t + (n : ℝ) * Real.pi) / Real.pi - 1 / 2)
      refine (Finset.finite_toSet ((Finset.Icc lo_z hi_z).image
        fun m : ℤ => ((m : ℝ) * Real.pi + Real.pi / 2 - t) / (n : ℝ))).subset ?_
      rintro θ ⟨hθ, hcos⟩
      rw [Real.cos_eq_zero_iff] at hcos; obtain ⟨m, hm⟩ := hcos
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hθ_eq : θ = ((m : ℝ) * Real.pi + Real.pi / 2 - t) / (n : ℝ) := by
        rw [eq_div_iff hn_pos.ne']; linarith
      have hm_eq : (m : ℝ) = (t + (n : ℝ) * θ) / Real.pi - 1 / 2 := by
        field_simp [Real.pi_ne_zero]; linarith
      have hm_lo : lo_z ≤ m := by
        have h1 : (lo_z : ℝ) ≤ (t + (n : ℝ) * 0) / Real.pi - 1 / 2 := Int.floor_le _
        have h2 : (t + (n : ℝ) * 0) / Real.pi - 1 / 2 < (m : ℝ) := by
          rw [hm_eq]; have : 0 < (n : ℝ) * θ := mul_pos hn_pos hθ.1
          linarith [div_lt_div_of_pos_right (by linarith : t + (n : ℝ) * 0 < t + (n : ℝ) * θ) Real.pi_pos]
        exact_mod_cast (h1.trans_lt h2).le
      have hm_hi : m ≤ hi_z := by
        have h1 : (t + (n : ℝ) * Real.pi) / Real.pi - 1 / 2 ≤ (hi_z : ℝ) := Int.le_ceil _
        have h2 : (m : ℝ) < (t + (n : ℝ) * Real.pi) / Real.pi - 1 / 2 := by
          rw [hm_eq]; have : (n : ℝ) * θ < (n : ℝ) * Real.pi := mul_lt_mul_of_pos_left hθ.2 hn_pos
          linarith [div_lt_div_of_pos_right (by linarith : t + (n : ℝ) * θ < t + (n : ℝ) * Real.pi) Real.pi_pos]
        exact_mod_cast (h2.trans_le h1).le
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨m, ⟨hm_lo, hm_hi⟩, hθ_eq.symm⟩
    have him_fin : ∀ idx : ι k, {θ ∈ Ioo (0 : ℝ) Real.pi |
        (Γ' k idx ((lo k idx + hi k idx) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0}.Finite := by
      intro idx
      let w := Γ' k idx ((lo k idx + hi k idx) / 2)
      have hw_ne : w ≠ 0 := by
        have hmid_icc : (lo k idx + hi k idx) / 2 ∈ Icc (lo k idx) (hi k idx) :=
          ⟨by linarith [hlo_lt_hi k idx], by linarith [hlo_lt_hi k idx]⟩
        have hsp := ((hbr_spec k idx.1).2.2.1 idx.2.1 idx.2.2).2.2.2 ((lo k idx + hi k idx) / 2) hmid_icc
        dsimp [w, Γ', γs']; rw [hsp.2.2]; exact div_ne_zero (rayDir_ne_zero t false) hsp.2.1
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
      have hm_lo : lo_z ≤ m := by
        have hfl : (lo_z : ℝ) ≤ Complex.arg w / Real.pi - 1 := Int.floor_le _
        have hm_gt : Complex.arg w / Real.pi - 1 < (m : ℝ) := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; linarith [hθ.2]
        exact_mod_cast (hfl.trans_lt hm_gt).le
      have hm_hi : m ≤ hi_z := by
        have hcl : Complex.arg w / Real.pi ≤ (hi_z : ℝ) := Int.le_ceil _
        have hm_lt : (m : ℝ) < Complex.arg w / Real.pi := by
          rw [lt_div_iff₀ Real.pi_pos]; linarith [hθ.1]
        exact_mod_cast (hm_lt.trans_le hcl).le
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨m, ⟨hm_lo, hm_hi⟩, hθ_eq.symm⟩
    have hsub : badθ_k k ⊆ {θ ∈ Ioo (0 : ℝ) Real.pi | Real.cos (t + (n : ℝ) * θ) = 0} ∪
        ⋃ idx : ι k, {θ ∈ Ioo (0 : ℝ) Real.pi |
          (Γ' k idx ((lo k idx + hi k idx) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0} := by
      rintro θ ⟨hθ, h1 | ⟨idx, h2⟩⟩
      · exact Or.inl ⟨hθ, h1⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨idx, hθ, h2⟩)
    exact (hcos_fin.union (Set.finite_iUnion him_fin)).subset hsub
  have hSk_eval : ∀ k θ, θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k →
      Integrable (fun h : ℝ => N_set (S_k k) θ h) ∧
      (∀ h : ℝ, N_set (S_k k) θ h ≤ (n : ℝ) ∧ (M_in < |h| → N_set (S_k k) θ h = 0)) ∧
      (∫ h : ℝ, N_set (S_k k) θ h) =
        ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx),
          |(Γ' k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
    intro k θ hθ
    have hcos : Real.cos (t + (n : ℝ) * θ) ≠ 0 := fun h => hθ.2 ⟨hθ.1, Or.inl h⟩
    have hθ_ne : ∀ idx : ι k,
        (Γ' k idx ((lo k idx + hi k idx) / 2) * Complex.exp (-(θ : ℂ) * Complex.I)).im ≠ 0 :=
      fun idx h => hθ.2 ⟨hθ.1, Or.inr ⟨idx, h⟩⟩
    have harc := fun idx : ι k =>
      one_arc_crofton_eval_int (hlo_lt_hi k idx) (hlo_hi_ext k idx).1 (hlo_hi_ext k idx).2
        (hΓ_an k idx) (hΓ'_an k idx) (hΓ_der k idx) (hθ_ne idx)
    let arm_x : ℝ → ι k → Set ℝ := fun h idx =>
      (fun u => (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
        {u ∈ Ioo (lo k idx) (hi k idx) | (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
    have hset_sub : ∀ h : ℝ, {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} ⊆
        (⋃ idx ∈ (Finset.univ : Finset (ι k)), arm_x h idx) ∪
        {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ E_end k} := by
      intro h x hx
      rcases (hSk_eq_arcs k).2 hx with hU | hE
      · rcases mem_iUnion.mp hU with ⟨idx, u, hu, hzu⟩
        have hrot : Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
          rw [hzu, mul_assoc, mul_left_comm (Complex.exp ((θ : ℂ) * Complex.I)), ← Complex.exp_add]; simp
        exact Or.inl (mem_iUnion₂.mpr ⟨idx, Finset.mem_univ _, u, ⟨hu, by rw [hrot]; simp⟩, by dsimp only; rw [hrot]; simp⟩)
      · exact Or.inr hE
    have hU_sub : ∀ h : ℝ, (⋃ idx ∈ (Finset.univ : Finset (ι k)), arm_x h idx) ⊆
        {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} := by
      intro h x hx; rcases mem_iUnion₂.mp hx with ⟨idx, _, u, ⟨hu, him⟩, hre⟩
      have hrot : Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
        Complex.ext (by simpa using hre) (by simpa using him)
      have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = Γ k idx u := by
        rw [← hrot, mul_left_comm, ← Complex.exp_add]; simp
      change Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k
      rw [hz_eq]; exact (hSk_eq_arcs k).1 (mem_iUnion.mpr ⟨idx, u, hu, rfl⟩)
    have hdisj : ∀ h : ℝ, Pairwise fun idx₁ idx₂ => Disjoint (arm_x h idx₁) (arm_x h idx₂) := by
      intro h idx₁ idx₂ hne; rw [Set.disjoint_left]
      rintro x ⟨u₁, ⟨hu₁, him₁⟩, hre₁⟩ ⟨u₂, ⟨hu₂, him₂⟩, hre₂⟩
      have hz_eq : Γ k idx₁ u₁ = Γ k idx₂ u₂ := mul_right_cancel₀ (Complex.exp_ne_zero _)
        (Complex.ext (by simpa using hre₁.trans hre₂.symm) (by simpa using him₁.trans him₂.symm))
      exact Set.disjoint_left.mp (hSk_disj k hne) ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hz_eq.symm⟩
    have hcard_arm : ∀ h : ℝ, ∀ idx : ι k, (arm_x h idx).ncard =
        ({u ∈ Ioo (lo k idx) (hi k idx) | (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard := by
      intro h idx; refine Set.ncard_image_of_injOn ?_
      rintro u₁ ⟨hu₁, him₁⟩ u₂ ⟨hu₂, him₂⟩ hre
      have hz_eq : Γ k idx u₁ = Γ k idx u₂ := mul_right_cancel₀ (Complex.exp_ne_zero _)
        (Complex.ext (by simpa using hre) (by simpa using him₁.trans him₂.symm))
      exact hΓ_injOn k idx (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self hu₂) hz_eq
    let bad_h_k : Set ℝ := (fun w : ℂ => (w * Complex.exp (-(θ : ℂ) * Complex.I)).im) '' E_end k
    have hbad_h_fin : bad_h_k.Finite := (hEend_fin k).image _
    have hN_ae : (fun h : ℝ => N_set (S_k k) θ h) =ᵐ[volume] fun h : ℝ =>
        ∑ idx : ι k, (({u ∈ Ioo (lo k idx) (hi k idx) |
          (Γ k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
      refine eventuallyEq_iff_exists_mem.mpr ⟨bad_h_kᶜ,
        mem_ae_iff.mpr (by simpa using hbad_h_fin.measure_zero volume), fun h hh => ?_⟩
      have hE_emp : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ E_end k} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hx; apply hh
        refine ⟨Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I), hx, ?_⟩
        dsimp only; rw [mul_assoc, mul_left_comm (Complex.exp ((θ : ℂ) * Complex.I)), ← Complex.exp_add]
        simp
      have hS_eq : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} =
          ⋃ idx : ι k, arm_x h idx := by
        refine subset_antisymm ?_ ?_
        · intro x hx
          rcases hset_sub h hx with hU | hE
          · simp only [mem_iUnion, Finset.mem_univ, exists_true_left] at hU ⊢; exact hU
          · exfalso; have : x ∈ (∅ : Set ℝ) := hE_emp ▸ hE; exact this
        · intro x hx
          apply hU_sub h
          simp only [mem_iUnion, Finset.mem_univ, exists_true_left] at hx ⊢; exact hx
      have hfin_arm : ∀ idx : ι k, (arm_x h idx).Finite := fun idx => ((harc idx).1 h).image _
      dsimp [N_set]
      rw [hS_eq, Set.ncard_iUnion_of_finite hfin_arm (hdisj h), finsum_eq_sum_of_fintype]
      push_cast
      exact Finset.sum_congr rfl fun idx _ => by rw [hcard_arm h idx]
    have hN_int : Integrable (fun h : ℝ => N_set (S_k k) θ h) :=
      (MeasureTheory.integrable_finsetSum _ fun idx _ => (harc idx).2.1).congr hN_ae.symm
    have hN_le : ∀ h : ℝ, N_set (S_k k) θ h ≤ (n : ℝ) ∧ (M_in < |h| → N_set (S_k k) θ h = 0) := by
      intro h
      obtain ⟨hfin_line, hcard_line⟩ := line_inter_card_le_n hn1 t hQm hQd hcos h
      constructor
      · have hsubL : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} ⊆
            {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
              (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0} := by
          intro x hx
          have hL := hSk_sub_L k hx
          exact hL.1
        have hnc : ({x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k}).ncard ≤
            ({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
              (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0}).ncard :=
          Set.ncard_le_ncard hsubL hfin_line
        have hnc' : (({x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k}).ncard : ℝ) ≤
            N_line t Q θ h := by dsimp [N_line]; exact_mod_cast hnc
        exact hnc'.trans hcard_line
      · intro hgt
        have hemp : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
          intro hx
          have hball : ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ M_in := by
            have hmem := hL_sub_ball (hSk_sub_L k hx)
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
      rw [integral_congr_ae hN_ae, integral_finset_sum _ fun idx _ => (harc idx).2.1]
      exact Finset.sum_congr rfl fun idx _ => (harc idx).2.2
    exact ⟨hN_int, hN_le, hN_eval⟩
  let bound_h : ℝ → ℝ := (Icc (-M_in) M_in).indicator (fun _ => (n : ℝ))
  have hbound_h_int : Integrable bound_h :=
    (integrableOn_const (C := (n : ℝ)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
  have hbound_h_eval : ∫ h : ℝ, bound_h h = 2 * (n : ℝ) * M_in := by
    dsimp [bound_h]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith : -M_in ≤ M_in)]
    ring
  have hN_bound_int : ∀ k θ, θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k →
      (∀ h : ℝ, ‖N_set (S_k k) θ h‖ ≤ bound_h h) ∧
      ∫ h : ℝ, N_set (S_k k) θ h ≤ 2 * (n : ℝ) * M_in := by
    intro k θ hθ
    obtain ⟨hN_int, hN_le, _⟩ := hSk_eval k θ hθ
    have hpt : ∀ h : ℝ, ‖N_set (S_k k) θ h‖ ≤ bound_h h := by
      intro h
      dsimp [N_set]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hh : h ∈ Icc (-M_in) M_in
      · dsimp [bound_h]; rw [indicator_of_mem hh]; exact (hN_le h).1
      · have hgt : M_in < |h| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with hlt | hlt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact hlt
        have h0 := (hN_le h).2 hgt; dsimp [N_set] at h0
        dsimp [bound_h]; rw [indicator_of_notMem hh, h0]
    refine ⟨hpt, ?_⟩
    rw [← hbound_h_eval]
    refine integral_mono hN_int hbound_h_int fun h => ?_
    calc N_set (S_k k) θ h ≤ ‖N_set (S_k k) θ h‖ := le_abs_self _
      _ ≤ bound_h h := hpt h
  have hSk_bd : ∀ k : ℕ, (μH[1] (S_k k)).toReal ≤ 4 * (n : ℝ) * M_in := by
    intro k
    let bad_pair : Set ℝ := badθ_k k ∪ (fun θ : ℝ => θ + Real.pi / 2) ⁻¹' (badθ_k k)
    have hbad_pair_fin : bad_pair.Finite :=
      (hbadθ_k_fin k).union ((hbadθ_k_fin k).preimage ((add_left_injective (Real.pi / 2)).injOn))
    let seq : ℕ → ℝ := fun m => Real.pi / (2 * ((m : ℝ) + 2))
    have hseq_inj : Function.Injective seq := by
      intro a b hab
      have ha : 0 < 2 * ((a : ℝ) + 2) := by positivity
      have hb : 0 < 2 * ((b : ℝ) + 2) := by positivity
      have heq : 2 * ((a : ℝ) + 2) = 2 * ((b : ℝ) + 2) := by
        have := div_eq_div_iff ha.ne' hb.ne' |>.mp hab
        have hmul : (a : ℝ) + 2 = (b : ℝ) + 2 := by
          nlinarith [Real.pi_pos]
        linarith
      have : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective this
    have hseq_sub : Set.range seq ⊆ Ioo (0 : ℝ) (Real.pi / 2) := by
      rintro _ ⟨m, rfl⟩
      refine ⟨div_pos Real.pi_pos (by positivity), ?_⟩
      dsimp [seq]
      have hgt1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hnon : ((Set.range seq) \ bad_pair).Nonempty :=
      ((Set.infinite_range_of_injective hseq_inj).diff hbad_pair_fin).nonempty
    obtain ⟨θ₁, hθ₁_rng, hθ₁_nbad⟩ := hnon
    have hθ₁_half : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2) := hseq_sub hθ₁_rng
    let θ₂ : ℝ := θ₁ + Real.pi / 2
    have hθ₁_good : θ₁ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k :=
      ⟨⟨hθ₁_half.1, by linarith [hθ₁_half.2, Real.pi_pos]⟩, fun h => hθ₁_nbad (Or.inl h)⟩
    have hθ₂_good : θ₂ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k :=
      ⟨⟨by dsimp [θ₂]; linarith [hθ₁_half.1, Real.pi_pos], by dsimp [θ₂]; linarith [hθ₁_half.2]⟩, fun h => hθ₁_nbad (Or.inr h)⟩
    have hexp_rot : Complex.exp (-(θ₂ : ℂ) * Complex.I) = Complex.exp (-(θ₁ : ℂ) * Complex.I) * (-Complex.I) := by
      dsimp [θ₂]
      rw [Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]
      congr 1
      rw [neg_mul, Complex.exp_neg, Complex.exp_ofReal_mul_I,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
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
      have hi1 : IntegrableOn (fun u => |(Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)).im|)
          (Ioo (lo k idx) (hi k idx)) :=
        hcont_1.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun u => |(Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im|)
          (Ioo (lo k idx) (hi k idx)) :=
        hcont_2.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hin : IntegrableOn (fun u => ‖Γ' k idx u‖) (Ioo (lo k idx) (hi k idx)) :=
        hcont_n.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← integral_add hi1 hi2]
      exact integral_mono hin (hi1.add hi2) (fun u => hpt_norm idx u)
    rw [hSk_toReal k]
    calc ∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx), ‖Γ' k idx u‖
        ≤ ∑ idx : ι k, ((∫ u in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)).im|) +
            (∫ u in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im|)) :=
          Finset.sum_le_sum fun idx _ => hint_idx idx
      _ = (∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx u * Complex.exp (-(θ₁ : ℂ) * Complex.I)).im|) +
          (∑ idx : ι k, ∫ u in Ioo (lo k idx) (hi k idx),
            |(Γ' k idx u * Complex.exp (-(θ₂ : ℂ) * Complex.I)).im|) :=
          Finset.sum_add_distrib
      _ = (∫ h : ℝ, N_set (S_k k) θ₁ h) + (∫ h : ℝ, N_set (S_k k) θ₂ h) := by
          rw [(hSk_eval k θ₁ hθ₁_good).2.2, (hSk_eval k θ₂ hθ₂_good).2.2]
      _ ≤ 2 * (n : ℝ) * M_in + 2 * (n : ℝ) * M_in :=
          add_le_add (hN_bound_int k θ₁ hθ₁_good).2 (hN_bound_int k θ₂ hθ₂_good).2
      _ = 4 * (n : ℝ) * M_in := by ring
  have hSk_enn_bd : ∀ k : ℕ, μH[1] (S_k k) ≤ ENNReal.ofReal (4 * (n : ℝ) * M_in) := fun k => by
    calc μH[1] (S_k k) = ENNReal.ofReal (μH[1] (S_k k)).toReal :=
          (ENNReal.ofReal_toReal (hSk_fin k)).symm
      _ ≤ ENNReal.ofReal (4 * (n : ℝ) * M_in) := ENNReal.ofReal_le_ofReal (hSk_bd k)
  have hL_eq_union : μH[1] (L_set t Q R₀) = μH[1] (⋃ k : ℕ, S_k k) := by
    have hE0 : μH[1] E_in = 0 := hausdorffMeasure_one_finite_eq_zero hEin_fin
    refine le_antisymm ?_ (measure_mono (iUnion_subset fun k => hSk_sub_L k))
    have hsub : L_set t Q R₀ ⊆ (⋃ k : ℕ, S_k k) ∪ E_in := by
      intro w hw
      by_cases hwE : w ∈ E_in
      · exact Or.inr hwE
      · exact Or.inl (hSk_union ⟨hw, hwE⟩)
    calc μH[1] (L_set t Q R₀) ≤ μH[1] ((⋃ k : ℕ, S_k k) ∪ E_in) := measure_mono hsub
      _ ≤ μH[1] (⋃ k : ℕ, S_k k) + μH[1] E_in := measure_union_le _ _
      _ = μH[1] (⋃ k : ℕ, S_k k) := by rw [hE0, add_zero]
  have hSk_tendsto_enn : Tendsto (fun k : ℕ => μH[1] (S_k k)) atTop (𝓝 (μH[1] (L_set t Q R₀))) := by
    rw [hL_eq_union]; exact tendsto_measure_iUnion_atTop hSk_mono
  have hL_le : μH[1] (L_set t Q R₀) ≤ ENNReal.ofReal (4 * (n : ℝ) * M_in) :=
    le_of_tendsto hSk_tendsto_enn (Eventually.of_forall hSk_enn_bd)
  have hL_fin : μH[1] (L_set t Q R₀) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL_le
  have hSk_tendsto_real : Tendsto (fun k : ℕ => (μH[1] (S_k k)).toReal)
      atTop (𝓝 (μH[1] (L_set t Q R₀)).toReal) :=
    (ENNReal.tendsto_toReal hL_fin).comp hSk_tendsto_enn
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
        dsimp [μθ, μu]
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
        intro p hp
        have hu_cont : ContinuousAt (Γ' k idx) p.2 :=
          (hΓ'_an k idx p.2 ⟨(hlo_hi_ext k idx).1.trans hp.2.1,
            hp.2.2.trans (hlo_hi_ext k idx).2⟩).continuousAt
        have hcomp : ContinuousAt (fun q : ℝ × ℝ =>
            |(Γ' k idx q.2 * Complex.exp (-(q.1 : ℂ) * Complex.I)).im|) p := by
          refine ContinuousAt.abs (Complex.continuous_im.continuousAt.comp ?_)
          exact (hu_cont.comp continuousAt_snd).mul
            ((Complex.continuous_exp.continuousAt.comp
              ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).neg.mul
                continuousAt_const)))
        exact hcomp.continuousWithinAt
      have hbd_ae : ∀ᵐ p ∂(μθ.prod μu), ‖F_idx idx p‖ ≤ C := by
        have hmem_prod : ∀ᵐ p ∂(μθ.prod μu), p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (lo k idx) (hi k idx) := by
          dsimp [μθ, μu]
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        refine hmem_prod.mono fun p hp => ?_
        dsimp [F_idx]
        rw [abs_of_nonneg (abs_nonneg _)]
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
        rw [ae_iff, show {θ : ℝ | ¬θ ∉ badθ_k k} = badθ_k k by ext; simp]
        exact hbad0
      exact (hmem_ioo.and hnot_bad).mono fun θ ⟨h1, h2⟩ => (hSk_eval k θ ⟨h1, h2⟩).2.2
    have hint_lhs : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N_set (S_k k) θ h) (Ioo (0 : ℝ) Real.pi) :=
      hsum_int.congr hae_θ.symm
    refine ⟨hint_lhs, ?_⟩
    rw [integral_congr_ae hae_θ,
      integral_finset_sum _ fun idx _ => (hF_int idx).integral_prod_left]
    have hidx_eval : ∀ idx : ι k,
        ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ u in Ioo (lo k idx) (hi k idx),
          |(Γ' k idx u * Complex.exp (-(θ : ℂ) * Complex.I)).im| =
        2 * ∫ u in Ioo (lo k idx) (hi k idx), ‖Γ' k idx u‖ := by
      intro idx
      rw [MeasureTheory.integral_integral_swap (hF_int idx), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      let w := Γ' k idx u
      by_cases hw0 : w = 0
      · simp [show Γ' k idx u = 0 from hw0]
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
      Integrable (fun h : ℝ => N_set (L_set t Q R₀) θ h) ∧
      Tendsto (fun k : ℕ => ∫ h : ℝ, N_set (S_k k) θ h)
        atTop (𝓝 (∫ h : ℝ, N_set (L_set t Q R₀) θ h)) := by
    intro θ hθ
    have hθ_good : ∀ k : ℕ, θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k := fun k =>
      ⟨hθ.1, fun hk => hθ.2 (mem_iUnion.mpr ⟨k, hk⟩)⟩
    have hcos : Real.cos (t + (n : ℝ) * θ) ≠ 0 := by
      intro hc; exact hθ.2 (mem_iUnion.mpr ⟨0, hθ.1, Or.inl hc⟩)
    let bad_h_in : Set ℝ := (fun w : ℂ => (w * Complex.exp (-(θ : ℂ) * Complex.I)).im) '' E_in
    have hbad_h_in_fin : bad_h_in.Finite := hEin_fin.image _
    have hnot_bad_h : ∀ᵐ h ∂volume, h ∉ bad_h_in := by
      rw [ae_iff, show {x : ℝ | ¬x ∉ bad_h_in} = bad_h_in by ext; simp]
      exact hbad_h_in_fin.measure_zero volume
    have hlim_h : ∀ᵐ h ∂volume, Tendsto (fun k : ℕ => N_set (S_k k) θ h)
        atTop (𝓝 (N_set (L_set t Q R₀) θ h)) := by
      refine hnot_bad_h.mono fun h hh => ?_
      let S_L : Set ℝ := {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ L_set t Q R₀}
      have hS_L_fin : S_L.Finite := by
        obtain ⟨hfin, _⟩ := line_inter_card_le_n hn1 t hQm hQd hcos h
        exact hfin.subset fun x hx => hx.1
      have hex_k : ∀ x ∈ S_L, ∃ k : ℕ,
          Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k := by
        intro x hx
        have hnotE : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∉ E_in := by
          intro hxE; apply hh
          refine ⟨Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I), hxE, ?_⟩
          dsimp only; rw [mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]
          simp [add_comm]
        exact mem_iUnion.mp (hSk_union ⟨hx, hnotE⟩)
      classical
      let K : ℕ := hS_L_fin.toFinset.sup fun x =>
        if hx : x ∈ S_L then (hex_k x hx).choose else 0
      have hconst : ∀ k ≥ K, N_set (S_k k) θ h = N_set (L_set t Q R₀) θ h := by
        intro k hk
        have hset_eq : {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ S_k k} = S_L := by
          refine subset_antisymm (fun x hx => hSk_sub_L k hx) fun x hx => ?_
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
    have hL_meas : AEStronglyMeasurable (fun h : ℝ => N_set (L_set t Q R₀) θ h) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop hF_meas hlim_h
    have hL_bd : ∀ᵐ h ∂volume, ‖N_set (L_set t Q R₀) θ h‖ ≤ bound_h h := by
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
  have houter_bd : ∀ k : ℕ, ∀ᵐ θ ∂μθ, ‖∫ h : ℝ, N_set (S_k k) θ h‖ ≤ 2 * (n : ℝ) * M_in := by
    intro k
    refine hae_good_θ.mono fun θ hθ => ?_
    have hθ_good : θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k :=
      ⟨hθ.1, fun hk => hθ.2 (mem_iUnion.mpr ⟨k, hk⟩)⟩
    have hnn : 0 ≤ ∫ h : ℝ, N_set (S_k k) θ h := integral_nonneg fun h => by dsimp [N_set]; positivity
    rw [Real.norm_of_nonneg hnn]
    exact (hN_bound_int k θ hθ_good).2
  have houter_lim : ∀ᵐ θ ∂μθ, Tendsto (fun k : ℕ => ∫ h : ℝ, N_set (S_k k) θ h)
      atTop (𝓝 (∫ h : ℝ, N_set (L_set t Q R₀) θ h)) :=
    hae_good_θ.mono fun θ hθ => (hinner_conv θ hθ).2
  have houter_L_meas : AEStronglyMeasurable (fun θ : ℝ => ∫ h : ℝ, N_set (L_set t Q R₀) θ h) μθ :=
    aestronglyMeasurable_of_tendsto_ae atTop houter_meas houter_lim
  have houter_L_bd : ∀ᵐ θ ∂μθ, ‖∫ h : ℝ, N_set (L_set t Q R₀) θ h‖ ≤ 2 * (n : ℝ) * M_in := by
    filter_upwards [houter_lim, hae_good_θ] with θ hlim hθ
    exact le_of_tendsto hlim.norm (Eventually.of_forall fun k => by
      have hθ_good : θ ∈ Ioo (0 : ℝ) Real.pi \ badθ_k k :=
        ⟨hθ.1, fun hk => hθ.2 (mem_iUnion.mpr ⟨k, hk⟩)⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun h => by dsimp [N_set]; positivity)]
      exact (hN_bound_int k θ hθ_good).2)
  have houter_L_int : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N_set (L_set t Q R₀) θ h) (Ioo (0 : ℝ) Real.pi) :=
    (integrable_const (2 * (n : ℝ) * M_in)).mono' houter_L_meas houter_L_bd
  have houter_tendsto : Tendsto
      (fun k : ℕ => ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (S_k k) θ h)
      atTop (𝓝 (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (L_set t Q R₀) θ h)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 2 * (n : ℝ) * M_in)
      houter_meas (integrable_const _) houter_bd houter_lim
  have hhalf_tendsto : Tendsto
      (fun k : ℕ => (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (S_k k) θ h)
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (L_set t Q R₀) θ h)) :=
    tendsto_const_nhds.mul houter_tendsto
  have hhalf_eq : (fun k : ℕ => (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (S_k k) θ h) =
      fun k : ℕ => (μH[1] (S_k k)).toReal := funext fun k => (hSk_outer_eval k).2
  rw [hhalf_eq] at hhalf_tendsto
  refine ⟨hL_fin, hae_good_θ.mono fun θ hθ => (hinner_conv θ hθ).1, houter_L_int,
    tendsto_nhds_unique hhalf_tendsto hSk_tendsto_real⟩

end InteriorCrofton

section MainCroftonAndShift

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology ENNReal

lemma L_set_X_pow_measure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    μH[1] (L_set t (X ^ n) R) ≠ ⊤ ∧
      (μH[1] (L_set t (X ^ n) R)).toReal = 2 * (n : ℝ) * R ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hset : L_set t (X ^ n) 0 = {0} := by
      ext w; rw [mem_L_set_iff]; constructor
      · rintro ⟨s, hs, hq⟩
        have hs0 : s = 0 := le_antisymm (by linarith [hs.2]) (by linarith [hs.1])
        subst hs0; simp only [eval_pow, eval_X, Complex.ofReal_zero, mul_zero] at hq
        exact eq_zero_of_pow_eq_zero hq
      · rintro rfl; refine ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
        simp [zero_pow (by omega : n ≠ 0)]
    rw [hset, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton 0)]
    refine ⟨ENNReal.zero_ne_top, ?_⟩
    rw [ENNReal.toReal_zero, Real.zero_rpow (by positivity), mul_zero]
  · let L : ℝ := R ^ (1 / (n : ℝ))
    have hL_pos : 0 < L := Real.rpow_pos_of_pos hR_pos _
    have hLn : L ^ n = R := by
      dsimp [L]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    let arm : (Bool × Fin n) → Set ℂ := fun j =>
      (fun u : ℝ => (u : ℂ) * rayOmega t n j) '' Ioc 0 L
    have hpick_root : ∀ {b : Bool} {z : ℂ}, z ^ n = rayDir t b → ∃ k : Fin n, z = rayOmega t n (b, k) := by
      intro b z hz
      have h0 : (X ^ n - C (rayDir t b) : ℂ[X]).eval z = 0 := by simp [hz]
      rw [X_pow_sub_rayDir_eq_prod t hn b, eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨k, _, hk⟩ := h0
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
      exact ⟨k, hk⟩
    have hsub1 : L_set t (X ^ n) R ⊆ {0} ∪ ⋃ j : Bool × Fin n, arm j := by
      intro w hw
      rw [mem_L_set_iff] at hw
      obtain ⟨s, hs, hq⟩ := hw
      simp only [eval_pow, eval_X] at hq
      rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
      · refine Or.inr ?_
        let u : ℝ := (-s) ^ (1 / (n : ℝ))
        have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith) _
        have hu_mem : u ∈ Ioc 0 L := ⟨hu_pos, Real.rpow_le_rpow (by linarith) (by linarith [hs.1]) (by positivity)⟩
        have hun : u ^ n = -s := by
          dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -s),
            one_div_mul_cancel hn_pos.ne', Real.rpow_one]
        have hzn : (w / (u : ℂ)) ^ n = rayDir t true := by
          have hu_c0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
          rw [div_pow, div_eq_iff (pow_ne_zero n hu_c0), hq, ← Complex.ofReal_pow, hun,
            rayDir_eq_false_mul t true (-s)]
          dsimp [arm_σ]; simp
        obtain ⟨k, hk⟩ := hpick_root hzn
        have hw_eq : w = (u : ℂ) * rayOmega t n (true, k) := by
          have hu_c0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
          rw [← hk, mul_div_cancel₀ _ hu_c0]
        exact mem_iUnion.mpr ⟨(true, k), u, hu_mem, hw_eq.symm⟩
      · left; simp only [Complex.ofReal_zero, mul_zero] at hq; exact eq_zero_of_pow_eq_zero hq
      · refine Or.inr ?_
        let u : ℝ := s ^ (1 / (n : ℝ))
        have hu_pos : 0 < u := Real.rpow_pos_of_pos hs_pos _
        have hu_mem : u ∈ Ioc 0 L := ⟨hu_pos, Real.rpow_le_rpow hs_pos.le hs.2 (by positivity)⟩
        have hun : u ^ n = s := by
          dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
            one_div_mul_cancel hn_pos.ne', Real.rpow_one]
        have hzn : (w / (u : ℂ)) ^ n = rayDir t false := by
          have hu_c0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
          rw [div_pow, div_eq_iff (pow_ne_zero n hu_c0), hq]
          have : ((u : ℂ) ^ n) = (s : ℂ) := by rw [← Complex.ofReal_pow, hun]
          rw [this, mul_comm]
        obtain ⟨k, hk⟩ := hpick_root hzn
        have hw_eq : w = (u : ℂ) * rayOmega t n (false, k) := by
          have hu_c0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
          rw [← hk, mul_div_cancel₀ _ hu_c0]
        exact mem_iUnion.mpr ⟨(false, k), u, hu_mem, hw_eq.symm⟩
    have hsub2 : {0} ∪ (⋃ j : Bool × Fin n, arm j) ⊆ L_set t (X ^ n) R := by
      rintro w (rfl | hw)
      · rw [mem_L_set_iff]; refine ⟨0, ⟨by linarith, hR_pos.le⟩, ?_⟩
        simp [zero_pow (by omega : n ≠ 0)]
      · rcases mem_iUnion.mp hw with ⟨j, u, hu, rfl⟩
        rw [mem_L_set_iff]
        refine ⟨arm_σ j.1 * u ^ n, ?_, ?_⟩
        · have hu_le : u ^ n ≤ R := by rw [← hLn]; exact pow_le_pow_left₀ hu.1.le hu.2 n
          cases hj : j.1 <;> simp [arm_σ, hj] <;> constructor <;> linarith [pow_nonneg hu.1.le n]
        · simp only [eval_pow, eval_X, mul_pow, rayOmega_pow t hn]
          rw [← Complex.ofReal_pow, mul_comm _ (rayDir t j.1), rayDir_eq_false_mul t j.1 (u ^ n)]
    have hdisj : Pairwise fun j₁ j₂ => Disjoint (arm j₁) (arm j₂) := by
      intro j₁ j₂ hne; rw [Set.disjoint_left]
      rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, h2⟩
      have hu_norm : u₁ = u₂ := by
        have h1 : ‖(u₁ : ℂ) * rayOmega t n j₁‖ = u₁ := by
          rw [norm_mul, norm_rayOmega, mul_one, Complex.norm_real, Real.norm_of_nonneg hu₁.1.le]
        have h2n : ‖(u₂ : ℂ) * rayOmega t n j₂‖ = u₂ := by
          rw [norm_mul, norm_rayOmega, mul_one, Complex.norm_real, Real.norm_of_nonneg hu₂.1.le]
        dsimp only at h2
        rw [← h1, ← h2n, h2]
      subst hu_norm
      have hu_c0 : (u₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu₁.1.ne'
      have hpow := congr_arg (· ^ n) h2
      simp only [mul_pow, rayOmega_pow t hn] at hpow
      have hdir : rayDir t j₁.1 = rayDir t j₂.1 := mul_left_cancel₀ (pow_ne_zero n hu_c0) hpow.symm
      have hb_eq : j₁.1 = j₂.1 := by
        cases h1 : j₁.1 <;> cases h2b : j₂.1
        · rfl
        · exfalso; dsimp [rayDir, arm_σ] at hdir; rw [h1, h2b] at hdir
          have h0 : Complex.exp (-(t : ℂ) * Complex.I) * Complex.I = 0 := by
            have : (Complex.exp (-(t : ℂ) * Complex.I) * Complex.I * 1 : ℂ) =
                Complex.exp (-(t : ℂ) * Complex.I) * Complex.I * (-1) := by simpa using hdir
            linear_combination this / 2
          exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h0
        · exfalso; dsimp [rayDir, arm_σ] at hdir; rw [h1, h2b] at hdir
          have h0 : Complex.exp (-(t : ℂ) * Complex.I) * Complex.I = 0 := by
            have : (Complex.exp (-(t : ℂ) * Complex.I) * Complex.I * (-1) : ℂ) =
                Complex.exp (-(t : ℂ) * Complex.I) * Complex.I * 1 := by simpa using hdir
            linear_combination -this / 2
          exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h0
        · rfl
      cases j₁ with | mk b₁ k₁ =>
      cases j₂ with | mk b₂ k₂ =>
      dsimp at hb_eq; subst hb_eq
      have hrom : rayOmega t n (b₁, k₁) = rayOmega t n (b₁, k₂) := mul_left_cancel₀ hu_c0 h2.symm
      have hk_eq := rayOmega_inj t hn b₁ hrom
      subst hk_eq; exact hne rfl
    have hmeas : ∀ j : Bool × Fin n, MeasurableSet (arm j) := by
      intro j
      have hkc : IsCompact ((fun u : ℝ => (u : ℂ) * rayOmega t n j) '' Icc 0 L) :=
        isCompact_Icc.image_of_continuousOn
          ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      have hset : arm j = ((fun u : ℝ => (u : ℂ) * rayOmega t n j) '' Icc 0 L) \ {0} := by
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩; refine ⟨⟨u, Ioc_subset_Icc_self hu, rfl⟩, ?_⟩
          simp [mul_eq_zero, hu.1.ne', show rayOmega t n j ≠ 0 from by
            intro h0; have := norm_rayOmega t n j; rw [h0, norm_zero] at this; norm_num at this]
        · rintro ⟨⟨u, hu, rfl⟩, hz⟩; refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, hu.2⟩, rfl⟩
          rintro rfl; exact hz (by simp)
      rw [hset]; exact hkc.measurableSet.diff (Set.finite_singleton 0).measurableSet
    have harm_meas : ∀ j : Bool × Fin n, μH[1] (arm j) = ENNReal.ofReal L := by
      intro j
      have hdiff : ((fun u : ℝ => (u : ℂ) * rayOmega t n j) '' Icc 0 L) ⊆ arm j ∪ {0} := by
        rintro _ ⟨u, hu, rfl⟩
        rcases eq_or_lt_of_le hu.1 with rfl | h1
        · exact Or.inr (by simp)
        · exact Or.inl ⟨u, ⟨h1, hu.2⟩, rfl⟩
      have hIoc_Icc : μH[1] (arm j) = μH[1] ((fun u : ℝ => (u : ℂ) * rayOmega t n j) '' Icc 0 L) := by
        refine le_antisymm (measure_mono (image_mono Ioc_subset_Icc_self)) ?_
        calc μH[1] ((fun u : ℝ => (u : ℂ) * rayOmega t n j) '' Icc 0 L)
            ≤ μH[1] (arm j ∪ {0}) := measure_mono hdiff
          _ ≤ μH[1] (arm j) + μH[1] {0} := measure_union_le _ _
          _ = μH[1] (arm j) := by rw [hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton 0), add_zero]
      rw [hIoc_Icc]
      have hinj : InjOn (fun u : ℝ => (u : ℂ) * rayOmega t n j) (Icc 0 L) := by
        intro u₁ _ u₂ _ h12
        have hrom_ne : rayOmega t n j ≠ 0 := fun h0 => by
          have := norm_rayOmega t n j; rw [h0, norm_zero] at this; norm_num at this
        exact Complex.ofReal_injective (mul_right_cancel₀ hrom_ne h12)
      have hder : ∀ u ∈ Icc 0 L, HasDerivAt (fun x : ℝ => (x : ℂ) * rayOmega t n j) (rayOmega t n j) u := by
        intro u _
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (rayOmega t n j)
      have hlen := hausdorffMeasure_one_image_Icc_eq_integral hL_pos.le hinj hder continuousOn_const
      simpa [norm_rayOmega, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] using hlen
    have hmeas_eq : μH[1] (L_set t (X ^ n) R) = μH[1] (⋃ j : Bool × Fin n, arm j) := by
      refine le_antisymm ?_ (measure_mono (fun w hw => hsub2 (Or.inr hw)))
      calc μH[1] (L_set t (X ^ n) R)
          ≤ μH[1] ({0} ∪ ⋃ j : Bool × Fin n, arm j) := measure_mono hsub1
        _ ≤ μH[1] {0} + μH[1] (⋃ j : Bool × Fin n, arm j) := measure_union_le _ _
        _ = μH[1] (⋃ j : Bool × Fin n, arm j) := by
            rw [hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton 0), zero_add]
    have hbi := measure_biUnion_finset (μ := (μH[1] : Measure ℂ)) (s := (Finset.univ : Finset (Bool × Fin n)))
      (fun j₁ _ j₂ _ hne => hdisj hne) (fun j _ => hmeas j)
    rw [show (⋃ j ∈ (Finset.univ : Finset (Bool × Fin n)), arm j) = ⋃ j : Bool × Fin n, arm j by simp] at hbi
    rw [hmeas_eq, hbi]
    simp_rw [harm_meas, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have hL_nn : 0 ≤ L := hL_pos.le
    refine ⟨?_, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * n)) ENNReal.ofReal_ne_top
    · rw [ENNReal.toReal_mul, show ((2 * n : ℕ) : ℝ≥0∞).toReal = ((2 * n : ℕ) : ℝ) by simp,
        ENNReal.toReal_ofReal hL_nn, Nat.cast_mul, Nat.cast_ofNat]

lemma L_set_decomp {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {R_start R₀ R M_cv : ℝ} (hRs : 2 ≤ R_start) (hRs_lt : R_start < R₀) (hR₀_lt : R₀ < R)
    (hM_lt : M_cv < R_start) (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv)
    (bQ : ExtBranchData n t R_start Q) (hL_fin : μH[1] (L_set t Q R₀) ≠ ⊤) :
    μH[1] (L_set t Q R) ≠ ⊤ ∧
      (μH[1] (L_set t Q R)).toReal = (μH[1] (L_set t Q R₀)).toReal +
        ∑ j : Bool × Fin n, ∫ r in R₀..R, ‖extBranchDeriv bQ j r‖ := by
  let arm : (Bool × Fin n) → Set ℂ := fun j => bQ.z j '' Ioc R₀ R
  have hunion : L_set t Q R = L_set t Q R₀ ∪ ⋃ j : Bool × Fin n, arm j := by
    ext w; constructor
    · intro hw
      by_cases hw0 : w ∈ L_set t Q R₀
      · exact Or.inl hw0
      · refine Or.inr ?_
        rw [mem_L_set_iff] at hw hw0
        obtain ⟨s, hs, hq⟩ := hw
        have hs_gt : R₀ < |s| := by
          by_contra hle; push Not at hle
          exact hw0 ⟨s, abs_le.mp hle, hq⟩
        rcases lt_or_gt_of_ne (show s ≠ 0 from fun h0 => by rw [h0, abs_zero] at hs_gt; linarith) with hs_neg | hs_pos
        · have hrs : -s ∈ Ioc R₀ R := ⟨by rw [abs_of_neg hs_neg] at hs_gt; exact hs_gt, by linarith [hs.1]⟩
          have hq' : Q.eval w = rayDir t true * ((-s : ℝ) : ℂ) := by
            rw [rayDir_eq_false_mul t true (-s), hq]; dsimp [arm_σ]; simp
          obtain ⟨k, hk⟩ := (bQ.preimage_iff true (-s) (lt_trans hRs_lt hrs.1) w).mp hq'
          exact mem_iUnion.mpr ⟨(true, k), -s, hrs, hk.symm⟩
        · have hrs : s ∈ Ioc R₀ R := ⟨by rw [abs_of_pos hs_pos] at hs_gt; exact hs_gt, hs.2⟩
          obtain ⟨k, hk⟩ := (bQ.preimage_iff false s (lt_trans hRs_lt hrs.1) w).mp hq
          exact mem_iUnion.mpr ⟨(false, k), s, hrs, hk.symm⟩
    · rintro (hw0 | hwU)
      · rw [mem_L_set_iff] at hw0 ⊢
        obtain ⟨s, hs, hq⟩ := hw0
        exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hq⟩
      · rcases mem_iUnion.mp hwU with ⟨j, r, hr, rfl⟩
        rw [mem_L_set_iff]
        refine ⟨arm_σ j.1 * r, ?_, ?_⟩
        · cases hj : j.1 <;> simp [arm_σ] <;> constructor <;> linarith [hr.1, hr.2]
        · rw [bQ.eval_eq j r (hRs_lt.le.trans hr.1.le), rayDir_eq_false_mul t j.1 r]
  have hdisj_in : Disjoint (L_set t Q R₀) (⋃ j : Bool × Fin n, arm j) := by
    rw [Set.disjoint_left]; intro w hw0 hwU
    rcases mem_iUnion.mp hwU with ⟨j, r, hr, rfl⟩
    rw [mem_L_set_iff] at hw0
    obtain ⟨s, hs, hq⟩ := hw0
    have hev := bQ.eval_eq j r (hRs_lt.le.trans hr.1.le)
    rw [hq, rayDir_eq_false_mul t j.1 r] at hev
    have hsr := rayDir_false_inj t hev
    cases hj : j.1 <;> simp [arm_σ, hj] at hsr
    · linarith [hs.2, hr.1]
    · linarith [hs.1, hr.1]
  have hdisj_arm : Pairwise fun j₁ j₂ => Disjoint (arm j₁) (arm j₂) := by
    intro j₁ j₂ hne; rw [Set.disjoint_left]
    rintro w ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, h2⟩
    have h12 := bQ.disjoint j₁ j₂ r₁ (hRs_lt.le.trans hr₁.1.le) r₂ (hRs_lt.le.trans hr₂.1.le) h2.symm
    exact hne h12.1
  have hmeas_arm : ∀ j : Bool × Fin n, MeasurableSet (arm j) := by
    intro j
    have hkc : IsCompact (bQ.z j '' Icc R₀ R) :=
      isCompact_Icc.image_of_continuousOn
        ((bQ.cont j).mono fun _ hr => le_trans hRs_lt.le hr.1)
    have hset : arm j = (bQ.z j '' Icc R₀ R) \ {bQ.z j R₀} := by
      ext w; constructor
      · rintro ⟨r, hr, rfl⟩; refine ⟨⟨r, Ioc_subset_Icc_self hr, rfl⟩, ?_⟩
        rw [mem_singleton_iff]; intro heq
        have h12 := bQ.disjoint j j r (hRs_lt.le.trans hr.1.le) R₀ hRs_lt.le heq
        exact hr.1.ne' h12.2
      · rintro ⟨⟨r, hr, rfl⟩, hw⟩; refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, hr.2⟩, rfl⟩
        rintro rfl; exact hw (mem_singleton _)
    rw [hset]; exact hkc.measurableSet.diff (Set.finite_singleton _).measurableSet
  have harm_meas : ∀ j : Bool × Fin n, μH[1] (arm j) =
      ENNReal.ofReal (∫ r in R₀..R, ‖extBranchDeriv bQ j r‖) := by
    intro j
    have hdiff : bQ.z j '' Icc R₀ R ⊆ arm j ∪ {bQ.z j R₀} := by
      rintro _ ⟨r, hr, rfl⟩
      rcases eq_or_lt_of_le hr.1 with rfl | h1
      · exact Or.inr (mem_singleton _)
      · exact Or.inl ⟨r, ⟨h1, hr.2⟩, rfl⟩
    have hIoc_Icc : μH[1] (arm j) = μH[1] (bQ.z j '' Icc R₀ R) := by
      refine le_antisymm (measure_mono (image_mono Ioc_subset_Icc_self)) ?_
      calc μH[1] (bQ.z j '' Icc R₀ R)
          ≤ μH[1] (arm j ∪ {bQ.z j R₀}) := measure_mono hdiff
        _ ≤ μH[1] (arm j) + μH[1] {bQ.z j R₀} := measure_union_le _ _
        _ = μH[1] (arm j) := by
            rw [hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _), add_zero]
    rw [hIoc_Icc]
    have hinj : InjOn (bQ.z j) (Icc R₀ R) := fun r₁ hr₁ r₂ hr₂ h12 =>
      (bQ.disjoint j j r₁ (hRs_lt.le.trans hr₁.1) r₂ (hRs_lt.le.trans hr₂.1) h12).2
    have hder : ∀ r ∈ Icc R₀ R, HasDerivAt (bQ.z j) (extBranchDeriv bQ j r) r := fun r hr =>
      bQ.hasDeriv j r (lt_of_lt_of_le hRs_lt hr.1)
    have hcont' : ContinuousOn (extBranchDeriv bQ j) (Icc R₀ R) := by
      intro r hr
      have hr_gt : R_start < r := lt_of_lt_of_le hRs_lt hr.1
      have ha_z := bQ.analytic j r hr_gt
      have ha_Qd := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (bQ.z j r) trivial).restrictScalars (𝕜 := ℝ)
      have hne0 := extBranch_deriv_ne_zero bQ hM_lt (by linarith : (0 : ℝ) < R_start) hQcv j hr_gt
      have hev : extBranchDeriv bQ j = fun s => rayDir t j.1 * (Q.derivative.eval (bQ.z j s))⁻¹ := by
        ext s; dsimp [extBranchDeriv]; rw [div_eq_mul_inv]
      rw [hev]; exact (analyticAt_const.mul ((ha_Qd.comp ha_z).inv hne0)).continuousAt.continuousWithinAt
    exact hausdorffMeasure_one_image_Icc_eq_integral hR₀_lt.le hinj hder hcont'
  have hmeas_union : MeasurableSet (⋃ j : Bool × Fin n, arm j) := by
    rw [show (⋃ j : Bool × Fin n, arm j) = ⋃ j ∈ (Finset.univ : Finset (Bool × Fin n)), arm j by simp]
    exact Finset.measurableSet_biUnion _ fun j _ => hmeas_arm j
  have hbi := measure_biUnion_finset (μ := (μH[1] : Measure ℂ)) (s := (Finset.univ : Finset (Bool × Fin n)))
    (fun j₁ _ j₂ _ hne => hdisj_arm hne) (fun j _ => hmeas_arm j)
  rw [show (⋃ j ∈ (Finset.univ : Finset (Bool × Fin n)), arm j) = ⋃ j : Bool × Fin n, arm j by simp] at hbi
  rw [hunion, measure_union hdisj_in hmeas_union, hbi]
  simp_rw [harm_meas]
  have hsum_fin : (∑ j : Bool × Fin n, ENNReal.ofReal (∫ r in R₀..R, ‖extBranchDeriv bQ j r‖)) ≠ ⊤ :=
    ne_top_of_lt (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top)
  refine ⟨ENNReal.add_ne_top.mpr ⟨hL_fin, hsum_fin⟩, ?_⟩
  rw [ENNReal.toReal_add hL_fin hsum_fin,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hR₀_lt.le fun _ _ => norm_nonneg _)

lemma homog_ray_hits {n : ℕ} (hn : 1 ≤ n) (t θ : ℝ) (hcos : Real.cos (t + (n : ℝ) * θ) ≠ 0)
    {h : ℝ} (hh : h ≠ 0) :
    N_line t (X ^ n) θ h = (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let S_h : Set ℝ := {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval
    (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0}
  have hle := line_inter_card_le_n hn t (monic_X_pow n) (natDegree_X_pow n) hcos h
  let α : ℝ := t + (n : ℝ) * θ
  let k₀ : ℤ := Int.floor ((α - Real.pi / 2) / Real.pi) + 1
  have hk₀_lt : (k₀ : ℝ) * Real.pi - Real.pi / 2 < α := by
    have hle_fl : ((k₀ - 1 : ℤ) : ℝ) ≤ (α - Real.pi / 2) / Real.pi := by
      have heq : ((k₀ - 1 : ℤ) : ℝ) = (Int.floor ((α - Real.pi / 2) / Real.pi) : ℝ) := by
        simp [k₀]
      rw [heq]; exact Int.floor_le _
    have hmul : ((k₀ : ℝ) - 1) * Real.pi ≤ α - Real.pi / 2 := by
      have h1 : (k₀ : ℝ) - 1 ≤ (α - Real.pi / 2) / Real.pi := by exact_mod_cast hle_fl
      exact (le_div_iff₀ Real.pi_pos).mp h1
    have hne : ((k₀ : ℝ) - 1) * Real.pi ≠ α - Real.pi / 2 := by
      intro heq
      have hα : α = Real.pi / 2 + ((k₀ - 1 : ℤ) : ℝ) * Real.pi := by push_cast; linarith
      apply hcos
      change Real.cos α = 0
      rw [hα, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
    linarith [lt_of_le_of_ne hmul hne]
  have hk₀_gt : α < (k₀ : ℝ) * Real.pi + Real.pi / 2 := by
    have hlt_fl : (α - Real.pi / 2) / Real.pi < (k₀ : ℝ) := by
      exact_mod_cast Int.lt_floor_add_one ((α - Real.pi / 2) / Real.pi)
    have hmul := (div_lt_iff₀ Real.pi_pos).mp hlt_fl
    linarith
  let s : Fin (n + 1) → ℝ := fun r =>
    if r.1 = 0 then (α + ((k₀ : ℝ) * Real.pi + Real.pi / 2)) / 2
    else if r.1 = n then (((k₀ : ℝ) + (n : ℝ) - 1) * Real.pi + Real.pi / 2 + (α + (n : ℝ) * Real.pi)) / 2
    else ((k₀ : ℝ) + (r.1 : ℝ)) * Real.pi
  have hs_range : ∀ r : Fin (n + 1), s r ∈ Ioo α (α + (n : ℝ) * Real.pi) := by
    intro r; dsimp [s]
    split_ifs with h0 hn_eq
    · constructor
      · linarith [hk₀_gt]
      · have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos, hk₀_lt]
    · constructor
      · have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos, hk₀_gt]
      · nlinarith [Real.pi_pos, hk₀_gt]
    · have hr1 : (1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      have hrn : (r.1 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (show r.1 ≤ n - 1 by omega)
      constructor <;> nlinarith [Real.pi_pos, hk₀_lt, hk₀_gt]
  have hs_mono : StrictMono s := by
    intro r₁ r₂ hlt
    have hs_adj : ∀ j : Fin n, s j.castSucc < s j.succ := by
      intro j
      have hc0 : j.castSucc.1 = j.1 := rfl
      have hcs : j.succ.1 = j.1 + 1 := rfl
      have hne_succ0 : j.succ.1 ≠ 0 := by omega
      have hne_castn : j.castSucc.1 ≠ n := by omega
      have hjn_ne : j.1 ≠ n := by omega
      have hs0_ne : j.1 + 1 ≠ 0 := by omega
      by_cases hj0 : j.1 = 0
      · by_cases hjn : j.1 + 1 = n
        · have hn_nat : n = 1 := by omega
          dsimp only [s]
          simp only [hc0, hcs, hj0, hn_nat, ↓reduceIte]
          norm_num; nlinarith [Real.pi_pos, hk₀_lt, hk₀_gt]
        · have h1n : 1 ≠ n := by omega
          dsimp only [s]
          simp only [hc0, hcs, hj0, h1n, ↓reduceIte]
          norm_num; nlinarith [Real.pi_pos, hk₀_gt]
      · by_cases hjn : j.1 + 1 = n
        · have hn0 : n ≠ 0 := by omega
          have hj_eq : (j.1 : ℝ) = (n : ℝ) - 1 := by exact_mod_cast (by omega : j.1 = n - 1)
          dsimp only [s]
          simp only [hc0, hcs, hj0, hjn, hn0, hjn_ne, ↓reduceIte, hj_eq]
          nlinarith [Real.pi_pos, hk₀_lt]
        · dsimp only [s]
          simp only [hc0, hcs, hj0, hjn, hjn_ne, hs0_ne, ↓reduceIte]
          push_cast; nlinarith [Real.pi_pos]
    have hstep : ∀ a b : ℕ, ∀ (hab : a < b) (hb : b ≤ n),
        s ⟨a, by omega⟩ < s ⟨b, by omega⟩ := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt'
        · exact hs_adj ⟨a, by omega⟩
        · exact (ih hlt' (by omega)).trans (hs_adj ⟨k, by omega⟩)
    exact hstep r₁.1 r₂.1 hlt (Nat.lt_succ_iff.mp r₂.isLt)
  have hcos_sign : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (k₀ + (r.1 : ℤ)) * Real.cos (s r) := by
    intro r
    let m : ℤ := k₀ + (r.1 : ℤ)
    let d : ℝ := s r - (m : ℝ) * Real.pi
    have hd_mem : d ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      dsimp [d, m, s]
      split_ifs with h0 hn_eq
      · rw [h0]; push_cast; constructor <;> nlinarith [Real.pi_pos, hk₀_lt, hk₀_gt]
      · rw [hn_eq]; push_cast; constructor <;> nlinarith [Real.pi_pos, hk₀_lt, hk₀_gt]
      · push_cast; have : (k₀ : ℝ) + (r.1 : ℝ) - ((k₀ : ℝ) + (r.1 : ℝ)) = 0 := by ring
        rw [show ((k₀ : ℝ) + (r.1 : ℝ)) * Real.pi - ((k₀ : ℝ) + (r.1 : ℝ)) * Real.pi = 0 by ring]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo hd_mem
    have hs_eq : s r = d + (m : ℝ) * Real.pi := by dsimp [d]; ring
    rw [hs_eq, Real.cos_add_int_mul_pi]
    change 0 < (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Real.cos d)
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← zpow_add₀ (by norm_num), show m + m = 2 * m by ring, zpow_mul]; norm_num
    rw [← mul_assoc, hsq, one_mul]
    exact hcos_d
  let y : Fin (n + 1) → ℝ := fun r => Real.tan (Real.pi / 2 - (s r - α) / (n : ℝ))
  have hy_anti : ∀ {r₁ r₂ : Fin (n + 1)}, r₁ < r₂ → y r₂ < y r₁ := by
    intro r₁ r₂ hlt
    have hmem : ∀ r : Fin (n + 1), Real.pi / 2 - (s r - α) / (n : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      intro r
      have hr := hs_range r
      have h1 : 0 < (s r - α) / (n : ℝ) := div_pos (sub_pos.mpr hr.1) hn_pos
      have h2 : (s r - α) / (n : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hn_pos]; linarith [hr.2]
      exact ⟨by linarith, by linarith⟩
    have hs_lt := hs_mono hlt
    have harg_lt : Real.pi / 2 - (s r₂ - α) / (n : ℝ) < Real.pi / 2 - (s r₁ - α) / (n : ℝ) := by
      have : (s r₁ - α) / (n : ℝ) < (s r₂ - α) / (n : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hn_pos
      linarith
    exact Real.strictMonoOn_tan (hmem r₂) (hmem r₁) harg_lt
  have hpoly_y : ∀ r : Fin (n + 1),
      (Complex.exp ((α : ℂ) * Complex.I) * ((y r : ℂ) + Complex.I) ^ n).re =
        (Real.sqrt (1 + (y r) ^ 2)) ^ n * Real.cos (s r) := by
    intro r
    have hhr := hs_range r
    have harg : Real.pi / 2 - (s r - α) / (n : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 : 0 < (s r - α) / (n : ℝ) := div_pos (sub_pos.mpr hhr.1) hn_pos
      have h2 : (s r - α) / (n : ℝ) < Real.pi := by rw [div_lt_iff₀ hn_pos]; linarith [hhr.2]
      exact ⟨by linarith, by linarith⟩
    have harctan : Real.arctan (y r) = Real.pi / 2 - (s r - α) / (n : ℝ) :=
      Real.arctan_tan harg.1 harg.2
    have hy_polar : (y r : ℂ) + Complex.I =
        ((Real.sqrt (1 + (y r) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((Real.pi / 2 - Real.arctan (y r) : ℝ) : ℂ) * Complex.I) := by
      have hsq_pos : 0 < Real.sqrt (1 + (y r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
        Real.sin_arctan, Real.cos_arctan]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.mul_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, mul_one, add_zero]
        field_simp [hsq_pos.ne']; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, zero_mul, add_zero, Complex.add_re, Complex.mul_re, mul_one, sub_zero]
        field_simp [hsq_pos.ne']
    rw [hy_polar, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have hexp_eq : (α : ℂ) * Complex.I +
        (n : ℂ) * (((Real.pi / 2 - Real.arctan (y r) : ℝ) : ℂ) * Complex.I) =
        (s r : ℂ) * Complex.I := by
      rw [harctan]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hn_ne]; ring
    rw [mul_left_comm (Complex.exp ((α : ℂ) * Complex.I)), ← Complex.exp_add, hexp_eq,
      mul_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]; ring
  let g : ℝ → ℝ := fun u => (Complex.exp ((t : ℂ) * Complex.I) * (X ^ n : ℂ[X]).eval
    (Complex.exp ((θ : ℂ) * Complex.I) * ((u : ℂ) + (h : ℂ) * Complex.I))).re
  have hg_cont : Continuous g := by
    refine Complex.continuous_re.comp (continuous_const.mul ?_)
    have hpow : Continuous (fun u : ℝ => (Complex.exp ((θ : ℂ) * Complex.I) * ((u : ℂ) + (h : ℂ) * Complex.I)) ^ n) :=
      (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).pow n
    simpa using hpow
  have hg_x : ∀ r : Fin (n + 1), g (y r * h) =
      h ^ n * ((Real.sqrt (1 + (y r) ^ 2)) ^ n * Real.cos (s r)) := by
    intro r
    dsimp [g]
    simp only [eval_pow, eval_X]
    have hpt : (y r * h : ℝ) + (h : ℂ) * Complex.I = (h : ℂ) * ((y r : ℂ) + Complex.I) := by
      push_cast; ring
    have hev : Complex.exp ((t : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) * (((y r * h : ℝ) : ℂ) + (h : ℂ) * Complex.I)) ^ n =
        ((h ^ n : ℝ) : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * ((y r : ℂ) + Complex.I) ^ n) := by
      rw [hpt, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      have harg : (t : ℂ) * Complex.I + (n : ℂ) * ((θ : ℂ) * Complex.I) = (α : ℂ) * Complex.I := by
        dsimp [α]; push_cast; ring
      calc Complex.exp ((t : ℂ) * Complex.I) *
            (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) * ((h : ℂ) ^ n * ((y r : ℂ) + Complex.I) ^ n))
          = (h : ℂ) ^ n * ((Complex.exp ((t : ℂ) * Complex.I) *
              Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) * ((y r : ℂ) + Complex.I) ^ n) := by ring
        _ = ((h ^ n : ℝ) : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * ((y r : ℂ) + Complex.I) ^ n) := by
            rw [← Complex.exp_add, harg, Complex.ofReal_pow]
    rw [hev, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hpoly_y r]
  have hroot_j : ∀ j : Fin n, ∃ z : ℝ,
      z ∈ Ioo (min (y j.succ * h) (y j.castSucc * h)) (max (y j.succ * h) (y j.castSucc * h)) ∧
      g z = 0 := by
    intro j
    let a := min (y j.succ * h) (y j.castSucc * h)
    let b := max (y j.succ * h) (y j.castSucc * h)
    have ha_lt_b : a < b := by
      have hy_lt : y j.succ < y j.castSucc := hy_anti Fin.castSucc_lt_succ
      rcases lt_or_gt_of_ne hh with hneg | hpos
      · have h1 : y j.castSucc * h < y j.succ * h := mul_lt_mul_of_neg_right hy_lt hneg
        exact min_lt_max.mpr h1.ne'
      · have h1 : y j.succ * h < y j.castSucc * h := mul_lt_mul_of_pos_right hy_lt hpos
        exact min_lt_max.mpr h1.ne
    have hprod_neg : g (y j.castSucc * h) * g (y j.succ * h) < 0 := by
      rw [hg_x j.castSucc, hg_x j.succ]
      have hhn : 0 < (h ^ n) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero n hh)
      have hr1 : 0 < (Real.sqrt (1 + (y j.castSucc) ^ 2)) ^ n :=
        pow_pos (Real.sqrt_pos.mpr (by positivity)) n
      have hr2 : 0 < (Real.sqrt (1 + (y j.succ) ^ 2)) ^ n :=
        pow_pos (Real.sqrt_pos.mpr (by positivity)) n
      have hc1 := hcos_sign j.castSucc
      have hc2 := hcos_sign j.succ
      have hmul_cos : (-1 : ℝ) ^ (k₀ + (j.castSucc.1 : ℤ)) * Real.cos (s j.castSucc) *
          ((-1 : ℝ) ^ (k₀ + (j.succ.1 : ℤ)) * Real.cos (s j.succ)) > 0 := mul_pos hc1 hc2
      have hpow_neg : (-1 : ℝ) ^ (k₀ + (j.castSucc.1 : ℤ)) * (-1 : ℝ) ^ (k₀ + (j.succ.1 : ℤ)) = -1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have hexp : k₀ + (j.castSucc.1 : ℤ) + (k₀ + (j.succ.1 : ℤ)) = 2 * (k₀ + (j.1 : ℤ)) + 1 := by
          simp [Fin.val_castSucc, Fin.val_succ]; ring
        rw [hexp, zpow_add₀ (by norm_num), zpow_mul]; norm_num
      have hcc_neg : Real.cos (s j.castSucc) * Real.cos (s j.succ) < 0 := by
        have : Real.cos (s j.castSucc) * Real.cos (s j.succ) =
            -((-1 : ℝ) ^ (k₀ + (j.castSucc.1 : ℤ)) * Real.cos (s j.castSucc) *
              ((-1 : ℝ) ^ (k₀ + (j.succ.1 : ℤ)) * Real.cos (s j.succ))) := by
          calc Real.cos (s j.castSucc) * Real.cos (s j.succ)
              = -((-1 : ℝ) * (Real.cos (s j.castSucc) * Real.cos (s j.succ))) := by ring
            _ = -(((-1 : ℝ) ^ (k₀ + (j.castSucc.1 : ℤ)) * (-1 : ℝ) ^ (k₀ + (j.succ.1 : ℤ))) *
                (Real.cos (s j.castSucc) * Real.cos (s j.succ))) := by rw [hpow_neg]
            _ = _ := by ring
        linarith
      calc h ^ n * ((Real.sqrt (1 + y j.castSucc ^ 2)) ^ n * Real.cos (s j.castSucc)) *
            (h ^ n * ((Real.sqrt (1 + y j.succ ^ 2)) ^ n * Real.cos (s j.succ)))
          = (h ^ n) ^ 2 * ((Real.sqrt (1 + y j.castSucc ^ 2)) ^ n *
              (Real.sqrt (1 + y j.succ ^ 2)) ^ n) * (Real.cos (s j.castSucc) * Real.cos (s j.succ)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg (mul_pos hhn (mul_pos hr1 hr2)) hcc_neg
    have h0_mem : (0 : ℝ) ∈ Icc (min (g a) (g b)) (max (g a) (g b)) := by
      have hga_gb : g a * g b < 0 := by
        dsimp [a, b]
        rcases le_total (y j.succ * h) (y j.castSucc * h) with hle' | hle'
        · rw [min_eq_left hle', max_eq_right hle']; linarith [hprod_neg]
        · rw [min_eq_right hle', max_eq_left hle']; exact hprod_neg
      rcases le_total (g a) (g b) with hle' | hle'
      · rw [min_eq_left hle', max_eq_right hle']
        have h1 : g a < 0 := by by_contra h; push Not at h; nlinarith [hle', hga_gb]
        have h2 : 0 < g b := by by_contra h; push Not at h; nlinarith [h1, hga_gb]
        exact ⟨h1.le, h2.le⟩
      · rw [min_eq_right hle', max_eq_left hle']
        have h1 : g b < 0 := by by_contra h; push Not at h; nlinarith [hle', hga_gb]
        have h2 : 0 < g a := by by_contra h; push Not at h; nlinarith [h1, hga_gb]
        exact ⟨h1.le, h2.le⟩
    have hiv := intermediate_value_Icc' ha_lt_b.le hg_cont.continuousOn
    have hiv2 := intermediate_value_Icc ha_lt_b.le hg_cont.continuousOn
    have h0_in : (0 : ℝ) ∈ g '' Icc a b := by
      rcases le_total (g a) (g b) with hle' | hle'
      · rw [min_eq_left hle', max_eq_right hle'] at h0_mem; exact hiv2 h0_mem
      · rw [min_eq_right hle', max_eq_left hle'] at h0_mem; exact hiv h0_mem
    obtain ⟨z, hz_icc, hgz⟩ := h0_in
    refine ⟨z, ⟨lt_of_le_of_ne hz_icc.1 ?_, lt_of_le_of_ne hz_icc.2 ?_⟩, hgz⟩
    · intro hza; rw [← hza] at hgz
      have hga0 : g a = 0 := hgz
      rcases le_total (y j.succ * h) (y j.castSucc * h) with hle' | hle'
      · dsimp [a] at hga0; rw [min_eq_left hle'] at hga0; rw [hga0, mul_zero] at hprod_neg; exact lt_irrefl 0 hprod_neg
      · dsimp [a] at hga0; rw [min_eq_right hle'] at hga0; rw [hga0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    · intro hzb; rw [hzb] at hgz
      change g (max (y j.succ * h) (y j.castSucc * h)) = 0 at hgz
      rcases le_total (y j.succ * h) (y j.castSucc * h) with hle' | hle'
      · rw [max_eq_right hle'] at hgz; rw [hgz, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
      · rw [max_eq_left hle'] at hgz; rw [hgz, mul_zero] at hprod_neg; exact lt_irrefl 0 hprod_neg
  let z : Fin n → ℝ := fun j => (hroot_j j).choose
  have hz_prop : ∀ j : Fin n,
      z j ∈ Ioo (min (y j.succ * h) (y j.castSucc * h)) (max (y j.succ * h) (y j.castSucc * h)) ∧
      z j ∈ S_h := fun j => (hroot_j j).choose_spec
  have hz_inj : Function.Injective z := by
    intro j₁ j₂ heq
    by_contra hne
    have hval : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    have hord : ∀ {a b : Fin n}, a < b → z a ≠ z b := by
      intro a b hab heq_ab
      have ha_mem := (hz_prop a).1
      have hb_mem := (hz_prop b).1
      have hle_b : b.castSucc ≥ a.succ := by exact hab
      have hy_b : y b.castSucc ≤ y a.succ := by
        rcases eq_or_lt_of_le hle_b with he | hl
        · rw [he]
        · exact (hy_anti hl).le
      rcases lt_or_gt_of_ne hh with hneg | hpos
      · have h1 : y a.castSucc * h < z a := by
          have := ha_mem.1; rwa [min_eq_right (mul_lt_mul_of_neg_right (hy_anti Fin.castSucc_lt_succ) hneg).le] at this
        have h2 : z a < y a.succ * h := by
          have := ha_mem.2; rwa [max_eq_left (mul_lt_mul_of_neg_right (hy_anti Fin.castSucc_lt_succ) hneg).le] at this
        have h3 : y b.castSucc * h < z b := by
          have := hb_mem.1; rwa [min_eq_right (mul_lt_mul_of_neg_right (hy_anti Fin.castSucc_lt_succ) hneg).le] at this
        have h4 : y a.succ * h ≤ y b.castSucc * h := mul_le_mul_of_nonpos_right hy_b hneg.le
        linarith
      · have h1 : y a.succ * h < z a := by
          have := ha_mem.1; rwa [min_eq_left (mul_lt_mul_of_pos_right (hy_anti Fin.castSucc_lt_succ) hpos).le] at this
        have h2 : z b < y b.castSucc * h := by
          have := hb_mem.2; rwa [max_eq_right (mul_lt_mul_of_pos_right (hy_anti Fin.castSucc_lt_succ) hpos).le] at this
        have h3 : y b.castSucc * h ≤ y a.succ * h := mul_le_mul_of_nonneg_right hy_b hpos.le
        linarith
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hord hlt heq
    · exact hord hgt heq.symm
  have hge_n : n ≤ S_h.ncard := by
    have himg : (Finset.univ.image z : Set ℝ) ⊆ S_h := by
      rintro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨j, _, rfl⟩ := hx; exact (hz_prop j).2
    have hcard := Set.ncard_le_ncard himg hle.1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hz_inj,
      Finset.card_fin] at hcard
    exact hcard
  have hle_n : S_h.ncard ≤ n := Nat.cast_le.mp (show (S_h.ncard : ℝ) ≤ (n : ℝ) from hle.2)
  dsimp [N_line]; exact_mod_cast le_antisymm hle_n hge_n

lemma N_line_decomp {n : ℕ} (hn : 3 ≤ n) (t : ℝ) {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {R_start R₀ : ℝ} (hRs_lt : R_start < R₀) (hR₀_nn : 0 ≤ R₀) (bQ : ExtBranchData n t R_start Q)
    {θ : ℝ} (hcos : Real.cos (t + (n : ℝ) * θ) ≠ 0) (h : ℝ) :
    N_line t Q θ h = N_set (L_set t Q R₀) θ h +
      ∑ j : Bool × Fin n, (({r ∈ Ioi R₀ | (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  let line : Set ℝ := {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
    (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0}
  let line_in : Set ℝ := {x : ℝ | Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) ∈ L_set t Q R₀}
  let line_arm : (Bool × Fin n) → Set ℝ := fun j =>
    (fun r : ℝ => (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
      {r ∈ Ioi R₀ | (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
  have hline_fin : line.Finite := (line_inter_card_le_n hn1 t hQm hQd hcos h).1
  have hunion : line = line_in ∪ ⋃ j : Bool × Fin n, line_arm j := by
    ext x; constructor
    · intro hx
      let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
      by_cases hw0 : w ∈ L_set t Q R₀
      · exact Or.inl hw0
      · refine Or.inr ?_
        have him_gt : R₀ < |(Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).im| := by
          by_contra hle; push Not at hle; exact hw0 ⟨hx, hle⟩
        let s : ℝ := (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).im
        have hq_s : Q.eval w = rayDir t false * (s : ℂ) := by
          have h1 : Complex.exp ((t : ℂ) * Complex.I) * Q.eval w = Complex.I * (s : ℂ) := by
            apply Complex.ext
            · exact hx.trans (by simp)
            · change s = (Complex.I * (s : ℂ)).im
              rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
              ring
          have hexp : Q.eval w = Complex.exp (-(t : ℂ) * Complex.I) * (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w) := by
            rw [← mul_assoc, ← Complex.exp_add]; simp
          rw [hexp, h1]; dsimp [rayDir, arm_σ]; simp; ring
        have hw_rot : w * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
          dsimp [w]; rw [mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]; simp [add_comm]
        rcases lt_or_gt_of_ne (show s ≠ 0 from fun h0 => by
            change (Complex.exp ((t : ℂ) * Complex.I) * Q.eval w).im = 0 at h0
            rw [h0, abs_zero] at him_gt; linarith) with hs_neg | hs_pos
        · have hrs : R₀ < -s := by rw [abs_of_neg hs_neg] at him_gt; exact him_gt
          have hq' : Q.eval w = rayDir t true * ((-s : ℝ) : ℂ) := by
            rw [rayDir_eq_false_mul t true (-s), hq_s]; dsimp [arm_σ]; simp
          obtain ⟨k, hk⟩ := (bQ.preimage_iff true (-s) (lt_trans hRs_lt hrs) w).mp hq'
          refine mem_iUnion.mpr ⟨(true, k), -s, ⟨hrs, ?_⟩, ?_⟩
          · rw [← hk, hw_rot]; simp
          · dsimp only; rw [← hk, hw_rot]; simp
        · have hrs : R₀ < s := by rw [abs_of_pos hs_pos] at him_gt; exact him_gt
          obtain ⟨k, hk⟩ := (bQ.preimage_iff false s (lt_trans hRs_lt hrs) w).mp hq_s
          refine mem_iUnion.mpr ⟨(false, k), s, ⟨hrs, ?_⟩, ?_⟩
          · rw [← hk, hw_rot]; simp
          · dsimp only; rw [← hk, hw_rot]; simp
    · rintro (hx_in | hx_arm)
      · exact hx_in.1
      · rcases mem_iUnion.mp hx_arm with ⟨j, r, ⟨hr, him⟩, hre⟩
        have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = bQ.z j r := by
          have hrot : bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
            apply Complex.ext
            · simpa using hre
            · simpa using him
          rw [← hrot, mul_left_comm, ← Complex.exp_add]; simp
        dsimp [line]; rw [hz_eq, bQ.eval_eq j r (hRs_lt.le.trans (mem_Ioi.mp hr).le)]
        dsimp [rayDir]
        rw [show Complex.exp ((t : ℂ) * Complex.I) *
            (Complex.exp (-(t : ℂ) * Complex.I) * Complex.I * ((arm_σ j.1 : ℝ) : ℂ) * (r : ℂ)) =
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I)) *
            (Complex.I * ((arm_σ j.1 : ℝ) : ℂ) * (r : ℂ)) by ring, ← Complex.exp_add]; simp
  have hsub_in : line_in ⊆ line := fun x hx => hunion ▸ Or.inl hx
  have hsub_arm : ∀ j : Bool × Fin n, line_arm j ⊆ line := fun j x hx => hunion ▸ Or.inr (mem_iUnion.mpr ⟨j, hx⟩)
  have hfin_in : line_in.Finite := hline_fin.subset hsub_in
  have hfin_arm : ∀ j : Bool × Fin n, (line_arm j).Finite := fun j => hline_fin.subset (hsub_arm j)
  have hdisj_in : Disjoint line_in (⋃ j : Bool × Fin n, line_arm j) := by
    rw [Set.disjoint_left]; intro x hx_in hx_arm
    rcases mem_iUnion.mp hx_arm with ⟨j, r, ⟨hr, him⟩, hre⟩
    have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = bQ.z j r := by
      have hrot : bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
        apply Complex.ext
        · simpa using hre
        · simpa using him
      rw [← hrot, mul_left_comm, ← Complex.exp_add]; simp
    have hL : bQ.z j r ∈ L_set t Q R₀ := hz_eq ▸ hx_in
    rw [mem_L_set_iff] at hL; obtain ⟨s, hs, hq⟩ := hL
    have hev := bQ.eval_eq j r (hRs_lt.le.trans (mem_Ioi.mp hr).le)
    rw [hq, rayDir_eq_false_mul t j.1 r] at hev
    have hsr := rayDir_false_inj t hev
    cases hj : j.1 <;> simp [arm_σ, hj] at hsr
    · linarith [hs.2, mem_Ioi.mp hr]
    · linarith [hs.1, mem_Ioi.mp hr]
  have hdisj_arm : Pairwise fun j₁ j₂ => Disjoint (line_arm j₁) (line_arm j₂) := by
    intro j₁ j₂ hne; rw [Set.disjoint_left]
    rintro x ⟨r₁, ⟨hr₁, him₁⟩, hre₁⟩ ⟨r₂, ⟨hr₂, him₂⟩, hre₂⟩
    have heq : bQ.z j₁ r₁ = bQ.z j₂ r₂ := by
      refine mul_right_cancel₀ (Complex.exp_ne_zero (-(θ : ℂ) * Complex.I)) ?_
      apply Complex.ext
      · exact hre₁.trans hre₂.symm
      · exact him₁.trans him₂.symm
    exact hne (bQ.disjoint j₁ j₂ r₁ (hRs_lt.le.trans hr₁.le) r₂ (hRs_lt.le.trans hr₂.le) heq).1
  have hcard_arm : ∀ j : Bool × Fin n, (line_arm j).ncard =
      ({r ∈ Ioi R₀ | (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard := by
    intro j; refine Set.ncard_image_of_injOn ?_
    rintro r₁ ⟨hr₁, him₁⟩ r₂ ⟨hr₂, him₂⟩ hre
    have heq : bQ.z j r₁ = bQ.z j r₂ := by
      refine mul_right_cancel₀ (Complex.exp_ne_zero (-(θ : ℂ) * Complex.I)) ?_
      apply Complex.ext
      · exact hre
      · exact him₁.trans him₂.symm
    exact (bQ.disjoint j j r₁ (hRs_lt.le.trans hr₁.le) r₂ (hRs_lt.le.trans hr₂.le) heq).2
  have hfin_U : (⋃ j : Bool × Fin n, line_arm j).Finite := Set.finite_iUnion hfin_arm
  dsimp [N_line, N_set]
  change (line.ncard : ℝ) = (line_in.ncard : ℝ) + _
  rw [hunion, Set.ncard_union_eq hdisj_in hfin_in hfin_U, Set.ncard_iUnion_of_finite hfin_arm hdisj_arm,
    finsum_eq_sum_of_fintype]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hcard_arm j]

set_option maxHeartbeats 1600000 in
lemma prove_H2_centered : ∀ n : ℕ, 3 ≤ n → ∀ (t : ℝ) (Q : ℂ[X]),
    Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    Tendsto (fun R : ℝ =>
        2 * (n : ℝ) * R ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R)).toReal)
      atTop
      (nhds ((1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) - N_line t Q θ h))) := by
  intro n hn t Q hQm hQd hQc
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let M_cv : ℝ := ∑ x ∈ Q.derivative.roots.toFinset, ‖Q.eval x‖
  have hM_cv_nn : 0 ≤ M_cv := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ M_cv := by
    intro x hx
    have hd_ne : Q.derivative ≠ 0 := by
      intro h0
      have hc : Q.derivative.coeff (n - 1) = (n : ℂ) := by
        have h1 : n - 1 + 1 = n := by omega
        rw [Polynomial.coeff_derivative, h1, show Q.coeff n = 1 from hQd ▸ hQm.coeff_natDegree, one_mul]
        norm_cast
      rw [h0, Polynomial.coeff_zero] at hc; exact Nat.cast_ne_zero.mpr (by omega) hc.symm
    have hmem : x ∈ Q.derivative.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hd_ne).mpr hx)
    exact Finset.single_le_sum (fun y _ => norm_nonneg (Q.eval y)) hmem
  let R_start : ℝ := M_cv + 2
  let R₀ : ℝ := R_start + 1
  have hRs : 2 ≤ R_start := by linarith
  have hRs_lt : R_start < R₀ := by linarith
  have hR₀ : 2 ≤ R₀ := by linarith
  have hM_lt : M_cv < R_start := by linarith
  have hXcv : ∀ x : ℂ, (X ^ n : ℂ[X]).derivative.IsRoot x → ‖(X ^ n : ℂ[X]).eval x‖ ≤ (0 : ℝ) := by
    intro x hx
    have hxn : (X ^ n : ℂ[X]).derivative = C (n : ℂ) * X ^ (n - 1) := by
      rw [derivative_X_pow]
    rw [IsRoot, hxn, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero] at hx
    rcases hx with hn0 | hx0
    · exact False.elim (Nat.cast_ne_zero.mpr (by omega) hn0)
    · have : x = 0 := eq_zero_of_pow_eq_zero hx0
      subst this; simp [zero_pow (by omega : n ≠ 0)]
  have hX_coeff : (X ^ n : ℂ[X]).coeff (n - 1) = 0 := by
    rw [coeff_X_pow]; exact if_neg (by omega)
  let bQ := mkExtBranchData t hn hQm hQd hRs hM_lt hQcv
  let bX := mkExtBranchData_X_pow t hn hRs
  obtain ⟨hLQ_fin, hLQ_inner_int, hLQ_outer_int, hLQ_crofton⟩ :=
    interior_crofton hn t hQm hQd hR₀
  obtain ⟨hLX_fin, hLX_inner_int, hLX_outer_int, hLX_crofton⟩ :=
    interior_crofton hn t (monic_X_pow n) (natDegree_X_pow n) hR₀
  have hLX_R₀ := L_set_X_pow_measure hn1 t (by linarith : 0 ≤ R₀)
  have hderiv_diff : ∀ j : Bool × Fin n, ∃ C ≥ (0 : ℝ),
      ∀ r ∈ Ioi R₀, ‖extBranchDeriv bX j r - extBranchDeriv bQ j r‖ ≤ C * r ^ (-1 - 1 / (n : ℝ)) := by
    intro j
    obtain ⟨C, hC_nn, hC_bd⟩ := extBranch_deriv_diff_bound t hn
      (monic_X_pow n) (natDegree_X_pow n) hX_coeff
      hRs (by linarith : (0 : ℝ) < R_start) hM_lt hXcv hQm hQd hQc hQcv bX bQ j
    exact ⟨C, hC_nn, fun r hr => hC_bd r (lt_trans hRs_lt hr)⟩
  have hdiff_int_Ioi : ∀ j : Bool × Fin n,
      IntegrableOn (fun r : ℝ => ‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖) (Ioi R₀) := by
    intro j
    obtain ⟨C, hC_nn, hC_bd⟩ := hderiv_diff j
    obtain ⟨hrpow_int, _⟩ := integrableOn_Ioi_rpow_neg (by linarith : 0 < R₀)
      (lt_add_of_pos_right 1 (by positivity : (0 : ℝ) < 1 / (n : ℝ)))
    have hrpow_int' : IntegrableOn (fun r : ℝ => r ^ (-1 - 1 / (n : ℝ))) (Ioi R₀) := by
      have heq : (fun r : ℝ => r ^ (-1 - 1 / (n : ℝ))) = fun r => r ^ (-(1 + 1 / (n : ℝ))) := by
        ext r; congr 1; ring
      rwa [heq]
    have hcont : ContinuousOn (fun r : ℝ => ‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖) (Ioi R₀) := by
      intro r hr
      have hr_gt : R_start < r := lt_trans hRs_lt hr
      have hc1 : ContinuousAt (fun s => extBranchDeriv bX j s) r := by
        have ha_z : AnalyticAt ℝ (bX.z j) r := bX.analytic j r hr_gt
        have ha_Qd : AnalyticAt ℝ (fun w => (X ^ n : ℂ[X]).derivative.eval w) (bX.z j r) :=
          (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (X ^ n : ℂ[X]).derivative (bX.z j r) trivial).restrictScalars (𝕜 := ℝ)
        have hne0 := extBranch_deriv_ne_zero bX (by linarith : (0 : ℝ) < R_start) (by linarith) hXcv j hr_gt
        have hev : (fun s => extBranchDeriv bX j s) =
            fun s => rayDir t j.1 * ((X ^ n : ℂ[X]).derivative.eval (bX.z j s))⁻¹ := by
          ext s; dsimp [extBranchDeriv]; rw [div_eq_mul_inv]
        have ha_d : AnalyticAt ℝ (fun s => extBranchDeriv bX j s) r := by
          rw [hev]; exact analyticAt_const.mul ((ha_Qd.comp ha_z).inv hne0)
        exact ha_d.continuousAt
      have hc2 : ContinuousAt (fun s => extBranchDeriv bQ j s) r := by
        have ha_z : AnalyticAt ℝ (bQ.z j) r := bQ.analytic j r hr_gt
        have ha_Qd : AnalyticAt ℝ (fun w => Q.derivative.eval w) (bQ.z j r) :=
          (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (bQ.z j r) trivial).restrictScalars (𝕜 := ℝ)
        have hne0 := extBranch_deriv_ne_zero bQ hM_lt (by linarith) hQcv j hr_gt
        have hev : (fun s => extBranchDeriv bQ j s) =
            fun s => rayDir t j.1 * (Q.derivative.eval (bQ.z j s))⁻¹ := by
          ext s; dsimp [extBranchDeriv]; rw [div_eq_mul_inv]
        have ha_d : AnalyticAt ℝ (fun s => extBranchDeriv bQ j s) r := by
          rw [hev]; exact analyticAt_const.mul ((ha_Qd.comp ha_z).inv hne0)
        exact ha_d.continuousAt
      exact (hc1.norm.sub hc2.norm).continuousWithinAt
    refine (hrpow_int'.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (hC_bd r hr)
  have hLHS_tendsto : Tendsto (fun R : ℝ =>
        2 * (n : ℝ) * R ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R)).toReal)
      atTop
      (nhds (2 * (n : ℝ) * R₀ ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R₀)).toReal +
        ∑ j : Bool × Fin n, ∫ r in Ioi R₀, (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖))) := by
    have hsplit_ev : ∀ᶠ R in atTop,
        2 * (n : ℝ) * R ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R)).toReal =
          2 * (n : ℝ) * R₀ ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R₀)).toReal +
            ∑ j : Bool × Fin n, ∫ r in R₀..R, (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖) := by
      filter_upwards [eventually_gt_atTop R₀] with R hR_gt
      have hdecQ := L_set_decomp hn t hQm hQd hRs hRs_lt hR_gt hM_lt hQcv bQ hLQ_fin
      have hdecX := L_set_decomp hn t (monic_X_pow n) (natDegree_X_pow n) hRs hRs_lt hR_gt
        (by linarith : (0 : ℝ) < R_start) hXcv bX hLX_fin
      have hLX_R := L_set_X_pow_measure hn1 t (by linarith : 0 ≤ R)
      rw [← hLX_R.2, ← hLX_R₀.2, hdecQ.2, hdecX.2]
      have hsub_sum : (∑ j : Bool × Fin n, ∫ r in R₀..R, ‖extBranchDeriv bX j r‖) -
          (∑ j : Bool × Fin n, ∫ r in R₀..R, ‖extBranchDeriv bQ j r‖) =
          ∑ j : Bool × Fin n, ∫ r in R₀..R, (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcont1 : ContinuousOn (fun r => ‖extBranchDeriv bX j r‖) (Icc R₀ R) := by
          intro r hr
          have hr_gt : R_start < r := lt_of_lt_of_le hRs_lt hr.1
          have ha_z : AnalyticAt ℝ (bX.z j) r := bX.analytic j r hr_gt
          have ha_Qd : AnalyticAt ℝ (fun w => (X ^ n : ℂ[X]).derivative.eval w) (bX.z j r) :=
            (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (X ^ n : ℂ[X]).derivative (bX.z j r) trivial).restrictScalars (𝕜 := ℝ)
          have hne0 := extBranch_deriv_ne_zero bX (by linarith : (0 : ℝ) < R_start) (by linarith) hXcv j hr_gt
          have hev : (fun s => extBranchDeriv bX j s) =
              fun s => rayDir t j.1 * ((X ^ n : ℂ[X]).derivative.eval (bX.z j s))⁻¹ := by
            ext s; dsimp [extBranchDeriv]; rw [div_eq_mul_inv]
          have ha_d : AnalyticAt ℝ (fun s => extBranchDeriv bX j s) r := by
            rw [hev]; exact analyticAt_const.mul ((ha_Qd.comp ha_z).inv hne0)
          exact ha_d.continuousAt.norm.continuousWithinAt
        have hcont2 : ContinuousOn (fun r => ‖extBranchDeriv bQ j r‖) (Icc R₀ R) := by
          intro r hr
          have hr_gt : R_start < r := lt_of_lt_of_le hRs_lt hr.1
          have ha_z : AnalyticAt ℝ (bQ.z j) r := bQ.analytic j r hr_gt
          have ha_Qd : AnalyticAt ℝ (fun w => Q.derivative.eval w) (bQ.z j r) :=
            (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (bQ.z j r) trivial).restrictScalars (𝕜 := ℝ)
          have hne0 := extBranch_deriv_ne_zero bQ hM_lt (by linarith) hQcv j hr_gt
          have hev : (fun s => extBranchDeriv bQ j s) =
              fun s => rayDir t j.1 * (Q.derivative.eval (bQ.z j s))⁻¹ := by
            ext s; dsimp [extBranchDeriv]; rw [div_eq_mul_inv]
          have ha_d : AnalyticAt ℝ (fun s => extBranchDeriv bQ j s) r := by
            rw [hev]; exact analyticAt_const.mul ((ha_Qd.comp ha_z).inv hne0)
          exact ha_d.continuousAt.norm.continuousWithinAt
        exact (intervalIntegral.integral_sub
          (hcont1.intervalIntegrable_of_Icc hR_gt.le)
          (hcont2.intervalIntegrable_of_Icc hR_gt.le)).symm
      linarith
    have hsum_tend : Tendsto (fun R : ℝ =>
        2 * (n : ℝ) * R₀ ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R₀)).toReal +
          ∑ j : Bool × Fin n, ∫ r in R₀..R, (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖))
        atTop
        (nhds (2 * (n : ℝ) * R₀ ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R₀)).toReal +
          ∑ j : Bool × Fin n, ∫ r in Ioi R₀, (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖))) :=
      tendsto_const_nhds.add (tendsto_finset_sum _ fun j _ =>
        MeasureTheory.intervalIntegral_tendsto_integral_Ioi R₀ (hdiff_int_Ioi j) tendsto_id)
    exact hsum_tend.congr' (hsplit_ev.mono fun _ h => h.symm)
  let μθ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  haveI : IsFiniteMeasure μθ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hcos_fin : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.cos (t + (n : ℝ) * θ) = 0}.Finite := by
    let lo_z : ℤ := Int.floor ((t + (n : ℝ) * 0) / Real.pi - 1 / 2)
    let hi_z : ℤ := Int.ceil ((t + (n : ℝ) * Real.pi) / Real.pi - 1 / 2)
    refine (Finset.finite_toSet ((Finset.Icc lo_z hi_z).image
      fun m : ℤ => ((m : ℝ) * Real.pi + Real.pi / 2 - t) / (n : ℝ))).subset ?_
    rintro θ ⟨hθ, hcos⟩
    rw [Real.cos_eq_zero_iff] at hcos; obtain ⟨m, hm⟩ := hcos
    have hθ_eq : θ = ((m : ℝ) * Real.pi + Real.pi / 2 - t) / (n : ℝ) := by
      rw [eq_div_iff hn_pos.ne']; linarith
    have hm_eq : (m : ℝ) = (t + (n : ℝ) * θ) / Real.pi - 1 / 2 := by
      field_simp [Real.pi_ne_zero]; linarith
    have hm_lo : lo_z ≤ m := by
      have h1 : (lo_z : ℝ) ≤ (t + (n : ℝ) * 0) / Real.pi - 1 / 2 := Int.floor_le _
      have h2 : (t + (n : ℝ) * 0) / Real.pi - 1 / 2 < (m : ℝ) := by
        rw [hm_eq]; have : 0 < (n : ℝ) * θ := mul_pos hn_pos hθ.1
        linarith [div_lt_div_of_pos_right (by linarith : t + (n : ℝ) * 0 < t + (n : ℝ) * θ) Real.pi_pos]
      exact_mod_cast (h1.trans_lt h2).le
    have hm_hi : m ≤ hi_z := by
      have h1 : (t + (n : ℝ) * Real.pi) / Real.pi - 1 / 2 ≤ (hi_z : ℝ) := Int.le_ceil _
      have h2 : (m : ℝ) < (t + (n : ℝ) * Real.pi) / Real.pi - 1 / 2 := by
        rw [hm_eq]; have : (n : ℝ) * θ < (n : ℝ) * Real.pi := mul_lt_mul_of_pos_left hθ.2 hn_pos
        linarith [div_lt_div_of_pos_right (by linarith : t + (n : ℝ) * θ < t + (n : ℝ) * Real.pi) Real.pi_pos]
      exact_mod_cast (h2.trans_le h1).le
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨m, ⟨hm_lo, hm_hi⟩, hθ_eq.symm⟩
  let g_ext : (Bool × Fin n) → ℝ → ℝ → ℝ := fun j θ r =>
    |(extBranchDeriv bX j r * Complex.exp (-(θ : ℂ) * Complex.I)).im| -
    |(extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im|
  let hdiff_ext : (Bool × Fin n) → ℝ → ℝ → ℝ := fun j θ h =>
    (({r ∈ Ioi R₀ | (bX.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) -
    (({r ∈ Ioi R₀ | (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ)
  have hg_prod_int : ∀ j : Bool × Fin n, Integrable (Function.uncurry (g_ext j))
      (μθ.prod (volume.restrict (Ioi R₀))) := by
    intro j
    obtain ⟨C, hC_nn, hC_bd⟩ := hderiv_diff j
    obtain ⟨hrpow_int, _⟩ := integrableOn_Ioi_rpow_neg (by linarith : 0 < R₀)
      (lt_add_of_pos_right 1 (by positivity : (0 : ℝ) < 1 / (n : ℝ)))
    have hrpow_int' : IntegrableOn (fun r : ℝ => r ^ (-1 - 1 / (n : ℝ))) (Ioi R₀) := by
      have heq : (fun r : ℝ => r ^ (-1 - 1 / (n : ℝ))) = fun r => r ^ (-(1 + 1 / (n : ℝ))) := by
        ext r; congr 1; ring
      rwa [heq]
    let μr : Measure ℝ := volume.restrict (Ioi R₀)
    have hmeas : AEStronglyMeasurable (Function.uncurry (g_ext j)) (μθ.prod μr) := by
      dsimp [μθ, μr]; rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioi)
      intro p hp
      have hr_gt : R_start < p.2 := lt_trans hRs_lt hp.2
      have hc1 : ContinuousAt (fun r => extBranchDeriv bX j r) p.2 := by
        have ha_z := bX.analytic j p.2 hr_gt
        have ha_Qd := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (X ^ n : ℂ[X]).derivative (bX.z j p.2) trivial).restrictScalars (𝕜 := ℝ)
        have hne0 := extBranch_deriv_ne_zero bX (by linarith : (0 : ℝ) < R_start) (by linarith) hXcv j hr_gt
        have hev : (fun s => extBranchDeriv bX j s) =
            fun s => rayDir t j.1 * ((X ^ n : ℂ[X]).derivative.eval (bX.z j s))⁻¹ := by
          ext s; dsimp [extBranchDeriv]; rw [div_eq_mul_inv]
        rw [hev]; exact (analyticAt_const.mul ((ha_Qd.comp ha_z).inv hne0)).continuousAt
      have hc2 : ContinuousAt (fun r => extBranchDeriv bQ j r) p.2 := by
        have ha_z := bQ.analytic j p.2 hr_gt
        have ha_Qd := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (bQ.z j p.2) trivial).restrictScalars (𝕜 := ℝ)
        have hne0 := extBranch_deriv_ne_zero bQ hM_lt (by linarith) hQcv j hr_gt
        have hev : (fun s => extBranchDeriv bQ j s) =
            fun s => rayDir t j.1 * (Q.derivative.eval (bQ.z j s))⁻¹ := by
          ext s; dsimp [extBranchDeriv]; rw [div_eq_mul_inv]
        rw [hev]; exact (analyticAt_const.mul ((ha_Qd.comp ha_z).inv hne0)).continuousAt
      have hexp_c : ContinuousAt (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) p.1 :=
        Complex.continuous_exp.continuousAt.comp
          ((Complex.continuous_ofReal.continuousAt).neg.mul continuousAt_const)
      have h1 : ContinuousAt (fun q : ℝ × ℝ =>
          |(extBranchDeriv bX j q.2 * Complex.exp (-(q.1 : ℂ) * Complex.I)).im|) p :=
        (Complex.continuous_im.continuousAt.comp ((hc1.comp continuousAt_snd).mul
          (hexp_c.comp continuousAt_fst))).abs
      have h2 : ContinuousAt (fun q : ℝ × ℝ =>
          |(extBranchDeriv bQ j q.2 * Complex.exp (-(q.1 : ℂ) * Complex.I)).im|) p :=
        (Complex.continuous_im.continuousAt.comp ((hc2.comp continuousAt_snd).mul
          (hexp_c.comp continuousAt_fst))).abs
      exact (h1.sub h2).continuousWithinAt
    have hbd_ae : ∀ᵐ p ∂(μθ.prod μr), ‖Function.uncurry (g_ext j) p‖ ≤ C * p.2 ^ (-1 - 1 / (n : ℝ)) := by
      have hmem : ∀ᵐ p ∂(μθ.prod μr), p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioi R₀ := by
        dsimp [μθ, μr]; rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)
      refine hmem.mono fun p hp => ?_
      dsimp [Function.uncurry, g_ext]
      calc |(|(extBranchDeriv bX j p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).im| -
              |(extBranchDeriv bQ j p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).im|)|
          ≤ |(extBranchDeriv bX j p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).im -
              (extBranchDeriv bQ j p.2 * Complex.exp (-(p.1 : ℂ) * Complex.I)).im| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = |((extBranchDeriv bX j p.2 - extBranchDeriv bQ j p.2) *
              Complex.exp (-(p.1 : ℂ) * Complex.I)).im| := by simp [sub_mul]
        _ ≤ ‖(extBranchDeriv bX j p.2 - extBranchDeriv bQ j p.2) *
              Complex.exp (-(p.1 : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
        _ = ‖extBranchDeriv bX j p.2 - extBranchDeriv bQ j p.2‖ := by
            rw [norm_mul, show -(p.1 : ℂ) * Complex.I = ((-p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ C * p.2 ^ (-1 - 1 / (n : ℝ)) := hC_bd p.2 hp.2
    have hdom_int : Integrable (fun p : ℝ × ℝ => C * p.2 ^ (-1 - 1 / (n : ℝ))) (μθ.prod μr) :=
      (hrpow_int'.const_mul C).comp_snd μθ
    exact hdom_int.mono' hmeas hbd_ae
  have hext_crofton : ∀ j : Bool × Fin n,
      IntegrableOn (fun θ : ℝ => ∫ h : ℝ, hdiff_ext j θ h) (Ioo (0 : ℝ) Real.pi) ∧
      (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, hdiff_ext j θ h =
        ∫ r in Ioi R₀, (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖) := by
    intro j
    have hae_θ : (fun θ : ℝ => ∫ h : ℝ, hdiff_ext j θ h) =ᵐ[μθ]
        fun θ : ℝ => ∫ r in Ioi R₀, g_ext j θ r := by
      have hbad0 : μθ (badThetaRay t n) = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans_eq ((badThetaRay_finite t n).measure_zero volume)) zero_le
      have h1 : ∀ᵐ θ ∂μθ, θ ∈ Ioo (0 : ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
      have h2 : ∀ᵐ θ ∂μθ, θ ∉ badThetaRay t n := by
        rw [ae_iff, show {θ : ℝ | ¬θ ∉ badThetaRay t n} = badThetaRay t n by ext; simp]
        exact hbad0
      refine (h1.and h2).mono fun θ hθ => ?_
      exact (one_ext_ray_crofton_eval t hn (monic_X_pow n) (natDegree_X_pow n) hX_coeff
        hRs hRs_lt (by linarith) hM_lt hXcv hQm hQd hQc hQcv bX bQ hθ j).2.2.2
    have hint_θ : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, hdiff_ext j θ h) (Ioo (0 : ℝ) Real.pi) :=
      (hg_prod_int j).integral_prod_left.congr hae_θ.symm
    refine ⟨hint_θ, ?_⟩
    rw [integral_congr_ae hae_θ, MeasureTheory.integral_integral_swap (hg_prod_int j)]
    have hinner_r : ∀ r ∈ Ioi R₀, ∫ θ in Ioo (0 : ℝ) Real.pi, g_ext j θ r =
        2 * (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖) := by
      intro r hr
      have h1_int : IntegrableOn (fun θ : ℝ => |(extBranchDeriv bX j r * Complex.exp (-(θ : ℂ) * Complex.I)).im|)
          (Ioo (0 : ℝ) Real.pi) := by
        have hc : Continuous fun θ : ℝ => |(extBranchDeriv bX j r * Complex.exp (-(θ : ℂ) * Complex.I)).im| :=
          (Complex.continuous_im.comp (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.neg.mul continuous_const)))).abs
        exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have h2_int : IntegrableOn (fun θ : ℝ => |(extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im|)
          (Ioo (0 : ℝ) Real.pi) := by
        have hc : Continuous fun θ : ℝ => |(extBranchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im| :=
          (Complex.continuous_im.comp (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.neg.mul continuous_const)))).abs
        exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have heval_w : ∀ w : ℂ, ∫ θ in Ioo (0 : ℝ) Real.pi, |(w * Complex.exp (-(θ : ℂ) * Complex.I)).im| =
          2 * ‖w‖ := by
        intro w
        by_cases hw0 : w = 0
        · simp [hw0]
        · have hpt : ∀ θ : ℝ, |(w * Complex.exp (-(θ : ℂ) * Complex.I)).im| =
              ‖w‖ * |Real.sin (Complex.arg w - θ)| := by
            intro θ
            have him : (w * Complex.exp (-(θ : ℂ) * Complex.I)).im = ‖w‖ * Real.sin (Complex.arg w - θ) := by
              conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
              rw [mul_assoc, ← Complex.exp_add, show (Complex.arg w : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
                ((Complex.arg w - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
            rw [him, abs_mul, abs_of_nonneg (norm_nonneg _)]
          simp_rw [hpt]
          rw [MeasureTheory.integral_const_mul, integral_abs_sin_sub_Ioo (Complex.arg w), mul_comm]
      dsimp [g_ext]
      rw [integral_sub h1_int h2_int, heval_w, heval_w, ← mul_sub]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner_r, integral_const_mul]
    ring
  have hgood_θ : ∀ᵐ θ ∂μθ,
      θ ∈ Ioo (0 : ℝ) Real.pi ∧ θ ∉ badThetaRay t n ∧ Real.cos (t + (n : ℝ) * θ) ≠ 0 ∧
      Integrable (fun h : ℝ => N_set (L_set t (X ^ n) R₀) θ h) ∧
      Integrable (fun h : ℝ => N_set (L_set t Q R₀) θ h) := by
    have hmem : ∀ᵐ θ ∂μθ, θ ∈ Ioo (0 : ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
    have hnb : ∀ᵐ θ ∂μθ, θ ∉ badThetaRay t n := by
      rw [ae_iff, show {θ : ℝ | ¬θ ∉ badThetaRay t n} = badThetaRay t n by ext; simp]
      exact le_antisymm ((Measure.restrict_le_self _).trans_eq ((badThetaRay_finite t n).measure_zero volume)) zero_le
    let bad_cos : Set ℝ := {θ ∈ Ioo (0 : ℝ) Real.pi | Real.cos (t + (n : ℝ) * θ) = 0}
    have hnc : ∀ᵐ θ ∂μθ, θ ∉ bad_cos := by
      rw [ae_iff, show {θ : ℝ | ¬θ ∉ bad_cos} = bad_cos by ext; simp]
      exact le_antisymm ((Measure.restrict_le_self _).trans_eq (hcos_fin.measure_zero volume)) zero_le
    filter_upwards [hmem, hnb, hnc, hLX_inner_int, hLQ_inner_int] with θ hm hb hc hix hiq
    exact ⟨hm, hb, fun h0 => hc ⟨hm, h0⟩, hix, hiq⟩
  have hRHS_ae : (fun θ : ℝ => ∫ h : ℝ, ((n : ℝ) - N_line t Q θ h)) =ᵐ[μθ]
      fun θ : ℝ => (∫ h : ℝ, N_set (L_set t (X ^ n) R₀) θ h) -
        (∫ h : ℝ, N_set (L_set t Q R₀) θ h) +
        ∑ j : Bool × Fin n, ∫ h : ℝ, hdiff_ext j θ h := by
    refine hgood_θ.mono fun θ ⟨hθ_ioo, hθ_nb, hcos, hiX, hiQ⟩ => ?_
    dsimp only
    have hext_int : ∀ j : Bool × Fin n, Integrable (fun h : ℝ => hdiff_ext j θ h) := fun j =>
      (one_ext_ray_crofton_eval t hn (monic_X_pow n) (natDegree_X_pow n) hX_coeff
        hRs hRs_lt (by linarith) hM_lt hXcv hQm hQd hQc hQcv bX bQ ⟨hθ_ioo, hθ_nb⟩ j).2.1
    have hnot0 : ∀ᵐ (h : ℝ) ∂volume, h ≠ 0 := by
      rw [ae_iff, show {h : ℝ | ¬h ≠ 0} = {(0 : ℝ)} by ext; simp]
      exact (Set.finite_singleton (0 : ℝ)).measure_zero volume
    have hpt_ae : (fun h : ℝ => (n : ℝ) - N_line t Q θ h) =ᵐ[volume]
        fun h : ℝ => (N_set (L_set t (X ^ n) R₀) θ h - N_set (L_set t Q R₀) θ h) +
          ∑ j : Bool × Fin n, hdiff_ext j θ h := by
      refine hnot0.mono fun h hh => ?_
      dsimp only
      have hX_n : N_line t (X ^ n) θ h = (n : ℝ) := homog_ray_hits hn1 t θ hcos hh
      have hdX := N_line_decomp hn t (monic_X_pow n) (natDegree_X_pow n) hRs_lt (by linarith [hR₀]) bX hcos h
      have hdQ := N_line_decomp hn t hQm hQd hRs_lt (by linarith [hR₀]) bQ hcos h
      rw [← hX_n, hdX, hdQ]
      dsimp [hdiff_ext]
      rw [Finset.sum_sub_distrib]
      ring
    have hi_sub : Integrable (fun h : ℝ =>
        N_set (L_set t (X ^ n) R₀) θ h - N_set (L_set t Q R₀) θ h) := hiX.sub hiQ
    have hi_sub_eq : (∫ h : ℝ, (N_set (L_set t (X ^ n) R₀) θ h - N_set (L_set t Q R₀) θ h)) =
        (∫ h : ℝ, N_set (L_set t (X ^ n) R₀) θ h) - ∫ h : ℝ, N_set (L_set t Q R₀) θ h :=
      integral_sub hiX hiQ
    have hi_sum : Integrable (fun h : ℝ => ∑ j : Bool × Fin n, hdiff_ext j θ h) :=
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ => hext_int j
    rw [integral_congr_ae hpt_ae, integral_add hi_sub hi_sum, hi_sub_eq,
      MeasureTheory.integral_finsetSum Finset.univ fun j _ => hext_int j]
  have hRHS_eval : (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) - N_line t Q θ h) =
      2 * (n : ℝ) * R₀ ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R₀)).toReal +
        ∑ j : Bool × Fin n, ∫ r in Ioi R₀, (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖) := by
    change (1 / 2 : ℝ) * (∫ θ : ℝ, (∫ h : ℝ, ((n : ℝ) - N_line t Q θ h)) ∂μθ) = _
    rw [integral_congr_ae hRHS_ae]
    dsimp only [μθ]
    have h_out_sub : IntegrableOn (fun θ : ℝ =>
        (∫ h : ℝ, N_set (L_set t (X ^ n) R₀) θ h) - ∫ h : ℝ, N_set (L_set t Q R₀) θ h)
        (Ioo (0 : ℝ) Real.pi) := hLX_outer_int.sub hLQ_outer_int
    have h_out_sub_eq : (∫ θ in Ioo (0 : ℝ) Real.pi,
        ((∫ h : ℝ, N_set (L_set t (X ^ n) R₀) θ h) - ∫ h : ℝ, N_set (L_set t Q R₀) θ h)) =
        (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (L_set t (X ^ n) R₀) θ h) -
        (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (L_set t Q R₀) θ h) :=
      integral_sub hLX_outer_int hLQ_outer_int
    have h_out_sum : IntegrableOn (fun θ : ℝ => ∑ j : Bool × Fin n, ∫ h : ℝ, hdiff_ext j θ h)
        (Ioo (0 : ℝ) Real.pi) :=
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ => (hext_crofton j).1
    rw [integral_add h_out_sub h_out_sum, h_out_sub_eq,
      MeasureTheory.integral_finsetSum Finset.univ fun j _ => (hext_crofton j).1]
    have hsum_eq : (1 / 2 : ℝ) * ∑ j : Bool × Fin n, ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, hdiff_ext j θ h =
        ∑ j : Bool × Fin n, ∫ r in Ioi R₀, (‖extBranchDeriv bX j r‖ - ‖extBranchDeriv bQ j r‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (hext_crofton j).2
    have hlhs_1 : (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_set (L_set t (X ^ n) R₀) θ h =
        2 * (n : ℝ) * R₀ ^ (1 / (n : ℝ)) := by
      rw [hLX_crofton, hLX_R₀.2]
    rw [mul_add, mul_sub, hlhs_1, hLQ_crofton, hsum_eq]
  rwa [hRHS_eval]

lemma prove_H2 : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hn t F_t hFm hFd
  have hn1 : 1 ≤ n := by omega
  have hn_c0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let G : ℂ[X] := F_t + C (Complex.exp (-(t : ℂ) * Complex.I) / 2)
  have hGm : G.Monic := by
    have hc : (C (Complex.exp (-(t : ℂ) * Complex.I) / 2)).degree < F_t.degree := by
      rw [degree_eq_natDegree hFm.ne_zero, hFd]
      exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
    exact hFm.add_of_left hc
  have hGd : G.natDegree = n := by
    have hc : (C (Complex.exp (-(t : ℂ) * Complex.I) / 2)).degree < F_t.degree := by
      rw [degree_eq_natDegree hFm.ne_zero, hFd]
      exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
    simpa [G, hFd] using natDegree_add_eq_left_of_degree_lt hc
  have hGeval : ∀ w : ℂ, Complex.exp ((t : ℂ) * Complex.I) * G.eval w =
      Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w + 1 / 2 := by
    intro w
    simp only [G, eval_add, eval_C, mul_add]
    congr 1
    rw [mul_div_assoc', ← Complex.exp_add]
    simp
  have hL_set_eq : ∀ R : ℝ,
      {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re = -1 / 2 ∧
        |(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im| ≤ R} = L_set t G R := by
    intro R; ext w
    have hre : (Complex.exp ((t : ℂ) * Complex.I) * G.eval w).re =
        (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re + 1 / 2 := by
      rw [hGeval w]; simp
    have him : (Complex.exp ((t : ℂ) * Complex.I) * G.eval w).im =
        (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im := by
      rw [hGeval w]; simp
    dsimp [L_set]
    rw [hre, him]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  have hline_set_eq : ∀ θ h : ℝ,
      {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2} =
      {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * G.eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0} := by
    intro θ h; ext x
    have hre : (Complex.exp ((t : ℂ) * Complex.I) * G.eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re =
        (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re + 1 / 2 := by
      rw [hGeval]; simp
    simp only [mem_setOf_eq, hre]
    constructor <;> intro h1 <;> linarith
  let w₀ : ℂ := -G.coeff (n - 1) / (n : ℂ)
  let Q : ℂ[X] := G.comp (X + C w₀)
  have hQm : Q.Monic := hGm.comp_X_add_C w₀
  have hQd : Q.natDegree = n := by
    dsimp [Q]; rw [natDegree_comp, hGd, natDegree_X_add_C, mul_one]
  have hQc : Q.coeff (n - 1) = 0 := by
    have hcomp_sum : Q = ∑ m ∈ Finset.range (n + 1), C (G.coeff m) * (X + C w₀) ^ m := by
      have hG_sum := G.as_sum_range_C_mul_X_pow
      rw [hGd] at hG_sum
      dsimp [Q]
      calc G.comp (X + C w₀) = compRingHom (X + C w₀) G := rfl
        _ = compRingHom (X + C w₀) (∑ m ∈ Finset.range (n + 1), C (G.coeff m) * X ^ m) := by
            conv_lhs => rw [hG_sum]
        _ = ∑ m ∈ Finset.range (n + 1), compRingHom (X + C w₀) (C (G.coeff m) * X ^ m) :=
            map_sum _ _ _
        _ = _ := Finset.sum_congr rfl fun m _ => by
            simp only [coe_compRingHom_apply, mul_comp, C_comp, pow_comp, X_comp]
    rw [hcomp_sum, finsetSum_coeff, Finset.sum_range_succ]
    have hsplit_n : ∑ m ∈ Finset.range n, (C (G.coeff m) * (X + C w₀) ^ m).coeff (n - 1) =
        (∑ m ∈ Finset.range (n - 1), (C (G.coeff m) * (X + C w₀) ^ m).coeff (n - 1)) +
          (C (G.coeff (n - 1)) * (X + C w₀) ^ (n - 1)).coeff (n - 1) := by
      conv_lhs => rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega]
      exact Finset.sum_range_succ _ (n - 1)
    rw [hsplit_n]
    have hlow : ∑ m ∈ Finset.range (n - 1), (C (G.coeff m) * (X + C w₀) ^ m).coeff (n - 1) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, mul_zero, mul_zero]
    rw [hlow, zero_add, coeff_C_mul, coeff_X_add_C_pow, Nat.sub_self, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, mul_one, coeff_C_mul, show G.coeff n = 1 by rw [← hGd]; exact hGm.coeff_natDegree,
      one_mul, coeff_X_add_C_pow, show n - (n - 1) = 1 by omega, pow_one,
      show n.choose (n - 1) = n by rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]]
    dsimp [w₀]; field_simp [hn_c0]; ring
  have hQ_meas : ∀ R : ℝ, μH[1] (L_set t Q R) = μH[1] (L_set t G R) := by
    intro R
    let e : ℂ ≃ᵢ ℂ := IsometryEquiv.vaddConst w₀
    have he_apply : ∀ z : ℂ, e z = z + w₀ := fun z => vadd_eq_add z w₀
    have hpre : e ⁻¹' L_set t G R = L_set t Q R := by
      ext z; simp only [mem_preimage]
      have hzq : Q.eval z = G.eval (e z) := by
        dsimp only [Q]; rw [eval_comp]; congr 1; simp only [eval_add, eval_X, eval_C, he_apply]
      dsimp [L_set]; rw [hzq]
    rw [← hpre, e.hausdorffMeasure_preimage 1 (L_set t G R)]
  have hQ_line_eq : ∀ θ h : ℝ,
      N_line t Q θ (h + (-(w₀ * Complex.exp (-(θ : ℂ) * Complex.I)).im)) = N_line t G θ h := by
    intro θ h
    let u : ℂ := w₀ * Complex.exp (-(θ : ℂ) * Complex.I)
    let SG : Set ℝ := {x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * G.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = 0}
    let SQ : Set ℝ := {y : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((y : ℂ) + ((h + (-u.im) : ℝ) : ℂ) * Complex.I))).re = 0}
    have himg : (fun x : ℝ => x + (-u.re)) '' SG = SQ := by
      ext y; simp only [mem_image, mem_setOf_eq]
      have heval_eq : ∀ x : ℝ, Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          (((x + (-u.re) : ℝ) : ℂ) + ((h + (-u.im) : ℝ) : ℂ) * Complex.I)) =
          G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
        intro x
        dsimp only [Q]; rw [eval_comp]; congr 1
        simp only [eval_add, eval_X, eval_C]
        have hu_re_im : (u.re : ℂ) + (u.im : ℂ) * Complex.I = u := Complex.re_add_im u
        have hw0_eq : Complex.exp ((θ : ℂ) * Complex.I) * u = w₀ := by
          dsimp [u]; rw [mul_left_comm, ← Complex.exp_add]; simp
        push_cast
        calc Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (-u.re : ℂ) + ((h : ℂ) + (-u.im : ℂ)) * Complex.I) + w₀
            = Complex.exp ((θ : ℂ) * Complex.I) * (((x : ℂ) + (h : ℂ) * Complex.I) -
                ((u.re : ℂ) + (u.im : ℂ) * Complex.I)) + w₀ := by ring
          _ = Complex.exp ((θ : ℂ) * Complex.I) * (((x : ℂ) + (h : ℂ) * Complex.I) - u) + w₀ := by
              rw [hu_re_im]
          _ = Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) -
              Complex.exp ((θ : ℂ) * Complex.I) * u + w₀ := by ring
          _ = Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) := by
              rw [hw0_eq]; ring
      constructor
      · rintro ⟨x, hx, rfl⟩; dsimp [SG, SQ] at hx ⊢; rwa [heval_eq x]
      · intro hy; refine ⟨y - (-u.re), ?_, by ring⟩
        have hev := heval_eq (y - (-u.re))
        rw [show y - (-u.re) + (-u.re) = y by ring] at hev
        dsimp [SG, SQ] at hy ⊢; rwa [← hev]
    dsimp [N_line]
    change (SQ.ncard : ℝ) = (SG.ncard : ℝ)
    rw [← himg, Set.ncard_image_of_injective _ (fun x y (h : x + -u.re = y + -u.re) => by linarith)]
  have hQ_int_eq : ∀ θ : ℝ,
      ∫ h : ℝ, ((n : ℝ) - N_line t Q θ h) = ∫ h : ℝ, ((n : ℝ) - N_line t G θ h) := by
    intro θ
    let c : ℝ := -(w₀ * Complex.exp (-(θ : ℂ) * Complex.I)).im
    calc ∫ h : ℝ, ((n : ℝ) - N_line t Q θ h)
        = ∫ h : ℝ, ((n : ℝ) - N_line t Q θ (h + c)) :=
          (MeasureTheory.integral_add_right_eq_self (fun y : ℝ => (n : ℝ) - N_line t Q θ y) c).symm
      _ = ∫ h : ℝ, ((n : ℝ) - N_line t G θ h) := by
          refine integral_congr_ae (Eventually.of_forall fun h => ?_)
          dsimp [c]; rw [hQ_line_eq θ h]
  have hmain := prove_H2_centered n hn t Q hQm hQd hQc
  have h_eq1 : (fun R : ℝ => 2 * (n : ℝ) * R ^ (1 / (n : ℝ)) -
        (μH[1] {w : ℂ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).re = -1 / 2 ∧
          |(Complex.exp ((t : ℂ) * Complex.I) * F_t.eval w).im| ≤ R}).toReal) =
      fun R : ℝ => 2 * (n : ℝ) * R ^ (1 / (n : ℝ)) - (μH[1] (L_set t Q R)).toReal := by
    ext R; rw [hL_set_eq R, hQ_meas R]
  have h_eq2 : ((1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * F_t.eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ))) =
      (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) - N_line t Q θ h) := by
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [hQ_int_eq θ]
    congr 1; ext h; dsimp [N_line]; rw [hline_set_eq θ h]
  rw [h_eq1, h_eq2]
  exact hmain

end MainCroftonAndShift

end NewCroftonH2Helpers

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact NewCroftonH2Helpers.prove_H2
