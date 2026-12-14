import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2:
Far-part uniform tail bound on `R < ‖(H r).eval w‖` vs `R < ‖w ^ n‖`.
-/

namespace OMA.Erdos114FarPartTailBound

open Polynomial MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal Real

noncomputable section

private lemma q0 {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma q1 {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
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

private def q2 (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma q3 (a b : ℝ) (M : ℕ) : q2 a b M 0 = a := by
  simp [q2]

private lemma q4 (a b : ℝ) {M : ℕ} (hM : 0 < M) : q2 a b M M = b := by
  unfold q2
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma q5 (a b : ℝ) (M j : ℕ) :
    q2 a b M (j + 1) - q2 a b M j = (b - a) / (M : ℝ) := by
  unfold q2
  push_cast
  ring

private lemma q6 {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    q2 a b M i ≤ q2 a b M j := by
  unfold q2
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma q7 {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (q2 a b M j) (q2 a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ q2 a b M j :=
    (q3 a b M).symm.trans_le (q6 hab M (Nat.zero_le j))
  have hhi : q2 a b M (j + 1) ≤ b :=
    (q6 hab M (by omega : j + 1 ≤ M)).trans_eq (q4 a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma q8 {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (q2 a b M j) (q2 a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [q2, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold q2
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, q4 a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold q2
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact q7 hab hM hj ⟨h1, h2⟩

private lemma q9 {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Icc (q2 a b M j) (q2 a b M (j + 1))) := by
  let E : Set ℂ := γ '' ((Finset.range (M + 1)).image (q2 a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    q0 ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (q2 a b M j) (q2 a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) := by
    intro j hj
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    have hsub : γ '' Icc (q2 a b M j) (q2 a b M (j + 1)) ⊆
        γ '' Ioo (q2 a b M j) (q2 a b M (j + 1)) ∪
          {γ (q2 a b M j), γ (q2 a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (q2 a b M j), γ (q2 a b M (j + 1))} = 0 :=
      q0 ((Set.finite_singleton _).insert _)
    calc (μH[1] : Measure ℂ) (γ '' Icc (q2 a b M j) (q2 a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (q2 a b M j) (q2 a b M (j + 1)) ∪
            {γ (q2 a b M j), γ (q2 a b M (j + 1))}) := measure_mono hsub
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (q2 a b M j), γ (q2 a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : q2 a b M j ≤ q2 a b M (j + 1) := q6 hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (q2 a b M j) (q2 a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (q7 hab hM hj'))
    have hset : γ '' Ioo (q2 a b M j) (q2 a b M (j + 1)) =
        (γ '' Icc (q2 a b M j) (q2 a b M (j + 1))) \
          {γ (q2 a b M j), γ (q2 a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (q7 hab hM hj' (Ioo_subset_Icc_self hx))
            (q7 hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (q7 hab hM hj' (Ioo_subset_Icc_self hx))
            (q7 hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (q7 hab hM hi' (Ioo_subset_Icc_self hx))
      (q7 hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := q6 hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := q6 hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [q8 hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨q2 a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨q2 a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (q7 hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ Finset.range M, γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (q2 a b M j) (q2 a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

private lemma q10 {a b : ℝ} (hab : a ≤ b)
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
        ENNReal.ofReal (max 0 (‖γ' (q2 a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (q2 a b M j) (q2 a b M (j + 1))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := q7 hab hM_pos hj'
      set t₀ := q2 a b M j
      set t₁ := q2 a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := q5 a b M j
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
      have hlb := q1 (f := γ) (s := Icc t₀ t₁)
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
        ∑ j ∈ Finset.range M, ∫ t in (q2 a b M j)..(q2 a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := q2 a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (q2 a b M j) (q2 a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (q6 hab M (Nat.le_succ j))]
            exact q7 hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [q3, q4 a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        ∫ t in (q2 a b M j)..(q2 a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (q2 a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := q7 hab hM_pos hj'
      set t₀ := q2 a b M j
      set t₁ := q2 a b M (j + 1)
      have hle : t₀ ≤ t₁ := q6 hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := q5 a b M j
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
    rw [q9 hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
        ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
            max 0 (‖γ' (q2 a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (q2 a b M j)..(q2 a b M (j + 1)), ‖γ' t‖) -
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (q2 a b M j)..(q2 a b M (j + 1)), ‖γ' t‖) -
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          have hm : ‖γ' (q2 a b M j)‖ - ε ≤ max 0 (‖γ' (q2 a b M j)‖ - ε) :=
            le_max_right _ _
          nlinarith
      _ = ∑ j ∈ Finset.range M,
            ENNReal.ofReal (max 0 (‖γ' (q2 a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
      _ ≤ ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (q2 a b M j) (q2 a b M (j + 1))) :=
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

private lemma q11 {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, q0 (finite_singleton _)]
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
        (μH[1] : Measure ℂ) (γ '' Icc (q2 a b M j) (q2 a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (q2 a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := q7 hab hM_pos hj'
      set t₀ := q2 a b M j
      set t₁ := q2 a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := q5 a b M j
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
        ∑ j ∈ Finset.range M, ∫ t in (q2 a b M j)..(q2 a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := q2 a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (q2 a b M j) (q2 a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (q6 hab M (Nat.le_succ j))]
            exact q7 hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [q3, q4 a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (q2 a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (q2 a b M j)..(q2 a b M (j + 1)), ‖γ' t‖ := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := q7 hab hM_pos hj'
      set t₀ := q2 a b M j
      set t₁ := q2 a b M (j + 1)
      have hle : t₀ ≤ t₁ := q6 hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := q5 a b M j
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
    rw [q9 hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (q2 a b M j) (q2 a b M (j + 1)))
        ≤ ∑ j ∈ Finset.range M,
            ENNReal.ofReal ((‖γ' (q2 a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
      _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
            (‖γ' (q2 a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (by linarith [norm_nonneg (γ' (q2 a b M j))]) (le_of_lt hstep_pos)
      _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (q2 a b M j)..(q2 a b M (j + 1)), ‖γ' t‖) +
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (q2 a b M j)..(q2 a b M (j + 1)), ‖γ' t‖) +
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

private lemma q12 {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal ‖γ' t‖ := by
  have heq : (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) :=
    le_antisymm (q11 hab hinj hderiv hcont')
      (q10 hab hinj hderiv hcont')
  rw [heq, intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => ‖γ' t‖) (Ioc a b) volume :=
    (hcont'.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => norm_nonneg _)]
  exact setLIntegral_congr Ioc_ae_eq_Icc

private lemma q13 {a b : ℝ} (hab : a < b)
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
    q12 (hcd k) (hinj.mono (hsub k))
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

private def q14 (n : ℕ) (Q : ℂ[X]) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1

private def q15 (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  Q.eval z / z ^ n

private def q16 (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  Q.derivative.eval z / ((n : ℂ) * z ^ (n - 1))

private def q17 (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  z * (q15 n Q z) ^ ((1 : ℂ) / (n : ℂ))

private lemma q18 {n : ℕ} {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    2 ≤ q14 n Q := by
  unfold q14
  rw [Finset.sum_range_succ, ← hdQ, hQ.coeff_natDegree, norm_one]
  have h0 : 0 ≤ ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private lemma q19 {n : ℕ} {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    q14 n Q - 2 = ∑ k ∈ Finset.range n, ‖Q.coeff k‖ := by
  unfold q14
  rw [Finset.sum_range_succ, ← hdQ, hQ.coeff_natDegree, norm_one]
  ring

private lemma q20 {n : ℕ} (_hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖q15 n Q z - 1‖ ≤ (q14 n Q - 2) / ‖z‖ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
  have heval : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, hdQ, Finset.sum_range_succ, ← hdQ,
      hQ.coeff_natDegree, one_mul, add_comm]
  have hsub : q15 n Q z - 1 = ∑ k ∈ Finset.range n, Q.coeff k * (z ^ k / z ^ n) := by
    unfold q15
    rw [heval, add_div, div_self hzn0, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsub, q19 hQ hdQ, Finset.sum_div]
  calc ‖∑ k ∈ Finset.range n, Q.coeff k * (z ^ k / z ^ n)‖
      ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k * (z ^ k / z ^ n)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [norm_mul, norm_div, norm_pow, norm_pow]
        have hpow : ‖z‖ ^ k / ‖z‖ ^ n ≤ 1 / ‖z‖ := by
          rw [div_le_div_iff₀ (pow_pos (by linarith) n) (by linarith), one_mul]
          calc ‖z‖ ^ k * ‖z‖ = ‖z‖ ^ (k + 1) := by rw [pow_succ]
            _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz (by omega)
        calc ‖Q.coeff k‖ * (‖z‖ ^ k / ‖z‖ ^ n)
            ≤ ‖Q.coeff k‖ * (1 / ‖z‖) :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = ‖Q.coeff k‖ / ‖z‖ := by ring

private lemma q21 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖q16 n Q z - 1‖ ≤ (q14 n Q - 2) / ‖z‖ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (n : ℂ) * z ^ (n - 1) ≠ 0 := mul_ne_zero hn0 (pow_ne_zero _ hz0)
  have hdeg_d : Q.derivative.natDegree ≤ n - 1 := by
    calc Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le _
      _ = n - 1 := by rw [hdQ]
  have heval : Q.derivative.eval z =
      (n : ℂ) * z ^ (n - 1) + ∑ k ∈ Finset.range (n - 1),
        Q.coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_d),
      Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega, ← hdQ,
        hQ.coeff_natDegree, one_mul]
      have hcast : ((Q.natDegree - 1 : ℕ) : ℂ) + 1 = (Q.natDegree : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ Q.natDegree)
      rw [hcast]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
  have hsub : q16 n Q z - 1 =
      ∑ k ∈ Finset.range (n - 1),
        Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1))) := by
    unfold q16
    rw [heval, add_div, div_self hden0, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsub, q19 hQ hdQ, Finset.sum_div]
  calc ‖∑ k ∈ Finset.range (n - 1),
          Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1)))‖
      ≤ ∑ k ∈ Finset.range (n - 1),
          ‖Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n - 1), ‖Q.coeff (k + 1)‖ / ‖z‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
          norm_pow, norm_pow]
        have hfrac : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]
          exact Nat.cast_le.mpr (by omega)
        have hpow : ‖z‖ ^ k / ‖z‖ ^ (n - 1) ≤ 1 / ‖z‖ := by
          rw [div_le_div_iff₀ (pow_pos (by linarith) _) (by linarith), one_mul]
          calc ‖z‖ ^ k * ‖z‖ = ‖z‖ ^ (k + 1) := by rw [pow_succ]
            _ ≤ ‖z‖ ^ (n - 1) := pow_le_pow_right₀ hz (by omega)
        have hprod : ((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1)) ≤ 1 / ‖z‖ := by
          calc ((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1))
              ≤ 1 * (1 / ‖z‖) := mul_le_mul hfrac hpow (by positivity) (by positivity)
            _ = 1 / ‖z‖ := one_mul _
        calc ‖Q.coeff (k + 1)‖ * (((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1)))
            ≤ ‖Q.coeff (k + 1)‖ * (1 / ‖z‖) :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖Q.coeff (k + 1)‖ / ‖z‖ := by ring
    _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ := by
        have hsum : ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ =
            (∑ k ∈ Finset.range (n - 1), ‖Q.coeff (k + 1)‖ / ‖z‖) + ‖Q.coeff 0‖ / ‖z‖ := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
        rw [hsum]
        have h0 : 0 ≤ ‖Q.coeff 0‖ / ‖z‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith

private lemma q22 {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm (w - 1)
  have h1 : (w - 1).re = w.re - 1 := by simp
  rw [h1] at hre
  linarith [(abs_lt.mp (lt_of_le_of_lt hre hw)).1]

private lemma q23 {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : q14 n Q - 1 < ‖z‖) :
    q15 n Q z ∈ Complex.slitPlane := by
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  apply q22
  calc ‖q15 n Q z - 1‖ ≤ (q14 n Q - 2) / ‖z‖ := q20 hn hQ hdQ hz1
    _ < 1 := by rw [div_lt_one (by linarith)]; linarith

private lemma q24 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : q14 n Q - 1 < ‖z‖) :
    q16 n Q z ∈ Complex.slitPlane := by
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  apply q22
  calc ‖q16 n Q z - 1‖ ≤ (q14 n Q - 2) / ‖z‖ := q21 hn hQ hdQ hz1
    _ < 1 := by rw [div_lt_one (by linarith)]; linarith

private lemma q25 {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : q14 n Q - 1 < ‖z‖) :
    (q17 n Q z) ^ n = Q.eval z := by
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hq_ne : q15 n Q z ≠ 0 :=
    Complex.slitPlane_ne_zero (q23 hn hQ hdQ hz)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold q17
  rw [mul_pow, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
  have hmul : (n : ℂ) * (Complex.log (q15 n Q z) * ((1 : ℂ) / (n : ℂ))) =
      Complex.log (q15 n Q z) := by
    field_simp [hn0]
  rw [hmul, Complex.exp_log hq_ne]
  unfold q15
  exact mul_div_cancel₀ _ (pow_ne_zero n hz0)

private lemma q26 {n : ℕ} {Q : ℂ[X]} {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (q15 n Q) z := by
  unfold q15
  exact Q.differentiableAt.div (differentiableAt_id.pow n) (pow_ne_zero n hz)

private lemma q27 {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (q16 n Q) z := by
  unfold q16
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Q.derivative.differentiableAt.div
    ((differentiableAt_const _).mul (differentiableAt_id.pow (n - 1)))
    (mul_ne_zero hn0 (pow_ne_zero _ hz))

private lemma q28 {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : q14 n Q - 1 < ‖z‖) :
    DifferentiableAt ℂ (q17 n Q) z := by
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hq_diff : DifferentiableAt ℂ (q15 n Q) z := q26 hz0
  have hcpow : DifferentiableAt ℂ (fun u => (q15 n Q u) ^ ((1 : ℂ) / (n : ℂ))) z :=
    (hq_diff.hasDerivAt.cpow_const (q23 hn hQ hdQ hz)).differentiableAt
  exact differentiableAt_id.mul hcpow

private lemma q29 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : q14 n Q - 1 < ‖z‖) :
    HasDerivAt (q17 n Q)
      (q16 n Q z * (q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))) z := by
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : q15 n Q z ≠ 0 :=
    Complex.slitPlane_ne_zero (q23 (by omega) hQ hdQ hz)
  have hpsi_diff : DifferentiableAt ℂ (q17 n Q) z := q28 (by omega) hQ hdQ hz
  have hpow_eq : (fun u => (q17 n Q u) ^ n) =ᶠ[𝓝 z] (fun u => Q.eval u) := by
    have hopen : IsOpen {u : ℂ | q14 n Q - 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact q25 (by omega) hQ hdQ hu
  have hd1 : HasDerivAt (fun u => (q17 n Q u) ^ n)
      ((n : ℂ) * (q17 n Q z) ^ (n - 1) * deriv (q17 n Q) z) z :=
    ((hasDerivAt_pow n (q17 n Q z)).comp z hpsi_diff.hasDerivAt).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u => (q17 n Q u) ^ n) (Q.derivative.eval z) z :=
    (Q.hasDerivAt z).congr_of_eventuallyEq hpow_eq
  have heq : (n : ℂ) * (q17 n Q z) ^ (n - 1) * deriv (q17 n Q) z = Q.derivative.eval z :=
    hd1.unique hd2
  have hpsi_pow : (q17 n Q z) ^ (n - 1) =
      z ^ (n - 1) * (q15 n Q z) ^ ((1 : ℂ) - 1 / (n : ℂ)) := by
    unfold q17
    rw [mul_pow, Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      ← Complex.exp_nat_mul]
    congr 2
    have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    field_simp [hn0]
  have hpsi_ne : (n : ℂ) * (q17 n Q z) ^ (n - 1) ≠ 0 := by
    rw [hpsi_pow]
    refine mul_ne_zero hn0 (mul_ne_zero (pow_ne_zero _ hz0) ?_)
    rw [Complex.cpow_def_of_ne_zero hq_ne]
    exact Complex.exp_ne_zero _
  have hderiv_eq : deriv (q17 n Q) z =
      q16 n Q z * (q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) := by
    have h1 : deriv (q17 n Q) z = Q.derivative.eval z / ((n : ℂ) * (q17 n Q z) ^ (n - 1)) :=
      eq_div_of_mul_eq hpsi_ne (by linear_combination heq)
    rw [h1, hpsi_pow]
    unfold q16
    rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      show Complex.log (q15 n Q z) * -((1 : ℂ) - 1 / (n : ℂ)) =
        -(Complex.log (q15 n Q z) * ((1 : ℂ) - 1 / (n : ℂ))) by ring,
      Complex.exp_neg]
    ring
  rw [← hderiv_eq]
  exact hpsi_diff.hasDerivAt

private lemma q30 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 2 * q14 n Q ≤ ‖z‖) :
    ‖q17 n Q z - z‖ ≤ 4 * (q14 n Q - 2) := by
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hu_le : ‖q15 n Q z - 1‖ ≤ (q14 n Q - 2) / ‖z‖ := q20 (by omega) hQ hdQ hz1
  have hu_half : ‖q15 n Q z - 1‖ ≤ 1 / 2 := by
    calc ‖q15 n Q z - 1‖ ≤ (q14 n Q - 2) / ‖z‖ := hu_le
      _ ≤ (q14 n Q - 2) / (2 * q14 n Q) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hz
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
  have hlip : ‖(q15 n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1‖ ≤ 4 * ‖q15 n Q z - 1‖ := by
    let f : ℂ → ℂ := fun w => w ^ ((1 : ℂ) / (n : ℂ))
    have hf1 : f 1 = 1 := Complex.one_cpow _
    have hdiff : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ f w := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hslit : w ∈ Complex.slitPlane := q22 (by linarith)
      exact ((hasDerivAt_id w).cpow_const (c := (1 : ℂ) / (n : ℂ)) hslit).differentiableAt
    have hderiv_le : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), ‖deriv f w‖ ≤ 4 := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hslit : w ∈ Complex.slitPlane := q22 (by linarith)
      have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hw_lo : 1 / 2 ≤ ‖w‖ := by
        have h1 : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
        rw [norm_sub_rev] at h1
        linarith
      have hw_hi : ‖w‖ ≤ 3 / 2 := by
        have := norm_add_le (w - 1) 1
        simp only [sub_add_cancel, norm_one] at this
        linarith
      have hd : HasDerivAt f (((1 : ℂ) / (n : ℂ)) * w ^ (((1 : ℂ) / (n : ℂ)) - 1)) w :=
        ((hasDerivAt_id w).cpow_const (c := (1 : ℂ) / (n : ℂ)) hslit).congr_deriv (by simp only [id_eq]; ring)
      rw [hd.deriv, norm_mul, Complex.cpow_sub _ _ hw0, Complex.cpow_one, norm_div (w ^ ((1 : ℂ) / (n : ℂ))) w]
      have hpow_le : ‖w ^ ((1 : ℂ) / (n : ℂ))‖ ≤ 2 := by
        rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp]
        have hre : (Complex.log w * ((1 : ℂ) / (n : ℂ))).re = Real.log ‖w‖ / (n : ℝ) := by
          have h1 : ((1 : ℂ) / (n : ℂ)) = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.log_re]
          ring
        rw [hre]
        have hlog_le : Real.log ‖w‖ / (n : ℝ) ≤ Real.log 2 := by
          by_cases h1 : 1 ≤ ‖w‖
          · have hlog_nn : 0 ≤ Real.log ‖w‖ := Real.log_nonneg h1
            calc Real.log ‖w‖ / (n : ℝ) ≤ Real.log ‖w‖ / 1 :=
                  div_le_div_of_nonneg_left hlog_nn zero_lt_one (Nat.one_le_cast.mpr (by omega))
              _ = Real.log ‖w‖ := div_one _
              _ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
          · have hlog_np : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (by linarith) (le_of_not_ge h1)
            calc Real.log ‖w‖ / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_np (Nat.cast_nonneg n)
              _ ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        calc Real.exp (Real.log ‖w‖ / (n : ℝ)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog_le
          _ = 2 := Real.exp_log (by norm_num)
      have hcoeff : ‖(1 : ℂ) / (n : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_one, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr (by omega))]
        exact Nat.one_le_cast.mpr (by omega)
      have hdiv_le : ‖w ^ ((1 : ℂ) / (n : ℂ))‖ / ‖w‖ ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc ‖(1 : ℂ) / (n : ℂ)‖ * (‖w ^ ((1 : ℂ) / (n : ℂ))‖ / ‖w‖)
          ≤ 1 * 4 := mul_le_mul hcoeff hdiv_le (by positivity) (by norm_num)
        _ = 4 := one_mul 4
    have hconv := (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      hdiff hderiv_le (mem_closedBall_self (by norm_num))
      (by rw [mem_closedBall, dist_eq_norm]; exact hu_half)
    simpa [f, hf1] using hconv
  have hfactor : q17 n Q z - z = z * ((q15 n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1) := by
    unfold q17; ring
  rw [hfactor, norm_mul]
  calc ‖z‖ * ‖(q15 n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1‖
      ≤ ‖z‖ * (4 * ‖q15 n Q z - 1‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    _ ≤ ‖z‖ * (4 * ((q14 n Q - 2) / ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (by norm_num)) (norm_nonneg _)
    _ = 4 * (q14 n Q - 2) := by field_simp [hzpos.ne']

private lemma q31 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) :
    Tendsto (fun z => deriv (q17 n Q) z) (comap norm atTop) (𝓝 1) := by
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hq_tend : Tendsto (q15 n Q) (comap norm atTop) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((q14 n Q - 2) / ε + 1))] with r hr z hzr
    rw [dist_eq_norm]
    have hz1 : 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_left _ _) hr
    have hz2 : (q14 n Q - 2) / ε + 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_right _ _) hr
    calc ‖q15 n Q z - 1‖ ≤ (q14 n Q - 2) / ‖z‖ := q20 (by omega) hQ hdQ hz1
      _ < ε := by
          rw [div_lt_iff₀ (by linarith)]
          linarith [(div_lt_iff₀ hε).mp (show (q14 n Q - 2) / ε < ‖z‖ by linarith)]
  have hqd_tend : Tendsto (q16 n Q) (comap norm atTop) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((q14 n Q - 2) / ε + 1))] with r hr z hzr
    rw [dist_eq_norm]
    have hz1 : 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_left _ _) hr
    have hz2 : (q14 n Q - 2) / ε + 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_right _ _) hr
    calc ‖q16 n Q z - 1‖ ≤ (q14 n Q - 2) / ‖z‖ := q21 hn hQ hdQ hz1
      _ < ε := by
          rw [div_lt_iff₀ (by linarith)]
          linarith [(div_lt_iff₀ hε).mp (show (q14 n Q - 2) / ε < ‖z‖ by linarith)]
  have hpow_cont : ContinuousAt (fun w : ℂ => w ^ (-((1 : ℂ) - 1 / (n : ℂ)))) 1 :=
    ((hasDerivAt_id (1 : ℂ)).cpow_const (c := -((1 : ℂ) - 1 / (n : ℂ)))
      (q22 (by norm_num))).continuousAt
  have hprod : Tendsto
      (fun z => q16 n Q z * (q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))))
      (comap norm atTop) (𝓝 1) := by
    have hmul := hqd_tend.mul (hpow_cont.tendsto.comp hq_tend)
    simpa only [Function.comp_def, Complex.one_cpow, mul_one] using hmul
  refine hprod.congr' ?_
  change ∀ᶠ z in comap norm atTop, _
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_gt_atTop (q14 n Q - 1)] with r hr z hzr
  rw [← hzr] at hr
  exact (q29 hn hQ hdQ hr).deriv.symm

private lemma q32 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    ∃ R1 : ℝ, 2 * q14 n Q ≤ R1 ∧ 8 * (4 * (q14 n Q - 2) + 1) ≤ R1 ∧
      ∀ z : ℂ, R1 ≤ ‖z‖ → ‖deriv (q17 n Q) z - 1‖ ≤ 1 / 2 := by
  have hev := (Metric.tendsto_nhds.mp (q31 hn hQ hdQ)) (1 / 2) (by norm_num)
  rw [Filter.eventually_comap] at hev
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max (2 * q14 n Q) (8 * (4 * (q14 n Q - 2) + 1))) M,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro z hz
  have hlt := hM ‖z‖ (le_trans (le_max_right _ _) hz) z rfl
  rw [dist_eq_norm] at hlt
  exact hlt.le

private lemma q33 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {R1 : ℝ}
    (_hR1_a : 2 * q14 n Q ≤ R1) (hR1_b : 8 * (4 * (q14 n Q - 2) + 1) ≤ R1)
    (hR1_d : ∀ z : ℂ, R1 ≤ ‖z‖ → ‖deriv (q17 n Q) z - 1‖ ≤ 1 / 2)
    {w : ℂ} (hw : 2 * R1 ≤ ‖w‖) :
    ∃! z : ℂ, z ∈ closedBall w (R1 / 2) ∧ q17 n Q z = w := by
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hR1_pos : 0 < R1 := by linarith
  let B : Set ℂ := closedBall w (R1 / 2)
  let T : ℂ → ℂ := fun z => z - q17 n Q z + w
  have hB_ge : ∀ z ∈ B, R1 ≤ ‖z‖ := by
    intro z hz
    have hz_norm : ‖z - w‖ ≤ R1 / 2 := by simpa [B, mem_closedBall, dist_eq_norm] using hz
    have h1 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
    rw [norm_sub_rev] at h1
    linarith
  have hT_lip : ∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall w (R1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (f := T) (C := 1 / 2)
      (fun z hz => by
        have hzR : q14 n Q - 1 < ‖z‖ := by linarith [hB_ge z hz]
        exact (differentiableAt_id.sub (q28 (by omega) hQ hdQ hzR)).add
          (differentiableAt_const w))
      (fun z hz => by
        have hzR : q14 n Q - 1 < ‖z‖ := by linarith [hB_ge z hz]
        have hd : HasDerivAt T (1 - deriv (q17 n Q) z) z :=
          ((hasDerivAt_id z).sub (q28 (by omega) hQ hdQ hzR).hasDerivAt).add_const w
        rw [hd.deriv, norm_sub_rev]
        exact hR1_d z (hB_ge z hz))
      hy hx
  have hTw : ‖T w - w‖ ≤ R1 / 8 := by
    have h1 : T w - w = -(q17 n Q w - w) := by simp [T]
    rw [h1, norm_neg]
    calc ‖q17 n Q w - w‖ ≤ 4 * (q14 n Q - 2) := q30 hn hQ hdQ (by linarith)
      _ ≤ R1 / 8 := by linarith
  have hT_maps : ∀ z ∈ B, T z ∈ B := by
    intro z hz
    have hz_norm : ‖z - w‖ ≤ R1 / 2 := by simpa [B, mem_closedBall, dist_eq_norm] using hz
    rw [show T z ∈ B ↔ ‖T z - w‖ ≤ R1 / 2 by simp [B, mem_closedBall, dist_eq_norm]]
    calc ‖T z - w‖ = ‖(T z - T w) + (T w - w)‖ := by ring_nf
      _ ≤ ‖T z - T w‖ + ‖T w - w‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖z - w‖ + R1 / 8 := add_le_add (hT_lip z hz w (mem_closedBall_self (by linarith))) hTw
      _ ≤ (1 / 2) * (R1 / 2) + R1 / 8 := by linarith
      _ ≤ R1 / 2 := by linarith
  let f : B → B := fun z => ⟨T z.1, hT_maps z.1 z.2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [f, Subtype.dist_eq, dist_eq_norm] using hT_lip x.1 x.2 y.1 y.2
  have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  let x₀ : B := ⟨w, mem_closedBall_self (by linarith)⟩
  have : Nonempty B := ⟨x₀⟩
  obtain ⟨z, hz_fix, _, _⟩ := hcontr.exists_fixedPoint x₀ (by simp)
  refine ⟨z.1, ⟨z.2, ?_⟩, ?_⟩
  · have hfix : T z.1 = z.1 := congrArg Subtype.val hz_fix
    simp only [T] at hfix
    linear_combination -hfix
  · intro y ⟨hyB, hypsi⟩
    have hfix_y : f ⟨y, hyB⟩ = ⟨y, hyB⟩ := by ext; simp [f, T, hypsi]
    exact congrArg Subtype.val ((hcontr.fixedPoint_unique hfix_y).trans (hcontr.fixedPoint_unique hz_fix).symm)

private lemma q34 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    {f : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hcont : ContinuousAt f w₀)
    (heq : ∀ᶠ w in 𝓝 w₀, Q.eval (f w) = w ^ n)
    (hQ' : Q.derivative.eval (f w₀) ≠ 0) :
    HasDerivAt f ((n : ℂ) * w₀ ^ (n - 1) / Q.derivative.eval (f w₀)) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hpow_d : HasDerivAt (fun w : ℂ => w ^ n) ((n : ℂ) * w₀ ^ (n - 1)) w₀ :=
    hasDerivAt_pow n w₀
  have hpow_slope := hasDerivAt_iff_tendsto_slope.mp hpow_d
  have hQ_slope := hasDerivAt_iff_tendsto_slope.mp (Q.hasDerivAt (f w₀))
  have hpow_ne : (n : ℂ) * w₀ ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw₀)
  have hslope_ne : ∀ᶠ w in 𝓝[≠] w₀, slope (fun u : ℂ => u ^ n) w₀ w ≠ 0 :=
    hpow_slope.eventually_ne hpow_ne
  have hf_ne : ∀ᶠ w in 𝓝[≠] w₀, f w ≠ f w₀ := by
    have h2 : ∀ᶠ w in 𝓝[≠] w₀, Q.eval (f w) = w ^ n := heq.filter_mono nhdsWithin_le_nhds
    have h0 : Q.eval (f w₀) = w₀ ^ n := heq.self_of_nhds
    filter_upwards [hslope_ne, h2, self_mem_nhdsWithin] with w hsw hQw hwne
    intro hfw
    apply hsw
    rw [slope_def_field, ← hQw, hfw, h0, sub_self, zero_div]
  have hf_tend_punct : Tendsto f (𝓝[≠] w₀) (𝓝[≠] (f w₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.tendsto.mono_left nhdsWithin_le_nhds) hf_ne
  have hden_tend : Tendsto (fun w => slope Q.eval (f w₀) (f w)) (𝓝[≠] w₀)
      (𝓝 (Q.derivative.eval (f w₀))) :=
    hQ_slope.comp hf_tend_punct
  have hquot_tend := hpow_slope.div hden_tend hQ'
  refine hquot_tend.congr' ?_
  have h2 : ∀ᶠ w in 𝓝[≠] w₀, Q.eval (f w) = w ^ n := heq.filter_mono nhdsWithin_le_nhds
  have h0 : Q.eval (f w₀) = w₀ ^ n := heq.self_of_nhds
  filter_upwards [hslope_ne, hf_ne, h2, self_mem_nhdsWithin] with w hsw hfw hQw hwne
  have hsub_ne : f w - f w₀ ≠ 0 := sub_ne_zero.mpr hfw
  have hwsub_ne : w - w₀ ≠ 0 := sub_ne_zero.mpr hwne
  have hpow_sub_ne : w ^ n - w₀ ^ n ≠ 0 := by
    intro h0'; apply hsw; rw [slope_def_field, h0', zero_div]
  simp only [Pi.div_apply, slope_def_field, hQw, h0]
  field_simp [hsub_ne, hwsub_ne, hpow_sub_ne]

/- ### Section 2: Inductive radial continuation to Φ on {r₀ < ‖w‖}, injectivity, and square-root g -/


/- ### Section 2b & 3: Uniform exterior conformal map Φ_∞ and O(‖w‖⁻²) derivative bound -/

private lemma q35 {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {θ : ℝ}
    (hf : HasDerivAt f f' (g θ)) (hg : HasDerivAt g g' θ) :
    HasDerivAt (fun t : ℝ => f (g t)) (f' * g') θ := by
  have h : HasDerivAt (f ∘ g) (g' * f') θ := by
    have h1 := ((hf.hasFDerivAt.restrictScalars ℝ).comp θ hg.hasFDerivAt).hasDerivAt
    have h2 : ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ f') ∘SL
        ContinuousLinearMap.toSpanSingleton ℝ g') 1) = g' * f' := by
      simp
    rwa [h2] at h1
  rw [mul_comm]
  exact h

private lemma q36 {n : ℕ} (hn : 2 ≤ n) (M₀ : ℝ) (hM₀ : 2 ≤ M₀) :
    ∃ R1 : ℝ, 2 * M₀ ≤ R1 ∧ 8 * (4 * (M₀ - 2) + 1) ≤ R1 ∧
      2 * (4 * (M₀ - 2)) * (n : ℝ) * (2 : ℝ) ^ n ≤ 2 * R1 ∧
      ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → q14 n Q ≤ M₀ →
        (∀ z : ℂ, R1 ≤ ‖z‖ → ‖deriv (q17 n Q) z - 1‖ ≤ 1 / 2) ∧
        (∀ z : ℂ, R1 ≤ ‖z‖ → ‖q16 n Q z - 1‖ ≤ 1 / 2) := by
  have hpow_cont : ContinuousAt (fun w : ℂ => w ^ (-((1 : ℂ) - 1 / (n : ℂ)))) 1 :=
    ((hasDerivAt_id (1 : ℂ)).cpow_const (c := -((1 : ℂ) - 1 / (n : ℂ)))
      (q22 (by norm_num))).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hpow_cont (1 / 4) (by norm_num)
  set η : ℝ := min δ (1 / 8)
  have hη_pos : 0 < η := lt_min hδ_pos (by norm_num)
  set R1 : ℝ := max (max (2 * M₀) (8 * (4 * (M₀ - 2) + 1)))
    (max ((4 * (M₀ - 2)) * (n : ℝ) * (2 : ℝ) ^ n) ((M₀ - 2) / η + 2))
  refine ⟨R1,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    by have h := le_trans (le_max_left _ _) (le_max_right (max (2 * M₀) (8 * (4 * (M₀ - 2) + 1)))
        (max ((4 * (M₀ - 2)) * (n : ℝ) * (2 : ℝ) ^ n) ((M₀ - 2) / η + 2))); linarith,
    ?_⟩
  intro Q hQ hdQ hRQ
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  have hR1_ge_2M : 2 * M₀ ≤ R1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR1_ge_eta : (M₀ - 2) / η + 2 ≤ R1 :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hsub_lt : ∀ z : ℂ, R1 ≤ ‖z‖ → (q14 n Q - 2) / ‖z‖ < η := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hlt : (M₀ - 2) / η < ‖z‖ := by linarith
    have hmul : M₀ - 2 < η * ‖z‖ := by
      have := (div_lt_iff₀ hη_pos).mp hlt
      linarith
    have h1 : (q14 n Q - 2) / ‖z‖ ≤ (M₀ - 2) / ‖z‖ :=
      div_le_div_of_nonneg_right (by linarith) hz_pos.le
    have h2 : (M₀ - 2) / ‖z‖ < η := (div_lt_iff₀ hz_pos).mpr (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hzR0 : q14 n Q - 1 < ‖z‖ := by linarith
    have hq_lt : ‖q15 n Q z - 1‖ < η :=
      lt_of_le_of_lt (q20 (by omega) hQ hdQ hz1) (hsub_lt z hz)
    have hqd_lt : ‖q16 n Q z - 1‖ < η :=
      lt_of_le_of_lt (q21 hn hQ hdQ hz1) (hsub_lt z hz)
    have hf_lt : ‖(q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1‖ < 1 / 4 := by
      have h := hδ (by rw [dist_eq_norm]; exact lt_of_lt_of_le hq_lt (min_le_left _ _))
      simpa [dist_eq_norm, Complex.one_cpow] using h
    have hf_norm : ‖(q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))‖ ≤ 5 / 4 := by
      have htri := norm_sub_norm_le ((q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))) 1
      rw [norm_one] at htri
      linarith
    have hqd_le : ‖q16 n Q z - 1‖ ≤ 1 / 8 := (lt_of_lt_of_le hqd_lt (min_le_right _ _)).le
    rw [(q29 hn hQ hdQ hzR0).deriv]
    have hsplit : q16 n Q z * (q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1 =
        (q16 n Q z - 1) * (q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) +
        ((q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1) := by ring
    rw [hsplit]
    calc ‖(q16 n Q z - 1) * (q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) +
            ((q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1)‖
        ≤ ‖(q16 n Q z - 1) * (q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))‖ +
          ‖(q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1‖ := norm_add_le _ _
      _ = ‖q16 n Q z - 1‖ * ‖(q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))‖ +
          ‖(q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) - 1‖ := by rw [norm_mul]
      _ ≤ (1 / 8) * (5 / 4) + 1 / 4 := by
          have hmul : ‖q16 n Q z - 1‖ * ‖(q15 n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))‖ ≤
              (1 / 8) * (5 / 4) :=
            mul_le_mul hqd_le hf_norm (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ 1 / 2 := by norm_num
  · intro z hz
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hqd_lt : ‖q16 n Q z - 1‖ < η :=
      lt_of_le_of_lt (q21 hn hQ hdQ hz1) (hsub_lt z hz)
    exact le_trans (lt_of_lt_of_le hqd_lt (min_le_right _ _)).le (by norm_num)

private lemma q37 {z w : ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hzw : ‖z - w‖ ≤ C₀) (hz : ‖z‖ ≤ 2 * ‖w‖) :
    ∀ m : ℕ, ‖z ^ m - w ^ m‖ ≤ C₀ * (m : ℝ) * (2 * ‖w‖) ^ (m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
    have hsplit : z ^ (m + 1) - w ^ (m + 1) = (z - w) * z ^ m + w * (z ^ m - w ^ m) := by ring
    rw [hsplit]
    calc ‖(z - w) * z ^ m + w * (z ^ m - w ^ m)‖
        ≤ ‖(z - w) * z ^ m‖ + ‖w * (z ^ m - w ^ m)‖ := norm_add_le _ _
      _ = ‖z - w‖ * ‖z‖ ^ m + ‖w‖ * ‖z ^ m - w ^ m‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ C₀ * (2 * ‖w‖) ^ m + (2 * ‖w‖) * (C₀ * (m : ℝ) * (2 * ‖w‖) ^ (m - 1)) := by
          have h1 : ‖z - w‖ * ‖z‖ ^ m ≤ C₀ * (2 * ‖w‖) ^ m :=
            mul_le_mul hzw (pow_le_pow_left₀ (norm_nonneg _) hz m) (pow_nonneg (norm_nonneg _) _) hC₀
          have h2 : ‖w‖ * ‖z ^ m - w ^ m‖ ≤ (2 * ‖w‖) * (C₀ * (m : ℝ) * (2 * ‖w‖) ^ (m - 1)) :=
            mul_le_mul (by linarith) ih (norm_nonneg _) (by positivity)
          linarith
      _ ≤ C₀ * ((m + 1 : ℕ) : ℝ) * (2 * ‖w‖) ^ m := by
          cases m with
          | zero => simp
          | succ k =>
            have hpow : (2 * ‖w‖) * (2 * ‖w‖) ^ k = (2 * ‖w‖) ^ (k + 1) := by rw [pow_succ']
            have hrew : (2 * ‖w‖) * (C₀ * ((k + 1 : ℕ) : ℝ) * (2 * ‖w‖) ^ k) =
                C₀ * ((k + 1 : ℕ) : ℝ) * (2 * ‖w‖) ^ (k + 1) := by
              rw [← hpow]; ring
            rw [Nat.add_sub_cancel, hrew]
            push_cast
            linarith

private lemma q38 {n : ℕ} (hn : 2 ≤ n) {M₀ : ℝ} (hM₀ : 2 ≤ M₀)
    {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) (hRQ : q14 n Q ≤ M₀)
    {z w : ℂ} (hQeq : Q.eval z = w ^ n)
    (hzw : ‖z - w‖ ≤ 4 * (M₀ - 2)) (hw1 : 1 ≤ ‖w‖)
    (hz_le : ‖z‖ ≤ 2 * ‖w‖) (hz_ge : ‖w‖ / 2 ≤ ‖z‖)
    (hw_big : 2 * (4 * (M₀ - 2)) * (n : ℝ) * (2 : ℝ) ^ n ≤ ‖w‖)
    (hqd : ‖q16 n Q z - 1‖ ≤ 1 / 2) :
    ‖(n : ℂ) * w ^ (n - 1) / Q.derivative.eval z - 1‖ ≤
      (((n : ℝ) ^ 2 * ((2 / (n : ℝ)) * (M₀ * (4 * (M₀ - 2)) * (n : ℝ) + M₀) * (2 : ℝ) ^ (n - 2)) +
        M₀ * (4 * (M₀ - 2)) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * M₀) * (2 : ℝ) ^ (n - 2) *
        (2 : ℝ) ^ n / (n : ℝ)) / ‖w‖ ^ 2 := by
  set C₀ : ℝ := 4 * (M₀ - 2)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < ‖w‖ := by linarith
  have h2w_ge1 : 1 ≤ 2 * ‖w‖ := by linarith
  have hcoeff_le : ∀ k < n, ‖Q.coeff k‖ ≤ M₀ := by
    intro k hk
    have hmem : k ∈ Finset.range n := Finset.mem_range.mpr hk
    have hle : ‖Q.coeff k‖ ≤ ∑ j ∈ Finset.range n, ‖Q.coeff j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (Q.coeff j)) hmem
    rw [← q19 hQ hdQ] at hle
    linarith
  -- Step 1: Lower bound on ‖S_n‖ where S_m = ∑ j ∈ range m, z^j * w^(m-1-j)
  set Sn : ℂ := ∑ j ∈ Finset.range n, z ^ j * w ^ (n - 1 - j)
  have hSn_mul : Sn * (z - w) = z ^ n - w ^ n := geom_sum₂_mul z w n
  have hSn_sub_w : ‖Sn - (n : ℂ) * w ^ (n - 1)‖ ≤ (n : ℝ) / 2 * ‖w‖ ^ (n - 1) := by
    have heq : Sn - (n : ℂ) * w ^ (n - 1) =
        ∑ j ∈ Finset.range n, (z ^ j - w ^ j) * w ^ (n - 1 - j) := by
      dsimp [Sn]
      have hcard : (n : ℂ) * w ^ (n - 1) = ∑ j ∈ Finset.range n, w ^ j * w ^ (n - 1 - j) := by
        have hterm : ∀ j ∈ Finset.range n, w ^ j * w ^ (n - 1 - j) = w ^ (n - 1) := by
          intro j hj; rw [← pow_add]; congr 1
          have := Finset.mem_range.mp hj; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hcard, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hsum : ‖∑ j ∈ Finset.range n, (z ^ j - w ^ j) * w ^ (n - 1 - j)‖ ≤
        (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
      calc ‖∑ j ∈ Finset.range n, (z ^ j - w ^ j) * w ^ (n - 1 - j)‖
          ≤ ∑ j ∈ Finset.range n, ‖(z ^ j - w ^ j) * w ^ (n - 1 - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < n := Finset.mem_range.mp hj
            rw [norm_mul, norm_pow]
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · simp only [pow_zero, sub_self, norm_zero, zero_mul]; positivity
            · have h1 := q37 hC₀ hzw hz_le j
              have h2 : ‖w‖ ^ (n - 1 - j) ≤ (2 * ‖w‖) ^ (n - 1 - j) :=
                pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
              have h3 : (j : ℝ) ≤ n := by exact_mod_cast hj_lt.le
              have h4 : (2 * ‖w‖) ^ (j - 1) * (2 * ‖w‖) ^ (n - 1 - j) = (2 * ‖w‖) ^ (n - 2) := by
                rw [← pow_add]; congr 1; omega
              calc ‖z ^ j - w ^ j‖ * ‖w‖ ^ (n - 1 - j)
                  ≤ (C₀ * (j : ℝ) * (2 * ‖w‖) ^ (j - 1)) * (2 * ‖w‖) ^ (n - 1 - j) :=
                    mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
                _ = C₀ * (j : ℝ) * ((2 * ‖w‖) ^ (j - 1) * (2 * ‖w‖) ^ (n - 1 - j)) := by ring
                _ = C₀ * (j : ℝ) * (2 * ‖w‖) ^ (n - 2) := by rw [h4]
                _ ≤ C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by gcongr
        _ = (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2pow : (2 : ℝ) ^ (n - 2) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_split : ‖w‖ ^ (n - 1) = ‖w‖ ^ (n - 2) * ‖w‖ := by
      rw [← pow_succ]; congr 1; omega
    calc ‖∑ j ∈ Finset.range n, (z ^ j - w ^ j) * w ^ (n - 1 - j)‖
        ≤ (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := hsum
      _ = (C₀ * (n : ℝ) * (2 : ℝ) ^ (n - 2)) * (n : ℝ) * ‖w‖ ^ (n - 2) := by
          rw [mul_pow]; ring
      _ ≤ (‖w‖ / 2) * (n : ℝ) * ‖w‖ ^ (n - 2) := by
          have hle1 : C₀ * (n : ℝ) * (2 : ℝ) ^ (n - 2) ≤ ‖w‖ / 2 := by
            have : C₀ * (n : ℝ) * (2 : ℝ) ^ (n - 2) ≤ C₀ * (n : ℝ) * (2 : ℝ) ^ n := by gcongr
            linarith
          have hle2 : 0 ≤ (n : ℝ) * ‖w‖ ^ (n - 2) := by positivity
          nlinarith
      _ = (n : ℝ) / 2 * ‖w‖ ^ (n - 1) := by rw [hpow_split]; ring
  have hSn_ge : (n : ℝ) / 2 * ‖w‖ ^ (n - 1) ≤ ‖Sn‖ := by
    have htri := norm_sub_norm_le ((n : ℂ) * w ^ (n - 1)) Sn
    rw [norm_sub_rev, norm_mul, Complex.norm_natCast, norm_pow] at htri
    linarith
  -- Step 2: Bound ‖z - w + Q.coeff (n-1) / n‖ ≤ C1 / ‖w‖
  set C1 : ℝ := (2 / (n : ℝ)) * (M₀ * C₀ * (n : ℝ) + M₀) * (2 : ℝ) ^ (n - 2)
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hzw_a : ‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ ≤ C1 / ‖w‖ := by
    have heval : Q.eval z = z ^ n + Q.coeff (n - 1) * z ^ (n - 1) +
        ∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, hdQ, Finset.sum_range_succ, ← hdQ,
        hQ.coeff_natDegree, one_mul, hdQ, show n = (n - 1) + 1 by omega,
        Finset.sum_range_succ, Nat.add_sub_cancel]
      ring
    have hzn_sub : z ^ n - w ^ n = -Q.coeff (n - 1) * z ^ (n - 1) -
        ∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k := by
      linear_combination heval.symm.trans hQeq
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hSn_alg : Sn * (z - w + Q.coeff (n - 1) / (n : ℂ)) =
        (Q.coeff (n - 1) / (n : ℂ)) * (Sn - (n : ℂ) * z ^ (n - 1)) -
        ∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k := by
      have h1 : Sn * (z - w + Q.coeff (n - 1) / (n : ℂ)) =
          Sn * (z - w) + (Q.coeff (n - 1) / (n : ℂ)) * Sn := by ring
      rw [h1, hSn_mul, hzn_sub]
      field_simp [hnC]
      ring
    have hSn_sub_z : ‖Sn - (n : ℂ) * z ^ (n - 1)‖ ≤
        (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
      have heq : Sn - (n : ℂ) * z ^ (n - 1) =
          ∑ j ∈ Finset.range n, z ^ j * (w ^ (n - 1 - j) - z ^ (n - 1 - j)) := by
        dsimp [Sn]
        have hcard : (n : ℂ) * z ^ (n - 1) = ∑ j ∈ Finset.range n, z ^ j * z ^ (n - 1 - j) := by
          have hterm : ∀ j ∈ Finset.range n, z ^ j * z ^ (n - 1 - j) = z ^ (n - 1) := by
            intro j hj; rw [← pow_add]; congr 1
            have := Finset.mem_range.mp hj; omega
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hcard, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      calc ‖∑ j ∈ Finset.range n, z ^ j * (w ^ (n - 1 - j) - z ^ (n - 1 - j))‖
          ≤ ∑ j ∈ Finset.range n, ‖z ^ j * (w ^ (n - 1 - j) - z ^ (n - 1 - j))‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < n := Finset.mem_range.mp hj
            rw [norm_mul, norm_pow, norm_sub_rev]
            rcases Nat.eq_zero_or_pos (n - 1 - j) with h0 | hpos
            · rw [h0, pow_zero, pow_zero, sub_self, norm_zero, mul_zero]; positivity
            · have h1 := q37 hC₀ hzw hz_le (n - 1 - j)
              have h2 : ‖z‖ ^ j ≤ (2 * ‖w‖) ^ j := pow_le_pow_left₀ (norm_nonneg _) hz_le j
              have h3 : ((n - 1 - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - 1 - j ≤ n by omega)
              have h4 : (2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 1 - j - 1) = (2 * ‖w‖) ^ (n - 2) := by
                rw [← pow_add]; congr 1; omega
              calc ‖z‖ ^ j * ‖z ^ (n - 1 - j) - w ^ (n - 1 - j)‖
                  ≤ (2 * ‖w‖) ^ j * (C₀ * ((n - 1 - j : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 1 - j - 1)) :=
                    mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
                _ = C₀ * ((n - 1 - j : ℕ) : ℝ) * ((2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 1 - j - 1)) := by ring
                _ = C₀ * ((n - 1 - j : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 2) := by rw [h4]
                _ ≤ C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by gcongr
        _ = (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrem : ‖∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k‖ ≤ M₀ * (2 * ‖w‖) ^ (n - 2) := by
      calc ‖∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k‖
          ≤ ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖ * (2 * ‖w‖) ^ (n - 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < n - 1 := Finset.mem_range.mp hk
            rw [norm_mul, norm_pow]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖z‖ ^ k ≤ (2 * ‖w‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hz_le k
              _ ≤ (2 * ‖w‖) ^ (n - 2) := pow_le_pow_right₀ h2w_ge1 (by omega)
        _ = (∑ k ∈ Finset.range (n - 1), ‖Q.coeff k‖) * (2 * ‖w‖) ^ (n - 2) := by
            rw [Finset.sum_mul]
        _ ≤ M₀ * (2 * ‖w‖) ^ (n - 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : Finset.range (n - 1) ⊆ Finset.range n := Finset.range_mono (by omega)
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => norm_nonneg (Q.coeff k))
            rw [← q19 hQ hdQ] at hle
            linarith
    have hprod_le : ‖Sn‖ * ‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ ≤
        (M₀ * C₀ * (n : ℝ) + M₀) * (2 * ‖w‖) ^ (n - 2) := by
      rw [← norm_mul, hSn_alg]
      calc ‖(Q.coeff (n - 1) / (n : ℂ)) * (Sn - (n : ℂ) * z ^ (n - 1)) -
              ∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k‖
          ≤ ‖(Q.coeff (n - 1) / (n : ℂ)) * (Sn - (n : ℂ) * z ^ (n - 1))‖ +
            ‖∑ k ∈ Finset.range (n - 1), Q.coeff k * z ^ k‖ := norm_sub_le _ _
        _ ≤ (M₀ / (n : ℝ)) * ((n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2))) +
            M₀ * (2 * ‖w‖) ^ (n - 2) := by
            rw [norm_mul, norm_div, Complex.norm_natCast]
            have h1 : ‖Q.coeff (n - 1)‖ / (n : ℝ) ≤ M₀ / (n : ℝ) :=
              div_le_div_of_nonneg_right (hcoeff_le (n - 1) (by omega)) hn_pos.le
            have h2 := mul_le_mul h1 hSn_sub_z (norm_nonneg _) (by positivity)
            linarith
        _ = (M₀ * C₀ * (n : ℝ) + M₀) * (2 * ‖w‖) ^ (n - 2) := by
            field_simp [hn_pos.ne']
    have hmul_le : ((n : ℝ) / 2 * ‖w‖ ^ (n - 1)) * ‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ ≤
        (M₀ * C₀ * (n : ℝ) + M₀) * (2 * ‖w‖) ^ (n - 2) :=
      le_trans (mul_le_mul_of_nonneg_right hSn_ge (norm_nonneg _)) hprod_le
    rw [le_div_iff₀ hw_pos]
    have hpow_split : ‖w‖ ^ (n - 1) = ‖w‖ ^ (n - 2) * ‖w‖ := by
      rw [← pow_succ]; congr 1; omega
    have hden_pos : 0 < (n : ℝ) / 2 * ‖w‖ ^ (n - 2) := by positivity
    rw [hpow_split] at hmul_le
    have hmul_le' : ((n : ℝ) / 2 * ‖w‖ ^ (n - 2)) * (‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ * ‖w‖) ≤
        ((n : ℝ) / 2 * ‖w‖ ^ (n - 2)) * C1 := by
      have hrhs : ((n : ℝ) / 2 * ‖w‖ ^ (n - 2)) * C1 =
          (M₀ * C₀ * (n : ℝ) + M₀) * (2 * ‖w‖) ^ (n - 2) := by
        dsimp [C1]; rw [mul_pow]; field_simp [hn_pos.ne']
      rw [hrhs]
      linarith
    exact le_of_mul_le_mul_left hmul_le' hden_pos
  -- Step 3: Bound ‖Q'(z) - n * w^(n-1)‖ * ‖w‖ ≤ C2 * ‖w‖^(n-2)
  set S' : ℂ := ∑ j ∈ Finset.range (n - 1), z ^ j * w ^ (n - 2 - j)
  have hS'_mul : S' * (z - w) = z ^ (n - 1) - w ^ (n - 1) := by
    have h := geom_sum₂_mul z w (n - 1)
    have hS'_eq : S' = ∑ i ∈ Finset.range (n - 1), z ^ i * w ^ (n - 1 - 1 - i) := by
      dsimp [S']
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
    rw [hS'_eq]
    exact h
  have hS'_norm : ‖S'‖ ≤ (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
    calc ‖S'‖ ≤ ∑ j ∈ Finset.range (n - 1), ‖z ^ j * w ^ (n - 2 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (n - 1), (2 * ‖w‖) ^ (n - 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < n - 1 := Finset.mem_range.mp hj
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖z‖ ^ j * ‖w‖ ^ (n - 2 - j)
              ≤ (2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 2 - j) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_le j)
                  (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (pow_nonneg (norm_nonneg _) _)
                  (by positivity)
            _ = (2 * ‖w‖) ^ (n - 2) := by rw [← pow_add]; congr 1; omega
      _ = ((n - 1 : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
          have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          gcongr
  have hQ'_expand : Q.derivative.eval z - (n : ℂ) * w ^ (n - 1) =
      (n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ)) +
      Q.coeff (n - 1) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S') +
      ∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k := by
    have hdeg_d : Q.derivative.natDegree ≤ n - 1 := by
      calc Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le _
        _ = n - 1 := by rw [hdQ]
    have h1 : Q.derivative.eval z =
        (n : ℂ) * z ^ (n - 1) +
        ∑ k ∈ Finset.range (n - 1), Q.coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_d),
        Finset.sum_range_succ, add_comm]
      congr 1
      · rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega, ← hdQ,
          hQ.coeff_natDegree, one_mul]
        have hcast : ((Q.natDegree - 1 : ℕ) : ℂ) + 1 = (Q.natDegree : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ Q.natDegree)
        rw [hcast]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
    have h2 : ∑ k ∈ Finset.range (n - 1), Q.coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k =
        ((n - 1 : ℕ) : ℂ) * Q.coeff (n - 1) * z ^ (n - 2) +
        ∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k := by
      rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ, add_comm]
      congr 1
      · rw [show n - 2 + 1 = n - 1 by omega]; ring
      · refine Finset.sum_congr rfl fun k _ => by ring
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h1, h2]
    have h3 : (n : ℂ) * z ^ (n - 1) - (n : ℂ) * w ^ (n - 1) = (n : ℂ) * (S' * (z - w)) := by
      rw [hS'_mul]; ring
    have h4 : (n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ)) =
        (n : ℂ) * (S' * (z - w)) + Q.coeff (n - 1) * S' := by
      field_simp [hnC]
    linear_combination h3 + h4.symm
  have hpiece1 : ‖(n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ))‖ * ‖w‖ ≤
      (n : ℝ) ^ 2 * C1 * (2 * ‖w‖) ^ (n - 2) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖S'‖ * ‖z - w + Q.coeff (n - 1) / (n : ℂ)‖ * ‖w‖
        ≤ (n : ℝ) * ((n : ℝ) * (2 * ‖w‖) ^ (n - 2)) * (C1 / ‖w‖) * ‖w‖ := by
          have h1 := mul_le_mul_of_nonneg_left hS'_norm hn_pos.le
          have h2 := mul_le_mul h1 hzw_a (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 hw_pos.le
      _ = (n : ℝ) ^ 2 * C1 * (2 * ‖w‖) ^ (n - 2) := by
          field_simp [hw_pos.ne']
  have hpiece2 : ‖Q.coeff (n - 1) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S')‖ * ‖w‖ ≤
      M₀ * C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) := by
    have hdiff : ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S' =
        ∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j)) := by
      dsimp [S']
      have hcard : ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) =
          ∑ j ∈ Finset.range (n - 1), z ^ j * z ^ (n - 2 - j) := by
        have hterm : ∀ j ∈ Finset.range (n - 1), z ^ j * z ^ (n - 2 - j) = z ^ (n - 2) := by
          intro j hj; rw [← pow_add]; congr 1
          have := Finset.mem_range.mp hj; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hcard, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [norm_mul, hdiff]
    have hsum : ‖∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖ ≤
        C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) := by
      calc ‖∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖
          ≤ (∑ j ∈ Finset.range (n - 1), ‖z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw_pos.le
        _ = ∑ j ∈ Finset.range (n - 1), ‖z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖ := by
            rw [Finset.sum_mul]
        _ ≤ ∑ _j ∈ Finset.range (n - 1), C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < n - 1 := Finset.mem_range.mp hj
            rw [norm_mul, norm_pow]
            rcases Nat.eq_zero_or_pos (n - 2 - j) with h0 | hpos
            · rw [h0, pow_zero, pow_zero, sub_self, norm_zero, mul_zero, zero_mul]; positivity
            · have h1 := q37 hC₀ hzw hz_le (n - 2 - j)
              have h2 : ‖z‖ ^ j ≤ (2 * ‖w‖) ^ j := pow_le_pow_left₀ (norm_nonneg _) hz_le j
              have h3 : ((n - 2 - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - 2 - j ≤ n by omega)
              have h4 : (2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 2 - j - 1) * (2 * ‖w‖) = (2 * ‖w‖) ^ (n - 2) := by
                rw [← pow_add, ← pow_succ]; congr 1; omega
              calc ‖z‖ ^ j * ‖z ^ (n - 2 - j) - w ^ (n - 2 - j)‖ * ‖w‖
                  ≤ (2 * ‖w‖) ^ j * (C₀ * ((n - 2 - j : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 2 - j - 1)) * (2 * ‖w‖) := by
                    have hm1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
                    exact mul_le_mul hm1 (by linarith) hw_pos.le (by positivity)
                _ = C₀ * ((n - 2 - j : ℕ) : ℝ) * ((2 * ‖w‖) ^ j * (2 * ‖w‖) ^ (n - 2 - j - 1) * (2 * ‖w‖)) := by ring
                _ = C₀ * ((n - 2 - j : ℕ) : ℝ) * (2 * ‖w‖) ^ (n - 2) := by rw [h4]
                _ ≤ C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2) := by gcongr
        _ = ((n - 1 : ℕ) : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (C₀ * (n : ℝ) * (2 * ‖w‖) ^ (n - 2)) := by
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            gcongr
        _ = C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) := by ring
    calc ‖Q.coeff (n - 1)‖ *
          ‖∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖
        = ‖Q.coeff (n - 1)‖ *
          (‖∑ j ∈ Finset.range (n - 1), z ^ j * (z ^ (n - 2 - j) - w ^ (n - 2 - j))‖ * ‖w‖) := by ring
      _ ≤ M₀ * (C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2)) :=
          mul_le_mul (hcoeff_le (n - 1) (by omega)) hsum (by positivity) (by linarith)
      _ = M₀ * C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) := by ring
  have hpiece3 : ‖∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ * ‖w‖ ≤
      (n : ℝ) ^ 2 * M₀ * (2 * ‖w‖) ^ (n - 2) := by
    calc ‖∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ * ‖w‖
        ≤ (∑ k ∈ Finset.range (n - 2), ‖((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw_pos.le
      _ = ∑ k ∈ Finset.range (n - 2), ‖((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ * ‖w‖ := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _k ∈ Finset.range (n - 2), (n : ℝ) * M₀ * (2 * ‖w‖) ^ (n - 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < n - 2 := Finset.mem_range.mp hk
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
          have h2 : ‖Q.coeff (k + 1)‖ ≤ M₀ := hcoeff_le (k + 1) (by omega)
          have h3 : ‖z‖ ^ k * ‖w‖ ≤ (2 * ‖w‖) ^ (n - 2) := by
            calc ‖z‖ ^ k * ‖w‖ ≤ (2 * ‖w‖) ^ k * (2 * ‖w‖) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_le k) (by linarith) hw_pos.le (by positivity)
              _ = (2 * ‖w‖) ^ (k + 1) := by rw [pow_succ]
              _ ≤ (2 * ‖w‖) ^ (n - 2) := pow_le_pow_right₀ h2w_ge1 (by omega)
          have hm1 : ((k + 1 : ℕ) : ℝ) * ‖Q.coeff (k + 1)‖ ≤ (n : ℝ) * M₀ :=
            mul_le_mul h1 h2 (norm_nonneg _) hn_pos.le
          calc ((k + 1 : ℕ) : ℝ) * ‖Q.coeff (k + 1)‖ * ‖z‖ ^ k * ‖w‖
              = (((k + 1 : ℕ) : ℝ) * ‖Q.coeff (k + 1)‖) * (‖z‖ ^ k * ‖w‖) := by ring
            _ ≤ ((n : ℝ) * M₀) * (2 * ‖w‖) ^ (n - 2) :=
                mul_le_mul hm1 h3 (by positivity) (by positivity)
            _ = (n : ℝ) * M₀ * (2 * ‖w‖) ^ (n - 2) := by ring
      _ = ((n - 2 : ℕ) : ℝ) * ((n : ℝ) * M₀ * (2 * ‖w‖) ^ (n - 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((n : ℝ) * M₀ * (2 * ‖w‖) ^ (n - 2)) := by
          have : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
          gcongr
      _ = (n : ℝ) ^ 2 * M₀ * (2 * ‖w‖) ^ (n - 2) := by ring
  set C2 : ℝ := ((n : ℝ) ^ 2 * C1 + M₀ * C₀ * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * M₀) * (2 : ℝ) ^ (n - 2)
  have hQ'_diff : ‖Q.derivative.eval z - (n : ℂ) * w ^ (n - 1)‖ * ‖w‖ ≤ C2 * ‖w‖ ^ (n - 2) := by
    rw [hQ'_expand]
    have htri : ‖(n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ)) +
          Q.coeff (n - 1) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S') +
          ∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ ≤
        ‖(n : ℂ) * S' * (z - w + Q.coeff (n - 1) / (n : ℂ))‖ +
        ‖Q.coeff (n - 1) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2) - S')‖ +
        ‖∑ k ∈ Finset.range (n - 2), ((k + 1 : ℕ) : ℂ) * Q.coeff (k + 1) * z ^ k‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    have hmul := mul_le_mul_of_nonneg_right htri hw_pos.le
    have hrhs : C2 * ‖w‖ ^ (n - 2) =
        (n : ℝ) ^ 2 * C1 * (2 * ‖w‖) ^ (n - 2) +
        M₀ * C₀ * (n : ℝ) ^ 2 * (2 * ‖w‖) ^ (n - 2) +
        (n : ℝ) ^ 2 * M₀ * (2 * ‖w‖) ^ (n - 2) := by
      dsimp [C2]; rw [mul_pow]; ring
    rw [hrhs]
    linarith
  -- Step 4: Lower bound on ‖Q'(z)‖ and conclude
  have hQ'_ge : (n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1) ≤ ‖Q.derivative.eval z‖ := by
    have h1 : (1 / 2 : ℝ) ≤ ‖q16 n Q z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (q16 n Q z)
      rw [norm_one, norm_sub_rev] at htri
      linarith
    unfold q16 at h1
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow] at h1
    have hden_pos : 0 < (n : ℝ) * ‖z‖ ^ (n - 1) := by
      have hz_pos : 0 < ‖z‖ := by linarith
      positivity
    have h2 : (1 / 2 : ℝ) * ((n : ℝ) * ‖z‖ ^ (n - 1)) ≤ ‖Q.derivative.eval z‖ :=
      (le_div_iff₀ hden_pos).mp h1
    have h3 : (‖w‖ / 2) ^ (n - 1) ≤ ‖z‖ ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hz_ge (n - 1)
    have h4 : (n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1) = (1 / 2 : ℝ) * ((n : ℝ) * (‖w‖ / 2) ^ (n - 1)) := by
      rw [div_pow, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by rw [← pow_succ']; congr 1; omega]
      ring
    rw [h4]
    nlinarith
  have hQ'_ne : Q.derivative.eval z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hQ'_ge
    have : 0 < (n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1) := by positivity
    linarith
  have hratio : (n : ℂ) * w ^ (n - 1) / Q.derivative.eval z - 1 =
      -(Q.derivative.eval z - (n : ℂ) * w ^ (n - 1)) / Q.derivative.eval z := by
    field_simp [hQ'_ne]; ring
  rw [hratio, norm_div, norm_neg]
  have hnum_le : ‖Q.derivative.eval z - (n : ℂ) * w ^ (n - 1)‖ ≤ C2 * ‖w‖ ^ (n - 2) / ‖w‖ :=
    (le_div_iff₀ hw_pos).mpr hQ'_diff
  have hden_pos : 0 < (n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1) := by positivity
  calc ‖Q.derivative.eval z - (n : ℂ) * w ^ (n - 1)‖ / ‖Q.derivative.eval z‖
      ≤ (C2 * ‖w‖ ^ (n - 2) / ‖w‖) / ((n : ℝ) / (2 : ℝ) ^ n * ‖w‖ ^ (n - 1)) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hQ'_ge
    _ = (C2 * (2 : ℝ) ^ n / (n : ℝ)) / ‖w‖ ^ 2 := by
        have hpow_split : ‖w‖ ^ (n - 1) = ‖w‖ ^ (n - 2) * ‖w‖ := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow_split]
        field_simp [hn_pos.ne', hw_pos.ne', (pow_pos hw_pos (n - 2)).ne',
          (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
    _ = (((n : ℝ) ^ 2 * ((2 / (n : ℝ)) * (M₀ * (4 * (M₀ - 2)) * (n : ℝ) + M₀) * (2 : ℝ) ^ (n - 2)) +
          M₀ * (4 * (M₀ - 2)) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * M₀) * (2 : ℝ) ^ (n - 2) *
          (2 : ℝ) ^ n / (n : ℝ)) / ‖w‖ ^ 2 := by
        dsimp [C2, C1, C₀]

private lemma q39 {n : ℕ} (hn : 2 ≤ n) (M₀ : ℝ) (hM₀ : 2 ≤ M₀) :
    ∃ (R1 C_der : ℝ), 2 * M₀ ≤ R1 ∧ 0 ≤ C_der ∧
      ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → q14 n Q ≤ M₀ →
        ∃ Φ : ℂ → ℂ,
          (∀ w : ℂ, 2 * R1 ≤ ‖w‖ → Q.eval (Φ w) = w ^ n) ∧
          (∀ w : ℂ, 2 * R1 ≤ ‖w‖ → q17 n Q (Φ w) = w) ∧
          (∀ z : ℂ, 3 * R1 ≤ ‖z‖ → Φ (q17 n Q z) = z) ∧
          (∀ w : ℂ, 2 * R1 < ‖w‖ →
            HasDerivAt Φ ((n : ℂ) * w ^ (n - 1) / Q.derivative.eval (Φ w)) w) ∧
          (∀ w : ℂ, 2 * R1 < ‖w‖ → Q.derivative.eval (Φ w) ≠ 0) ∧
          (∀ w : ℂ, 2 * R1 < ‖w‖ →
            ‖(n : ℂ) * w ^ (n - 1) / Q.derivative.eval (Φ w) - 1‖ ≤ C_der / ‖w‖ ^ 2) := by
  obtain ⟨R1, hR1_a, hR1_b, hR1_c, hR1_all⟩ := q36 hn M₀ hM₀
  set C_der : ℝ :=
    ((n : ℝ) ^ 2 * ((2 / (n : ℝ)) * (M₀ * (4 * (M₀ - 2)) * (n : ℝ) + M₀) * (2 : ℝ) ^ (n - 2)) +
      M₀ * (4 * (M₀ - 2)) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * M₀) * (2 : ℝ) ^ (n - 2) *
      (2 : ℝ) ^ n / (n : ℝ)
  have hC_der : 0 ≤ C_der := by
    dsimp [C_der]
    have hM2 : 0 ≤ M₀ - 2 := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨R1, C_der, hR1_a, hC_der, ?_⟩
  intro Q hQ hdQ hRQ
  have hR0 : 2 ≤ q14 n Q := q18 hQ hdQ
  obtain ⟨hR1_d, hR1_qd⟩ := hR1_all Q hQ hdQ hRQ
  let Φ : ℂ → ℂ := fun w =>
    if hw : 2 * R1 ≤ ‖w‖ then
      (q33 hn hQ hdQ (by linarith) (by linarith) hR1_d hw).choose
    else 0
  have hΦ_spec : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ →
      Φ w ∈ closedBall w (R1 / 2) ∧ q17 n Q (Φ w) = w := by
    intro w hw; simp only [Φ, dif_pos hw]
    exact (q33 hn hQ hdQ (by linarith) (by linarith) hR1_d hw).choose_spec.1
  have hΦ_tight : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ → ‖Φ w - w‖ ≤ 4 * (M₀ - 2) := by
    intro w hw
    have hspec := hΦ_spec w hw
    have hge : 2 * q14 n Q ≤ ‖Φ w‖ := by
      have h1 := norm_sub_norm_le w (Φ w); rw [norm_sub_rev] at h1
      have h2 : ‖Φ w - w‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hspec.1
      linarith
    have h3 : ‖q17 n Q (Φ w) - Φ w‖ ≤ 4 * (q14 n Q - 2) := q30 hn hQ hdQ hge
    rw [hspec.2, norm_sub_rev] at h3
    linarith
  have hΦ_ge_R1 : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ → R1 ≤ ‖Φ w‖ := by
    intro w hw
    have h1 := norm_sub_norm_le w (Φ w); rw [norm_sub_rev] at h1
    have h2 : ‖Φ w - w‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using (hΦ_spec w hw).1
    linarith
  have hΦ_Q : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ → Q.eval (Φ w) = w ^ n := by
    intro w hw
    have hge : q14 n Q - 1 < ‖Φ w‖ := by linarith [hΦ_ge_R1 w hw]
    rw [← q25 (by omega) hQ hdQ hge, (hΦ_spec w hw).2]
  have hΦ_left : ∀ z : ℂ, 3 * R1 ≤ ‖z‖ → Φ (q17 n Q z) = z := by
    intro z hz
    have hpsi_diff : ‖q17 n Q z - z‖ ≤ 4 * (q14 n Q - 2) := q30 hn hQ hdQ (by linarith)
    have hpsi_ge : 2 * R1 ≤ ‖q17 n Q z‖ := by
      have h1 := norm_sub_norm_le z (q17 n Q z); rw [norm_sub_rev] at h1
      linarith
    have hz_in : z ∈ closedBall (q17 n Q z) (R1 / 2) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith
    have huniq := (q33 hn hQ hdQ (by linarith) (by linarith) hR1_d hpsi_ge).choose_spec.2
    exact (huniq (Φ (q17 n Q z)) (hΦ_spec (q17 n Q z) hpsi_ge)).trans (huniq z ⟨hz_in, rfl⟩).symm
  have hQ'_ne : ∀ w : ℂ, 2 * R1 < ‖w‖ → Q.derivative.eval (Φ w) ≠ 0 := by
    intro w hw
    have hqd := hR1_qd (Φ w) (hΦ_ge_R1 w hw.le)
    intro h0
    have hqn0 : q16 n Q (Φ w) = 0 := by unfold q16; rw [h0, zero_div]
    rw [hqn0, zero_sub, norm_neg, norm_one] at hqd
    linarith
  have hΦ_deriv : ∀ w : ℂ, 2 * R1 < ‖w‖ →
      HasDerivAt Φ ((n : ℂ) * w ^ (n - 1) / Q.derivative.eval (Φ w)) w := by
    intro w₀ hw₀
    have hcont : ContinuousAt Φ w₀ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (min (‖w₀‖ - 2 * R1) (R1 / 4)) (ε / 2),
        lt_min (lt_min (by linarith) (by linarith)) (by linarith), ?_⟩
      intro w hw
      rw [dist_eq_norm] at hw ⊢
      have hw_ge : 2 * R1 ≤ ‖w‖ := by
        have h1 := norm_sub_norm_le w₀ w; rw [norm_sub_rev] at h1
        have h2 : ‖w - w₀‖ < ‖w₀‖ - 2 * R1 := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _))
        linarith
      have hz_in : Φ w ∈ closedBall w₀ (R1 / 2) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hΦ_tight w hw_ge
        have h2 : ‖w - w₀‖ < R1 / 4 := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
        calc ‖Φ w - w₀‖ = ‖(Φ w - w) + (w - w₀)‖ := by ring_nf
          _ ≤ ‖Φ w - w‖ + ‖w - w₀‖ := norm_add_le _ _
          _ ≤ R1 / 4 + R1 / 4 := by linarith
          _ = R1 / 2 := by ring
      have hlip : ‖(Φ w - q17 n Q (Φ w)) - (Φ w₀ - q17 n Q (Φ w₀))‖ ≤
          (1 / 2 : ℝ) * ‖Φ w - Φ w₀‖ := by
        exact (convex_closedBall w₀ (R1 / 2)).norm_image_sub_le_of_norm_deriv_le
          (f := fun z => z - q17 n Q z) (C := 1 / 2)
          (fun z hz => by
            have hz_ge : R1 ≤ ‖z‖ := by
              have h1 := norm_sub_norm_le w₀ z; rw [norm_sub_rev] at h1
              have h2 : ‖z - w₀‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
              linarith
            exact differentiableAt_id.sub (q28 (by omega) hQ hdQ (by linarith)))
          (fun z hz => by
            have hz_ge : R1 ≤ ‖z‖ := by
              have h1 := norm_sub_norm_le w₀ z; rw [norm_sub_rev] at h1
              have h2 : ‖z - w₀‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
              linarith
            have hd : HasDerivAt (fun z => z - q17 n Q z) (1 - deriv (q17 n Q) z) z :=
              (hasDerivAt_id z).sub (q28 (by omega) hQ hdQ (by linarith)).hasDerivAt
            rw [hd.deriv, norm_sub_rev]
            exact hR1_d z hz_ge)
          (hΦ_spec w₀ hw₀.le).1 hz_in
      rw [(hΦ_spec w hw_ge).2, (hΦ_spec w₀ hw₀.le).2] at hlip
      have htri : ‖Φ w - Φ w₀‖ - ‖w - w₀‖ ≤ ‖(Φ w - w) - (Φ w₀ - w₀)‖ := by
        have h := norm_sub_norm_le (Φ w - Φ w₀) (w - w₀)
        have heq : (Φ w - Φ w₀) - (w - w₀) = (Φ w - w) - (Φ w₀ - w₀) := by ring
        rwa [heq] at h
      have hw_eps : ‖w - w₀‖ < ε / 2 := lt_of_lt_of_le hw (min_le_right _ _)
      linarith
    have hev : ∀ᶠ w in 𝓝 w₀, Q.eval (Φ w) = w ^ n := by
      have hopen : IsOpen {w : ℂ | 2 * R1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hw₀] with w hw
      exact hΦ_Q w hw.le
    exact q34 hn
      (by intro h0; rw [h0, norm_zero] at hw₀; linarith) hcont hev (hQ'_ne w₀ hw₀)
  refine ⟨Φ, hΦ_Q, fun w hw => (hΦ_spec w hw).2, hΦ_left, hΦ_deriv, hQ'_ne, ?_⟩
  intro w hw
  have htight := hΦ_tight w hw.le
  have hz_le : ‖Φ w‖ ≤ 2 * ‖w‖ := by
    have htri := norm_sub_norm_le (Φ w) w
    linarith
  have hz_ge : ‖w‖ / 2 ≤ ‖Φ w‖ := by
    have htri := norm_sub_norm_le w (Φ w); rw [norm_sub_rev] at htri
    linarith
  exact q38 hn hM₀ hQ hdQ hRQ (hΦ_Q w hw.le) htight (by linarith)
    hz_le hz_ge (by linarith) (hR1_qd (Φ w) (hΦ_ge_R1 w hw.le))

/- ### Section 4: Circle-tail parametrization and uniform 1D integral bound -/

private def q40 (T R : ℝ) : ℝ :=
  2 * Real.arccos (R / (2 * T))

private def q41 (n : ℕ) (T : ℝ) (k : Fin n) (θ : ℝ) : ℂ :=
  (((2 * T * Real.cos (θ / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((θ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ))

private def q42 (n : ℕ) (T : ℝ) (k : Fin n) (θ : ℝ) : ℂ :=
  (T : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) /
    ((n : ℂ) * (q41 n T k θ) ^ (n - 1))

private lemma q43 {T R : ℝ} (hR : 0 < R) (hRT : R < 2 * T) :
    0 < q40 T R := by
  have hT : 0 < T := by linarith
  have hlt : R / (2 * T) < 1 := (div_lt_one (by positivity)).mpr hRT
  have harc : 0 < Real.arccos (R / (2 * T)) := Real.arccos_pos.mpr hlt
  unfold q40; linarith

private lemma q44 {T R : ℝ} (hR : 0 < R) (hRT : R < 2 * T) :
    q40 T R < Real.pi := by
  have hT : 0 < T := by linarith
  have hpos : 0 < R / (2 * T) := div_pos hR (by positivity)
  have hle1 : R / (2 * T) ≤ 1 := ((div_lt_one (by positivity)).mpr hRT).le
  have hlt : Real.arccos (R / (2 * T)) < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hpos hle1
  unfold q40; linarith

private lemma q45 {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (hθ : θ ∈ Ioo (-q40 T R) (q40 T R)) :
    R < 2 * T * Real.cos (θ / 2) := by
  have hT : 0 < T := by linarith
  have hα_lt : q40 T R < Real.pi := q44 hR hRT
  have habs : |θ| < q40 T R := abs_lt.mpr hθ
  have hhalf_lt : |θ| / 2 < Real.arccos (R / (2 * T)) := by
    unfold q40 at habs; linarith
  have harc_le : Real.arccos (R / (2 * T)) ≤ Real.pi := Real.arccos_le_pi _
  have hcos_lt : Real.cos (Real.arccos (R / (2 * T))) < Real.cos (|θ| / 2) :=
    Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by positivity, by linarith⟩)
      (Set.mem_Icc.mpr ⟨Real.arccos_nonneg _, harc_le⟩) hhalf_lt
  have hcos_arc : Real.cos (Real.arccos (R / (2 * T))) = R / (2 * T) :=
    Real.cos_arccos (by linarith [div_pos hR (show 0 < 2 * T by positivity)])
      ((div_lt_one (by positivity)).mpr hRT).le
  have hcos_abs : Real.cos (|θ| / 2) = Real.cos (θ / 2) := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_div, Real.cos_neg]
  rw [hcos_arc, hcos_abs] at hcos_lt
  have hmul := mul_lt_mul_of_pos_left hcos_lt (show 0 < 2 * T by positivity)
  rwa [mul_div_cancel₀ R (by positivity : (2 * T) ≠ 0)] at hmul

private lemma q46 {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (hθ : θ ∈ Icc (-q40 T R) (q40 T R)) :
    R ≤ 2 * T * Real.cos (θ / 2) := by
  have hT : 0 < T := by linarith
  have habs : |θ| ≤ q40 T R := abs_le.mpr hθ
  have hhalf_le : |θ| / 2 ≤ Real.arccos (R / (2 * T)) := by
    unfold q40 at habs; linarith
  have harc_le : Real.arccos (R / (2 * T)) ≤ Real.pi := Real.arccos_le_pi _
  have hcos_le : Real.cos (Real.arccos (R / (2 * T))) ≤ Real.cos (|θ| / 2) :=
    Real.strictAntiOn_cos.antitoneOn (Set.mem_Icc.mpr ⟨by positivity, by linarith⟩)
      (Set.mem_Icc.mpr ⟨Real.arccos_nonneg _, harc_le⟩) hhalf_le
  have hcos_arc : Real.cos (Real.arccos (R / (2 * T))) = R / (2 * T) :=
    Real.cos_arccos (by linarith [div_pos hR (show 0 < 2 * T by positivity)])
      ((div_lt_one (by positivity)).mpr hRT).le
  have hcos_abs : Real.cos (|θ| / 2) = Real.cos (θ / 2) := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_div, Real.cos_neg]
  rw [hcos_arc, hcos_abs] at hcos_le
  have hmul := mul_le_mul_of_nonneg_left hcos_le (show 0 ≤ 2 * T by positivity)
  rwa [mul_div_cancel₀ R (by positivity : (2 * T) ≠ 0)] at hmul

private lemma q47 {θ : ℝ} :
    ((2 * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      1 + Complex.exp ((θ : ℂ) * Complex.I) := by
  have hcos : ((Real.cos (θ / 2) : ℝ) : ℂ) =
      (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hcos]
  have h1 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by ring_nf
  rw [h1]
  have h2 : (2 : ℂ) * ((Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) / 2) *
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    ring
  rw [h2, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h3 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
    push_cast; ring
  rw [h3, add_comm]

private lemma q48 {n : ℕ} (hn : 2 ≤ n) {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-q40 T R) (q40 T R)) :
    (q41 n T k θ) ^ n = (T : ℂ) * (1 + Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hpos : 0 < 2 * T * Real.cos (θ / 2) := lt_trans hR (q45 hR hRT hθ)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold q41
  rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel hn_ne, Real.rpow_one, ← Complex.exp_nat_mul]
  have hexp : (n : ℂ) * (Complex.I * (((θ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ)) =
      Complex.I * ((θ / 2 : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hnC_ne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hcast : ((2 * T * Real.cos (θ / 2) : ℝ) : ℂ) =
      (T : ℂ) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, mul_assoc, q47]

private lemma q49 {n : ℕ} {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-q40 T R) (q40 T R)) :
    ‖q41 n T k θ‖ = (2 * T * Real.cos (θ / 2)) ^ (1 / (n : ℝ)) := by
  have hpos : 0 < 2 * T * Real.cos (θ / 2) := lt_trans hR (q45 hR hRT hθ)
  unfold q41
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hmul : Complex.I * (((θ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ) =
      (((θ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hmul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma q50 {n : ℕ} {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-q40 T R) (q40 T R)) :
    q41 n T k θ ≠ 0 := by
  have hpos : 0 < 2 * T * Real.cos (θ / 2) := lt_trans hR (q45 hR hRT hθ)
  intro h0
  have h := q49 hR hRT k hθ
  rw [h0, norm_zero] at h
  linarith [Real.rpow_pos_of_pos hpos (1 / (n : ℝ))]

private lemma q51 {n : ℕ} {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-q40 T R) (q40 T R)) :
    DifferentiableAt ℝ (q41 n T k) θ := by
  have hpos : 0 < 2 * T * Real.cos (θ / 2) := lt_trans hR (q45 hR hRT hθ)
  unfold q41
  have h1 : DifferentiableAt ℝ (fun t : ℝ => (2 * T * Real.cos (t / 2)) ^ (1 / (n : ℝ))) θ := by
    refine DifferentiableAt.rpow_const ?_ (Or.inl hpos.ne')
    exact ((Real.differentiableAt_cos.comp θ (differentiableAt_id.div_const 2)).const_mul (2 * T))
  have h2 : DifferentiableAt ℝ (fun t : ℝ => (((2 * T * Real.cos (t / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ)) θ :=
    Complex.ofRealCLM.differentiableAt.comp θ h1
  have h3 : DifferentiableAt ℝ
      (fun t : ℝ => Complex.exp (Complex.I * (((t + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ))) θ := by
    refine Complex.differentiable_exp.differentiableAt.comp θ ?_
    have hlin : DifferentiableAt ℝ (fun t : ℝ => (t + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ))) θ :=
      (differentiableAt_id.add_const _).div_const _
    exact (Complex.ofRealCLM.differentiableAt.comp θ hlin).const_mul Complex.I
  exact h2.mul h3

private lemma q52 {n : ℕ} (hn : 2 ≤ n) {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) (hθ : θ ∈ Ioo (-q40 T R) (q40 T R)) :
    HasDerivAt (q41 n T k) (q42 n T k θ) θ := by
  have hdiff := q51 hR hRT k hθ
  have hd_pow : HasDerivAt (fun t : ℝ => (q41 n T k t) ^ n)
      ((n : ℂ) * (q41 n T k θ) ^ (n - 1) * deriv (q41 n T k) θ) θ :=
    q35 (hasDerivAt_pow n (q41 n T k θ)) hdiff.hasDerivAt
  have hd_rhs : HasDerivAt (fun t : ℝ => (T : ℂ) * (1 + Complex.exp ((t : ℂ) * Complex.I)))
      ((T : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
      q35 (Complex.hasDerivAt_exp _) h1
    have h3 : HasDerivAt (fun t : ℝ => (T : ℂ) * (1 + Complex.exp ((t : ℂ) * Complex.I)))
        ((T : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ :=
      (h2.const_add (1 : ℂ)).const_mul (T : ℂ)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h3
  have hev : (fun t : ℝ => (q41 n T k t) ^ n) =ᶠ[𝓝 θ]
      (fun t : ℝ => (T : ℂ) * (1 + Complex.exp ((t : ℂ) * Complex.I))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact q48 hn hR hRT k ht
  have heq : (n : ℂ) * (q41 n T k θ) ^ (n - 1) * deriv (q41 n T k) θ =
      (T : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) :=
    hd_pow.unique (hd_rhs.congr_of_eventuallyEq hev)
  have hden_ne : (n : ℂ) * (q41 n T k θ) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (q50 hR hRT k hθ))
  have hderiv_eq : deriv (q41 n T k) θ = q42 n T k θ := by
    unfold q42
    exact eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact heq)
  rw [← hderiv_eq]
  exact hdiff.hasDerivAt

private lemma q53 {n : ℕ} (hn : 2 ≤ n) {T R : ℝ}
    (hR : 0 < R) (hRT : R < 2 * T) (k : Fin n) :
    ContinuousOn (q42 n T k) (Ioo (-q40 T R) (q40 T R)) := by
  have hcont_g : ContinuousOn (q41 n T k) (Ioo (-q40 T R) (q40 T R)) :=
    fun θ hθ => (q51 hR hRT k hθ).continuousAt.continuousWithinAt
  unfold q42
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  · exact continuousOn_const.mul (hcont_g.pow (n - 1))
  · intro θ hθ
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (pow_ne_zero _ (q50 hR hRT k hθ))

private lemma q54 {n : ℕ} {T R θ : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) :
    ‖q42 n T k θ‖ = T / ((n : ℝ) * ‖q41 n T k θ‖ ^ (n - 1)) := by
  have hT : 0 < T := by linarith
  unfold q42
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le,
    Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_mul, Complex.norm_natCast, norm_pow]

private lemma q55 :
    InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Ioo (-Real.pi) Real.pi) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨m, hm⟩ := heq
  have him := congrArg Complex.im hm
  have hcast : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
    have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, hcast] at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [hm0] at him
  simp at him
  exact him

private lemma q56 {n : ℕ} (hn : 2 ≤ n) {T R : ℝ} (hR : 0 < R) (hRT : R < 2 * T)
    (k : Fin n) :
    InjOn (q41 n T k) (Ioo (-q40 T R) (q40 T R)) := by
  have hT : 0 < T := by linarith
  have hα_lt : q40 T R < Real.pi := q44 hR hRT
  intro θ₁ h₁ θ₂ h₂ heq
  have hpow := congrArg (fun z : ℂ => z ^ n) heq
  rw [q48 hn hR hRT k h₁, q48 hn hR hRT k h₂] at hpow
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have h1 := mul_left_cancel₀ hT_ne hpow
  have h2 : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    add_left_cancel h1
  exact q55 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ h2

private lemma q57 {n : ℕ} (hn : 2 ≤ n) {T R : ℝ}
    (hR : 0 < R) (hRT : R < 2 * T) :
    Pairwise (fun j k : Fin n =>
      Disjoint (q41 n T j '' Ioo (-q40 T R) (q40 T R))
        (q41 n T k '' Ioo (-q40 T R) (q40 T R))) := by
  have hT : 0 < T := by linarith
  have hα_lt : q40 T R < Real.pi := q44 hR hRT
  intro j k hjk
  rw [Set.disjoint_left]
  rintro w ⟨θ₁, h₁, rfl⟩ ⟨θ₂, h₂, heq⟩
  have hpow := congrArg (fun z : ℂ => z ^ n) heq
  rw [q48 hn hR hRT j h₁, q48 hn hR hRT k h₂] at hpow
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hθ_eq : θ₁ = θ₂ :=
    q55 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ (add_left_cancel (mul_left_cancel₀ hT_ne hpow.symm))
  subst hθ_eq
  unfold q41 at heq
  have hpos : 0 < (2 * T * Real.cos (θ₁ / 2)) ^ (1 / (n : ℝ)) :=
    Real.rpow_pos_of_pos (lt_trans hR (q45 hR hRT h₁)) _
  have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have him := congrArg Complex.im hm
  have h1 : (Complex.I * (((θ₁ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ)).im =
      (θ₁ + 4 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) := by
    rw [mul_comm, Complex.mul_I_im, Complex.ofReal_re]
  have h2 : (Complex.I * (((θ₁ + 4 * Real.pi * (j : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ)).im =
      (θ₁ + 4 * Real.pi * (j : ℝ)) / (2 * (n : ℝ)) := by
    rw [mul_comm, Complex.mul_I_im, Complex.ofReal_re]
  have h3 : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
    have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  simp only [Complex.add_im, h1, h2, h3] at him
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiff : ((k : ℝ) - (j : ℝ)) = (m : ℝ) * (n : ℝ) := by
    field_simp [hn_pos.ne'] at him
    nlinarith [Real.pi_pos]
  have hdiff_int : ((k : ℤ) - (j : ℤ)) = m * (n : ℤ) := by exact_mod_cast hdiff
  have hk_lt : (k : ℤ) < n := by omega
  have hj_lt : (j : ℤ) < n := by omega
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul] at hdiff_int
  exact hjk (Fin.ext (by omega))

private lemma q58 {n : ℕ} (hn : 2 ≤ n) {T R : ℝ}
    (hR : 0 < R) (hRT : R < 2 * T) :
    {w : ℂ | ‖w ^ n - (T : ℂ)‖ = T ∧ R < ‖w ^ n‖} =
      ⋃ k : Fin n, q41 n T k '' Ioo (-q40 T R) (q40 T R) := by
  have hT : 0 < T := by linarith
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  ext w
  simp only [mem_ofPred_eq, mem_iUnion, mem_image]
  constructor
  · rintro ⟨hcirc, hgt⟩
    set u : ℂ := w ^ n
    set z : ℂ := (u - (T : ℂ)) / (T : ℂ)
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_div, hcirc, Complex.norm_real, Real.norm_of_nonneg hT.le, div_self hT.ne']
    have hz_ne_neg1 : z ≠ -1 := by
      intro h
      have hu0 : u = 0 := by
        have h1 : u - (T : ℂ) = -(T : ℂ) := by
          have := (div_eq_iff hT_ne).mp h
          simpa using this
        linear_combination h1
      rw [hu0, norm_zero] at hgt
      linarith
    set θ : ℝ := Complex.arg z
    have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg z
    have hθ_lt : θ < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi z) ?_
      intro hpi
      have hz_eq := Complex.norm_mul_exp_arg_mul_I z
      rw [hz_norm, Complex.ofReal_one, one_mul, show z.arg = θ from rfl, hpi,
        Complex.exp_pi_mul_I] at hz_eq
      exact hz_ne_neg1 hz_eq.symm
    have hexp_z : Complex.exp ((θ : ℂ) * Complex.I) = z := by
      have hz_eq := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz_norm, Complex.ofReal_one, one_mul] at hz_eq
    have hu_eq : u = (T : ℂ) * (1 + Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [hexp_z]
      dsimp [z]
      field_simp [hT_ne]
      ring
    have hu_norm : ‖u‖ = 2 * T * Real.cos (θ / 2) := by
      rw [hu_eq, ← q47, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hT.le,
        Complex.norm_real]
      have hcos_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [Real.norm_of_nonneg (by positivity)]
      have hmul : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [hmul, Complex.norm_exp_ofReal_mul_I, mul_one]
      ring
    have hθ_mem : θ ∈ Ioo (-q40 T R) (q40 T R) := by
      rw [hu_norm] at hgt
      have hcos_gt : R / (2 * T) < Real.cos (θ / 2) := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hcos_abs : Real.cos (|θ| / 2) = Real.cos (θ / 2) := by
        rcases le_or_gt 0 θ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, neg_div, Real.cos_neg]
      have habs_lt : |θ| / 2 < Real.arccos (R / (2 * T)) := by
        rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ |θ| / 2)
          (by have : |θ| < Real.pi := abs_lt.mpr ⟨hθ_gt, hθ_lt⟩; linarith)]
        exact Real.arccos_lt_arccos (by linarith [div_pos hR (show 0 < 2 * T by positivity)])
          (by rwa [hcos_abs]) (Real.cos_le_one _)
      exact abs_lt.mp (by unfold q40; linarith)
    let k0 : Fin n := ⟨0, by omega⟩
    set w0 : ℂ := q41 n T k0 θ
    have hw0_ne : w0 ≠ 0 := q50 hR hRT k0 hθ_mem
    have hratio_pow : (w / w0) ^ n = 1 := by
      rw [div_pow, q48 hn hR hRT k0 hθ_mem, ← hu_eq, div_self]
      intro hu0; change u = 0 at hu0; rw [hu0, norm_zero] at hgt; linarith
    have hratio_norm : ‖w / w0‖ = 1 := by
      have h1 : ‖w / w0‖ ^ n = 1 := by rw [← norm_pow, hratio_pow, norm_one]
      nlinarith [norm_nonneg (w / w0),
        (pow_left_inj₀ (norm_nonneg (w / w0)) zero_le_one (by omega : n ≠ 0)).mp (by simpa using h1)]
    set φ : ℝ := Complex.arg (w / w0)
    have hexp_ratio : Complex.exp ((φ : ℂ) * Complex.I) = w / w0 := by
      have h := Complex.norm_mul_exp_arg_mul_I (w / w0)
      rwa [hratio_norm, Complex.ofReal_one, one_mul] at h
    have hexp_n : Complex.exp (((n : ℝ) * φ : ℂ) * Complex.I) = 1 := by
      have h1 : Complex.exp (((n : ℝ) * φ : ℂ) * Complex.I) = (Complex.exp ((φ : ℂ) * Complex.I)) ^ n := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [h1, hexp_ratio, hratio_pow]
    rw [Complex.exp_eq_one_iff] at hexp_n
    obtain ⟨m, hm⟩ := hexp_n
    have hm_re : (n : ℝ) * φ = (m : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hm
      have h1 : (((n : ℝ) * (φ : ℂ)) * Complex.I).im = (n : ℝ) * φ := by
        have : ((n : ℝ) * (φ : ℂ)) * Complex.I = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      have h2 : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
        have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      rwa [h1, h2] at him
    set r_int : ℤ := m % (n : ℤ)
    have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg m (by omega)
    have hr_lt : r_int < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
    let k : Fin n := ⟨r_int.toNat, by omega⟩
    have hk_cast : (k : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
    refine ⟨k, θ, hθ_mem, ?_⟩
    have hq : ∃ q : ℤ, m = r_int + (n : ℤ) * q := ⟨m / (n : ℤ), by
      have := Int.emod_add_mul_ediv m (n : ℤ); linarith⟩
    obtain ⟨q, hq⟩ := hq
    have hφ_eq : φ = 2 * Real.pi * (k : ℝ) / (n : ℝ) + (q : ℝ) * (2 * Real.pi) := by
      have hm_cast : (m : ℝ) = (k : ℝ) + (n : ℝ) * (q : ℝ) := by
        have : (m : ℝ) = (r_int : ℝ) + (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
        have hk' : (k : ℝ) = (r_int : ℝ) := by exact_mod_cast hk_cast
        linarith
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hm_cast] at hm_re
      field_simp [hn_ne] at hm_re ⊢
      linarith
    have hratio_eq : w / w0 = Complex.exp (Complex.I * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ))) := by
      rw [← hexp_ratio, hφ_eq]
      have h1 : (((2 * Real.pi * (k : ℝ) / (n : ℝ) + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          Complex.I * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ)) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hw_eq : w = w0 * Complex.exp (Complex.I * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ))) := by
      rw [← hratio_eq, mul_div_cancel₀ _ hw0_ne]
    rw [hw_eq]
    dsimp [w0, k0, q41]
    rw [mul_assoc (((2 * T * Real.cos (θ / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ), ← Complex.exp_add]
    congr 2
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hnC]
    ring
  · rintro ⟨k, θ, hθ, rfl⟩
    rw [q48 hn hR hRT k hθ]
    refine ⟨?_, ?_⟩
    · have hsub : (T : ℂ) * (1 + Complex.exp ((θ : ℂ) * Complex.I)) - (T : ℂ) =
          (T : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [← q47, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hT.le, Complex.norm_real]
      have hpos := lt_trans hR (q45 hR hRT hθ)
      have hcos_pos : 0 < Real.cos (θ / 2) := by nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hmul : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [hmul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hgt := q45 hR hRT hθ
      linarith

private lemma q59 {n : ℕ} (hn : 2 ≤ n) {T R : ℝ}
    (hR : 0 < R) (hRT : R < 2 * T) :
    ∫ θ in Ioo (-q40 T R) (q40 T R),
      T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) ≤
      Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) := by
  have hT : 0 < T := by linarith
  have hα_pos : 0 < q40 T R := q43 hR hRT
  have hα_lt : q40 T R < Real.pi := q44 hR hRT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set α := q40 T R
  set f : ℝ → ℝ := fun θ => T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))
  have hf_cont : ContinuousOn f (Icc (-α) α) := by
    refine continuousOn_const.div ?_ ?_
    · refine ContinuousOn.rpow_const ?_ ?_
      · exact continuousOn_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
      · intro θ hθ; left
        exact (lt_of_lt_of_le hR (q46 hR hRT hθ)).ne'
    · intro θ hθ
      exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hR (q46 hR hRT hθ)) _).ne'
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -α ≤ α)]
  have heven : ∫ θ in (-α)..α, f θ = 2 * ∫ θ in (0 : ℝ)..α, f θ := by
    have hsplit : (∫ θ in (-α)..α, f θ) = (∫ θ in (-α)..0, f θ) + ∫ θ in (0 : ℝ)..α, f θ :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
        ((hf_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hα_pos.le)).symm
    have hneg : (∫ θ in (-α)..0, f θ) = ∫ θ in (0 : ℝ)..α, f θ := by
      have h := intervalIntegral.integral_comp_neg (f := f) (a := -α) (b := 0)
      simp only [neg_neg, neg_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp [f, neg_div, Real.cos_neg]
    linarith
  rw [heven]
  set g : ℝ → ℝ := fun θ => (Real.pi / 2) * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
    (Real.pi - θ) ^ (-(1 + 1 / (n : ℝ)))
  have hle_fg : ∀ θ ∈ Icc (0 : ℝ) α, f θ ≤ g θ := by
    intro θ hθ
    have hsub_pos : 0 < Real.pi - θ := by linarith [hθ.2]
    have hsin_ge : (Real.pi - θ) / Real.pi ≤ Real.cos (θ / 2) := by
      have h1 : Real.cos (θ / 2) = Real.sin ((Real.pi - θ) / 2) := by
        rw [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub]
      rw [h1]
      have h2 := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ (Real.pi - θ) / 2)
        (by linarith [hθ.1] : (Real.pi - θ) / 2 ≤ Real.pi / 2)
      have h2' : 2 / Real.pi * ((Real.pi - θ) / 2) = (Real.pi - θ) / Real.pi := by ring
      linarith
    have hden_ge : (2 * T / Real.pi) * (Real.pi - θ) ≤ 2 * T * Real.cos (θ / 2) := by
      calc (2 * T / Real.pi) * (Real.pi - θ) = 2 * T * ((Real.pi - θ) / Real.pi) := by ring
        _ ≤ 2 * T * Real.cos (θ / 2) := mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    have hden_pos : 0 < (2 * T / Real.pi) * (Real.pi - θ) := by positivity
    have hpow_ge : ((2 * T / Real.pi) * (Real.pi - θ)) ^ (1 + 1 / (n : ℝ)) ≤
        (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) :=
      Real.rpow_le_rpow hden_pos.le hden_ge (by positivity)
    calc f θ ≤ T / ((2 * T / Real.pi) * (Real.pi - θ)) ^ (1 + 1 / (n : ℝ)) :=
          div_le_div_of_nonneg_left hT.le (Real.rpow_pos_of_pos hden_pos _) hpow_ge
      _ = g θ := by
          dsimp [g]
          rw [Real.mul_rpow (by positivity : 0 ≤ 2 * T / Real.pi) hsub_pos.le,
            Real.rpow_add (by positivity : 0 < 2 * T / Real.pi), Real.rpow_one,
            Real.rpow_neg hsub_pos.le,
            show Real.pi / (2 * T) = (2 * T / Real.pi)⁻¹ by field_simp,
            Real.inv_rpow (by positivity : 0 ≤ 2 * T / Real.pi)]
          field_simp [hT.ne', hpi.ne', (Real.rpow_pos_of_pos (show 0 < 2 * T / Real.pi by positivity) _).ne',
            (Real.rpow_pos_of_pos hsub_pos _).ne']
  have hg_cont : ContinuousOn g (Icc 0 α) := by
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_
    intro θ hθ; left; linarith [hθ.2]
  have hint_le : (∫ θ in (0 : ℝ)..α, f θ) ≤ ∫ θ in (0 : ℝ)..α, g θ := by
    refine intervalIntegral.integral_mono_on hα_pos.le
      ((hf_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hα_pos.le)
      (hg_cont.intervalIntegrable_of_Icc hα_pos.le) hle_fg
  set F : ℝ → ℝ := fun θ => (Real.pi / 2) * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
    ((n : ℝ) * (Real.pi - θ) ^ (-(1 / (n : ℝ))))
  have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) α, HasDerivAt F (g θ) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hα_pos.le] at hθ
    have hsub_pos : 0 < Real.pi - θ := by linarith [hθ.2]
    have h1 : HasDerivAt (fun t : ℝ => Real.pi - t) (-1) θ :=
      (hasDerivAt_id θ).const_sub Real.pi
    have h2 : HasDerivAt (fun t : ℝ => (Real.pi - t) ^ (-(1 / (n : ℝ))))
        (-1 * (-(1 / (n : ℝ))) * (Real.pi - θ) ^ (-(1 / (n : ℝ)) - 1)) θ :=
      h1.rpow_const (Or.inl hsub_pos.ne')
    have h3 := (h2.const_mul (n : ℝ)).const_mul ((Real.pi / 2) * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)))
    have h3_eq : (Real.pi / 2) * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
        ((n : ℝ) * (-1 * -(1 / (n : ℝ)) * (Real.pi - θ) ^ (-(1 / (n : ℝ)) - 1))) = g θ := by
      dsimp [g]
      have hexp : -(1 / (n : ℝ)) - 1 = -(1 + 1 / (n : ℝ)) := by ring
      rw [hexp]
      field_simp [hn_pos.ne']
    rw [← h3_eq]
    exact h3
  have hint_g : (∫ θ in (0 : ℝ)..α, g θ) = F α - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hg_cont.intervalIntegrable_of_Icc hα_pos.le)
  have hF0_nonneg : 0 ≤ F 0 := by
    dsimp [F]; positivity
  have h2T_ge : 2 * R ≤ 2 * T * (Real.pi - α) := by
    have h1 : R / (2 * T) = Real.sin ((Real.pi - α) / 2) := by
      have hcos : Real.cos (α / 2) = R / (2 * T) := by
        dsimp [α, q40]
        rw [mul_div_cancel_left₀ _ two_ne_zero]
        exact Real.cos_arccos (by linarith [div_pos hR (show 0 < 2 * T by positivity)])
          ((div_lt_one (by positivity)).mpr hRT).le
      rw [← hcos, show (Real.pi - α) / 2 = Real.pi / 2 - α / 2 by ring, Real.sin_pi_div_two_sub]
    have hsin_le : Real.sin ((Real.pi - α) / 2) ≤ (Real.pi - α) / 2 :=
      Real.sin_le (by linarith)
    rw [← h1] at hsin_le
    have hmul := mul_le_mul_of_nonneg_left hsin_le (show 0 ≤ 4 * T by positivity)
    have h4 : 4 * T * (R / (2 * T)) = 2 * R := by field_simp [hT.ne']; ring
    linarith
  have h2F : 2 * F α ≤ Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) := by
    dsimp [F]
    have hsub_pos : 0 < Real.pi - α := by linarith
    have hcomb : (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) * (Real.pi - α) ^ (-(1 / (n : ℝ))) =
        (Real.pi / (2 * T * (Real.pi - α))) ^ (1 / (n : ℝ)) := by
      rw [Real.rpow_neg hsub_pos.le, ← Real.inv_rpow hsub_pos.le,
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [hT.ne', hsub_pos.ne']
    have hle_ratio : Real.pi / (2 * T * (Real.pi - α)) ≤ Real.pi / (2 * R) :=
      div_le_div_of_nonneg_left hpi.le (by positivity) h2T_ge
    have hle_pow : (Real.pi / (2 * T * (Real.pi - α))) ^ (1 / (n : ℝ)) ≤
        (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hle_ratio (by positivity)
    calc 2 * (Real.pi / 2 * (Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
            ((n : ℝ) * (Real.pi - α) ^ (-(1 / (n : ℝ)))))
        = Real.pi * (n : ℝ) * ((Real.pi / (2 * T)) ^ (1 / (n : ℝ)) *
            (Real.pi - α) ^ (-(1 / (n : ℝ)))) := by ring
      _ = Real.pi * (n : ℝ) * (Real.pi / (2 * T * (Real.pi - α))) ^ (1 / (n : ℝ)) := by rw [hcomb]
      _ ≤ Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_pow (by positivity)
  linarith

/- ### Section 5: Main theorem H2 -/

private lemma q60 {n : ℕ} {Q : ℂ[X]} (hdQ : Q.natDegree = n)
    {M₀ A : ℝ} (hRQ : q14 n Q ≤ M₀) (hA : 1 ≤ A) {z : ℂ} (hz : ‖z‖ ≤ A) :
    ‖Q.eval z‖ ≤ M₀ * A ^ n := by
  rw [Polynomial.eval_eq_sum_range, hdQ]
  calc ‖∑ k ∈ Finset.range (n + 1), Q.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ * A ^ n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_pow]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖z‖ ^ k ≤ A ^ k := pow_le_pow_left₀ (norm_nonneg _) hz k
          _ ≤ A ^ n := pow_le_pow_right₀ hA hk_le
    _ = (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖) * A ^ n := by rw [Finset.sum_mul]
    _ ≤ M₀ * A ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold q14 at hRQ; linarith

theorem q61 :
    ∀ n : ℕ, 2 ≤ n → ∀ (H_t : ℂ[X]) (H : ℝ → ℂ[X]),
      H_t.Monic → H_t.natDegree = n →
      (∀ r ∈ Ioo (0 : ℝ) 1, (H r).Monic ∧ (H r).natDegree = n) →
      (∀ k, Tendsto (fun r : ℝ => (H r).coeff k) (nhdsWithin 1 (Iio 1)) (nhds (H_t.coeff k))) →
      ∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ r in nhdsWithin 1 (Iio 1),
        μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖} ≠ ⊤ ∧
        μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
          R < ‖(H r).eval w‖} ≠ ⊤ ∧
        |(μH[1] {w : ℂ | ‖w ^ n - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧ R < ‖w ^ n‖}).toReal -
          (μH[1] {w : ℂ | ‖(H r).eval w - ((1 - r ^ 2 : ℝ)⁻¹ : ℂ)‖ = (1 - r ^ 2)⁻¹ ∧
            R < ‖(H r).eval w‖}).toReal| ≤ ε := by
  intro n hn H_t H hHt_m hHt_d hH_md hH_conv ε hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set M₀ : ℝ := q14 n H_t + 1
  have hM₀ : 2 ≤ M₀ := by linarith [q18 hHt_m hHt_d]
  obtain ⟨R1, C_der, hR1_ge2M, hC_der, hPhi_all⟩ := q39 hn M₀ hM₀
  have hR1_ge1 : 1 ≤ R1 := by linarith
  set R_tail : ℝ := (Real.pi / 2) * ((C_der * Real.pi * (n : ℝ) + 1) / ε) ^ n
  have hR_tail_pos : 0 < R_tail := by dsimp [R_tail]; positivity
  set R₀ : ℝ := max (max ((2 * R1) ^ n + 1) (M₀ * (3 * R1) ^ n + 1)) (R_tail + 1)
  have hR₀_pos : 0 < R₀ := by
    have : 0 < (2 * R1) ^ n + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_of_le_left (le_max_left _ _))
  refine ⟨R₀, hR₀_pos, ?_⟩
  intro R hR_ge
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR_ge
  have hR_gt_2R1 : (2 * R1) ^ n < R := by
    have h : (2 * R1) ^ n + 1 ≤ R₀ := le_max_of_le_left (le_max_left _ _)
    linarith
  have hR_gt_3R1 : M₀ * (3 * R1) ^ n < R := by
    have h : M₀ * (3 * R1) ^ n + 1 ≤ R₀ := le_max_of_le_left (le_max_right _ _)
    linarith
  have hR_gt_tail : R_tail < R := by
    have h : R_tail + 1 ≤ R₀ := le_max_right _ _
    linarith
  have hev_Ioo : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), r ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have hev_R0 : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), q14 n (H r) ≤ M₀ := by
    have hR0_tend : Tendsto (fun r : ℝ => q14 n (H r)) (nhdsWithin 1 (Iio 1)) (nhds (q14 n H_t)) := by
      unfold q14
      refine (tendsto_finsetSum _ fun k _ => (hH_conv k).norm).add tendsto_const_nhds
    exact (hR0_tend.eventually (ge_mem_nhds (by dsimp [M₀]; linarith)))
  have hev_T : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), R < 2 * (1 - r ^ 2)⁻¹ := by
    have hlt1 : max (0 : ℝ) (1 - 1 / (R + 1)) < 1 := by
      rw [max_lt_iff]
      refine ⟨zero_lt_one, ?_⟩
      have hpos : 0 < 1 / (R + 1) := by positivity
      linarith
    filter_upwards [Ioo_mem_nhdsLT hlt1] with r hr
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr.1
    have hr_lo : 1 - 1 / (R + 1) < r := lt_of_le_of_lt (le_max_right _ _) hr.1
    have hτ_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
    have hτ_lt : 1 - r ^ 2 < 2 / R := by
      have h1 : 1 - r < 1 / (R + 1) := by linarith
      have h2 : 1 + r < 2 := by linarith [hr.2]
      have h3 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have h4 : 1 / (R + 1) < 1 / R :=
        one_div_lt_one_div_of_lt hR_pos (by linarith)
      have h5 : 2 * (1 / R) = 2 / R := by ring
      nlinarith
    have hmul : R * (1 - r ^ 2) < 2 := by linarith [(lt_div_iff₀ hR_pos).mp hτ_lt]
    rw [show 2 * (1 - r ^ 2)⁻¹ = 2 / (1 - r ^ 2) by rw [div_eq_mul_inv], lt_div_iff₀ hτ_pos]
    exact hmul
  filter_upwards [hev_Ioo, hev_R0, hev_T] with r hr hRQ hRT
  obtain ⟨hQm, hQd⟩ := hH_md r hr
  set Q : ℂ[X] := H r
  set T : ℝ := (1 - r ^ 2)⁻¹
  have hT_pos : 0 < T := by linarith
  have hT_cast : ((1 - r ^ 2 : ℝ) : ℂ)⁻¹ = (T : ℂ) := by
    dsimp [T]; rw [Complex.ofReal_inv]
  simp_rw [hT_cast]
  obtain ⟨Φ, hΦ_Q, hΦ_psi, hΦ_left, hΦ_deriv, hQ'_ne, hΦ_err⟩ := hPhi_all Q hQm hQd hRQ
  set α : ℝ := q40 T R
  have hα_pos : 0 < α := q43 hR_pos hRT
  -- Step A: S_X and S_H decompose into n pairwise disjoint C¹ open curves
  set SX : Set ℂ := {w : ℂ | ‖w ^ n - (T : ℂ)‖ = T ∧ R < ‖w ^ n‖}
  set SH : Set ℂ := {z : ℂ | ‖Q.eval z - (T : ℂ)‖ = T ∧ R < ‖Q.eval z‖}
  have hSX_gt_2R1 : ∀ w ∈ SX, 2 * R1 < ‖w‖ := by
    intro w hw
    have hpow : (2 * R1) ^ n < ‖w‖ ^ n := by
      rw [← norm_pow]; exact lt_trans hR_gt_2R1 hw.2
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (norm_nonneg w) hle n
    linarith
  have hSH_eq_img : SH = Φ '' SX := by
    ext z
    constructor
    · intro hz
      have hz_ge : 3 * R1 ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        have hle := q60 hQd hRQ (by linarith : 1 ≤ 3 * R1) hlt.le
        linarith [hz.2]
      refine ⟨q17 n Q z, ?_, hΦ_left z hz_ge⟩
      have hpsi_pow : (q17 n Q z) ^ n = Q.eval z :=
        q25 (by omega) hQm hQd (by linarith)
      exact ⟨by rw [hpsi_pow]; exact hz.1, by rw [hpsi_pow]; exact hz.2⟩
    · rintro ⟨w, hw, rfl⟩
      have hw_gt := hSX_gt_2R1 w hw
      have hQeq := hΦ_Q w hw_gt.le
      exact ⟨by rw [hQeq]; exact hw.1, by rw [hQeq]; exact hw.2⟩
  have hSX_union : SX = ⋃ k : Fin n, q41 n T k '' Ioo (-α) α :=
    q58 hn hR_pos hRT
  have hSH_union : SH = ⋃ k : Fin n, (Φ ∘ q41 n T k) '' Ioo (-α) α := by
    rw [hSH_eq_img, hSX_union, image_iUnion]
    refine iUnion_congr fun k => ?_
    rw [image_comp]
  have hγ_gt_2R1 : ∀ (k : Fin n) (θ : ℝ), θ ∈ Ioo (-α) α → 2 * R1 < ‖q41 n T k θ‖ := by
    intro k θ hθ
    have hmem : q41 n T k θ ∈ SX := by
      rw [hSX_union]; exact mem_iUnion.mpr ⟨k, θ, hθ, rfl⟩
    exact hSX_gt_2R1 _ hmem
  have hΦ_inj : InjOn Φ {w : ℂ | 2 * R1 < ‖w‖} := by
    intro w₁ h₁ w₂ h₂ heq
    have := congrArg (q17 n Q) heq
    rwa [hΦ_psi w₁ h₁.le, hΦ_psi w₂ h₂.le] at this
  -- Step B: Measure of each curve via q13
  let Φ' : ℂ → ℂ := fun w => (n : ℂ) * w ^ (n - 1) / Q.derivative.eval (Φ w)
  let η' : Fin n → ℝ → ℂ := fun k θ => Φ' (q41 n T k θ) * q42 n T k θ
  have hγ_meas : ∀ k : Fin n,
      MeasurableSet (q41 n T k '' Ioo (-α) α) ∧
      (μH[1] : Measure ℂ) (q41 n T k '' Ioo (-α) α) =
        ∫⁻ θ in Ioo (-α) α, ENNReal.ofReal ‖q42 n T k θ‖ := fun k =>
    q13 (by linarith)
      (q56 hn hR_pos hRT k)
      (fun θ hθ => q52 hn hR_pos hRT k hθ)
      (q53 hn hR_pos hRT k)
  have hη_meas : ∀ k : Fin n,
      MeasurableSet ((Φ ∘ q41 n T k) '' Ioo (-α) α) ∧
      (μH[1] : Measure ℂ) ((Φ ∘ q41 n T k) '' Ioo (-α) α) =
        ∫⁻ θ in Ioo (-α) α, ENNReal.ofReal ‖η' k θ‖ := by
    intro k
    refine q13 (by linarith) ?_ ?_ ?_
    · intro θ₁ h₁ θ₂ h₂ heq
      exact q56 hn hR_pos hRT k h₁ h₂
        (hΦ_inj (hγ_gt_2R1 k θ₁ h₁) (hγ_gt_2R1 k θ₂ h₂) heq)
    · intro θ hθ
      exact q35 (hΦ_deriv _ (hγ_gt_2R1 k θ hθ))
        (q52 hn hR_pos hRT k hθ)
    · have hcont_g : ContinuousOn (q41 n T k) (Ioo (-α) α) :=
        fun θ hθ => (q51 hR_pos hRT k hθ).continuousAt.continuousWithinAt
      have hcont_Φg : ContinuousOn (Φ ∘ q41 n T k) (Ioo (-α) α) := fun θ hθ =>
        ((hΦ_deriv _ (hγ_gt_2R1 k θ hθ)).continuousAt.comp
          (q51 hR_pos hRT k hθ).continuousAt).continuousWithinAt
      have hcont_Φ' : ContinuousOn (fun θ => Φ' (q41 n T k θ)) (Ioo (-α) α) := by
        refine ContinuousOn.div (continuousOn_const.mul (hcont_g.pow (n - 1)))
          (Q.derivative.continuous.comp_continuousOn hcont_Φg) ?_
        intro θ hθ; exact hQ'_ne _ (hγ_gt_2R1 k θ hθ)
      exact hcont_Φ'.mul (q53 hn hR_pos hRT k)
  -- Step C: Integrability and finiteness of both measures
  have : IsFiniteMeasure (volume.restrict (Ioo (-α) α)) := ⟨by simp⟩
  have hγ'_int : ∀ k : Fin n, IntegrableOn (fun θ => ‖q42 n T k θ‖) (Ioo (-α) α) := by
    intro k
    refine Integrable.of_bound
      ((q53 hn hR_pos hRT k).norm.aestronglyMeasurable measurableSet_Ioo)
      (T / ((n : ℝ) * (2 * R1) ^ (n - 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_of_nonneg (norm_nonneg _), q54 hR_pos hRT k]
    have hgt := hγ_gt_2R1 k θ hθ
    have hpow : (2 * R1) ^ (n - 1) ≤ ‖q41 n T k θ‖ ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hgt.le (n - 1)
    exact div_le_div_of_nonneg_left hT_pos.le (by positivity) (mul_le_mul_of_nonneg_left hpow hn_pos.le)
  have hη'_int : ∀ k : Fin n, IntegrableOn (fun θ => ‖η' k θ‖) (Ioo (-α) α) := by
    intro k
    have hcont_η' : ContinuousOn (η' k) (Ioo (-α) α) := by
      have hcont_g : ContinuousOn (q41 n T k) (Ioo (-α) α) :=
        fun θ hθ => (q51 hR_pos hRT k hθ).continuousAt.continuousWithinAt
      have hcont_Φg : ContinuousOn (Φ ∘ q41 n T k) (Ioo (-α) α) := fun θ hθ =>
        ((hΦ_deriv _ (hγ_gt_2R1 k θ hθ)).continuousAt.comp
          (q51 hR_pos hRT k hθ).continuousAt).continuousWithinAt
      have hcont_Φ' : ContinuousOn (fun θ => Φ' (q41 n T k θ)) (Ioo (-α) α) := by
        refine ContinuousOn.div (continuousOn_const.mul (hcont_g.pow (n - 1)))
          (Q.derivative.continuous.comp_continuousOn hcont_Φg) ?_
        intro θ hθ; exact hQ'_ne _ (hγ_gt_2R1 k θ hθ)
      exact hcont_Φ'.mul (q53 hn hR_pos hRT k)
    refine Integrable.of_bound
      (hcont_η'.norm.aestronglyMeasurable measurableSet_Ioo)
      ((1 + C_der) * (T / ((n : ℝ) * (2 * R1) ^ (n - 1)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp [η']
    rw [norm_mul, q54 hR_pos hRT k]
    have hgt := hγ_gt_2R1 k θ hθ
    have herr := hΦ_err _ hgt
    have hΦ'_le : ‖Φ' (q41 n T k θ)‖ ≤ 1 + C_der := by
      have htri := norm_sub_norm_le (Φ' (q41 n T k θ)) 1
      rw [norm_one] at htri
      have hge1 : 1 ≤ ‖q41 n T k θ‖ := by linarith
      have hsq : 1 ≤ ‖q41 n T k θ‖ ^ 2 := one_le_pow₀ hge1
      have h1 : C_der / ‖q41 n T k θ‖ ^ 2 ≤ C_der := div_le_self hC_der hsq
      linarith
    have hγ'_le : T / ((n : ℝ) * ‖q41 n T k θ‖ ^ (n - 1)) ≤ T / ((n : ℝ) * (2 * R1) ^ (n - 1)) := by
      have hpow : (2 * R1) ^ (n - 1) ≤ ‖q41 n T k θ‖ ^ (n - 1) :=
        pow_le_pow_left₀ (by positivity) hgt.le (n - 1)
      exact div_le_div_of_nonneg_left hT_pos.le (by positivity) (mul_le_mul_of_nonneg_left hpow hn_pos.le)
    exact mul_le_mul hΦ'_le hγ'_le (by positivity) (by positivity)
  have hSX_eq : (μH[1] : Measure ℂ) SX =
      ∑ k : Fin n, ENNReal.ofReal (∫ θ in Ioo (-α) α, ‖q42 n T k θ‖) := by
    rw [hSX_union, measure_iUnion (q57 hn hR_pos hRT)
      (fun k => (hγ_meas k).1), tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hγ_meas k).2,
      ← ofReal_integral_eq_lintegral_ofReal (hγ'_int k) (ae_of_all _ fun _ => norm_nonneg _)]
  have hη_disj : Pairwise (fun j k : Fin n =>
      Disjoint ((Φ ∘ q41 n T j) '' Ioo (-α) α) ((Φ ∘ q41 n T k) '' Ioo (-α) α)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro z ⟨θ₁, h₁, rfl⟩ ⟨θ₂, h₂, heq⟩
    have hw_eq : q41 n T j θ₁ = q41 n T k θ₂ :=
      hΦ_inj (hγ_gt_2R1 j θ₁ h₁) (hγ_gt_2R1 k θ₂ h₂) heq.symm
    exact Set.disjoint_left.mp (q57 hn hR_pos hRT hjk)
      ⟨θ₁, h₁, rfl⟩ ⟨θ₂, h₂, hw_eq.symm⟩
  have hSH_eq : (μH[1] : Measure ℂ) SH =
      ∑ k : Fin n, ENNReal.ofReal (∫ θ in Ioo (-α) α, ‖η' k θ‖) := by
    rw [hSH_union, measure_iUnion hη_disj (fun k => (hη_meas k).1), tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hη_meas k).2,
      ← ofReal_integral_eq_lintegral_ofReal (hη'_int k) (ae_of_all _ fun _ => norm_nonneg _)]
  have hSX_fin : (μH[1] : Measure ℂ) SX ≠ ⊤ := by
    rw [hSX_eq]; exact (ENNReal.sum_lt_top.mpr fun k _ => ENNReal.ofReal_lt_top).ne
  have hSH_fin : (μH[1] : Measure ℂ) SH ≠ ⊤ := by
    rw [hSH_eq]; exact (ENNReal.sum_lt_top.mpr fun k _ => ENNReal.ofReal_lt_top).ne
  refine ⟨hSX_fin, hSH_fin, ?_⟩
  -- Step D: Bound the difference of .toReal values
  have hSX_toReal : ((μH[1] : Measure ℂ) SX).toReal =
      ∑ k : Fin n, ∫ θ in Ioo (-α) α, ‖q42 n T k θ‖ := by
    rw [hSX_eq, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun k _ =>
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _)
  have hSH_toReal : ((μH[1] : Measure ℂ) SH).toReal =
      ∑ k : Fin n, ∫ θ in Ioo (-α) α, ‖η' k θ‖ := by
    rw [hSH_eq, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun k _ =>
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _)
  change |(μH[1] SX).toReal - (μH[1] SH).toReal| ≤ ε
  rw [hSX_toReal, hSH_toReal, ← Finset.sum_sub_distrib]
  have hmaj_int : IntegrableOn
      (fun θ => (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))))
      (Ioo (-α) α) := by
    have hcont : ContinuousOn
        (fun θ => (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))))
        (Icc (-α) α) := by
      refine continuousOn_const.mul (continuousOn_const.div ?_ ?_)
      · refine ContinuousOn.rpow_const ?_ ?_
        · exact continuousOn_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
        · intro θ hθ; left
          exact (lt_of_lt_of_le hR_pos (q46 hR_pos hRT hθ)).ne'
      · intro θ hθ
        exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hR_pos (q46 hR_pos hRT hθ)) _).ne'
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hterm_le : ∀ k : Fin n,
      |(∫ θ in Ioo (-α) α, ‖q42 n T k θ‖) - (∫ θ in Ioo (-α) α, ‖η' k θ‖)| ≤
      (C_der / (n : ℝ)) * ∫ θ in Ioo (-α) α, T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) := by
    intro k
    rw [← integral_sub (hγ'_int k) (hη'_int k)]
    calc |∫ θ in Ioo (-α) α, (‖q42 n T k θ‖ - ‖η' k θ‖)|
        ≤ ∫ θ in Ioo (-α) α, |‖q42 n T k θ‖ - ‖η' k θ‖| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ θ in Ioo (-α) α,
            (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))) := by
          refine setIntegral_mono_on ((hγ'_int k).sub (hη'_int k)).abs hmaj_int measurableSet_Ioo ?_
          intro θ hθ
          have hpos : 0 < 2 * T * Real.cos (θ / 2) :=
            lt_trans hR_pos (q45 hR_pos hRT hθ)
          have hgt := hγ_gt_2R1 k θ hθ
          have herr := hΦ_err _ hgt
          have hnorm_diff : |‖q42 n T k θ‖ - ‖η' k θ‖| ≤
              ‖Φ' (q41 n T k θ) - 1‖ * ‖q42 n T k θ‖ := by
            dsimp [η']
            rw [norm_mul, show ‖q42 n T k θ‖ - ‖Φ' (q41 n T k θ)‖ * ‖q42 n T k θ‖ =
              (1 - ‖Φ' (q41 n T k θ)‖) * ‖q42 n T k θ‖ by ring,
              abs_mul, abs_of_nonneg (norm_nonneg _)]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [abs_sub_comm]
            simpa [norm_one] using abs_norm_sub_norm_le (Φ' (q41 n T k θ)) 1
          have hprod_eq : (C_der / ‖q41 n T k θ‖ ^ 2) * ‖q42 n T k θ‖ =
              (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))) := by
            rw [q54 hR_pos hRT k]
            have hpow : ‖q41 n T k θ‖ ^ 2 * ‖q41 n T k θ‖ ^ (n - 1) =
                (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) := by
              rw [← pow_add, show 2 + (n - 1) = n + 1 by omega,
                q49 hR_pos hRT k hθ, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
              congr 1
              push_cast
              field_simp [hn_pos.ne']
            calc C_der / ‖q41 n T k θ‖ ^ 2 * (T / ((n : ℝ) * ‖q41 n T k θ‖ ^ (n - 1)))
                = (C_der / (n : ℝ)) * (T / (‖q41 n T k θ‖ ^ 2 * ‖q41 n T k θ‖ ^ (n - 1))) := by ring
              _ = (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))) := by rw [hpow]
          calc |‖q42 n T k θ‖ - ‖η' k θ‖|
              ≤ ‖Φ' (q41 n T k θ) - 1‖ * ‖q42 n T k θ‖ := hnorm_diff
            _ ≤ (C_der / ‖q41 n T k θ‖ ^ 2) * ‖q42 n T k θ‖ :=
                mul_le_mul_of_nonneg_right herr (norm_nonneg _)
            _ = (C_der / (n : ℝ)) * (T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ))) := hprod_eq
      _ = (C_der / (n : ℝ)) * ∫ θ in Ioo (-α) α, T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) := by
          rw [integral_const_mul]
  have hsum_le : |∑ k : Fin n, ((∫ θ in Ioo (-α) α, ‖q42 n T k θ‖) -
        (∫ θ in Ioo (-α) α, ‖η' k θ‖))| ≤
      C_der * Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) := by
    calc |∑ k : Fin n, ((∫ θ in Ioo (-α) α, ‖q42 n T k θ‖) -
            (∫ θ in Ioo (-α) α, ‖η' k θ‖))|
        ≤ ∑ k : Fin n, |(∫ θ in Ioo (-α) α, ‖q42 n T k θ‖) -
            (∫ θ in Ioo (-α) α, ‖η' k θ‖)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (C_der / (n : ℝ)) *
            ∫ θ in Ioo (-α) α, T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = C_der * ∫ θ in Ioo (-α) α, T / (2 * T * Real.cos (θ / 2)) ^ (1 + 1 / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
      _ ≤ C_der * (Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (q59 hn hR_pos hRT) hC_der
      _ = C_der * Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) := by ring
  have hfinal : C_der * Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) ≤ ε := by
    have hratio : Real.pi / (2 * R) ≤ (ε / (C_der * Real.pi * (n : ℝ) + 1)) ^ n := by
      have h1 : Real.pi / (2 * R) ≤ Real.pi / (2 * R_tail) :=
        div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
      have h2 : Real.pi / (2 * R_tail) = (ε / (C_der * Real.pi * (n : ℝ) + 1)) ^ n := by
        dsimp [R_tail]
        rw [div_pow, div_pow]
        field_simp [hpi.ne', hε.ne', (show (0 : ℝ) < C_der * Real.pi * (n : ℝ) + 1 by positivity).ne']
      linarith
    have hpow : (Real.pi / (2 * R)) ^ (1 / (n : ℝ)) ≤ ε / (C_der * Real.pi * (n : ℝ) + 1) := by
      calc (Real.pi / (2 * R)) ^ (1 / (n : ℝ))
          ≤ ((ε / (C_der * Real.pi * (n : ℝ) + 1)) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hratio (by positivity)
        _ = ε / (C_der * Real.pi * (n : ℝ) + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    calc C_der * Real.pi * (n : ℝ) * (Real.pi / (2 * R)) ^ (1 / (n : ℝ))
        ≤ C_der * Real.pi * (n : ℝ) * (ε / (C_der * Real.pi * (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (C_der * Real.pi * (n : ℝ) + 1) * (ε / (C_der * Real.pi * (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact le_trans hsum_le hfinal

end
end OMA.Erdos114FarPartTailBound

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMA.Erdos114FarPartTailBound.q61
