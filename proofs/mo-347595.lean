import OMAStatements.S_mo_347595
import Mathlib

/-!
# Positive part of Cauchy sequence of Sobolev functions is again Cauchy

Proof of `OMA.S_mo_347595.main`:
If `p ≥ 1` and `(f_k)` is a sequence of `C^∞(B)` functions Cauchy in `W^{1,p}(B)` on the unit
ball `B ⊂ ℝⁿ`, then:
1. By `L^p` completeness, `f_k → f` and `∂_i f_k → g_i` in `L^p(B)`.
2. For smooth `f_k`, testing `ψ_δ ∘ f_k` with `ψ_δ(t) = 1_{t>0} (√(t²+δ²) - δ)` against compactly
   supported test functions and letting `δ → 0⁺` shows `f_k⁺` has weak gradient
   `1_{f_k > 0} ∂_i f_k` (Stampacchia).
3. Testing `η_ε(f_k) = ε arctan(f_k / ε)` against compactly supported test functions, passing to
   an a.e.-convergent subsequence `f_{σ(m)} → f`, and letting `ε → 0⁺` via dominated convergence
   gives `g_i = 0` a.e. on `{f = 0}`.
4. Hence `1_{f_k > 0} ∂_i f_k → 1_{f > 0} g_i` in `L^p(B)` by a truncation and Markov cutoff
   estimate, so `(f_k⁺)` is Cauchy in `W^{1,p}(B)`.
-/

namespace OMA.P_mo_347595

open OMA.S_mo_347595
open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

private noncomputable abbrev Bvol (n : ℕ) : Measure (Space n) := volume.restrict (unitBall n)
private abbrev Fn (n : ℕ) : Type := Space n → ℝ
private abbrev qof (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal p
private abbrev AESM {α : Type*} {m : MeasurableSpace α} (f : α → ℝ) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ

private lemma isOpen_unitBall (n : ℕ) : IsOpen (unitBall n) :=
  isOpen_lt (continuous_finsetSum _ fun _ _ => (continuous_apply _).pow 2) continuous_const

private lemma unitBall_subset_pi_Icc (n : ℕ) :
    unitBall n ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
  intro x hx i _
  have hle : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hlt : (x i) ^ 2 < 1 := lt_of_le_of_lt hle hx
  have habs : |x i| < 1 := by rwa [← sq_lt_one_iff_abs_lt_one]
  exact abs_le.mp habs.le

private instance finiteMeasure_unitBall (n : ℕ) :
    IsFiniteMeasure (Bvol n) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (unitBall_subset_pi_Icc n)) hK.measure_lt_top

private lemma integrable_of_memLp {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {u : Fn n}
    (hu : MemLp u (qof p) (Bvol n)) :
    Integrable u (Bvol n) := by
  have hp1 : (1 : ℝ≥0∞) ≤ qof p := by simpa using ENNReal.ofReal_le_ofReal hp
  exact memLp_one_iff_integrable.mp (hu.mono_exponent hp1)

private lemma continuousOn_partialDeriv {n : ℕ} (i : Fin n) {u : Fn n}
    (hu : ContDiffOn ℝ ∞ u (unitBall n)) :
    ContinuousOn (partialDeriv i u) (unitBall n) := by
  intro y hy
  have huy : ContDiffAt ℝ ∞ u y := (hu y hy).contDiffAt ((isOpen_unitBall n).mem_nhds hy)
  have hfderiv : ContinuousAt (fderiv ℝ u) y := huy.continuousAt_fderiv (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.continuousAt.comp
    hfderiv).continuousWithinAt

private lemma continuous_partialDeriv_test {n : ℕ} (i : Fin n) {φ : Fn n}
    (hφ : ContDiff ℝ ∞ φ) : Continuous (partialDeriv i φ) := by
  show Continuous (fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ)))
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
    (hφ.continuous_fderiv (by simp))

private lemma fderiv_eq_zero_of_notMem_tsupport {n : ℕ} {φ : Fn n} {x : Space n}
    (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 := by
  have h_ev : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [h_ev.fderiv_eq]
  simp

private lemma exists_bound_smoothTest {n : ℕ} {φ : Fn n}
    (hφ : IsSmoothTest (unitBall n) φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hφ.2.1.bddAbove_image hφ.1.continuous.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma indicator_tsupport_eq {n : ℕ} {φ F : Fn n}
    (hF : ∀ x ∉ tsupport φ, F x = 0) :
    (tsupport φ).indicator F = F := by
  ext x
  by_cases hxK : x ∈ tsupport φ
  · simp [Set.indicator_of_mem hxK]
  · simp [Set.indicator_of_notMem hxK, hF x hxK]

private lemma integrableOn_of_integrableOn_tsupport {n : ℕ} {φ F : Fn n}
    (hφ : IsSmoothTest (unitBall n) φ) (hK : IntegrableOn F (tsupport φ))
    (hF : ∀ x ∉ tsupport φ, F x = 0) : IntegrableOn F (unitBall n) := by
  rw [← indicator_tsupport_eq hF]
  exact (hK.integrable_indicator hφ.2.1.measurableSet).integrableOn

private lemma integrableOn_norm_partialDeriv_test {n : ℕ} (i : Fin n) {φ : Fn n}
    (hφ : IsSmoothTest (unitBall n) φ) :
    Integrable (fun x => ‖partialDeriv i φ x‖) (Bvol n) := by
  have hdφ : Continuous (fun y => ‖partialDeriv i φ y‖) :=
    continuous_norm.comp (continuous_partialDeriv_test i hφ.1)
  have hK_int : IntegrableOn (fun x => ‖partialDeriv i φ x‖) (tsupport φ) :=
    hdφ.continuousOn.integrableOn_compact hφ.2.1
  exact integrableOn_of_integrableOn_tsupport hφ hK_int fun x hx => by
    simp [partialDeriv, fderiv_eq_zero_of_notMem_tsupport hx]

private lemma integrable_mul_smoothTest {n : ℕ} {h : Fn n}
    (hh : Integrable h (Bvol n))
    {φ : Fn n} (hφ : IsSmoothTest (unitBall n) φ) :
    Integrable (fun x => h x * φ x) (Bvol n) := by
  obtain ⟨C, _, hC⟩ := exists_bound_smoothTest hφ
  refine Integrable.mono' (hh.norm.const_mul C) ?_ ?_
  · exact hh.aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (h x))

private lemma integral_comp_mul_partialDeriv {n : ℕ} (i : Fin n)
    {u : Fn n} (hu : ContDiffOn ℝ ∞ u (unitBall n))
    {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {φ : Fn n} (hφ : IsSmoothTest (unitBall n) φ) :
    (∫ x in unitBall n, F (u x) * partialDeriv i φ x) =
      -(∫ x in unitBall n, F' (u x) * partialDeriv i u x * φ x) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    classical
    let B : Set (Space (m + 1)) := unitBall (m + 1)
    have hBo : IsOpen B := isOpen_unitBall (m + 1)
    have hφ_diff : ContDiff ℝ ∞ φ := hφ.1
    have hφ_sub : tsupport φ ⊆ B := hφ.2.2
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
    let w' : Space (m + 1) → Space (m + 1) →L[ℝ] ℝ := fun x =>
      if x ∈ B then
        F (u x) • fderiv ℝ φ x +
          φ x • (((1 : ℝ →L[ℝ] ℝ).smulRight (F' (u x))).comp (fderiv ℝ u x))
      else 0
    let fld : Fin (m + 1) → Space (m + 1) → ℝ := fun j x =>
      if j = i then F (u x) * φ x else 0
    let fld' : Fin (m + 1) → Space (m + 1) → Space (m + 1) →L[ℝ] ℝ := fun j x =>
      if j = i then w' x else 0
    have h_deriv : ∀ x, HasFDerivAt (fun y => F (u y) * φ y) (w' x) x := by
      intro x
      by_cases hxB : x ∈ B
      · have hu_at : ContDiffAt ℝ ∞ u x := (hu x hxB).contDiffAt (hBo.mem_nhds hxB)
        have hu_d : HasFDerivAt u (fderiv ℝ u x) x :=
          (hu_at.differentiableAt (by simp)).hasFDerivAt
        have hFu : HasFDerivAt (fun y => F (u y))
            (((1 : ℝ →L[ℝ] ℝ).smulRight (F' (u x))).comp (fderiv ℝ u x)) x :=
          HasFDerivAt.comp x (hF (u x)).hasFDerivAt hu_d
        have hφ_d : HasFDerivAt φ (fderiv ℝ φ x) x :=
          (hφ_diff.differentiable (by simp) x).hasFDerivAt
        have hmul := hFu.mul hφ_d
        have hw' : w' x = F (u x) • fderiv ℝ φ x +
            φ x • (((1 : ℝ →L[ℝ] ℝ).smulRight (F' (u x))).comp (fderiv ℝ u x)) := by
          simp [w', hxB]
        rw [hw']
        exact hmul
      · have hx_not : x ∉ tsupport φ := fun h => hxB (hφ_sub h)
        have h_ev : (fun y => F (u y) * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx_not] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        have h0 : HasFDerivAt (fun y => F (u y) * φ y) 0 x :=
          (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq h_ev
        simpa [w', hxB] using h0
    have hw'_cont : Continuous (fun x => w' x (Pi.single i (1 : ℝ))) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxB : x ∈ B
      · have h_on : ContinuousOn (fun y => F (u y) * partialDeriv i φ y +
            φ y * (F' (u y) * partialDeriv i u y)) B := by
          have hdφ_cont : ContinuousOn (partialDeriv i φ) B :=
            (continuous_partialDeriv_test i hφ_diff).continuousOn
          exact ((hF_cont.comp_continuousOn hu.continuousOn).mul hdφ_cont).add
            (hφ_diff.continuous.continuousOn.mul
              ((hF'.comp_continuousOn hu.continuousOn).mul (continuousOn_partialDeriv i hu)))
        have h_ev : (fun y => F (u y) * partialDeriv i φ y +
            φ y * (F' (u y) * partialDeriv i u y)) =ᶠ[𝓝 x]
            (fun y => w' y (Pi.single i (1 : ℝ))) := by
          filter_upwards [hBo.mem_nhds hxB] with y hy
          simp [w', hy, partialDeriv, mul_comm]
        exact (h_on.continuousAt (hBo.mem_nhds hxB)).congr h_ev
      · have hx_not : x ∉ tsupport φ := fun h => hxB (hφ_sub h)
        have h_ev : (fun _ : Space (m + 1) => (0 : ℝ)) =ᶠ[𝓝 x]
            (fun y => w' y (Pi.single i (1 : ℝ))) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx_not] with y hy
          have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
          have hdf0 : fderiv ℝ φ y = 0 := fderiv_eq_zero_of_notMem_tsupport hy
          by_cases hyB : y ∈ B
          · simp [w', hyB, hφ0, hdf0]
          · simp [w', hyB]
        exact continuousAt_const.congr h_ev
    let a : Space (m + 1) := fun _ => -1
    let b : Space (m + 1) := fun _ => 1
    have hle : a ≤ b := fun _ => by norm_num
    have hHc : ∀ j, ContinuousOn (fld j) (Set.Icc a b) := by
      intro j
      by_cases hj : j = i
      · subst hj
        intro x _
        apply ContinuousAt.continuousWithinAt
        by_cases hxB : x ∈ B
        · have h_on : ContinuousOn (fun y => F (u y) * φ y) B :=
            (hF_cont.comp_continuousOn hu.continuousOn).mul hφ_diff.continuous.continuousOn
          have h_ev : (fun y => F (u y) * φ y) =ᶠ[𝓝 x] fld j := by
            filter_upwards [hBo.mem_nhds hxB] with y _
            simp [fld]
          exact (h_on.continuousAt (hBo.mem_nhds hxB)).congr h_ev
        · have hx_not : x ∉ tsupport φ := fun h => hxB (hφ_sub h)
          have h_ev : (fun _ : Space (m + 1) => (0 : ℝ)) =ᶠ[𝓝 x] fld j := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx_not] with y hy
            simp [fld, image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr h_ev
      · simp only [fld, hj, ↓reduceIte]
        exact continuousOn_const
    have hHd : ∀ x ∈ (Set.pi Set.univ fun k => Set.Ioo (a k) (b k)) \ ∅,
        ∀ j, HasFDerivAt (fld j) (fld' j x) x := by
      intro x _ j
      by_cases hj : j = i
      · subst hj
        simpa [fld, fld'] using h_deriv x
      · simpa [fld, fld', hj] using hasFDerivAt_const (0 : ℝ) x
    have hsum_eq : (fun x => ∑ j : Fin (m + 1), fld' j x (Pi.single j (1 : ℝ))) =
        (fun x => w' x (Pi.single i (1 : ℝ))) := by
      ext x
      rw [Finset.sum_eq_single i]
      · simp [fld']
      · intro j _ hji
        simp [fld', hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hHi : IntegrableOn (fun x => ∑ j : Fin (m + 1), fld' j x (Pi.single j (1 : ℝ)))
        (Set.Icc a b) := by
      rw [hsum_eq]
      exact hw'_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
      a b hle fld fld' ∅ Set.countable_empty hHc hHd hHi
    have hface_zero : ∀ (j : Fin (m + 1)) (c : ℝ) (_ : c ^ 2 = 1) (x : Fin m → ℝ),
        fld j (Fin.insertNth j c x) = 0 := by
      intro j c hc x
      by_cases hj : j = i
      · subst hj
        have hnotB : Fin.insertNth j c x ∉ B := by
          intro hxB
          let v : Space (m + 1) := Fin.insertNth j c x
          have hxB' : (∑ k : Fin (m + 1), (v k) ^ 2) < (1 : ℝ) := hxB
          have hle_sum : (v j) ^ 2 ≤ ∑ k : Fin (m + 1), (v k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
          have hvj : v j = c := by simp [v]
          rw [hvj] at hle_sum
          linarith
        have hnot_supp : Fin.insertNth j c x ∉ tsupport φ := fun h => hnotB (hφ_sub h)
        simp [fld, image_eq_zero_of_notMem_tsupport hnot_supp]
      · simp [fld, hj]
    have hdiv0 : (∫ x in Set.Icc a b, w' x (Pi.single i (1 : ℝ))) = 0 := by
      rw [← hsum_eq, hdiv]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hb : ∀ x, fld j (Fin.insertNth j (b j) x) = 0 :=
        hface_zero j (b j) (by simp [b])
      have ha : ∀ x, fld j (Fin.insertNth j (a j) x) = 0 :=
        hface_zero j (a j) (by simp [a])
      simp [hb, ha]
    have hB_int : (∫ x in B, w' x (Pi.single i (1 : ℝ))) = 0 := by
      rw [← hdiv0, ← integral_indicator hBo.measurableSet, ← integral_indicator measurableSet_Icc]
      congr 1
      ext x
      by_cases hxB : x ∈ B
      · have hxIcc : x ∈ Set.Icc a b :=
          ⟨fun k => (unitBall_subset_pi_Icc (m + 1) hxB k trivial).1,
           fun k => (unitBall_subset_pi_Icc (m + 1) hxB k trivial).2⟩
        simp [hxB, hxIcc]
      · by_cases hxIcc : x ∈ Set.Icc a b
        · simp [hxB, hxIcc, w']
        · simp [hxB, hxIcc]
    have hB_eq : (∫ x in B, w' x (Pi.single i (1 : ℝ))) =
        ∫ x in B, (F (u x) * partialDeriv i φ x + F' (u x) * partialDeriv i u x * φ x) := by
      refine setIntegral_congr_fun hBo.measurableSet fun x hx => ?_
      simp [w', hx, partialDeriv]
      ring
    rw [hB_eq] at hB_int
    have h_int1 : IntegrableOn (fun x => F (u x) * partialDeriv i φ x) B := by
      have hFu : ContinuousOn (fun y => F (u y)) B :=
        hF_cont.comp_continuousOn hu.continuousOn
      have hdφ : Continuous (partialDeriv i φ) :=
        continuous_partialDeriv_test i hφ_diff
      have hK_int : IntegrableOn (fun x => F (u x) * partialDeriv i φ x) (tsupport φ) :=
        ((hFu.mono hφ_sub).mul hdφ.continuousOn).integrableOn_compact hφ.2.1
      have h_eq : (tsupport φ).indicator (fun x => F (u x) * partialDeriv i φ x) =
          (fun x => F (u x) * partialDeriv i φ x) := by
        ext x
        by_cases hxK : x ∈ tsupport φ
        · simp [Set.indicator_of_mem hxK]
        · simp [Set.indicator_of_notMem hxK, partialDeriv, fderiv_eq_zero_of_notMem_tsupport hxK]
      rw [← h_eq]
      exact (hK_int.integrable_indicator hφ.2.1.measurableSet).integrableOn
    have h_int2 : IntegrableOn (fun x => F' (u x) * partialDeriv i u x * φ x) B := by
      have hK_int : IntegrableOn (fun x => F' (u x) * partialDeriv i u x * φ x) (tsupport φ) :=
        (((hF'.comp_continuousOn hu.continuousOn).mono hφ_sub |>.mul
          ((continuousOn_partialDeriv i hu).mono hφ_sub)).mul
          hφ_diff.continuous.continuousOn).integrableOn_compact hφ.2.1
      exact integrableOn_of_integrableOn_tsupport hφ hK_int fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]
    rw [integral_add h_int1 h_int2] at hB_int
    exact eq_neg_of_add_eq_zero_left hB_int

private lemma weakGrad_eq_partialDeriv_ae {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {u : Fn n} (hu : ContDiffOn ℝ ∞ u (unitBall n))
    {g : Fin n → Fn n} (hg : HasWeakGradient (unitBall n) p u g) (i : Fin n) :
    g i =ᵐ[Bvol n] partialDeriv i u := by
  have hBo : IsOpen (unitBall n) := isOpen_unitBall n
  have h_loc_g : LocallyIntegrableOn (g i) (unitBall n) volume :=
    fun _ _ => ⟨unitBall n, self_mem_nhdsWithin, integrable_of_memLp hp (hg.2.1 i)⟩
  have h_loc_du : LocallyIntegrableOn (partialDeriv i u) (unitBall n) volume :=
    (continuousOn_partialDeriv i hu).locallyIntegrableOn hBo.measurableSet
  have h_ae : ∀ᵐ x ∂volume, x ∈ unitBall n → g i x - partialDeriv i u x = 0 := by
    refine hBo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h_loc_g.sub h_loc_du) ?_
    intro φ hφ_diff hφ_supp hφ_sub
    have hφ : IsSmoothTest (unitBall n) φ := ⟨hφ_diff, hφ_supp, hφ_sub⟩
    have h_ibp := integral_comp_mul_partialDeriv i hu
      (fun t => hasDerivAt_id t) continuous_const hφ
    have h_eq1 : (∫ x, φ x • (g i x - partialDeriv i u x)) =
        ∫ x in unitBall n, (g i x * φ x - partialDeriv i u x * φ x) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun hBo.measurableSet fun x _ => ?_
        simp [smul_eq_mul]
        ring
      · intro x hx
        have hx_not : x ∉ tsupport φ := fun h => hx (hφ_sub h)
        simp [image_eq_zero_of_notMem_tsupport hx_not]
    have h_int_g : IntegrableOn (fun x => g i x * φ x) (unitBall n) :=
      integrable_mul_smoothTest (integrable_of_memLp hp (hg.2.1 i)) hφ
    have h_int_du : IntegrableOn (fun x => partialDeriv i u x * φ x) (unitBall n) := by
      have hK_int : IntegrableOn (fun x => partialDeriv i u x * φ x) (tsupport φ) :=
        (((continuousOn_partialDeriv i hu).mono hφ_sub).mul
          hφ_diff.continuous.continuousOn).integrableOn_compact hφ_supp
      exact integrableOn_of_integrableOn_tsupport hφ hK_int fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]
    rw [h_eq1, integral_sub h_int_g h_int_du]
    have h_weak := hg.2.2 i φ hφ
    have h_du_eq : (∫ x in unitBall n, partialDeriv i u x * φ x) =
        -(∫ x in unitBall n, u x * partialDeriv i φ x) := by
      have := h_ibp
      simp only [id_eq, one_mul] at this
      linarith
    linarith
  change ∀ᵐ x ∂Bvol n, g i x = partialDeriv i u x
  rw [ae_restrict_iff' hBo.measurableSet]
  filter_upwards [h_ae] with x hx hxb
  exact sub_eq_zero.mp (hx hxb)

private noncomputable def psi (δ t : ℝ) : ℝ :=
  if 0 < t then Real.sqrt (t ^ 2 + δ ^ 2) - δ else 0

private noncomputable def psiDeriv (δ t : ℝ) : ℝ :=
  max t 0 / Real.sqrt (t ^ 2 + δ ^ 2)

private lemma hasDerivAt_psi {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (psi δ) (psiDeriv δ t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : psi δ =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      have hs' : s < 0 := hs
      simp [psi, not_lt.mpr hs'.le]
    have hpd : psiDeriv δ t = 0 := by simp [psiDeriv, max_eq_right ht.le]
    rw [hpd]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hpd : psiDeriv δ 0 = 0 := by simp [psiDeriv]
    rw [hpd, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun s : ℝ => |s| / δ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      by_cases hspos : 0 < s
      · have hnonneg : 0 ≤ Real.sqrt (s ^ 2 + δ ^ 2) - δ :=
          sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith))
        have hsq : (Real.sqrt (s ^ 2 + δ ^ 2) - δ) * (Real.sqrt (s ^ 2 + δ ^ 2) + δ) = s ^ 2 := by
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + δ ^ 2)]
        have hden : δ ≤ Real.sqrt (s ^ 2 + δ ^ 2) + δ :=
          le_add_of_nonneg_left (Real.sqrt_nonneg _)
        have hslope : ‖s⁻¹ • (psi δ (0 + s) - psi δ 0)‖ =
            s / (Real.sqrt (s ^ 2 + δ ^ 2) + δ) := by
          have hpos_den : 0 < Real.sqrt (s ^ 2 + δ ^ 2) + δ := by positivity
          have heq : s⁻¹ * (Real.sqrt (s ^ 2 + δ ^ 2) - δ) =
              s / (Real.sqrt (s ^ 2 + δ ^ 2) + δ) := by
            field_simp
            nlinarith [hsq]
          simp only [zero_add, psi, hspos, ↓reduceIte, lt_irrefl, sub_zero, smul_eq_mul,
            Real.norm_eq_abs]
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hspos.le) hnonneg)]
          exact heq
        rw [hslope, abs_of_pos hspos]
        exact div_le_div_of_nonneg_left hspos.le hδ hden
      · simp [psi, hspos]
        positivity
    · have h0 : Tendsto (fun s : ℝ => |s| / δ) (𝓝[≠] 0) (𝓝 (|0| / δ)) :=
        ((continuous_abs.div_const δ).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
  · have h_ev : psi δ =ᶠ[𝓝 t] (fun s => Real.sqrt (s ^ 2 + δ ^ 2) - δ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs' : 0 < s := hs
      simp [psi, hs']
    have h1 : HasDerivAt (fun s => s ^ 2 + δ ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).add_const (δ ^ 2)
    have h2 : HasDerivAt (fun s => Real.sqrt (s ^ 2 + δ ^ 2) - δ)
        ((2 * t) / (2 * Real.sqrt (t ^ 2 + δ ^ 2))) t :=
      (h1.sqrt (by positivity)).sub_const δ
    have hpd : psiDeriv δ t = (2 * t) / (2 * Real.sqrt (t ^ 2 + δ ^ 2)) := by
      simp only [psiDeriv, max_eq_left ht.le]
      have hsq : Real.sqrt (t ^ 2 + δ ^ 2) ≠ 0 := by positivity
      field_simp
    rw [hpd]
    exact h2.congr_of_eventuallyEq h_ev

private lemma continuous_psiDeriv {δ : ℝ} (hδ : 0 < δ) : Continuous (psiDeriv δ) := by
  unfold psiDeriv
  exact (continuous_id.max continuous_const).div
    (((continuous_id.pow 2).add continuous_const).sqrt) (fun t => by positivity)

private lemma abs_psi_sub_max_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |psi δ t - max t 0| ≤ δ := by
  by_cases ht : 0 < t
  · have hlo : t ≤ Real.sqrt (t ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hhi : Real.sqrt (t ^ 2 + δ ^ 2) ≤ t + δ :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    simp only [psi, ht, ↓reduceIte, max_eq_left ht.le]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [psi, ht, max_eq_right (not_lt.mp ht), hδ.le]

private lemma abs_psiDeriv_le_one {δ : ℝ} (t : ℝ) : |psiDeriv δ t| ≤ 1 := by
  have h0 : 0 ≤ psiDeriv δ t := div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg h0]
  by_cases hden : Real.sqrt (t ^ 2 + δ ^ 2) = 0
  · simp [psiDeriv, hden]
  · refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    exact Real.le_sqrt_of_sq_le (by
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht]; nlinarith
      · rw [max_eq_right (le_of_not_ge ht)]; nlinarith)

private lemma tendsto_psiDeriv (t : ℝ) :
    Tendsto (fun m : ℕ => psiDeriv (1 / ((m : ℝ) + 1)) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte, psiDeriv, max_eq_left ht.le]
    have hδ : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.pow 2
    have hsq : Tendsto (fun m : ℕ => Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2))
        atTop (𝓝 (Real.sqrt (t ^ 2 + 0))) :=
      (tendsto_const_nhds.add hδ).sqrt
    have hlim : Real.sqrt (t ^ 2 + 0) = t := by simp [Real.sqrt_sq ht.le]
    rw [hlim] at hsq
    have hdiv : Tendsto (fun m : ℕ => t / Real.sqrt (t ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2))
        atTop (𝓝 (t / t)) := tendsto_const_nhds.div hsq ht.ne'
    simpa [div_self ht.ne'] using hdiv
  · simp [ht, psiDeriv, max_eq_right (not_lt.mp ht)]

private lemma hasWeakGradient_pos {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {u : Fn n} (hu : ContDiffOn ℝ ∞ u (unitBall n))
    {g : Fin n → Fn n} (hg : HasWeakGradient (unitBall n) p u g) :
    HasWeakGradient (unitBall n) p (fun x => max (u x) 0)
      (fun i x => if 0 < u x then g i x else 0) := by
  let B := unitBall n
  let μ := volume.restrict B
  have hBo : IsOpen B := isOpen_unitBall n
  have h_pos_meas : MeasurableSet {x ∈ B | 0 < u x} :=
    (hu.continuousOn.isOpen_inter_preimage hBo isOpen_Ioi).measurableSet
  refine ⟨?_, ?_, ?_⟩
  · refine hg.1.mono ?_ (ae_of_all _ fun x => ?_)
    · exact (hg.1.aestronglyMeasurable.aemeasurable.sup aemeasurable_const).aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [le_max_right (u x) 0, abs_nonneg (u x)],
        max_le (le_abs_self _) (abs_nonneg _)⟩
  · intro i
    have h_eq : {x ∈ B | 0 < u x}.indicator (g i) =ᵐ[μ] (fun x => if 0 < u x then g i x else 0) := by
      change ∀ᵐ x ∂volume.restrict B, _
      rw [ae_restrict_iff' hBo.measurableSet]
      filter_upwards with x hxB
      by_cases hux : 0 < u x
      · simp [Set.indicator, hxB, hux]
      · simp [Set.indicator, hux]
    have h_meas : AESM (fun x => if 0 < u x then g i x else 0) μ :=
      ((hg.2.1 i).1.indicator h_pos_meas).congr h_eq
    refine (hg.2.1 i).mono h_meas (ae_of_all _ fun x => ?_)
    dsimp only
    split_ifs <;> simp
  · intro i φ hφ
    have h_eq_rhs : (∫ x in B, (if 0 < u x then g i x else 0) * φ x) =
        ∫ x in B, (if 0 < u x then 1 else 0) * partialDeriv i u x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [weakGrad_eq_partialDeriv_ae hp hu hg i] with x hx
      rw [hx]
      split_ifs <;> simp
    rw [h_eq_rhs]
    have h_lhs : Tendsto (fun m : ℕ =>
        ∫ x in B, psi (1 / ((m : ℝ) + 1)) (u x) * partialDeriv i φ x) atTop
        (𝓝 (∫ x in B, max (u x) 0 * partialDeriv i φ x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => (‖u x‖ + 1) * ‖partialDeriv i φ x‖) ?_ ?_ ?_ ?_
      · intro m
        have hδ : 0 < (1 / ((m : ℝ) + 1) : ℝ) := by positivity
        have hψ_cont : Continuous (psi (1 / ((m : ℝ) + 1))) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_psi hδ t).continuousAt
        have hψu_meas : AESM (fun x => psi (1 / ((m : ℝ) + 1)) (u x)) μ := by
          have hu_meas : AESM u μ := hg.1.aestronglyMeasurable
          exact (hψ_cont.measurable.comp_aemeasurable hu_meas.aemeasurable).aestronglyMeasurable
        have hdφ_cont : Continuous (partialDeriv i φ) :=
          continuous_partialDeriv_test i hφ.1
        exact hψu_meas.mul hdφ_cont.aestronglyMeasurable
      · have hdφ_meas : Continuous (fun x => ‖partialDeriv i φ x‖) :=
          continuous_norm.comp (continuous_partialDeriv_test i hφ.1)
        obtain ⟨D, hD⟩ := hφ.2.1.bddAbove_image hdφ_meas.continuousOn
        let M := max D 0
        have hM : ∀ x, ‖partialDeriv i φ x‖ ≤ M := fun x => by
          by_cases hxK : x ∈ tsupport φ
          · exact (hD ⟨x, hxK, rfl⟩).trans (le_max_left _ _)
          · simp [partialDeriv, fderiv_eq_zero_of_notMem_tsupport hxK, M]
        have hu1 : Integrable (fun x => (‖u x‖ + 1) * M) μ :=
          ((integrable_of_memLp hp hg.1).norm.add (integrable_const 1)).mul_const M
        refine Integrable.mono' hu1 ?_ ?_
        · exact ((hg.1.aestronglyMeasurable.norm.add aestronglyMeasurable_const).mul
            hdφ_meas.aestronglyMeasurable)
        · filter_upwards with x
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hM x) (by positivity)
      · intro m
        have hδ : 0 < (1 / ((m : ℝ) + 1) : ℝ) := by positivity
        have hδ1 : (1 / ((m : ℝ) + 1) : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
        filter_upwards with x
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 := abs_psi_sub_max_le hδ (u x)
        have hmax : |max (u x) 0| ≤ ‖u x‖ := by
          simp only [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [le_max_right (u x) 0, abs_nonneg (u x)],
            max_le (le_abs_self _) (abs_nonneg _)⟩
        calc ‖psi (1 / ((m : ℝ) + 1)) (u x)‖
            = |psi (1 / ((m : ℝ) + 1)) (u x)| := Real.norm_eq_abs _
          _ ≤ |psi (1 / ((m : ℝ) + 1)) (u x) - max (u x) 0| + |max (u x) 0| := by
            simpa [sub_add_cancel] using
              abs_add_le (psi (1 / ((m : ℝ) + 1)) (u x) - max (u x) 0) (max (u x) 0)
          _ ≤ 1 + ‖u x‖ := by linarith
          _ = ‖u x‖ + 1 := add_comm _ _
      · filter_upwards with x
        refine Tendsto.mul ?_ tendsto_const_nhds
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Real.norm_eq_abs] using abs_psi_sub_max_le (by positivity) (u x)
    have h_rhs : Tendsto (fun m : ℕ =>
        -(∫ x in B, psiDeriv (1 / ((m : ℝ) + 1)) (u x) * partialDeriv i u x * φ x)) atTop
        (𝓝 (-(∫ x in B, (if 0 < u x then 1 else 0) * partialDeriv i u x * φ x))) := by
      refine Tendsto.neg ?_
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖partialDeriv i u x * φ x‖) ?_ ?_ ?_ ?_
      · intro m
        have hδ : 0 < (1 / ((m : ℝ) + 1) : ℝ) := by positivity
        have hψd_meas : AESM (fun x => psiDeriv (1 / ((m : ℝ) + 1)) (u x)) μ :=
          ((continuous_psiDeriv hδ).measurable.comp_aemeasurable
            hg.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        have hdu_meas : AESM (partialDeriv i u) μ :=
          ((continuousOn_partialDeriv i hu).aestronglyMeasurable hBo.measurableSet)
        exact (hψd_meas.mul hdu_meas).mul hφ.1.continuous.aestronglyMeasurable
      · have hdu_loc : IntegrableOn (fun x => partialDeriv i u x * φ x) B := by
          have hK_int : IntegrableOn (fun x => partialDeriv i u x * φ x) (tsupport φ) :=
            (((continuousOn_partialDeriv i hu).mono hφ.2.2).mul
              hφ.1.continuous.continuousOn).integrableOn_compact hφ.2.1
          exact integrableOn_of_integrableOn_tsupport hφ hK_int fun x hx => by
            simp [image_eq_zero_of_notMem_tsupport hx]
        exact hdu_loc.norm
      · intro m
        filter_upwards with x
        rw [mul_assoc, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_eq_abs] using abs_psiDeriv_le_one (u x))
      · filter_upwards with x
        exact ((tendsto_psiDeriv (u x)).mul tendsto_const_nhds).mul tendsto_const_nhds
    have h_eq_seq : ∀ m : ℕ,
        (∫ x in B, psi (1 / ((m : ℝ) + 1)) (u x) * partialDeriv i φ x) =
        -(∫ x in B, psiDeriv (1 / ((m : ℝ) + 1)) (u x) * partialDeriv i u x * φ x) :=
      fun m => integral_comp_mul_partialDeriv i hu (hasDerivAt_psi (by positivity))
        (continuous_psiDeriv (by positivity)) hφ
    exact tendsto_nhds_unique (h_lhs.congr fun m => h_eq_seq m) h_rhs

private noncomputable def eta (ε t : ℝ) : ℝ := ε * Real.arctan (t / ε)
private noncomputable def etaDeriv (ε t : ℝ) : ℝ := 1 / (1 + (t / ε) ^ 2)

private lemma hasDerivAt_eta {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (eta ε) (etaDeriv ε t) t := by
  have h1 : HasDerivAt (fun s => Real.arctan (s / ε)) (1 / (1 + (t / ε) ^ 2) * (1 / ε)) t := by
    have ht : HasDerivAt (fun s : ℝ => s / ε) (1 / ε) t := by
      simpa [one_div] using (hasDerivAt_id t).div_const ε
    exact (Real.hasDerivAt_arctan (t / ε)).comp t ht
  have h2 := h1.const_mul ε
  have heq : ε * (1 / (1 + (t / ε) ^ 2) * (1 / ε)) = etaDeriv ε t := by
    simp only [etaDeriv]
    field_simp
  rwa [heq] at h2

private lemma continuous_etaDeriv (ε : ℝ) : Continuous (etaDeriv ε) := by
  unfold etaDeriv
  exact continuous_const.div (continuous_const.add ((continuous_id.div_const ε).pow 2))
    (fun t => by positivity)

private lemma continuous_eta (ε : ℝ) : Continuous (eta ε) := by
  unfold eta
  exact continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const ε))

private lemma measurable_ite_pos :
    Measurable (fun z : ℝ × ℝ => if 0 < z.1 then z.2 else 0) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_snd measurable_const

private lemma measurable_ite_abs_le (d : ℕ) :
    Measurable (fun z : ℝ × ℝ =>
      if 0 < |z.1| ∧ |z.1| ≤ 1 / ((d : ℝ) + 1) then z.2 else 0) :=
  Measurable.ite
    ((measurableSet_lt measurable_const (measurable_abs.comp measurable_fst)).inter
      (measurableSet_le (measurable_abs.comp measurable_fst) measurable_const))
    measurable_snd measurable_const

private lemma abs_eta_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |eta ε t| ≤ ε * (Real.pi / 2) := by
  simp only [eta, abs_mul, abs_of_pos hε]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

private lemma abs_etaDeriv_le_one (ε t : ℝ) : |etaDeriv ε t| ≤ 1 := by
  unfold etaDeriv
  have hpos : 0 < 1 + (t / ε) ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg zero_le_one hpos.le)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) hpos.le

private lemma tendsto_etaDeriv (t : ℝ) :
    Tendsto (fun m : ℕ => etaDeriv (1 / ((m : ℝ) + 1)) t) atTop (𝓝 (if t = 0 then 1 else 0)) := by
  by_cases ht : t = 0
  · simp [ht, etaDeriv]
  · simp only [ht, ↓reduceIte, etaDeriv]
    have h_at : Tendsto (fun m : ℕ => 1 + (t / (1 / ((m : ℝ) + 1))) ^ 2) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (max b 0 / t ^ 2)
      refine ⟨N, fun m hm => ?_⟩
      have hm_cast : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hdiv : (t / (1 / ((m : ℝ) + 1))) ^ 2 = t ^ 2 * ((m : ℝ) + 1) ^ 2 := by
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [hdiv]
      have h1 : max b 0 < t ^ 2 * (N : ℝ) := by
        have := (div_lt_iff₀ ht2).mp hN
        linarith
      have h2 : (N : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [le_max_left b 0]
    exact tendsto_const_nhds.div_atTop h_at

private lemma cauchy_eLpNorm_limit {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {u : ℕ → Fn n}
    (hu : ∀ k, MemLp (u k) (qof p) (Bvol n))
    (hcau : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k, N ≤ j → N ≤ k →
      eLpNorm (fun x => u j x - u k x) (qof p) (Bvol n) <
        ENNReal.ofReal ε) :
    ∃ u_lim : Fn n, MemLp u_lim (qof p) (Bvol n) ∧
      Tendsto (fun k => eLpNorm (fun x => u k x - u_lim x) (qof p)
        (Bvol n)) atTop (𝓝 0) := by
  let μ := Bvol n
  let q := qof p
  have hq1 : (1 : ℝ≥0∞) ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have h_sub_exists : ∀ m : ℕ, ∃ N : ℕ, ∀ j k, N ≤ j → N ≤ k →
      eLpNorm (fun x => u j x - u k x) q μ < ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
    fun m => hcau ((1 / 2 : ℝ) ^ m) (by positivity)
  choose N_of hN_of using h_sub_exists
  let seq : ℕ → ℕ := Nat.rec (N_of 0) fun m acc => max (acc + 1) (N_of (m + 1))
  have h_seq_ge : ∀ m, N_of m ≤ seq m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have h_seq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun m =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let B : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal ((1 / 2 : ℝ) ^ m)
  have hB : ∑' m, B m ≠ ⊤ := by
    have h_eq : B = fun m => (2⁻¹ : ℝ≥0∞) ^ m := by
      ext m
      simp only [B, one_div]
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [h_eq, ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr
      (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2))).ne'
  have h_cau_sub : ∀ M j k : ℕ, M ≤ j → M ≤ k →
      eLpNorm (u (seq j) - u (seq k)) q μ < B M := fun M j k hj hk =>
    hN_of M (seq j) (seq k) ((h_seq_ge M).trans (h_seq_mono.monotone hj))
      ((h_seq_ge M).trans (h_seq_mono.monotone hk))
  obtain ⟨u_lim, hu_lim, h_tend_sub⟩ :=
    MeasureTheory.Lp.cauchy_complete_eLpNorm hq1 (fun m => hu (seq m)) hB h_cau_sub
  refine ⟨u_lim, hu_lim, ?_⟩
  rw [ENNReal.tendsto_atTop_zero] at h_tend_sub ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := h_tend_sub (ε / 2) (ENNReal.half_pos hε.ne')
  have h_lim0 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 := (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp h0
    rw [ENNReal.ofReal_zero] at h1
    exact h1
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp h_lim0) (ε / 2) (ENNReal.half_pos hε.ne')
  let L := max M K
  refine ⟨seq L, fun k hk => ?_⟩
  have h_tri : eLpNorm (u k - u_lim) q μ ≤
      eLpNorm (u k - u (seq L)) q μ + eLpNorm (u (seq L) - u_lim) q μ := by
    have h_eq : (fun x => u k x - u_lim x) =
        (fun x => u k x - u (seq L) x) + (fun x => u (seq L) x - u_lim x) := by
      ext x
      simp only [Pi.add_apply]
      ring
    change eLpNorm (fun x => u k x - u_lim x) q μ ≤ _
    rw [h_eq]
    exact eLpNorm_add_le ((hu k).1.sub (hu (seq L)).1) ((hu (seq L)).1.sub hu_lim.1) hq1
  have h1 : eLpNorm (u k - u (seq L)) q μ < B L :=
    hN_of L k (seq L) ((h_seq_ge L).trans hk) (h_seq_ge L)
  have hBL : B L ≤ ε / 2 := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hK K le_rfl)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right M K)
  have h2 : eLpNorm (u (seq L) - u_lim) q μ ≤ ε / 2 := hM L (le_max_left M K)
  have h_le : eLpNorm (u k - u_lim) q μ ≤ ε / 2 + ε / 2 :=
    h_tri.trans (add_le_add (h1.le.trans hBL) h2)
  have h_le' : eLpNorm (u k - u_lim) q μ ≤ ε := by
    simpa [ENNReal.add_halves] using h_le
  exact h_le'

private lemma tendsto_integral_norm_zero_of_tendsto_eLpNorm {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {h : ℕ → Fn n} (h_meas : ∀ k, AESM (h k) (Bvol n))
    (h_tend : Tendsto (fun k => eLpNorm (h k) (qof p) (Bvol n))
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in unitBall n, ‖h k x‖) atTop (𝓝 0) := by
  let μ := Bvol n
  let q := qof p
  have hq1 : (1 : ℝ≥0∞) ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hC_top : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ := by
    have h_univ : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    exact ENNReal.rpow_ne_top_of_nonneg (by
      have hqp : 1 ≤ q.toReal := by
        rw [ENNReal.toReal_ofReal (by linarith)]
        exact hp
      have : 1 / q.toReal ≤ 1 := div_le_one_of_le₀ hqp (by linarith)
      simp only [one_div, ENNReal.toReal_one, inv_one] at this ⊢
      linarith) h_univ
  have h_le : ∀ k, eLpNorm (h k) 1 μ ≤
      eLpNorm (h k) q μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) :=
    fun k => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 (h_meas k)
  have h_zero_mul : Tendsto (fun k =>
      eLpNorm (h k) q μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h_tend (Or.inr hC_top)
  have h_e1 : Tendsto (fun k => eLpNorm (h k) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero_mul
      (fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) h_le
  have h_toReal : Tendsto (fun k => (eLpNorm (h k) 1 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_e1
  refine h_toReal.congr fun k => ?_
  rw [toReal_eLpNorm (h_meas k), lpNorm_one_eq_integral_norm (h_meas k)]

private lemma limit_weakGrad_vanishes_on_zero_set {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : ℕ → Fn n} (hf_smooth : ∀ k, ContDiffOn ℝ ∞ (f k) (unitBall n))
    {g : ℕ → Fin n → Fn n} (hg : ∀ k, HasWeakGradient (unitBall n) p (f k) (g k))
    {f_lim : Fn n} (hf_lim : MemLp f_lim (qof p) (Bvol n))
    (hf_tend : Tendsto (fun k => eLpNorm (fun x => f k x - f_lim x) (qof p)
      (Bvol n)) atTop (𝓝 0))
    (i : Fin n) {g_lim : Fn n}
    (hg_lim : MemLp g_lim (qof p) (Bvol n))
    (hg_tend : Tendsto (fun k => eLpNorm (fun x => g k i x - g_lim x) (qof p)
      (Bvol n)) atTop (𝓝 0)) :
    ∀ᵐ x ∂(Bvol n), f_lim x = 0 → g_lim x = 0 := by
  let B := unitBall n
  let μ := volume.restrict B
  let q := qof p
  have hBo : IsOpen B := isOpen_unitBall n
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have h_inMeas : TendstoInMeasure μ f atTop f_lim :=
    tendstoInMeasure_of_tendsto_eLpNorm hq0 (fun k => (hg k).1.1) hf_lim.1 hf_tend
  obtain ⟨σ, hσ_mono, hσ_ae⟩ := h_inMeas.exists_seq_tendsto_ae'
  have h_g_int : Integrable g_lim μ := integrable_of_memLp hp hg_lim
  have h_ae : ∀ᵐ x ∂volume, x ∈ B → (if f_lim x = 0 then g_lim x else 0) = 0 := by
    have h_loc : LocallyIntegrableOn (fun x => if f_lim x = 0 then g_lim x else 0) B volume := by
      have h_meas : AESM (fun x => if f_lim x = 0 then g_lim x else 0) μ := by
        have h_bor : Measurable (fun z : ℝ × ℝ => if z.1 = 0 then z.2 else 0) :=
          Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage measurable_fst)
            measurable_snd measurable_const
        exact (h_bor.comp_aemeasurable (hf_lim.1.aemeasurable.prodMk
          hg_lim.1.aemeasurable)).aestronglyMeasurable
      exact fun _ _ => ⟨B, self_mem_nhdsWithin, h_g_int.mono h_meas (ae_of_all _ fun x => by
        split_ifs <;> simp)⟩
    refine hBo.ae_eq_zero_of_integral_contDiff_smul_eq_zero h_loc ?_
    intro φ hφ_diff hφ_supp hφ_sub
    have hφ : IsSmoothTest B φ := ⟨hφ_diff, hφ_supp, hφ_sub⟩
    obtain ⟨C, hC0, hC⟩ := exists_bound_smoothTest hφ
    have htriple : ∀ (x : Space n) (a b : ℝ), ‖a‖ ≤ 1 → ‖a‖ * ‖b‖ * ‖φ x‖ ≤ C * ‖b‖ := by
      intro x a b ha
      calc ‖a‖ * ‖b‖ * ‖φ x‖ ≤ 1 * ‖b‖ * C := by
            gcongr
            exact hC x
        _ = C * ‖b‖ := by ring
    have h_fixed_eps : ∀ m : ℕ,
        (∫ x in B, eta (1 / ((m : ℝ) + 1)) (f_lim x) * partialDeriv i φ x) =
          -(∫ x in B, etaDeriv (1 / ((m : ℝ) + 1)) (f_lim x) * g_lim x * φ x) := by
      intro m
      let ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hmη : ∀ r, AESM (fun x => etaDeriv ε (f (σ r) x)) μ := fun r =>
        (continuous_etaDeriv ε).measurable.comp_aemeasurable (hg (σ r)).1.1.aemeasurable
          |>.aestronglyMeasurable
      have h_seq : ∀ r : ℕ,
          (∫ x in B, eta ε (f (σ r) x) * partialDeriv i φ x) =
            -(∫ x in B, etaDeriv ε (f (σ r) x) * g (σ r) i x * φ x) := by
        intro r
        have h_ibp := integral_comp_mul_partialDeriv i (hf_smooth (σ r))
          (hasDerivAt_eta hε.ne') (continuous_etaDeriv ε) hφ
        refine h_ibp.trans (congrArg Neg.neg ?_)
        refine integral_congr_ae ?_
        filter_upwards [weakGrad_eq_partialDeriv_ae hp (hf_smooth (σ r)) (hg (σ r)) i] with x hx
        rw [hx]
      have h_lhs : Tendsto (fun r : ℕ => ∫ x in B, eta ε (f (σ r) x) * partialDeriv i φ x)
          atTop (𝓝 (∫ x in B, eta ε (f_lim x) * partialDeriv i φ x)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x => (ε * (Real.pi / 2)) * ‖partialDeriv i φ x‖) ?_ ?_ ?_ ?_
        · intro r
          have hη_cont : Continuous (eta ε) := continuous_eta ε
          have hdφ_cont : Continuous (partialDeriv i φ) := continuous_partialDeriv_test i hφ_diff
          exact (hη_cont.measurable.comp_aemeasurable
            (hg (σ r)).1.1.aemeasurable).aestronglyMeasurable.mul hdφ_cont.aestronglyMeasurable
        · exact (integrableOn_norm_partialDeriv_test i hφ).const_mul (ε * (Real.pi / 2))
        · intro r
          filter_upwards with x
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_eta_le hε _) (norm_nonneg _)
        · filter_upwards [hσ_ae] with x hx
          have hη_cont : Continuous (eta ε) := continuous_eta ε
          exact ((hη_cont.continuousAt.tendsto.comp hx).mul tendsto_const_nhds)
      have h_R1 : Tendsto (fun r : ℕ =>
          ∫ x in B, etaDeriv ε (f (σ r) x) * (g (σ r) i x - g_lim x) * φ x) atTop (𝓝 0) := by
        have h_norm_int : Tendsto (fun r : ℕ => ∫ x in B, ‖g (σ r) i x - g_lim x‖) atTop (𝓝 0) :=
          (tendsto_integral_norm_zero_of_tendsto_eLpNorm hp
            (fun k => (hg k).2.1 i |>.1.sub hg_lim.1) hg_tend).comp hσ_mono
        refine squeeze_zero_norm (fun r => ?_) (by simpa using h_norm_int.const_mul C)
        refine (norm_integral_le_integral_norm _).trans ?_
        have h_int_sub : Integrable (fun x => ‖g (σ r) i x - g_lim x‖) μ :=
          (integrable_of_memLp hp ((hg (σ r)).2.1 i)).sub h_g_int |>.norm
        have h_int_prod : Integrable (fun x =>
            ‖etaDeriv ε (f (σ r) x) * (g (σ r) i x - g_lim x) * φ x‖) μ := by
          have h_meas : AESM (fun x =>
              etaDeriv ε (f (σ r) x) * (g (σ r) i x - g_lim x) * φ x) μ :=
            ((hmη r).mul
              ((hg (σ r)).2.1 i |>.1.sub hg_lim.1)).mul
              hφ_diff.continuous.aestronglyMeasurable
          refine (Integrable.mono' (h_int_sub.const_mul C) h_meas (ae_of_all _ fun x => ?_)).norm
          rw [norm_mul, norm_mul]
          exact htriple x _ _ (by simpa [Real.norm_eq_abs] using abs_etaDeriv_le_one ε _)
        calc ∫ x in B, ‖etaDeriv ε (f (σ r) x) * (g (σ r) i x - g_lim x) * φ x‖
            ≤ ∫ x in B, C * ‖g (σ r) i x - g_lim x‖ := by
              refine integral_mono h_int_prod (h_int_sub.const_mul C) fun x => ?_
              rw [norm_mul, norm_mul]
              exact htriple x _ _ (by simpa [Real.norm_eq_abs] using abs_etaDeriv_le_one ε _)
          _ = C * ∫ x in B, ‖g (σ r) i x - g_lim x‖ := integral_const_mul _ _
      have h_R2 : Tendsto (fun r : ℕ =>
          ∫ x in B, etaDeriv ε (f (σ r) x) * g_lim x * φ x) atTop
          (𝓝 (∫ x in B, etaDeriv ε (f_lim x) * g_lim x * φ x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => C * ‖g_lim x‖) ?_ ?_ ?_ ?_
        · intro r
          exact ((hmη r).mul hg_lim.1).mul
            hφ_diff.continuous.aestronglyMeasurable
        · exact h_g_int.norm.const_mul C
        · intro r
          filter_upwards with x
          rw [norm_mul, norm_mul]
          exact htriple x _ _ (by simpa [Real.norm_eq_abs] using abs_etaDeriv_le_one ε _)
        · filter_upwards [hσ_ae] with x hx
          exact (((continuous_etaDeriv ε).continuousAt.tendsto.comp hx).mul
            tendsto_const_nhds).mul tendsto_const_nhds
      have h_rhs : Tendsto (fun r : ℕ =>
          -(∫ x in B, etaDeriv ε (f (σ r) x) * g (σ r) i x * φ x)) atTop
          (-(∫ x in B, etaDeriv ε (f_lim x) * g_lim x * φ x) |> 𝓝) := by
        have h_sum_lim : Tendsto (fun r : ℕ =>
            (∫ x in B, etaDeriv ε (f (σ r) x) * (g (σ r) i x - g_lim x) * φ x) +
            (∫ x in B, etaDeriv ε (f (σ r) x) * g_lim x * φ x)) atTop
            (𝓝 (0 + ∫ x in B, etaDeriv ε (f_lim x) * g_lim x * φ x)) :=
          h_R1.add h_R2
        rw [zero_add] at h_sum_lim
        refine Tendsto.neg (h_sum_lim.congr fun r => ?_)
        have hi1 : Integrable (fun x =>
            etaDeriv ε (f (σ r) x) * (g (σ r) i x - g_lim x) * φ x) μ := by
          refine integrable_mul_smoothTest ?_ hφ
          have h_meas : AESM
              (fun x => etaDeriv ε (f (σ r) x) * (g (σ r) i x - g_lim x)) μ :=
            (hmη r).mul
              ((hg (σ r)).2.1 i |>.1.sub hg_lim.1)
          exact ((integrable_of_memLp hp ((hg (σ r)).2.1 i)).sub h_g_int).mono h_meas
            (ae_of_all _ fun x => by
              rw [norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _)
                (by simpa [Real.norm_eq_abs] using abs_etaDeriv_le_one ε (f (σ r) x)))
        have hi2 : Integrable (fun x => etaDeriv ε (f (σ r) x) * g_lim x * φ x) μ := by
          refine integrable_mul_smoothTest ?_ hφ
          have h_meas : AESM (fun x => etaDeriv ε (f (σ r) x) * g_lim x) μ :=
            (hmη r).mul hg_lim.1
          exact h_g_int.mono h_meas (ae_of_all _ fun x => by
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (by simpa [Real.norm_eq_abs] using abs_etaDeriv_le_one ε (f (σ r) x)))
        rw [← integral_add hi1 hi2]
        congr 1; ext x; ring
      exact tendsto_nhds_unique (h_lhs.congr fun r => h_seq r) h_rhs
    have h_m_lhs : Tendsto (fun m : ℕ =>
        ∫ x in B, eta (1 / ((m : ℝ) + 1)) (f_lim x) * partialDeriv i φ x) atTop (𝓝 0) := by
      have h_b : Tendsto (fun m : ℕ =>
          (1 / ((m : ℝ) + 1) * (Real.pi / 2)) * ∫ x in B, ‖partialDeriv i φ x‖) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Real.pi / 2)).mul_const
          (∫ x in B, ‖partialDeriv i φ x‖)
        simpa using this
      refine squeeze_zero_norm (fun m => ?_) h_b
      have hε : 0 < (1 / ((m : ℝ) + 1) : ℝ) := by positivity
      calc ‖∫ x in B, eta (1 / ((m : ℝ) + 1)) (f_lim x) * partialDeriv i φ x‖
          ≤ ∫ x in B, ‖eta (1 / ((m : ℝ) + 1)) (f_lim x) * partialDeriv i φ x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in B, (1 / ((m : ℝ) + 1) * (Real.pi / 2)) * ‖partialDeriv i φ x‖ := by
            refine integral_mono ?_ ((integrableOn_norm_partialDeriv_test i hφ).const_mul _)
              fun x => ?_
            · have hdφ_cont : Continuous (partialDeriv i φ) :=
                continuous_partialDeriv_test i hφ_diff
              have h_meas : AESM
                  (fun x => eta (1 / ((m : ℝ) + 1)) (f_lim x) * partialDeriv i φ x) μ :=
                ((continuous_eta _).measurable.comp_aemeasurable
                  hf_lim.1.aemeasurable).aestronglyMeasurable.mul hdφ_cont.aestronglyMeasurable
              exact (Integrable.mono' ((integrableOn_norm_partialDeriv_test i hφ).const_mul
                  (1 / ((m : ℝ) + 1) * (Real.pi / 2)))
                h_meas (ae_of_all _ fun x => by
                  rw [norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right (abs_eta_le hε _) (norm_nonneg _))).norm
            · rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (abs_eta_le hε _) (norm_nonneg _)
        _ = (1 / ((m : ℝ) + 1) * (Real.pi / 2)) * ∫ x in B, ‖partialDeriv i φ x‖ :=
            integral_const_mul _ _
    have h_m_rhs : Tendsto (fun m : ℕ =>
        -(∫ x in B, etaDeriv (1 / ((m : ℝ) + 1)) (f_lim x) * g_lim x * φ x)) atTop
        (-(∫ x in B, (if f_lim x = 0 then g_lim x else 0) * φ x) |> 𝓝) := by
      refine Tendsto.neg ?_
      refine tendsto_integral_of_dominated_convergence (fun x => C * ‖g_lim x‖) ?_ ?_ ?_ ?_
      · intro m
        exact (((continuous_etaDeriv (1 / ((m : ℝ) + 1))).measurable.comp_aemeasurable
          hf_lim.1.aemeasurable).aestronglyMeasurable.mul hg_lim.1).mul
          hφ_diff.continuous.aestronglyMeasurable
      · exact h_g_int.norm.const_mul C
      · intro m
        filter_upwards with x
        rw [norm_mul, norm_mul]
        exact htriple x _ _ (by simpa [Real.norm_eq_abs] using abs_etaDeriv_le_one _ _)
      · filter_upwards with x
        have h_lim : Tendsto (fun m : ℕ =>
            etaDeriv (1 / ((m : ℝ) + 1)) (f_lim x) * g_lim x * φ x) atTop
            (𝓝 ((if f_lim x = 0 then 1 else 0) * g_lim x * φ x)) :=
          ((tendsto_etaDeriv (f_lim x)).mul tendsto_const_nhds).mul tendsto_const_nhds
        simpa [apply_ite] using h_lim
    have h_eq0 : -(∫ x in B, (if f_lim x = 0 then g_lim x else 0) * φ x) = 0 :=
      tendsto_nhds_unique (h_m_rhs.congr fun m => (h_fixed_eps m).symm) h_m_lhs
    have h_zero_int : (∫ x in B, (if f_lim x = 0 then g_lim x else 0) * φ x) = 0 := by linarith
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simpa [mul_comm, smul_eq_mul] using h_zero_int
    · intro x hx
      have hx_not : x ∉ tsupport φ := fun h => hx (hφ_sub h)
      simp [image_eq_zero_of_notMem_tsupport hx_not]
  rw [ae_restrict_iff' hBo.measurableSet]
  filter_upwards [h_ae] with x hx hxb
  intro hfz
  have := hx hxb
  simpa [hfz] using this

private lemma tendsto_eLpNorm_posGrad {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : ℕ → Fn n} (hf_meas : ∀ k, AESM (f k) (Bvol n))
    {f_lim : Fn n} (hf_lim : MemLp f_lim (qof p) (Bvol n))
    (hf_tend : Tendsto (fun k => eLpNorm (fun x => f k x - f_lim x) (qof p)
      (Bvol n)) atTop (𝓝 0))
    {g_lim : Fn n} (hg_lim : MemLp g_lim (qof p) (Bvol n))
    (h_zero : ∀ᵐ x ∂(Bvol n), f_lim x = 0 → g_lim x = 0) :
    Tendsto (fun k => eLpNorm
      (fun x => (if 0 < f k x then g_lim x else 0) - (if 0 < f_lim x then g_lim x else 0))
      (qof p) (Bvol n)) atTop (𝓝 0) := by
  let μ := Bvol n
  let q := qof p
  have hp0 : 0 < p := by linarith
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  let h : ℕ → Fn n := fun k x =>
    (if 0 < f k x then g_lim x else 0) - (if 0 < f_lim x then g_lim x else 0)
  have hh_meas : ∀ k, AESM (h k) μ := by
    intro k
    have h_bor := measurable_ite_pos
    have ha1 := (h_bor.comp_aemeasurable ((hf_meas k).aemeasurable.prodMk
      hg_lim.1.aemeasurable)).aestronglyMeasurable
    have ha2 := (h_bor.comp_aemeasurable (hf_lim.1.aemeasurable.prodMk
      hg_lim.1.aemeasurable)).aestronglyMeasurable
    exact ha1.sub ha2
  have h_norm_le : ∀ (k : ℕ) (x : Space n), ‖h k x‖ ≤ ‖g_lim x‖ := fun k x => by
    dsimp [h]
    by_cases hkpos : 0 < f k x <;> by_cases hlpos : 0 < f_lim x <;> simp [hkpos, hlpos]
  let G : Fn n := fun x => ‖g_lim x‖ ^ p
  have hG_meas : AESM G μ :=
    (hg_lim.1.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have hG_fin : HasFiniteIntegral G μ := by
    have h_lt := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0 hq_top hg_lim.2
    rw [hq_toReal] at h_lt
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h_lt
    change ‖‖g_lim x‖ ^ p‖ₑ = ‖g_lim x‖ₑ ^ p
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hG_int : Integrable G μ := ⟨hG_meas, hG_fin⟩
  have h_int_tend : Tendsto (fun k => ∫ x, ‖h k x‖ ^ p ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let T1 : ℕ → Fn n := fun m x => if (m : ℝ) < G x then G x else 0
    have hT1_tend : Tendsto (fun m : ℕ => ∫ x, T1 m x ∂μ) atTop (𝓝 0) := by
      have h_zero_int : (∫ _ : Space n, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
      rw [← h_zero_int]
      refine tendsto_integral_of_dominated_convergence G ?_ hG_int ?_ ?_
      · intro m
        exact (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_id measurable_const).comp_aemeasurable hG_meas.aemeasurable |>.aestronglyMeasurable
      · intro m
        filter_upwards with x
        dsimp [T1]
        split_ifs
        · exact le_of_eq (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
        · simpa using Real.rpow_nonneg (norm_nonneg _) _
      · filter_upwards with x
        obtain ⟨m0, hm0⟩ := exists_nat_gt (G x)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m0, fun m hm => ?_⟩)
        have hle : G x ≤ (m : ℝ) := le_trans hm0.le (Nat.cast_le.mpr hm)
        simp [T1, not_lt.mpr hle]
    let T2 : ℕ → Fn n := fun d x =>
      if 0 < |f_lim x| ∧ |f_lim x| ≤ 1 / ((d : ℝ) + 1) then G x else 0
    have hT2_tend : Tendsto (fun d : ℕ => ∫ x, T2 d x ∂μ) atTop (𝓝 0) := by
      have h_zero_int : (∫ _ : Space n, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
      rw [← h_zero_int]
      refine tendsto_integral_of_dominated_convergence G ?_ hG_int ?_ ?_
      · intro d
        have h_bor := measurable_ite_abs_le d
        exact (h_bor.comp_aemeasurable (hf_lim.1.aemeasurable.prodMk
          hG_meas.aemeasurable)).aestronglyMeasurable
      · intro d
        filter_upwards with x
        dsimp [T2]
        split_ifs
        · exact le_of_eq (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
        · simpa using Real.rpow_nonneg (norm_nonneg _) _
      · filter_upwards with x
        by_cases hx0 : |f_lim x| = 0
        · simp only [T2, hx0, lt_self_iff_false, false_and, ↓reduceIte, tendsto_const_nhds]
        · have hxpos : 0 < |f_lim x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx0)
          obtain ⟨d0, hd0⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
            (eventually_lt_nhds hxpos)).exists_forall_of_atTop
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨d0, fun d hd => ?_⟩)
          have hlt : 1 / ((d : ℝ) + 1) < |f_lim x| := hd0 d hd
          exact (if_neg (fun (hc : 0 < |f_lim x| ∧ |f_lim x| ≤ 1 / ((d : ℝ) + 1)) =>
            (not_le.mpr hlt) hc.2)).symm
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hT1_tend) (η / 3) (by linarith)
    obtain ⟨d, hd⟩ := (Metric.tendsto_atTop.mp hT2_tend) (η / 3) (by linarith)
    have hT1M : ∫ x, T1 M x ∂μ < η / 3 :=
      lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hM M le_rfl)
    have hT2d : ∫ x, T2 d x ∂μ < η / 3 :=
      lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hd d le_rfl)
    let δ : ℝ := 1 / ((d : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have h_meas_tend : Tendsto (fun k => μ {x | ENNReal.ofReal δ ≤ ‖f k x - f_lim x‖ₑ})
        atTop (𝓝 0) := by
      have h_inm := tendstoInMeasure_of_tendsto_eLpNorm hq0 hf_meas hf_lim.1 hf_tend
      rw [tendstoInMeasure_iff_enorm] at h_inm
      exact h_inm (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_ne_top
    have h_real_tend : Tendsto (fun k =>
        (M : ℝ) * (μ {x | ENNReal.ofReal δ ≤ ‖f k x - f_lim x‖ₑ}).toReal) atTop (𝓝 0) := by
      have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_meas_tend).const_mul (M : ℝ)
      simpa using h1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_real_tend) (η / 3) (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    have h3 : (M : ℝ) * (μ {x | ENNReal.ofReal δ ≤ ‖f k x - f_lim x‖ₑ}).toReal < η / 3 :=
      lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hN k hk)
    let fk_m : Fn n := (hf_meas k).mk (f k)
    let fl_m : Fn n := hf_lim.1.mk f_lim
    let E_k : Set (Space n) := {x | ENNReal.ofReal δ ≤ ‖fk_m x - fl_m x‖ₑ}
    have hE_meas : MeasurableSet E_k :=
      measurableSet_le measurable_const
        ((hf_meas k).stronglyMeasurable_mk.sub hf_lim.1.stronglyMeasurable_mk).measurable.enorm
    have hE_eq : μ E_k = μ {x | ENNReal.ofReal δ ≤ ‖f k x - f_lim x‖ₑ} := by
      refine measure_congr ?_
      filter_upwards [(hf_meas k).ae_eq_mk, hf_lim.1.ae_eq_mk] with x hxk hxl
      change (ENNReal.ofReal δ ≤ ‖(hf_meas k).mk (f k) x - hf_lim.1.mk f_lim x‖ₑ) =
        (ENNReal.ofReal δ ≤ ‖f k x - f_lim x‖ₑ)
      rw [← hxk, ← hxl]
    let T3 : Fn n := E_k.indicator (fun _ => (M : ℝ))
    have h_ae_bound : ∀ᵐ x ∂μ, ‖h k x‖ ^ p ≤ T1 M x + T2 d x + T3 x := by
      filter_upwards [h_zero, (hf_meas k).ae_eq_mk, hf_lim.1.ae_eq_mk] with x hzx hfk_mk hfl_mk
      have h1 : 0 ≤ T1 M x := by dsimp [T1]; split_ifs <;> positivity
      have h2 : 0 ≤ T2 d x := by dsimp [T2]; split_ifs <;> positivity
      have h3 : 0 ≤ T3 x := Set.indicator_nonneg (fun _ _ => by positivity) _
      by_cases hf0 : f_lim x = 0
      · have hgx : g_lim x = 0 := hzx hf0
        have hx0 : ‖h k x‖ ^ p = 0 := by
          simp [h, hgx, Real.zero_rpow hp0.ne']
        rw [hx0]
        linarith
      · have h_h_le_G : ‖h k x‖ ^ p ≤ G x :=
          Real.rpow_le_rpow (norm_nonneg _) (h_norm_le k x) hp0.le
        by_cases hsmall : |f_lim x| ≤ δ
        · have hT2eq : T2 d x = G x :=
            if_pos ⟨abs_pos.mpr hf0, hsmall⟩
          linarith
        · have hbig : δ < |f_lim x| := not_le.mp hsmall
          by_cases hxEk : x ∈ E_k
          · have hT3eq : T3 x = (M : ℝ) := Set.indicator_of_mem hxEk _
            by_cases hMG : (M : ℝ) < G x
            · have hT1eq : T1 M x = G x := if_pos hMG
              linarith
            · have hGM : G x ≤ (M : ℝ) := not_lt.mp hMG
              have hT1eq : T1 M x = 0 := if_neg hMG
              linarith
          · have hlt_d : |f k x - f_lim x| < δ := by
              have hxn : ¬ ENNReal.ofReal δ ≤ ‖f k x - f_lim x‖ₑ := by
                simpa [E_k, fk_m, fl_m, ← hfk_mk, ← hfl_mk] using hxEk
              rw [not_le, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hδ] at hxn
              simpa [Real.norm_eq_abs] using hxn
            have hsame : (0 < f k x) ↔ (0 < f_lim x) := by
              rcases lt_or_gt_of_ne hf0 with hneg | hpos
              · have hfn : f_lim x < -δ := by
                  rw [abs_of_neg hneg] at hbig
                  linarith
                have hfk : f k x ≤ 0 := by
                  linarith [(abs_lt.mp hlt_d).2]
                simp [not_lt.mpr hneg.le, not_lt.mpr hfk]
              · have hfp : δ < f_lim x := by
                  rw [abs_of_pos hpos] at hbig
                  exact hbig
                have hfk : 0 < f k x := by
                  linarith [(abs_lt.mp hlt_d).1]
                simp [hpos, hfk]
            have hh0 : h k x = 0 := by
              dsimp [h]
              by_cases hl : 0 < f_lim x
              · simp [hsame.mpr hl, hl]
              · have hkl : ¬ 0 < f k x := mt hsame.mp hl
                simp [hl, hkl]
            rw [hh0, norm_zero, Real.zero_rpow hp0.ne']
            linarith

    have hiT1 : Integrable (T1 M) μ := by
      refine hG_int.mono' ((Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_id measurable_const).comp_aemeasurable hG_meas.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      dsimp [T1]
      split_ifs
      · exact le_of_eq (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
      · simp
        exact Real.rpow_nonneg (norm_nonneg _) _
    have hiT2 : Integrable (T2 d) μ := by
      have h_bor := measurable_ite_abs_le d
      refine hG_int.mono' (h_bor.comp_aemeasurable (hf_lim.1.aemeasurable.prodMk
        hG_meas.aemeasurable)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      dsimp [T2]
      split_ifs
      · exact le_of_eq (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
      · simp
        exact Real.rpow_nonneg (norm_nonneg _) _
    have hiT3 : Integrable T3 μ := by
      rw [integrable_indicator_iff hE_meas]
      exact integrableOn_const
    have hih : Integrable (fun x => ‖h k x‖ ^ p) μ := by
      refine hG_int.mono' (((hh_meas k).norm.aemeasurable.pow_const p).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (h_norm_le k x) hp0.le
    have hT3_eq : ∫ x, T3 x ∂μ = (M : ℝ) * (μ {x | ENNReal.ofReal δ ≤ ‖f k x - f_lim x‖ₑ}).toReal := by
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
        hE_eq]
    have h_int_le : ∫ x, ‖h k x‖ ^ p ∂μ ≤ ∫ x, (T1 M x + T2 d x + T3 x) ∂μ :=
      integral_mono_ae hih ((hiT1.add hiT2).add hiT3) h_ae_bound
    have h_int_nonneg : 0 ≤ ∫ x, ‖h k x‖ ^ p ∂μ :=
      integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    have h_s1 := integral_add (hiT1.add hiT2) hiT3
    have h_s2 := integral_add hiT1 hiT2
    change ∫ x, (T1 M x + T2 d x) + T3 x ∂μ = (∫ x, T1 M x + T2 d x ∂μ) + ∫ x, T3 x ∂μ at h_s1
    change ∫ x, T1 M x + T2 d x ∂μ = (∫ x, T1 M x ∂μ) + ∫ x, T2 d x ∂μ at h_s2
    rw [h_s1, h_s2, hT3_eq] at h_int_le
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have h_lp_tend : Tendsto (fun k => lpNorm (h k) q μ) atTop (𝓝 0) := by
    have h_rpow : Tendsto (fun k => (∫ x, ‖h k x‖ ^ p ∂μ) ^ p⁻¹) atTop (𝓝 ((0 : ℝ) ^ p⁻¹)) :=
      (Real.continuous_rpow_const (inv_nonneg.mpr hp0.le)).continuousAt.tendsto.comp h_int_tend
    rw [Real.zero_rpow (inv_ne_zero hp0.ne')] at h_rpow
    refine h_rpow.congr fun k => ?_
    rw [← hq_toReal, ← lpNorm_eq_integral_norm_rpow_toReal hq0 hq_top (hh_meas k)]
  have h_ofReal : Tendsto (fun k => ENNReal.ofReal (lpNorm (h k) q μ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_lp_tend
  refine h_ofReal.congr fun k => ?_
  have hk_mem : MemLp (h k) q μ := by
    refine hg_lim.mono (hh_meas k) (ae_of_all _ fun x => ?_)
    dsimp [h]
    by_cases hkpos : 0 < f k x <;> by_cases hlpos : 0 < f_lim x <;> simp [hkpos, hlpos]
  exact ofReal_lpNorm hk_mem

end OMA.P_mo_347595

section
open OMA.P_mo_347595 OMA.S_mo_347595 MeasureTheory Filter
open scoped ContDiff ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_347595.main := by
  intro n p hp f hf_smooth hcau
  rcases hcau with ⟨g, hg_weak, hcau_norm⟩
  let B := unitBall n
  let μ := volume.restrict B
  let q := qof p
  have hq1 : (1 : ℝ≥0∞) ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hf_cau : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k, N ≤ j → N ≤ k →
      eLpNorm (fun x => f j x - f k x) q μ < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcau_norm ε hε
    exact ⟨N, fun j k hj hk => (hN j k hj hk).1⟩
  obtain ⟨f_lim, hf_lim, hf_tend⟩ :=
    cauchy_eLpNorm_limit hp (fun k => (hg_weak k).1) hf_cau
  let posGrad : ℕ → Fin n → Fn n := fun k i x => if 0 < f k x then g k i x else 0
  have h_pos_weak : ∀ k, HasWeakGradient B p (fun x => max (f k x) 0) (posGrad k) :=
    fun k => hasWeakGradient_pos hp (hf_smooth k) (hg_weak k)
  refine ⟨posGrad, h_pos_weak, ?_⟩
  have h_pos_f_tend : Tendsto (fun k => eLpNorm
      (fun x => max (f k x) 0 - max (f_lim x) 0) q μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf_tend
      (fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (fun k => eLpNorm_mono fun x => ?_)
    simp only [Real.norm_eq_abs]
    by_cases hk : 0 ≤ f k x <;> by_cases hl : 0 ≤ f_lim x
    · simp [max_eq_left hk, max_eq_left hl]
    · simp only [max_eq_left hk, max_eq_right (le_of_not_ge hl), sub_zero]
      rw [abs_of_nonneg hk, abs_of_nonneg (by linarith)]
      linarith
    · simp only [max_eq_right (le_of_not_ge hk), max_eq_left hl, zero_sub, abs_neg]
      rw [abs_of_nonneg hl, abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_right (le_of_not_ge hk), max_eq_right (le_of_not_ge hl)]
  have h_posGrad_tend : ∀ i : Fin n, ∃ g_pos_lim : Fn n,
      AESM g_pos_lim μ ∧
      Tendsto (fun k => eLpNorm (fun x => posGrad k i x - g_pos_lim x) q μ) atTop (𝓝 0) := by
    intro i
    have hg_cau : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k, N ≤ j → N ≤ k →
        eLpNorm (fun x => g j i x - g k i x) q μ < ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcau_norm ε hε
      exact ⟨N, fun j k hj hk => (hN j k hj hk).2 i⟩
    obtain ⟨g_lim, hg_lim, hg_tend⟩ :=
      cauchy_eLpNorm_limit hp (fun k => (hg_weak k).2.1 i) hg_cau
    have h_zero := limit_weakGrad_vanishes_on_zero_set hp hf_smooth hg_weak hf_lim hf_tend
      i hg_lim hg_tend
    have h_jump := tendsto_eLpNorm_posGrad hp (fun k => (hg_weak k).1.1) hf_lim hf_tend
      hg_lim h_zero
    let g_pos_lim : Fn n := fun x => if 0 < f_lim x then g_lim x else 0
    have h_gpos_meas : AESM g_pos_lim μ := by
      have h_bor := measurable_ite_pos
      exact (h_bor.comp_aemeasurable (hf_lim.1.aemeasurable.prodMk
        hg_lim.1.aemeasurable)).aestronglyMeasurable
    refine ⟨g_pos_lim, h_gpos_meas, ?_⟩
    have h_diff_tend : Tendsto (fun k =>
        eLpNorm (fun x => (if 0 < f k x then g k i x else 0) -
          (if 0 < f k x then g_lim x else 0)) q μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
        (fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (fun k => eLpNorm_mono fun x => ?_)
      split_ifs <;> simp
    have h_sum_zero : Tendsto (fun k =>
        eLpNorm (fun x => (if 0 < f k x then g k i x else 0) -
          (if 0 < f k x then g_lim x else 0)) q μ +
        eLpNorm (fun x => (if 0 < f k x then g_lim x else 0) - g_pos_lim x) q μ) atTop (𝓝 0) := by
      simpa using h_diff_tend.add h_jump
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum_zero
      (fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (fun k => ?_)
    have h_eq : (fun x => posGrad k i x - g_pos_lim x) =
        (fun x => (if 0 < f k x then g k i x else 0) - (if 0 < f k x then g_lim x else 0)) +
        (fun x => (if 0 < f k x then g_lim x else 0) - g_pos_lim x) := by
      ext x; dsimp [posGrad, g_pos_lim]; ring
    rw [h_eq]
    have ha1 : AESM
        (fun x => (if 0 < f k x then g k i x else 0) - (if 0 < f k x then g_lim x else 0)) μ := by
      have h_bor := measurable_ite_pos
      exact (h_bor.comp_aemeasurable ((hg_weak k).1.1.aemeasurable.prodMk
        ((hg_weak k).2.1 i).1.aemeasurable)).aestronglyMeasurable.sub
        (h_bor.comp_aemeasurable ((hg_weak k).1.1.aemeasurable.prodMk
          hg_lim.1.aemeasurable)).aestronglyMeasurable
    have ha2 : AESM
        (fun x => (if 0 < f k x then g_lim x else 0) - g_pos_lim x) μ := by
      have h_bor := measurable_ite_pos
      exact (h_bor.comp_aemeasurable ((hg_weak k).1.1.aemeasurable.prodMk
        hg_lim.1.aemeasurable)).aestronglyMeasurable.sub
        (h_bor.comp_aemeasurable (hf_lim.1.aemeasurable.prodMk
          hg_lim.1.aemeasurable)).aestronglyMeasurable
    exact eLpNorm_add_le ha1 ha2 hq1
  choose g_pos_lim hg_pos_meas hg_pos_tend using h_posGrad_tend
  intro ε hε
  have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨Nf, hNf⟩ := (ENNReal.tendsto_atTop_zero.mp h_pos_f_tend) _ hε4
  have h_all_i : ∀ i : Fin n, ∃ Ni : ℕ, ∀ k, Ni ≤ k →
      eLpNorm (fun x => posGrad k i x - g_pos_lim i x) q μ ≤ ENNReal.ofReal (ε / 4) :=
    fun i => (ENNReal.tendsto_atTop_zero.mp (hg_pos_tend i)) _ hε4
  choose Ni hNi using h_all_i
  let N := max Nf (Finset.univ.sup Ni)
  have h_half_lt : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff hε]
    linarith
  refine ⟨N, fun j k hj hk => ⟨?_, fun i => ?_⟩⟩
  · have hjf : Nf ≤ j := le_trans (le_max_left _ _) hj
    have hkf : Nf ≤ k := le_trans (le_max_left _ _) hk
    have h_tri : eLpNorm (fun x => max (f j x) 0 - max (f k x) 0) q μ ≤
        eLpNorm (fun x => max (f j x) 0 - max (f_lim x) 0) q μ +
        eLpNorm (fun x => max (f k x) 0 - max (f_lim x) 0) q μ := by
      have h_eq : (fun x => max (f j x) 0 - max (f k x) 0) =
          (fun x => max (f j x) 0 - max (f_lim x) 0) +
          -(fun x => max (f k x) 0 - max (f_lim x) 0) := by
        ext x; dsimp; ring
      rw [h_eq]
      have ha1 : AESM (fun x => max (f j x) 0 - max (f_lim x) 0) μ :=
        (h_pos_weak j).1.1.sub
          (hf_lim.1.aemeasurable.sup aemeasurable_const).aestronglyMeasurable
      have ha2 : AESM (-(fun x => max (f k x) 0 - max (f_lim x) 0)) μ :=
        ((h_pos_weak k).1.1.sub
          (hf_lim.1.aemeasurable.sup aemeasurable_const).aestronglyMeasurable).neg
      exact (eLpNorm_add_le ha1 ha2 hq1).trans_eq (by rw [eLpNorm_neg])
    exact (h_tri.trans (add_le_add (hNf j hjf) (hNf k hkf))).trans_lt h_half_lt
  · have hji : Ni i ≤ j :=
      le_trans (Finset.le_sup (f := Ni) (Finset.mem_univ i)) (le_trans (le_max_right _ _) hj)
    have hki : Ni i ≤ k :=
      le_trans (Finset.le_sup (f := Ni) (Finset.mem_univ i)) (le_trans (le_max_right _ _) hk)
    have h_tri : eLpNorm (fun x => posGrad j i x - posGrad k i x) q μ ≤
        eLpNorm (fun x => posGrad j i x - g_pos_lim i x) q μ +
        eLpNorm (fun x => posGrad k i x - g_pos_lim i x) q μ := by
      have h_eq : (fun x => posGrad j i x - posGrad k i x) =
          (fun x => posGrad j i x - g_pos_lim i x) +
          -(fun x => posGrad k i x - g_pos_lim i x) := by
        ext x; dsimp; ring
      rw [h_eq]
      have ha1 : AESM (fun x => posGrad j i x - g_pos_lim i x) μ :=
        ((h_pos_weak j).2.1 i).1.sub (hg_pos_meas i)
      have ha2 : AESM (-(fun x => posGrad k i x - g_pos_lim i x)) μ :=
        (((h_pos_weak k).2.1 i).1.sub (hg_pos_meas i)).neg
      exact (eLpNorm_add_le ha1 ha2 hq1).trans_eq (by rw [eLpNorm_neg])
    exact (h_tri.trans (add_le_add (hNi i j hji) (hNi i k hki))).trans_lt h_half_lt

end

