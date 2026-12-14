import OMAStatements.S_mo_173212
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_173212

namespace CircularIntegral

noncomputable section

private def segment (s : ℝ) : Measure ℝ := volume.restrict (Icc 0 s)

private instance seg_finite (s : ℝ) : IsFiniteMeasure (segment s) := by
  unfold segment
  infer_instance

private lemma seg_ae (s : ℝ) : ∀ᵐ x ∂segment s, x ∈ Icc (0 : ℝ) s :=
  ae_restrict_mem measurableSet_Icc

private lemma abs_pow_interval {p : ℝ} (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x| ^ p) volume a b := by
  have right (t : ℝ) (ht : 0 ≤ t) :
      IntervalIntegrable (fun x : ℝ => |x| ^ p) volume 0 t := by
    refine (intervalIntegral.intervalIntegrable_rpow' hp).congr ?_
    intro x hx
    rw [uIoc_of_le ht] at hx
    change x ^ p = |x| ^ p
    rw [abs_of_nonneg hx.1.le]
  have fromZero (t : ℝ) : IntervalIntegrable (fun x : ℝ => |x| ^ p) volume 0 t := by
    rcases le_or_gt 0 t with ht | ht
    · exact right t ht
    · simpa only [zero_sub, neg_zero, neg_neg, abs_neg] using
        (right (-t) (by linarith)).comp_sub_left 0
  exact (fromZero a).symm.trans (fromZero b)

private lemma shift_integrable {p : ℝ} (hp : -1 < p) (c t : ℝ) :
    Integrable (fun x : ℝ => |x - c| ^ p) (segment t) := by
  have h : IntervalIntegrable (fun x : ℝ => |x| ^ p) volume (0 - c) (t - c) := by
    exact abs_pow_interval hp _ _
  rcases le_or_gt 0 t with ht | ht
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1
      (by simpa using h.comp_sub_right c)
  · simp [segment, Icc_eq_empty_of_lt ht]

private lemma shift_integral {p c t : ℝ} (hp : -1 < p) (hc : c ∈ Icc 0 t) :
    (∫ x, |x - c| ^ p ∂segment t) =
      (c ^ (p + 1) + (t - c) ^ (p + 1)) / (p + 1) := by
  have htc := sub_nonneg.mpr hc.2
  have he : p + 1 ≠ 0 := by linarith
  have H (u : ℝ) (hu : 0 ≤ u) :
      (∫ x in (0 : ℝ)..u, |x| ^ p) = u ^ (p + 1) / (p + 1) := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => x ^ p)]
    · rw [integral_rpow (Or.inl hp), Real.zero_rpow he, sub_zero]
    · intro x hx
      rw [uIcc_of_le hu] at hx
      change |x| ^ p = x ^ p
      rw [abs_of_nonneg hx.1]
  have L : (∫ x in (0 : ℝ)..c, |x - c| ^ p) = c ^ (p + 1) / (p + 1) := by
    simp_rw [abs_sub_comm (b := c)]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => |x| ^ p) c, sub_self, sub_zero]
    exact H _ hc.1
  have R : (∫ x in c..t, |x - c| ^ p) = (t - c) ^ (p + 1) / (p + 1) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => |x| ^ p) c, sub_self]
    exact H _ htc
  have hi (a b : ℝ) : IntervalIntegrable (fun x : ℝ => |x - c| ^ p) volume a b := by
    have h : IntervalIntegrable (fun x : ℝ => |x| ^ p) volume (a - c) (b - c) :=
      abs_pow_interval hp _ _
    simpa using h.comp_sub_right c
  rw [segment, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hc.1.trans hc.2),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c t), L, R, add_div]

private def kernel (e : ℝ) (z : ℝ × ℝ) : ℝ := e * |z.2 - z.1| ^ (e - 1)

private lemma kernel_meas (e : ℝ) : Measurable (kernel e) := by
  unfold kernel
  fun_prop

private lemma kernel_nonneg {e : ℝ} (he : 0 ≤ e) (z : ℝ × ℝ) : 0 ≤ kernel e z :=
  mul_nonneg he (Real.rpow_nonneg (abs_nonneg _) _)

private lemma kernel_comm (e x y : ℝ) : kernel e (x, y) = kernel e (y, x) := by
  simp only [kernel, abs_sub_comm y x]

private lemma kernel_slice {e x t : ℝ} (he : 0 < e) (hx : x ∈ Icc 0 t) :
    (∫ y, kernel e (x, y) ∂segment t) = x ^ e + (t - x) ^ e := by
  have hp : -1 < e - 1 := by linarith
  simp only [kernel]
  rw [integral_const_mul, shift_integral hp hx, sub_add_cancel, mul_div_cancel₀]
  exact he.ne'

private lemma kernel_slice_int {e : ℝ} (he : 0 < e) (x t : ℝ) :
    Integrable (fun y => kernel e (x, y)) (segment t) :=
  (shift_integrable (by linarith : -1 < e - 1) x t).const_mul e

private lemma positive_pow_le {K e x : ℝ} (hK : 1 ≤ K) (he : 0 < e) (he1 : e ≤ 1)
    (hx : x ∈ Icc 0 K) : x ^ e ≤ K := by
  calc
    x ^ e ≤ K ^ e := Real.rpow_le_rpow hx.1 hx.2 he.le
    _ ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK he1
    _ = K := Real.rpow_one K

private lemma kernel_slice_bound {e x t K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (ht : t ≤ K) (hx : x ∈ Icc 0 t) :
    (∫ y, kernel e (x, y) ∂segment t) ≤ 2 * K := by
  rw [kernel_slice he hx]
  have H₁ := positive_pow_le hK he he1 ⟨hx.1, hx.2.trans ht⟩
  have H₂ := positive_pow_le hK he he1 ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  linarith

private def pairBase (s t : ℝ) : Measure (ℝ × ℝ) := (segment s).prod (segment t)

private instance pairBase_finite (s t : ℝ) : IsFiniteMeasure (pairBase s t) := by
  unfold pairBase
  infer_instance

private def pairMeasure (e s t : ℝ) : Measure (ℝ × ℝ) :=
  (pairBase s t).withDensity (fun z => ENNReal.ofReal (kernel e z))

private lemma seg_mono {s t : ℝ} (h : s ≤ t) : segment s ≤ segment t :=
  Measure.restrict_mono (Icc_subset_Icc_right h) le_rfl

private lemma kernel_lintegral_bound {e x t K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (ht : t ≤ K) (hx : x ∈ Icc 0 K) :
    (∫⁻ y, ENNReal.ofReal (kernel e (x, y)) ∂segment t) ≤ ENNReal.ofReal (2 * K) := by
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (kernel e (x, y)) ∂segment K :=
      lintegral_mono' (seg_mono ht) le_rfl
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (kernel_slice_int he x K)
        (Eventually.of_forall fun _ => kernel_nonneg he.le _)]
      exact ENNReal.ofReal_le_ofReal (kernel_slice_bound he he1 hK le_rfl hx)

-- The first marginal of a pair has a uniformly bounded density on its interval.
private lemma pair_first_bound {e s t K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (hs : s ≤ K) (ht : t ≤ K)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z.1 ∂pairMeasure e s t) ≤ ENNReal.ofReal (2 * K) * ∫⁻ x, g x ∂segment s := by
  have hk : Measurable (fun z => ENNReal.ofReal (kernel e z)) := (kernel_meas _).ennreal_ofReal
  have hg' : Measurable (fun z : ℝ × ℝ => g z.1) := hg.comp measurable_fst
  rw [pairMeasure, lintegral_withDensity_eq_lintegral_mul _ hk hg', pairBase,
    lintegral_prod _ (hk.mul hg').aemeasurable]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 * K) * g x ∂segment s := by
      apply lintegral_mono_ae
      filter_upwards [seg_ae s] with x hx
      simp only [Pi.mul_apply]
      have hslice : Measurable (fun y : ℝ => ENNReal.ofReal (kernel e (x, y))) :=
        hk.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const _ hslice]
      gcongr
      exact kernel_lintegral_bound he he1 hK ht ⟨hx.1, hx.2.trans hs⟩
    _ = _ := lintegral_const_mul _ hg

private lemma segment_mass {s K : ℝ} (hs : s ≤ K) :
    segment s univ ≤ ENNReal.ofReal K := by
  simpa [segment, Real.volume_Icc] using ENNReal.ofReal_le_ofReal hs

private lemma pair_mass {e s t K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (hs : s ≤ K) (ht : t ≤ K) :
    pairMeasure e s t univ ≤ ENNReal.ofReal (2 * K) * ENNReal.ofReal K := by
  have h := pair_first_bound he he1 hK hs ht (g := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul] at h
  exact h.trans (by gcongr; exact segment_mass hs)

private lemma pair_finite {e s t K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (hs : s ≤ K) (ht : t ≤ K) : IsFiniteMeasure (pairMeasure e s t) :=
  ⟨(pair_mass he he1 hK hs ht).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩

private lemma density_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] (q : ι → X → ℝ)
    (hn : ∀ i x, 0 ≤ q i x)
    (hi : ∀ i, Integrable (q i) (μ i))
    [∀ i, IsFiniteMeasure ((μ i).withDensity (fun x => ENNReal.ofReal (q i x)))] :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (q i x))) =
      (Measure.pi μ).withDensity (fun z => ENNReal.ofReal (∏ i, q i (z i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hnon : ∀ z : ι → X, 0 ≤ ∏ i, q i (z i) := fun z =>
    Finset.prod_nonneg fun i _ => hn i _
  have hprod := Integrable.fintype_prod (μ := fun i => (μ i).restrict (s i))
    (fun i => (hi i).restrict (s := s i))
  rw [Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hprod (Eventually.of_forall hnon),
    integral_fintype_prod_eq_prod q, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal
      ((hi i).restrict (s := s i)) (Eventually.of_forall (hn i))]
  · exact fun i _ => integral_nonneg (hn i)

private lemma pair_kernel_int {e s t K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (hs : s ≤ K) (ht : t ≤ K) :
    Integrable (kernel e) (pairBase s t) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (kernel_meas _).aestronglyMeasurable
    (Eventually.of_forall (kernel_nonneg he.le))).1
  have h := (pair_finite he he1 hK hs ht).measure_univ_lt_top.ne
  rwa [pairMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

private lemma pair_ae (e s t : ℝ) :
    ∀ᵐ z ∂pairMeasure e s t, z.1 ∈ Icc (0 : ℝ) s ∧ z.2 ∈ Icc (0 : ℝ) t := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  simp only [pairBase, segment, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

-- Integrating the two pieces of each inner integral gives the pair profile.
private lemma pair_integral_of_le {e s t K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ K) :
    (∫ z, kernel e z ∂pairBase s t) =
      (s ^ (e + 1) + t ^ (e + 1) - (t - s) ^ (e + 1)) / (e + 1) := by
  rw [pairBase, integral_prod _ (pair_kernel_int he he1 hK (hst.trans ht) ht)]
  have hslice : (∫ x, ∫ y, kernel e (x, y) ∂segment t ∂segment s) =
      ∫ x, (x ^ e + (t - x) ^ e) ∂segment s := by
    apply integral_congr_ae
    filter_upwards [seg_ae s] with x hx
    exact kernel_slice he ⟨hx.1, hx.2.trans hst⟩
  change (∫ x, ∫ y, kernel e (x, y) ∂segment t ∂segment s) = _
  rw [hslice, segment, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_add, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ e) t,
    sub_zero, integral_rpow (Or.inl (by linarith : -1 < e)),
    integral_rpow (Or.inl (by linarith : -1 < e)), Real.zero_rpow (by linarith : e + 1 ≠ 0)]
  · ring
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · have h : IntervalIntegrable (fun x : ℝ => x ^ e) volume t (t - s) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa using h.comp_sub_left t

private lemma pair_integral {e s t K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (hs₀ : 0 ≤ s) (ht₀ : 0 ≤ t) (hs : s ≤ K) (ht : t ≤ K) :
    (∫ z, kernel e z ∂pairBase s t) =
      (s ^ (e + 1) + t ^ (e + 1) - |t - s| ^ (e + 1)) / (e + 1) := by
  rcases le_total s t with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using
      pair_integral_of_le he he1 hK hs₀ h ht
  · have H : (∫ z, kernel e z ∂pairBase s t) = ∫ z, kernel e z ∂pairBase t s := by
      rw [pairBase, pairBase, integral_prod_symm _ (pair_kernel_int he he1 hK hs ht),
        integral_prod _ (pair_kernel_int he he1 hK ht hs)]
      change (∫ y, ∫ x, kernel e (x, y) ∂segment s ∂segment t) =
        ∫ y, ∫ x, kernel e (y, x) ∂segment s ∂segment t
      apply integral_congr_ae
      exact Eventually.of_forall fun y => integral_congr_ae
        (Eventually.of_forall fun x => kernel_comm e x y)
    rw [H, pair_integral_of_le he he1 hK ht₀ h hs, abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub, add_comm (s ^ (e + 1))]

-- Reindex the original box by adjacent even and odd coordinates.
private def evenIndex {n : ℕ} (i : Fin n) : Fin (n * 2) := finProdFinEquiv (i, 0)
private def oddIndex {n : ℕ} (i : Fin n) : Fin (n * 2) := finProdFinEquiv (i, 1)

private lemma evenIndex_val {n : ℕ} (i : Fin n) : (evenIndex i).val = 2 * i.val := by
  simp [evenIndex, finProdFinEquiv]

private lemma oddIndex_val {n : ℕ} (i : Fin n) : (oddIndex i).val = 2 * i.val + 1 := by
  simp [oddIndex, finProdFinEquiv, Nat.add_comm]

private def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma prev_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : prev i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  change (i.val + n - 1) % n = i.val at hv
  by_cases hi : i.val = 0
  · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma even_pred {n : ℕ} (i : Fin n) :
    ((evenIndex i).val + n * 2 - 1) % (n * 2) = (oddIndex (prev i)).val := by
  rw [evenIndex_val, oddIndex_val]
  change (2 * i.val + n * 2 - 1) % (n * 2) = 2 * ((i.val + n - 1) % n) + 1
  by_cases hi : i.val = 0
  · simp only [hi, mul_zero, zero_add]
    rw [Nat.mod_eq_of_lt (by omega : n * 2 - 1 < n * 2),
      Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    omega
  · rw [show 2 * i.val + n * 2 - 1 = (2 * i.val - 1) + n * 2 by omega,
      show i.val + n - 1 = (i.val - 1) + n by omega,
      Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : 2 * i.val - 1 < n * 2),
      Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
    omega

private lemma odd_pred {n : ℕ} (i : Fin n) :
    ((oddIndex i).val + n * 2 - 1) % (n * 2) = (evenIndex i).val := by
  rw [evenIndex_val, oddIndex_val,
    show 2 * i.val + 1 + n * 2 - 1 = 2 * i.val + n * 2 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def ungroup (n : ℕ) : (Fin n → ℝ × ℝ) ≃ᵐ (Fin (n * 2) → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin n => MeasurableEquiv.finTwoArrow.symm)).trans
    ((MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n * 2) => ℝ) finProdFinEquiv))

private lemma ungroup_even {n : ℕ} (z : Fin n → ℝ × ℝ) (i : Fin n) :
    ungroup n z (evenIndex i) = (z i).1 := by
  simp [ungroup, evenIndex, MeasurableEquiv.piCongrLeft, MeasurableEquiv.curry,
    MeasurableEquiv.piCongrRight, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]

private lemma ungroup_odd {n : ℕ} (z : Fin n → ℝ × ℝ) (i : Fin n) :
    ungroup n z (oddIndex i) = (z i).2 := by
  simp [ungroup, oddIndex, MeasurableEquiv.piCongrLeft, MeasurableEquiv.curry,
    MeasurableEquiv.piCongrRight, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]

private lemma ungroup_preserving {n : ℕ} (t : Fin (n * 2) → ℝ) :
    MeasurePreserving (ungroup n)
      (Measure.pi fun i => pairBase (t (evenIndex i)) (t (oddIndex i)))
      (volume.restrict (univ.pi fun i => Icc 0 (t i))) := by
  refine ⟨(ungroup n).measurable, ?_⟩
  rw [volume_pi, Measure.restrict_pi_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have hpre : (ungroup n) ⁻¹' (univ.pi s) =
      univ.pi (fun i => s (evenIndex i) ×ˢ s (oddIndex i)) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h i
      exact ⟨by simpa only [ungroup_even] using h (evenIndex i),
        by simpa only [ungroup_odd] using h (oddIndex i)⟩
    · intro h j
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
      fin_cases k
      · change ungroup n z (evenIndex i) ∈ s (evenIndex i)
        rw [ungroup_even]
        exact (h i).1
      · change ungroup n z (oddIndex i) ∈ s (oddIndex i)
        rw [ungroup_odd]
        exact (h i).2
  rw [hpre, Measure.pi_pi]
  simp only [pairBase, Measure.prod_prod]
  calc
    _ = ∏ p : Fin n × Fin 2, segment (t (finProdFinEquiv p)) (s (finProdFinEquiv p)) := by
      rw [Fintype.prod_prod_type]
      simp only [Fin.prod_univ_two, evenIndex, oddIndex]
    _ = _ := Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)

private def distance {n : ℕ} (z : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  |(z i).1 - (z (prev i)).2|

private def weight {n : ℕ} (a : ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i, distance z i ^ a

private lemma weight_meas {n : ℕ} (a : ℝ) : Measurable (weight (n := n) a) := by
  unfold weight distance
  fun_prop

private lemma ungroup_integrand {n : ℕ} (a b : ℝ) (z : Fin n → ℝ × ℝ) :
    integrand (n * 2) a b (ungroup n z) =
      weight a z * ∏ i, |(z i).2 - (z i).1| ^ b := by
  unfold integrand weight
  rw [← Fin.prod_univ_eq_prod_range]
  rw [← Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl), Fintype.prod_prod_type,
    ← Finset.prod_mul_distrib]
  symm
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fin.prod_univ_two]
  have co (j : Fin (n * 2)) : coord (ungroup n z) j.val = ungroup n z j := by
    simp [coord, j.isLt]
  change _ = |coord (ungroup n z) (evenIndex i).val -
      coord (ungroup n z) (((evenIndex i).val + n * 2 - 1) % (n * 2))| ^
        (if (evenIndex i).val % 2 = 0 then a else b) *
      |coord (ungroup n z) (oddIndex i).val -
      coord (ungroup n z) (((oddIndex i).val + n * 2 - 1) % (n * 2))| ^
        (if (oddIndex i).val % 2 = 0 then a else b)
  simp only [even_pred, odd_pred, co, ungroup_even, ungroup_odd]
  simp [distance, evenIndex_val, oddIndex_val, Nat.add_mod]

private def envelope (K d : ℝ) : ℝ :=
  K ^ (1 / 2 : ℝ) + d ^ (-1 / 2 : ℝ)

private lemma envelope_nonneg {K d : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) : 0 ≤ envelope K d :=
  add_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg hd _)

private def segmentBound (K : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (K ^ (1 / 2 : ℝ)) * ENNReal.ofReal K +
    ENNReal.ofReal (4 * K ^ (1 / 2 : ℝ))

private lemma segmentBound_lt_top (K : ℝ) : segmentBound K < ∞ := by
  unfold segmentBound
  finiteness

private lemma envelope_segment {K s c : ℝ} (hs : s ≤ K) (hc : c ∈ Icc 0 K) :
    (∫⁻ x, ENNReal.ofReal (envelope K |x - c|) ∂segment s) ≤ segmentBound K := by
  apply le_trans (lintegral_mono' (seg_mono hs) le_rfl)
  have hK : 0 ≤ K := hc.1.trans hc.2
  have hpow : -1 < (-1 / 2 : ℝ) := by norm_num
  have hF : Integrable (fun x : ℝ => envelope K |x - c|) (segment K) :=
    (integrable_const _).add (shift_integrable hpow c K)
  rw [← ofReal_integral_eq_lintegral_ofReal hF
    (Eventually.of_forall fun _ => envelope_nonneg hK (abs_nonneg _))]
  change ENNReal.ofReal (∫ x, K ^ (1 / 2 : ℝ) + |x - c| ^ (-1 / 2 : ℝ) ∂segment K) ≤ _
  rw [integral_add (integrable_const _) (shift_integrable hpow c K),
    ENNReal.ofReal_add (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  unfold segmentBound
  gcongr
  · rw [integral_const, smul_eq_mul, mul_comm, ENNReal.ofReal_mul (by positivity)]
    gcongr
    simpa only [Measure.real, ENNReal.toReal_ofReal hK] using
      ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (segment_mass (le_refl K))
  · rw [shift_integral hpow hc]
    have h₁ := Real.rpow_le_rpow hc.1 hc.2 (by norm_num : 0 ≤ (1 / 2 : ℝ))
    have h₂ := Real.rpow_le_rpow (sub_nonneg.mpr hc.2) (by linarith [hc.1] : K - c ≤ K)
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    norm_num at *
    linarith

private lemma pair_first_ne (e s t c : ℝ) :
    ∀ᵐ z ∂pairMeasure e s t, z.1 ≠ c := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ z ∂(segment s).prod (segment t), z.1 ≠ c
  apply (Measure.ae_prod_iff_ae_ae (isClosed_singleton.measurableSet.preimage measurable_fst).compl).2
  have h : ∀ᵐ x ∂segment s, x ≠ c := by
    apply ae_iff.2
    have hnull : segment s {c} = 0 := by
      apply le_antisymm _ bot_le
      exact ((Measure.restrict_le_self : segment s ≤ volume) {c}).trans_eq (measure_singleton c)
    simpa using hnull
  filter_upwards [h] with x hx
  exact Eventually.of_forall fun _ => hx

private def massBound (K : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * K) * ENNReal.ofReal K

private def edgeBound (n : ℕ) (K : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * K) * segmentBound K * massBound K ^ (n - 1)

private lemma edgeBound_lt_top (n : ℕ) (K : ℝ) : edgeBound n K < ∞ := by
  have h := segmentBound_lt_top K
  unfold edgeBound massBound
  finiteness

-- Splitting off one pair leaves the other endpoint fixed in the remaining product.
private lemma edge_control {n : ℕ} {e K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (s t : Fin n → ℝ) (hs : ∀ i, s i ≤ K) (ht : ∀ i, t i ≤ K)
    (i j : Fin n) (hij : j ≠ i) :
    let μ := Measure.pi fun k => pairMeasure e (s k) (t k)
    (∀ᵐ z ∂μ, (z i).1 ≠ (z j).2) ∧
      (∫⁻ z, ENNReal.ofReal (envelope K |(z i).1 - (z j).2|) ∂μ) ≤ edgeBound n K := by
  intro μ
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let ν k := pairMeasure e (s k) (t k)
    let (k : Fin (n + 1)) : IsFiniteMeasure (ν k) := pair_finite he he1 hK (hs k) (ht k)
    let τ := Measure.pi fun k => ν (i.succAbove k)
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) i
    have hE : MeasurePreserving E μ ((ν i).prod τ) := measurePreserving_piFinSuccAbove ν i
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    have hsupport : ∀ᵐ y ∂τ, (y k).2 ∈ Icc 0 K := by
      have H := (Measure.quasiMeasurePreserving_eval (fun k => ν (i.succAbove k)) k).ae
        (pair_ae e (s (i.succAbove k)) (t (i.succAbove k)))
      filter_upwards [H] with y hy
      exact ⟨hy.2.1, hy.2.2.trans (ht _)⟩
    constructor
    · have H : ∀ᵐ z ∂(ν i).prod τ, z.1.1 ≠ (z.2 k).2 := by
        have hm : MeasurableSet {z : (ℝ × ℝ) × (Fin n → ℝ × ℝ) |
            z.1.1 ≠ (z.2 k).2} := (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
        have hswap : ∀ᵐ z ∂τ.prod (ν i), z.2.1 ≠ (z.1 k).2 :=
          (Measure.ae_prod_iff_ae_ae (hm.preimage measurable_swap)).2
            (Eventually.of_forall fun y => pair_first_ne e (s i) (t i) (y k).2)
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap
      exact hE.quasiMeasurePreserving.ae H
    · let G : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ≥0∞ :=
        fun z => ENNReal.ofReal (envelope K |z.1.1 - (z.2 k).2|)
      have hG : Measurable G := by
        dsimp [G, envelope]
        fun_prop
      change (∫⁻ z, G (E z) ∂μ) ≤ _
      rw [hE.lintegral_comp hG, lintegral_prod_symm _ hG.aemeasurable]
      calc
        _ ≤ ∫⁻ _y, ENNReal.ofReal (2 * K) * segmentBound K ∂τ := by
          apply lintegral_mono_ae
          filter_upwards [hsupport] with y hy
          have hg : Measurable (fun x : ℝ => ENNReal.ofReal (envelope K |x - (y k).2|)) := by
            unfold envelope
            fun_prop
          exact (pair_first_bound he he1 hK (hs i) (ht i) hg).trans
            (by gcongr; exact envelope_segment (hs i) hy)
        _ ≤ _ := by
          simp only [lintegral_const, edgeBound, Nat.add_sub_cancel]
          gcongr
          change Measure.pi (fun k => ν (i.succAbove k)) univ ≤ _
          rw [Measure.pi_univ]
          calc
            _ ≤ ∏ _k : Fin n, massBound K :=
              Finset.prod_le_prod' fun k _ => pair_mass he he1 hK (hs _) (ht _)
            _ = _ := by simp

private lemma exp_diff (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h : ‖Complex.exp (x : ℂ) - 1‖ ≤ ‖(x : ℂ)‖ * Real.exp ‖(x : ℂ)‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

private lemma log_envelope {K d : ℝ} (hd : 0 < d) (hle : d ≤ K) :
    Real.exp (|Real.log d| / 2) ≤ envelope K d := by
  have hK : 0 ≤ K := hd.le.trans hle
  unfold envelope
  rcases le_total 0 (Real.log d) with h | h
  · rw [abs_of_nonneg h]
    have hh := Real.rpow_le_rpow hd.le hle (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [Real.rpow_def_of_pos hd] at hh
    have he : Real.log d / 2 = Real.log d * (1 / 2) := by ring
    rw [he]
    linarith [Real.rpow_nonneg hd.le (-1 / 2 : ℝ)]
  · rw [abs_of_nonpos h, Real.rpow_def_of_pos hd]
    have he : -Real.log d / 2 = Real.log d * (-1 / 2) := by ring
    rw [he]
    exact le_add_of_nonneg_left (by positivity)

-- Bound the error in the product by a sum of integrable edge envelopes.
private lemma product_error {n : ℕ} (hn : 0 < n) {a K : ℝ}
    (ha : |a| ≤ 1 / (4 * (n : ℝ))) (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hle : ∀ i, d i ≤ K) :
    |(∏ i, d i ^ a) - 1| ≤ (4 * (n : ℝ) * |a|) * ∑ i, envelope K (d i) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have N : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |Real.log (d i)|) N
  let L := |Real.log (d j)|
  let S := ∑ i, Real.log (d i)
  have hS : |S| ≤ (n : ℝ) * L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [L, nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul Finset.univ (fun i => |Real.log (d i)|) L hmax)
  have haS : |a * S| ≤ L / 4 := by
    rw [abs_mul]
    apply (mul_le_mul ha hS (abs_nonneg _) (by positivity)).trans_eq
    field_simp
  have hL : L ≤ 4 * Real.exp (L / 4) := by
    linarith [Real.add_one_le_exp (L / 4)]
  have hprod : (∏ i, d i ^ a) = Real.exp (a * S) := by
    simp only [S, Finset.mul_sum, Real.exp_sum, Real.rpow_def_of_pos (hd _)]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm a]
  rw [hprod]
  calc
    _ ≤ |a * S| * Real.exp |a * S| := exp_diff _
    _ ≤ (|a| * ((n : ℝ) * (4 * Real.exp (L / 4)))) * Real.exp (L / 4) := by
      rw [abs_mul]
      gcongr
      · exact hS.trans (by gcongr)
      · simpa only [abs_mul] using haS
    _ = (4 * (n : ℝ) * |a|) * Real.exp (L / 2) := by
      rw [show L / 2 = L / 4 + L / 4 by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      gcongr
      exact (log_envelope (hd j) (hle j)).trans
        (Finset.single_le_sum (f := fun i => envelope K (d i))
          (fun i _ => envelope_nonneg ((hd i).le.trans (hle i)) (hd i).le) hj)

private def pairs {n : ℕ} (t : Fin (n * 2) → ℝ) (e : ℝ) :
    Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun i => pairMeasure e (t (evenIndex i)) (t (oddIndex i))

private lemma weight_error {n : ℕ} (hn : 2 ≤ n) {a e K : ℝ}
    (ha : |a| ≤ 1 / (4 * (n : ℝ))) (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (t : Fin (n * 2) → ℝ) (ht : ∀ j, t j ≤ K) :
    |(∫ z, weight a z ∂pairs t e) - (∫ _z, (1 : ℝ) ∂pairs t e)| ≤
      (4 * (n : ℝ) * |a|) * ((n : ℝ) * (edgeBound n K).toReal) := by
  let ν i := pairMeasure e (t (evenIndex i)) (t (oddIndex i))
  let (i : Fin n) : IsFiniteMeasure (ν i) := pair_finite he he1 hK (ht _) (ht _)
  let : IsFiniteMeasure (pairs t e) := show IsFiniteMeasure (Measure.pi ν) by infer_instance
  have hcontrol (i : Fin n) :=
    edge_control he he1 hK (fun i => t (evenIndex i)) (fun i => t (oddIndex i))
      (fun i => ht (evenIndex i)) (fun i => ht (oddIndex i)) i (prev i) (prev_ne hn i)
  have hpos : ∀ᵐ z ∂pairs t e, ∀ i, 0 < distance z i := by
    rw [ae_all_iff]
    intro i
    exact (hcontrol i).1.mono fun z h => abs_pos.2 (sub_ne_zero.2 h)
  have hle : ∀ᵐ z ∂pairs t e, ∀ i, distance z i ≤ K := by
    have H : ∀ᵐ z ∂pairs t e, ∀ i, (z i).1 ∈ Icc (0 : ℝ) K ∧ (z i).2 ∈ Icc (0 : ℝ) K := by
      rw [ae_all_iff]
      intro i
      have hi := (Measure.quasiMeasurePreserving_eval ν i).ae
        (pair_ae e (t (evenIndex i)) (t (oddIndex i)))
      exact hi.mono fun z hz => ⟨⟨hz.1.1, hz.1.2.trans (ht _)⟩, ⟨hz.2.1, hz.2.2.trans (ht _)⟩⟩
    filter_upwards [H] with z hz i
    unfold distance
    exact abs_le.2 ⟨by linarith [(hz i).1.1, (hz (prev i)).2.2],
      by linarith [(hz i).1.2, (hz (prev i)).2.1]⟩
  let B (i : Fin n) (z : Fin n → ℝ × ℝ) := envelope K (distance z i)
  have hBnn (i : Fin n) (z : Fin n → ℝ × ℝ) : 0 ≤ B i z :=
    envelope_nonneg (by linarith : 0 ≤ K) (abs_nonneg _)
  have hBI (i : Fin n) : Integrable (B i) (pairs t e) := by
    have hm : Measurable (B i) := by
      dsimp [B, envelope, distance]
      fun_prop
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall (hBnn i))).1
    exact ((hcontrol i).2.trans_lt (edgeBound_lt_top n K)).ne
  have hBInt (i : Fin n) : (∫ z, B i z ∂pairs t e) ≤ (edgeBound n K).toReal := by
    have h := (hcontrol i).2
    change (∫⁻ z, ENNReal.ofReal (B i z) ∂pairs t e) ≤ edgeBound n K at h
    rw [← ofReal_integral_eq_lintegral_ofReal (hBI i) (Eventually.of_forall (hBnn i))] at h
    exact (ENNReal.toReal_ofReal (integral_nonneg (hBnn i))) ▸
      ENNReal.toReal_mono (edgeBound_lt_top n K).ne h
  let q : ℝ := 4 * (n : ℝ) * |a|
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hBd : ∀ᵐ z ∂pairs t e, ‖weight a z - 1‖ ≤ q * ∑ i, B i z := by
    filter_upwards [hpos, hle] with z hp hl
    simpa only [Real.norm_eq_abs, weight] using product_error (by omega : 0 < n) ha
      (distance z) hp hl
  have hsum : Integrable (fun z => ∑ i, B i z) (pairs t e) :=
    integrable_finsetSum _ (fun i _ => hBI i)
  have hR := hsum.const_mul q
  have hD : Integrable (fun z => weight a z - 1) (pairs t e) :=
    hR.mono' ((weight_meas a).sub measurable_const).aestronglyMeasurable hBd
  have hW : Integrable (weight a) (pairs t e) := by
    exact (hD.add (integrable_const (1 : ℝ))).congr
      (Eventually.of_forall fun z => sub_add_cancel (weight a z) 1)
  calc
    _ = ‖∫ z, (weight a z - 1) ∂pairs t e‖ := by
      rw [integral_sub hW (integrable_const _), Real.norm_eq_abs]
    _ ≤ ∫ z, ‖weight a z - 1‖ ∂pairs t e := norm_integral_le_integral_norm _
    _ ≤ ∫ z, q * ∑ i, B i z ∂pairs t e := integral_mono_ae hD.norm hR hBd
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hBI i)]
      apply mul_le_mul_of_nonneg_left _ hq
      simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n => (edgeBound n K).toReal)
        (fun i _ => hBInt i)


private lemma normalized_eq {n : ℕ} {a e K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (t : Fin (n * 2) → ℝ) (ht : ∀ j, t j ≤ K) :
    e ^ n * f (n * 2) a (e - 1) t = ∫ z, weight a z ∂pairs t e := by
  let μ i := pairBase (t (evenIndex i)) (t (oddIndex i))
  let (i : Fin n) : IsFiniteMeasure ((μ i).withDensity (fun z => ENNReal.ofReal (kernel e z))) :=
    pair_finite he he1 hK (ht _) (ht _)
  have hD : pairs t e = (Measure.pi μ).withDensity
      (fun z => ENNReal.ofReal (∏ i, kernel e (z i))) :=
    density_pi μ (fun _ => kernel e) (fun _ => kernel_nonneg he.le)
      (fun i => pair_kernel_int he he1 hK (ht (evenIndex i)) (ht (oddIndex i)))
  have hmeas : Measurable (fun z : Fin n → ℝ × ℝ => ENNReal.ofReal (∏ i, kernel e (z i))) := by
    unfold kernel
    fun_prop
  rw [hD, integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), f,
    ← (ungroup_preserving t).integral_comp', ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change e ^ n * integrand (n * 2) a (e - 1) (ungroup n z) =
      (ENNReal.ofReal (∏ i, kernel e (z i))).toReal • weight a z
    rw [ungroup_integrand, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => kernel_nonneg he.le _),
      smul_eq_mul]
    simp only [kernel, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring

private def pairProfile (s t e : ℝ) : ℝ :=
  (s ^ (e + 1) + t ^ (e + 1) - |t - s| ^ (e + 1)) / (e + 1)

private lemma baseline_eq {n : ℕ} {e K : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hK : 1 ≤ K) (t : Fin (n * 2) → ℝ) (ht : ∀ j, t j ≤ K) (ht₀ : ∀ j, 0 ≤ t j) :
    (∫ _z, (1 : ℝ) ∂pairs t e) = ∏ i, pairProfile (t (evenIndex i)) (t (oddIndex i)) e := by
  let ν i := pairMeasure e (t (evenIndex i)) (t (oddIndex i))
  let (i : Fin n) : IsFiniteMeasure (ν i) := pair_finite he he1 hK (ht _) (ht _)
  have h := integral_fintype_prod_eq_prod (μ := ν) (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one] at h
  change (∫ _z, (1 : ℝ) ∂Measure.pi ν) = _
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  change (∫ _z, (1 : ℝ) ∂pairMeasure e (t (evenIndex i)) (t (oddIndex i))) = _
  rw [pairMeasure, integral_withDensity_eq_integral_toReal_smul (kernel_meas e).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, mul_one, ENNReal.toReal_ofReal (kernel_nonneg he.le _)]
  exact pair_integral he he1 hK (ht₀ _) (ht₀ _) (ht _) (ht _)

private lemma profile_continuous (s t : ℝ) : ContinuousAt (pairProfile s t) 0 := by
  have H (d : ℝ) : ContinuousAt (fun e : ℝ => d ^ (e + 1)) 0 := by
    have h := Real.continuousAt_rpow (d, (0 : ℝ) + 1) (Or.inr (by norm_num))
    have h₀ : ContinuousAt (fun e : ℝ => (d, e + 1)) 0 := by fun_prop
    exact ContinuousAt.comp (f := fun e : ℝ => (d, e + 1)) (x := 0) h h₀
  exact (((H s).add (H t)).sub (H |t - s|)).div
    (continuousAt_id.add continuousAt_const) (by norm_num)

private lemma profile_zero {n : ℕ} (t : Fin (n * 2) → ℝ) :
    (∏ i, pairProfile (t (evenIndex i)) (t (oddIndex i)) 0) = C t := by
  unfold C
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2), ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  have co (j : Fin (n * 2)) : coord t j.val = t j := by simp [coord, j.isLt]
  rw [← oddIndex_val, ← evenIndex_val]
  simp only [co]
  simp [pairProfile, add_comm]

end

end CircularIntegral

open CircularIntegral

theorem OMA.solution : type_of% @OMA.S_mo_173212.main := by
  intro m hm hm' t ht
  obtain ⟨n, heq⟩ := hm'
  have hb : m = n * 2 := by omega
  clear heq
  subst m
  have hn : 2 ≤ n := by omega
  let K : ℝ := 1 + ∑ j, t j
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => (ht j).le)]
  have htK (j : Fin (n * 2)) : t j ≤ K := by
    have hj := Finset.single_le_sum (f := t) (fun i _ => (ht i).le) (Finset.mem_univ j)
    dsimp [K]
    linarith
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2)]
  let F := 𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))
  let e (p : ℝ × ℝ) := p.2 + 1
  let Q (p : ℝ × ℝ) :=
    ∏ i, pairProfile (t (evenIndex i)) (t (oddIndex i)) (e p)
  let A (p : ℝ × ℝ) := (e p) ^ n * f (n * 2) p.1 p.2 t
  change Tendsto A F (𝓝 (C t))
  have ha0 : Tendsto Prod.fst F (𝓝 (0 : ℝ)) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he0 : Tendsto e F (𝓝 (0 : ℝ)) := by
    simpa [e] using
      (continuous_snd.continuousAt (x := ((0 : ℝ), (-1 : ℝ))).tendsto.mono_left
        (show F ≤ 𝓝 ((0 : ℝ), (-1 : ℝ)) from nhdsWithin_le_nhds)).add_const (1 : ℝ)
  have he_pos : ∀ᶠ p in F, 0 < e p := by
    have h : ∀ᶠ p : ℝ × ℝ in F, -1 < p.2 := self_mem_nhdsWithin
    exact h.mono fun p hp => by dsimp [e]; linarith
  have he_le : ∀ᶠ p in F, e p ≤ 1 :=
    (he0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hp => hp.le
  have ha_le : ∀ᶠ p : ℝ × ℝ in F, |p.1| ≤ 1 / (4 * (n : ℝ)) := by
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have H : Tendsto (fun p : ℝ × ℝ => |p.1|) F (𝓝 0) := by simpa using ha0.abs
    exact (H.eventually (eventually_lt_nhds (by positivity))).mono fun _ hp => hp.le
  have hQ : Tendsto Q F (𝓝 (C t)) := by
    rw [← profile_zero t]
    exact tendsto_finsetProd _ (fun i _ => (profile_continuous _ _).tendsto.comp he0)
  let D : ℝ := (n : ℝ) * (edgeBound n K).toReal
  have hsmall : Tendsto (fun p : ℝ × ℝ => (4 * (n : ℝ) * |p.1|) * D) F (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ha0.abs).mul_const D
  have hbound : ∀ᶠ p in F, ‖A p - Q p‖ ≤ (4 * (n : ℝ) * |p.1|) * D := by
    filter_upwards [ha_le, he_pos, he_le] with p hap hep he'p
    have hp : e p - 1 = p.2 := by dsimp [e]; ring
    rw [Real.norm_eq_abs]
    change |(e p) ^ n * f (n * 2) p.1 p.2 t -
      ∏ i, pairProfile (t (evenIndex i)) (t (oddIndex i)) (e p)| ≤ _
    rw [← hp, normalized_eq hep he'p hK t htK,
      ← baseline_eq hep he'p hK t htK (fun j => (ht j).le)]
    exact weight_error hn hap hep he'p hK t htK
  have hErr : Tendsto (fun p => A p - Q p) F (𝓝 0) :=
    squeeze_zero_norm' hbound hsmall
  simpa using hErr.add hQ
