import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
noncomputable section
-- ===== EHP.RealSlices =====
section
open Polynomial
open MeasureTheory
namespace EHP
/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))
theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring
theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl
theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg Complex.im hc
theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm
/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]
theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))
/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [Set.ncard_coe_finset]
    exact sliceIntersection_count_le p u h⟩
theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)
theorem countable_zero_slice_directions (n : ℕ) (hn : 0 < n) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩
end EHP
end
-- ===== EHP.CriticalValues =====
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
end EHP
end
-- ===== EHP.RegularFibers =====
section
open Polynomial
namespace EHP
theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  apply Set.Finite.image
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)
theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn
theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)
end EHP
end
-- ===== EHP.RegularLength =====
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
/-- A local inverse with nonzero derivative carries a finite-length target
set to a finite-length source set near the base point. -/
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)
end EHP
end
-- ===== EHP.RegularCovering =====
section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
/-- The derivative of any inverse chart is the reciprocal of the
polynomial derivative at its preimage. -/
theorem inverse_chart_hasStrictDerivAt (p : ℂ[X]) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : (e : ℂ → ℂ) = p.eval) (w : ℂ) (hw : w ∈ e.target)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt e.symm (p.derivative.eval (e.symm w))⁻¹ w := by
  have hd : p.derivative.eval (e.symm w) ≠ 0 := by
    intro hzero
    apply hregular
    refine ⟨e.symm w, hzero, ?_⟩
    calc
      p.eval (e.symm w) = e (e.symm w) := congrFun he.symm _
      _ = w := e.right_inv hw
  apply e.hasStrictDerivAt_symm hw hd
  simpa only [he] using p.hasStrictDerivAt (e.symm w)
end EHP
end
-- ===== EHP.LocalPower =====
section
open Polynomial
namespace EHP
/-- A polynomial has the local normal form of a power map at every point.
The coordinate has nonzero derivative, even at a multiple critical point.
The power identity is global; the chosen coordinate is differentiable locally. -/
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1
    all_goals try with_reducible_and_instances rfl
    all_goals try simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he
end EHP
end
-- ===== EHP.PowerCurves =====
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
/-- Local differentiability gives a finite-length image of a compact,
finite-length set. No arc-integral identity is used here. -/
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite
end EHP
end
-- ===== EHP.HausdorffDistortion =====
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
/-- A complex derivative controls the distortion of Hausdorff length on
every sufficiently small subset, rather than just on a chosen curve. -/
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
/-- The reverse bound follows from the local inverse. The constants may be
chosen arbitrarily close to the reciprocal derivative norm. -/
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h
end EHP
end
-- ===== EHP.ImageLengthMeasure =====
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
/-- Pull geometric image length back to the original compact set. -/
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)
theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)
end EHP
end
-- ===== EHP.ConformalLength =====
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
/-- Any limit of local image/source length ratios equals the modulus of
the conformal derivative. This is a pointwise statement on the support
of the source length measure. -/
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)
/-- The image length, pulled back to the source, has density equal to
the modulus of the conformal derivative. -/
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm
/-- The same identity on arbitrary Borel pieces of the compact source set.
This permits disjoint partitions of a target curve into inverse charts. -/
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass
end EHP
end
-- ===== EHP.InverseLengthGlobal =====
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change Set.Finite {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w
end EHP
end
-- ===== EHP.RealMultiplicity =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
/-- A nonzero strict derivative gives an actual injective neighborhood. -/
theorem exists_injective_open_of_strictDeriv (f : ℝ → ℝ) (x d : ℝ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U := by
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp (hf.eventually_left_inverse hd)
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb heq
  calc
    a = hf.localInverse f d x hd (f a) := (hsub ha).symm
    _ = hf.localInverse f d x hd (f b) := congrArg _ heq
    _ = b := hsub hb
/-- Local injectivity on a measurable real set can be organized into a
countable disjoint measurable partition. -/
theorem exists_injective_measurable_partition (f : ℝ → ℝ) (S : Set ℝ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ T : ℕ → Set ℝ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, Set.InjOn f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℝ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => Set.inter_subset_right)
  · rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hv]
  · intro i
    exact (hinj (v i)).mono (Set.inter_subset_right.trans (disjointed_subset V i))
/-- Geometric fiber cardinality, with infinity allowed and no multiplicities
assigned to tangencies. -/
def realFiberCount (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)
/-- On a disjoint injective partition, each fiber is counted by the
indicators of the images of the pieces. -/
theorem realFiberCount_eq_tsum (f : ℝ → ℝ) (S : Set ℝ) (T : ℕ → Set ℝ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, Set.InjOn f (T i)) (y : ℝ) :
    realFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℝ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℝ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ Set.mem_iUnion.mpr ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : Function.Surjective e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    let k : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact hinj i (hmem k) hi ((hvalue k).trans x.2.2.symm)
  calc
    realFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [Set.indicator, I, Set.mem_ofPred_eq]
/-- The one-dimensional area formula on a measurable set of regular
points. Its left side counts distinct inverse images. -/
theorem real_area_formula_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, ENNReal.ofReal |d x| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasDerivAt.hasDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℝ, realFiberCount f S y) =
        ∫⁻ y : ℝ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact realFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℝ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, ENNReal.ofReal |d x| := by simp only [hpiece]
    _ = ∫⁻ x in S, ENNReal.ofReal |d x| := by
      rw [← hcover, lintegral_iUnion hTm hdis]
theorem realFiberCount_measurable_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    Measurable (realFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
    exact (hf x hxS).hasDerivAt.continuousAt.continuousWithinAt
  have heq : realFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (realFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))
/-- The real one-dimensional Sard statement needed for tangent slices. -/
theorem image_derivative_zero_null (f : ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ x ∈ S, HasDerivAt f 0 x) : volume (f '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  simp only [ContinuousLinearMap.det_toSpanSingleton]
/-- The real area formula also includes critical points. Their images
have measure zero; no assumption of finite or simple critical points is used. -/
theorem real_area_formula (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 := by
    apply image_derivative_zero_null f C
    intro x hx
    simpa only [hx.2] using (hf x hx.1).hasDerivAt
  have hcount : (fun y => realFiberCount f S y) =ᵐ[volume]
      (fun y => realFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx, heq⟩
      refine ⟨⟨hx, ?_⟩, heq⟩
      intro hxC
      exact hy ⟨x, hxC, heq⟩
    · rintro ⟨hx, heq⟩
      exact ⟨hx.1, heq⟩
  have hzero : (∫⁻ x in C, ENNReal.ofReal |d x|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, real_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)]
  have hsplit : G ∪ C = S := by
    exact Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]
theorem realFiberCount_aemeasurable (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    AEMeasurable (realFiberCount f S) volume := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 := image_derivative_zero_null f C
    (fun x hx => by simpa only [hx.2] using (hf x hx.1).hasDerivAt)
  have hm := realFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx.1, hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨hx, fun hxC => hy ⟨x, hxC, hxy⟩⟩, hxy⟩
end EHP
end
-- ===== EHP.CircleIntegral =====
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
/-- Lebesgue measure of a real parameter interval is its geometric length
after the canonical embedding into the complex plane. -/
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map Complex.ofReal (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
  ext A hA
  rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
    Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
end EHP
end
-- ===== EHP.ProjectionAverage =====
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem integral_abs_sin_pi : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) = 2 := by
  have heq : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  rw [heq, integral_sin]
  norm_num
theorem integral_abs_sin_sub (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.sin (a - θ)|) = 2 := by
  have hper : Function.Periodic (fun θ : ℝ => |Real.sin θ|) Real.pi := by
    intro θ
    simp [Real.sin_add_pi]
  rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ => |Real.sin θ|) a]
  have h := hper.intervalIntegral_add_eq (a - Real.pi) 0
  simpa only [sub_add_cancel, sub_zero, zero_add, integral_abs_sin_pi] using h
/-- Averaging the absolute normal component of a vector over unoriented
line directions gives twice its Euclidean norm. -/
theorem integral_absolute_normal_projection (v : ℂ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) = 2 * ‖v‖ := by
  have heq (θ : ℝ) : |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im| =
      ‖v‖ * |Real.sin (v.arg - θ)| := by
    have hc : Complex.exp (-(θ : ℂ) * Complex.I) * v =
        (‖v‖ : ℂ) * Complex.exp (((v.arg - θ : ℝ) : ℂ) * Complex.I) := by
      calc
        Complex.exp (-(θ : ℂ) * Complex.I) * v =
            Complex.exp (-(θ : ℂ) * Complex.I) *
              ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) :=
          congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
        _ = (‖v‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
              Complex.exp ((v.arg : ℂ) * Complex.I)) := by ring
        _ = _ := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
    rw [hc]
    simp [Complex.mul_im, Complex.exp_im, abs_mul, abs_of_nonneg (norm_nonneg v)]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_sub]
  ring
/-- The same normalization in nonnegative-integral form, for use with
Tonelli's theorem. -/
theorem lintegral_absolute_normal_projection (v : ℂ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) =
        2 * (‖v‖₊ : ℝ≥0∞) := by
  have hc : Continuous (fun θ : ℝ => |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) := by
    fun_prop
  have hi : IntegrableOn (fun θ : ℝ => |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|)
      (Set.Icc (0 : ℝ) Real.pi) volume := hc.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => abs_nonneg _)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_absolute_normal_projection, ENNReal.ofReal_mul (by norm_num)]
  simp [enorm_eq_nnnorm]
end EHP
end
-- ===== EHP.Normalization =====
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
-- ===== EHP.ExteriorCoordinate =====
section
open Polynomial Filter
open scoped Topology
namespace EHP
/-- The reciprocal coordinate at infinity. Near zero its denominator is
the root of the reversed monic polynomial that is close to one. -/
def reciprocalCoordinate (p : ℂ[X]) (t : ℂ) : ℂ :=
  t / (p.reverse.eval t) ^ ((p.natDegree : ℂ)⁻¹)
theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]
theorem reciprocalCoordinate_zero (p : ℂ[X]) : reciprocalCoordinate p 0 = 0 := by
  simp [reciprocalCoordinate]
theorem reciprocalCoordinate_hasStrictDerivAt (p : ℂ[X]) (hp : p.Monic) :
    HasStrictDerivAt (reciprocalCoordinate p) 1 0 := by
  have hroot := (p.reverse.hasStrictDerivAt 0).cpow_const
    (c := (p.natDegree : ℂ)⁻¹) (by simp [reverse_eval_zero p hp, Complex.slitPlane])
  simpa [reciprocalCoordinate, reverse_eval_zero p hp] using!
    (hasStrictDerivAt_id (0 : ℂ)).div hroot (by simp [reverse_eval_zero p hp])
theorem reciprocalCoordinate_analyticAt (p : ℂ[X]) (hp : p.Monic) :
    AnalyticAt ℂ (reciprocalCoordinate p) 0 := by
  have hpoly : AnalyticAt ℂ p.reverse.eval 0 :=
    AnalyticOnNhd.eval_polynomial p.reverse 0 (Set.mem_univ _)
  exact analyticAt_id.div
    (hpoly.cpow analyticAt_const (by simp [reverse_eval_zero p hp, Complex.slitPlane]))
    (by simp [reverse_eval_zero p hp])
theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹
/-- The local coordinate converts the polynomial at infinity into a power.
This is an exact identity, not just a leading-term asymptotic. -/
theorem reciprocalCoordinate_power (p : ℂ[X]) (hn : 0 < p.natDegree)
    (t : ℂ) (ht : t ≠ 0) :
    p.eval t⁻¹ = (reciprocalCoordinate p t)⁻¹ ^ p.natDegree := by
  rw [reciprocalCoordinate, inv_div, div_pow,
    Complex.cpow_nat_inv_pow _ hn.ne', ← reverse_eval_inverse p t ht]
  rw [div_eq_mul_inv, inv_pow]
/-- A normalized analytic inverse in the reciprocal variable. It is
constructed by the inverse function theorem, without assuming an exterior
uniformization or a polynomial inverse branch. -/
theorem exists_inverse_reciprocalCoordinate (p : ℂ[X]) (hp : p.Monic) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ HasStrictDerivAt g 1 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), reciprocalCoordinate p (g t) = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), g (reciprocalCoordinate p t) = t) := by
  have ha := reciprocalCoordinate_analyticAt p hp
  have hd := reciprocalCoordinate_hasStrictDerivAt p hp
  have hdval : deriv (reciprocalCoordinate p) 0 = 1 := hd.hasDerivAt.deriv
  have hdn : deriv (reciprocalCoordinate p) 0 ≠ 0 := by rw [hdval]; exact one_ne_zero
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hdn
  have hg0 : g (reciprocalCoordinate p 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hga : AnalyticAt ℂ g 0 := by
    simpa [reciprocalCoordinate_zero] using ha.analyticAt_localInverse hdn
  have hgd : HasStrictDerivAt g 1 0 := by
    simpa [hdval, reciprocalCoordinate_zero] using ha.hasStrictDerivAt.to_localInverse hdn
  refine ⟨g, hga, ?_, hgd, ?_, ?_⟩
  · simpa [reciprocalCoordinate_zero] using hg0
  · simpa [reciprocalCoordinate_zero] using ha.hasStrictDerivAt.eventually_right_inverse hdn
  · exact ha.hasStrictDerivAt.eventually_left_inverse hdn
/-- The analytic multiplier of the normalized inverse near infinity.
The coefficient of its linear term is retained explicitly. -/
theorem exists_inverse_multiplier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 1 ∧
      HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ * B t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨g, hga, hg0, hgd, hright, hleft⟩ := exists_inverse_reciprocalCoordinate p hp
  let r : ℂ → ℂ := fun t => (p.reverse.eval (g t)) ^ ((p.natDegree : ℂ)⁻¹)
  let B : ℂ → ℂ := fun t => (r t)⁻¹
  have hr0 : r 0 = 1 := by simp [r, hg0, reverse_eval_zero p hp]
  have hqa : AnalyticAt ℂ (fun t => p.reverse.eval (g t)) 0 :=
    (AnalyticOnNhd.eval_polynomial p.reverse (g 0) (Set.mem_univ _)).comp hga
  have hra : AnalyticAt ℂ r 0 := hqa.cpow analyticAt_const
    (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
  have hba : AnalyticAt ℂ B 0 := hra.inv (by rw [hr0]; exact one_ne_zero)
  have hqderiv : p.reverse.derivative.eval 0 = p.nextCoeff := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [coeff_one_reverse]
  have hrderiv : HasStrictDerivAt r (p.nextCoeff / p.natDegree) 0 := by
    have h := ((p.reverse.hasStrictDerivAt (g 0)).comp 0 hgd).cpow_const
      (c := (p.natDegree : ℂ)⁻¹)
      (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
    simpa [r, hg0, reverse_eval_zero p hp, hqderiv, div_eq_mul_inv, mul_comm] using! h
  have hbderiv : HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 := by
    simpa [B, hr0, Pi.div_apply, one_div] using!
      (hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div hrderiv
        (by rw [hr0]; exact one_ne_zero)
  refine ⟨B, hba, by simp [B, hr0], hbderiv, ?_⟩
  have hrnonzero : ∀ᶠ t in 𝓝 (0 : ℂ), r t ≠ 0 :=
    hra.continuousAt.eventually_ne (by rw [hr0]; exact one_ne_zero)
  filter_upwards [hright, hrnonzero] with t ht hr ht0
  have hg : g t ≠ 0 := by
    intro hgz
    rw [hgz, reciprocalCoordinate_zero] at ht
    exact ht0 ht.symm
  have hgt : g t / r t = t := ht
  have hgt' : t⁻¹ * B t = (g t)⁻¹ := by
    dsimp [B]
    calc
      t⁻¹ * (r t)⁻¹ = (g t / r t)⁻¹ * (r t)⁻¹ := congrArg (fun z : ℂ => z⁻¹ * (r t)⁻¹) hgt.symm
      _ = (g t)⁻¹ := by rw [inv_div]; field_simp
  rw [hgt', reciprocalCoordinate_power p hn (g t) hg, ht]
/-- Centering removes the constant term of the exterior inverse. This
analytic remainder identity implies f(w)=w+O(1/w) near infinity. -/
theorem exists_centered_inverse_remainder (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ + t * A t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨B, hBa, hB0, hBd, hpower⟩ := exists_inverse_multiplier p hp hn
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos hn]
    exact hcenter
  have hBderiv : deriv B 0 = 0 := by
    rw [hBd.hasDerivAt.deriv, hnext]
    simp
  obtain ⟨A, hAa, hA⟩ := hBa.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨A, hAa, ?_⟩
  filter_upwards [hpower, hA] with t ht hBt ht0
  have hexp : B t = 1 + t ^ 2 * A t := by
    simpa [Finset.sum_range_succ, iteratedDeriv_one, hB0, hBderiv] using hBt
  have harg : t⁻¹ * B t = t⁻¹ + t * A t := by
    rw [hexp]
    field_simp
  rw [← harg]
  exact ht ht0
end EHP
end
-- ===== EHP.ExteriorGerm =====
section
open Polynomial Filter Metric Asymptotics
open scoped Topology
namespace EHP
def inverseFromRemainder (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  w + w⁻¹ * A w⁻¹
theorem inverseFromRemainder_analyticAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) : AnalyticAt ℂ (inverseFromRemainder A) w := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw
  exact analyticAt_id.add (hi.mul (hA.comp hi))
theorem inverseFromRemainder_hasStrictDerivAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) :
    HasStrictDerivAt (inverseFromRemainder A)
      (1 + (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) w := by
  have hi := hasStrictDerivAt_inv hw
  convert! (hasStrictDerivAt_id w).add (hi.mul (hA.hasStrictDerivAt.comp w hi)) using 1
  simp only [inv_pow, Function.comp_apply]
  ring
theorem inverseFromRemainder_injective_at_infinity (A : ℂ → ℂ)
    (hA : AnalyticAt ℂ A 0) :
    ∃ R : ℝ, 0 < R ∧ Set.InjOn (inverseFromRemainder A) {w | R ≤ ‖w‖} := by
  let G : ℂ → ℂ := fun t => t / (1 + t ^ 2 * A t)
  have hG : HasStrictDerivAt G 1 0 := by
    simpa [G] using! (hasStrictDerivAt_id (0 : ℂ)).fun_div
      ((hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).add
        (((hasStrictDerivAt_id (0 : ℂ)).pow 2).mul hA.hasStrictDerivAt)) (by simp)
  let H := hG.localInverse G 1 0 one_ne_zero
  have hleft : ∀ᶠ t in 𝓝 (0 : ℂ), H (G t) = t := hG.eventually_left_inverse one_ne_zero
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp (hi.eventually hleft)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro w hw v hv heq
  change max R 1 ≤ ‖w‖ at hw
  change max R 1 ≤ ‖v‖ at hv
  have hw0 : w ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hw
    linarith [le_max_right R 1]
  have hv0 : v ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hv
    linarith [le_max_right R 1]
  have hfactor (z : ℂ) (hz : z ≠ 0) :
      inverseFromRemainder A z = z * (1 + (z⁻¹)^2 * A z⁻¹) := by
    dsimp only [inverseFromRemainder]
    field_simp
  have hGinv (z : ℂ) (hz : z ≠ 0) :
      G z⁻¹ = (inverseFromRemainder A z)⁻¹ := by
    rw [hfactor z hz, mul_inv_rev]
    simp only [G, div_eq_mul_inv, mul_comm]
  apply inv_injective
  calc
    w⁻¹ = H (G w⁻¹) := (hR ((le_max_left R 1).trans hw)).symm
    _ = H (G v⁻¹) := by rw [hGinv w hw0, hGinv v hv0, heq]
    _ = v⁻¹ := hR ((le_max_left R 1).trans hv)
/-- Both asymptotic estimates are uniform in direction; the filter is the
complement of bounded subsets of the complex plane. -/
theorem inverseFromRemainder_asymptotics (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) :
    (fun w => inverseFromRemainder A w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
    (fun w => deriv (inverseFromRemainder A) w - 1) =O[Bornology.cobounded ℂ]
      (fun w : ℂ => (w⁻¹)^2) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hAa := hA.continuousAt.tendsto.comp hi
  have hAd := hA.deriv.continuousAt.tendsto.comp hi
  constructor
  · have h := (isBigO_refl (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ)).mul (hAa.isBigO_one ℂ)
    simpa [inverseFromRemainder] using h
  · have hc : Tendsto (fun w : ℂ => -(A w⁻¹ + w⁻¹ * deriv A w⁻¹))
        (Bornology.cobounded ℂ) (𝓝 (-A 0)) := by
      simpa using (hAa.add (hi.mul hAd)).neg
    have h := (isBigO_refl (fun w : ℂ => (w⁻¹)^2) (Bornology.cobounded ℂ)).mul
      (hc.isBigO_one ℂ)
    have heq : (fun w => deriv (inverseFromRemainder A) w - 1) =ᶠ[Bornology.cobounded ℂ]
        (fun w => (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) := by
      have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
        eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
      filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hzero
      rw [(inverseFromRemainder_hasStrictDerivAt A w hzero hw).hasDerivAt.deriv]
      ring
    exact (h.congr' heq.symm (Filter.Eventually.of_forall fun w => mul_one _))
/-- An actual centered inverse near infinity, with the derivative error
needed to integrate the unbounded ends of an inverse line. -/
theorem exists_centered_exterior_inverse (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ f : ℂ → ℂ,
      (∃ R : ℝ, 0 < R ∧ Set.InjOn f {w | R ≤ ‖w‖}) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, p.eval (f w) = w ^ p.natDegree) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, AnalyticAt ℂ f w) ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨A, hA, hpower⟩ := exists_centered_inverse_remainder p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  refine ⟨inverseFromRemainder A, inverseFromRemainder_injective_at_infinity A hA,
    ?_, ?_, (inverseFromRemainder_asymptotics A hA).1,
    (inverseFromRemainder_asymptotics A hA).2⟩
  · filter_upwards [hi.eventually hpower, hne] with w hw hw0
    simpa [inverseFromRemainder] using hw (inv_ne_zero hw0)
  · filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hw0
    exact inverseFromRemainder_analyticAt A w hw0 hw
end EHP
end
-- ===== EHP.PowerLine =====
section
open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal
namespace EHP
theorem im_eq_zero_iff_sq_eq_norm_sq (z : ℂ) :
    z.im = 0 ↔ z ^ 2 = (‖z‖ : ℂ) ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    nlinarith [Complex.sq_norm_sub_sq_re z]
  constructor
  · intro hz
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hz]
      nlinarith
    · simp [pow_two, hz]
  · intro hz
    have hr := congrArg Complex.re hz
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hr
    nlinarith [sq_nonneg z.im]
def radialSegment (u : ℂ) (R : ℝ) : Set ℂ :=
  (fun r : ℝ => u * (r : ℂ)) '' Set.Icc 0 R
theorem radialSegment_length (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) :
    μH[1] (radialSegment u R) = ENNReal.ofReal R := by
  have hi : Isometry (fun r : ℝ => u * (r : ℂ)) := by
    apply isometry_iff_dist_eq.mpr
    intro r s
    simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [radialSegment, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  simp [hausdorffMeasure_real, Real.volume_Icc]
theorem radialSegments_inter_subset_zero (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (R : ℝ) : radialSegment u R ∩ radialSegment v R ⊆ {0} := by
  rintro z ⟨⟨r, hr, rfl⟩, s, hs, heq⟩
  have hrs : s = r := by
    have h := congrArg norm heq
    simpa [norm_mul, hu, hv, abs_of_nonneg hr.1, abs_of_nonneg hs.1] using h
  subst s
  by_cases hr0 : r = 0
  · simp [hr0]
  · exfalso
    exact huv ((mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr0) heq).symm)
/-- The target truncation for a power map equals a union of its 2n radial
segments. This uses the target segment, not a different source cutoff. -/
theorem power_line_truncation_eq (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    (fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)) =
      ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ), radialSegment u R := by
  have hn2 : 0 < 2 * n := by omega
  ext z
  constructor
  · rintro ⟨t, ht, hzt⟩
    change (t : ℂ) = z ^ n at hzt
    by_cases hz0 : z = 0
    · subst z
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · simp [mem_nthRootsFinset hn2]
      · exact ⟨0, ⟨le_rfl, hR⟩, by simp⟩
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      have him : (z ^ n).im = 0 := by rw [← hzt]; simp
      have hsq := (im_eq_zero_iff_sq_eq_norm_sq (z ^ n)).mp him
      have hu : (z / (‖z‖ : ℂ)) ^ (2 * n) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hnz))]
        simpa only [norm_pow, Complex.ofReal_pow, pow_mul, Nat.mul_comm] using hsq
      have hbound : ‖z‖ ≤ R := by
        apply le_of_pow_le_pow_left₀ hn.ne' hR
        have hnorm : ‖z‖ ^ n = |t| := by
          simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hzt.symm
        rw [hnorm]
        exact abs_le.mpr ht
      refine Set.mem_iUnion.mpr ⟨z / (‖z‖ : ℂ),
        Set.mem_iUnion.mpr ⟨(mem_nthRootsFinset hn2 1).mpr hu,
          ‖z‖, ⟨norm_nonneg _, hbound⟩, ?_⟩⟩
      exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hnz)
  · intro hz
    obtain ⟨u, hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hz |>.imp fun u h => Set.mem_iUnion.mp h
    have hupow : u ^ (2 * n) = 1 := (mem_nthRootsFinset hn2 1).mp hu
    have hunorm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hupow hn2.ne'
    have hreal : (u ^ n).im = 0 := by
      apply (im_eq_zero_iff_sq_eq_norm_sq _).mpr
      simpa [norm_pow, hunorm, ← pow_mul, Nat.mul_comm] using hupow
    have him : ((u * (r : ℂ)) ^ n).im = 0 := by
      simp [mul_pow, Complex.mul_im, ← Complex.ofReal_pow, hreal]
    refine ⟨((u * (r : ℂ)) ^ n).re, ?_, Complex.ext (by simp) (by simpa using him.symm)⟩
    apply abs_le.mp
    calc
      |((u * (r : ℂ)) ^ n).re| ≤ ‖(u * (r : ℂ)) ^ n‖ := Complex.abs_re_le_norm _
      _ = r ^ n := by simp [norm_pow, hunorm, abs_of_nonneg hr.1]
      _ ≤ R ^ n := pow_le_pow_left₀ hr.1 hr.2 n
/-- Exact normalization of the truncated power-map inverse line. -/
theorem power_line_truncation_length (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n))) =
        ENNReal.ofReal ((2 : ℝ) * n * R) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn R hR]
  rw [measure_biUnion_finset₀]
  · calc
      ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), μH[1] (radialSegment u R)
          = ∑ _u ∈ nthRootsFinset (2 * n) (1 : ℂ), ENNReal.ofReal R := by
              apply Finset.sum_congr rfl
              intro u hu
              exact radialSegment_length u (hunit u hu) R
      _ = (2 * n) • ENNReal.ofReal R := by
        rw [Finset.sum_const, (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset]
      _ = ENNReal.ofReal ((2 : ℝ) * n * R) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
  · intro u hu v hv huv
    exact measure_mono_null (radialSegments_inter_subset_zero u v (hunit u hu) (hunit v hv) huv R)
      (measure_singleton 0)
  · intro u hu
    apply MeasurableSet.nullMeasurableSet
    exact (isCompact_Icc.image (continuous_const.mul Complex.continuous_ofReal)).measurableSet
end EHP
end
-- ===== EHP.ExteriorSheets =====
section
open Polynomial Filter Metric
open scoped Topology
namespace EHP
/-- A normalized inverse near infinity accounts for every point in each
large fiber. There is no omitted-sheet assumption. -/
theorem exterior_inverse_fiber (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : R ≤ ‖w‖) :
    {z : ℂ | p.eval z = w ^ p.natDegree} =
      (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
  classical
  let U := nthRootsFinset p.natDegree (1 : ℂ)
  let S := U.image (fun u => f (u * w))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
  have hbound (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
    simpa [norm_mul, hunit u hu] using hw
  have hcard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injOn]
    · exact (Complex.isPrimitiveRoot_exp p.natDegree hn.ne').card_nthRootsFinset
    · intro u hu v hv heq
      exact mul_right_cancel₀ hw0 (hinj (hbound u hu) (hbound v hv) heq)
  have hroots : (p - C (w ^ p.natDegree)).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub, eval_C, hpower _ (hbound u hu), mul_pow,
        (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
    · rw [natDegree_sub_C, hcard]
    · exact fiber_polynomial_ne_zero p hn _
  ext z
  have hmem : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
    rw [mem_roots (fiber_polynomial_ne_zero p hn _)]
    simp only [IsRoot, eval_sub, eval_C, sub_eq_zero]
  change (p.eval z = w ^ p.natDegree) ↔ _
  rw [hmem, hroots]
  simp [S, U]
/-- The full inverse image of a sufficiently distant target point is
covered by the normalized inverse, in all directions simultaneously. -/
theorem exterior_inverse_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = ‖p.eval z‖ := by
      simpa only [norm_pow] using congrArg norm hw
    have hwr : R ≤ ‖w‖ := le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _) (by rwa [hnorm])
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f R hR hinj hpower w hwr] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    refine ⟨u * w, ?_, hzu⟩
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    simpa [norm_mul, hunorm] using hwr
  · rintro ⟨w, hw, rfl⟩
    change R ^ p.natDegree ≤ ‖p.eval (f w)‖
    rw [hpower w hw, norm_pow]
    exact pow_le_pow_left₀ hR.le hw p.natDegree
/-- All normalization and covering properties are available beyond one
common radius, together with the analytic inverse and its error bounds. -/
theorem exists_centered_exterior_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧
      Set.InjOn f {w | R ≤ ‖w‖} ∧
      (∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree) ∧
      {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨f, ⟨R₀, hR₀, hinj⟩, hpower, hanalytic, hO, hO'⟩ :=
    exists_centered_exterior_inverse p hp hn hcenter
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hanalytic.and hpower)
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hinjR : Set.InjOn f {w | R ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact (le_max_left R₀ R₁).trans hw
  have hall : ∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hR₁ ((le_max_right _ _).trans hw)
  exact ⟨f, R, hR, hinjR, hall,
    exterior_inverse_image p hn f R hR hinjR (fun w hw => (hall w hw).2), hO, hO'⟩
end EHP
end
-- ===== EHP.CroftonArc =====
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * z).im
def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)
theorem projection_count_image (g : ℝ → ℂ) (S : Set ℝ) (hg : Set.InjOn g S) (θ h : ℝ) :
    curveIntersectionCount (g '' S) θ h = realFiberCount (normalProjection θ ∘ g) S h := by
  have heq : {z : ℂ | z ∈ g '' S ∧ normalProjection θ z = h} =
      g '' {x : ℝ | x ∈ S ∧ normalProjection θ (g x) = h} := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hz⟩
  unfold curveIntersectionCount realFiberCount
  rw [heq, (hg.mono (fun x hx => hx.1)).encard_image]
  rfl
theorem hasStrictDerivAt_im_comp_ofReal {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d (x : ℂ)) :
    HasStrictDerivAt (fun t : ℝ => (f t).im) d.im x := by
  have A : HasStrictFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM x :=
    Complex.ofRealCLM.hasStrictFDerivAt
  have B : HasStrictFDerivAt f
      ((ContinuousLinearMap.smulRight 1 d : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
      (Complex.ofRealCLM x) := hf.hasStrictFDerivAt.restrictScalars ℝ
  have C : HasStrictFDerivAt Complex.im Complex.imCLM (f (Complex.ofRealCLM x)) :=
    Complex.imCLM.hasStrictFDerivAt
  simpa using (C.comp x (B.comp x A)).hasStrictDerivAt
/-- The integrated number of intersections of one analytic arc with
parallel lines equals the integral of its absolute projection speed. -/
theorem projection_count_integral (f : ℂ → ℂ) (a b θ : ℝ)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal |normalProjection θ (deriv f t)| := by
  have hgi : Set.InjOn (fun t : ℝ => f t) (Set.Icc a b) := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) (Set.Icc a b) hgi]
  apply real_area_formula _ _ _ measurableSet_Icc hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
end EHP
end
-- ===== EHP.CroftonPieces =====
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem projection_count_integral_on (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
      ∫⁻ t in S, ENNReal.ofReal |normalProjection θ (deriv f t)| := by
  have hgi : Set.InjOn (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) S hgi]
  apply real_area_formula _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
theorem projection_count_aemeasurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount ((fun t : ℝ => f t) '' S) θ) volume := by
  have hgi : Set.InjOn (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  have heq : curveIntersectionCount ((fun t : ℝ => f t) '' S) θ =
      realFiberCount (normalProjection θ ∘ (fun t : ℝ => f t)) S :=
    funext (projection_count_image (fun t : ℝ => f t) S hgi θ)
  rw [heq]
  apply realFiberCount_aemeasurable _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
theorem projection_integral_measurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) := by
  simp_rw [projection_count_integral_on f S hS hinj ha]
  apply Measurable.lintegral_prod_right
  have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
    (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
  unfold normalProjection Function.uncurry
  fun_prop
theorem length_image_real_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    μH[1] ((fun t : ℝ => f t) '' S) = ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) := by
  let K : Set ℂ := Complex.ofReal '' Set.Icc a b
  let A : Set ℂ := Complex.ofReal '' S
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] K < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hA : MeasurableSet A := hS.image_of_continuousOn_injOn
    Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
  have hAK : A ⊆ K := Set.image_mono hsub
  have h := hausdorffMeasure_image_inter_eq_lintegral_deriv f (deriv f) K hK hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd A hA
  rw [Set.inter_eq_self_of_subset_left hAK] at h
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map Complex.ofReal (volume.restrict S)) =
        ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm Complex.continuous_ofReal.measurable
  rw [← map_ofReal_restrict S, hmap, Set.image_image] at h
  exact h
/-- Crofton is valid on arbitrary Borel portions of an analytic arc;
this version can be summed over disjoint chart partitions. -/
theorem crofton_analytic_arc_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' S) := by
  have hiS := hinj.mono (Set.image_mono hsub)
  have haS : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z :=
    fun z hz => ha z (Set.image_mono hsub hz)
  have hm : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
    unfold normalProjection
    fun_prop
  simp_rw [projection_count_integral_on f S hS hiS haS]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), length_image_real_subset f a b S hS hsub hinj ha hd]
end EHP
end
-- ===== EHP.CroftonUnion =====
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem curveIntersectionCount_iUnion (S : ℕ → Set ℂ)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j))) (θ h : ℝ) :
    curveIntersectionCount (⋃ i, S i) θ h = ∑' i, curveIntersectionCount (S i) θ h := by
  let T : ℕ → Set ℂ := fun i => {z | z ∈ S i ∧ normalProjection θ z = h}
  have heq : {z : ℂ | z ∈ ⋃ i, S i ∧ normalProjection θ z = h} = ⋃ i, T i := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, T]
    aesop
  have hpair : Set.univ.PairwiseDisjoint T := by
    intro i hi j hj hij
    exact (hdis hij).mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, ← ENNReal.tsum_set_one,
    ENNReal.tsum_biUnion (f := fun _ : ℂ => (1 : ℝ≥0∞)) hpair]
  simp only [ENNReal.tsum_set_one, T]
/-- A countable exceptional set does not change the integrated slice count. -/
theorem projection_integral_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ D) θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount S θ h := by
  apply lintegral_congr_ae
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩
end EHP
end
-- ===== EHP.AnalyticArcCover =====
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
/-- A compact injective arc given by a holomorphic coordinate. -/
structure AnalyticArc where
  map : ℂ → ℂ
  left : ℝ
  right : ℝ
  injective : Set.InjOn map (Complex.ofReal '' Set.Icc left right)
  analytic : ∀ z ∈ Complex.ofReal '' Set.Icc left right, AnalyticAt ℂ map z
  derivative_ne_zero : ∀ z ∈ Complex.ofReal '' Set.Icc left right, deriv map z ≠ 0
def AnalyticArc.param (A : AnalyticArc) (t : ℝ) : ℂ := A.map t
def AnalyticArc.trace (A : AnalyticArc) : Set ℂ := A.param '' Set.Icc A.left A.right
theorem AnalyticArc.continuousOn_param (A : AnalyticArc) :
    ContinuousOn A.param (Set.Icc A.left A.right) := by
  intro t ht
  have h : ContinuousAt (fun r : ℝ => A.map (r : ℂ)) t :=
    (A.analytic t ⟨t, ht, rfl⟩).continuousAt.comp
      (f := fun r : ℝ => (r : ℂ)) (x := t) Complex.continuous_ofReal.continuousAt
  exact h.continuousWithinAt
theorem AnalyticArc.isCompact_trace (A : AnalyticArc) : IsCompact A.trace :=
  isCompact_Icc.image_of_continuousOn A.continuousOn_param
/-- Every Borel subset of an arc is the image of a Borel set of parameters. -/
theorem AnalyticArc.borel_subset_representation (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Set.Icc A.left A.right ∧ A.param '' T = S := by
  classical
  let I := Set.Icc A.left A.right
  let g : ℝ → ℂ := I.piecewise A.param (fun _ => 0)
  have hgm : Measurable g := A.continuousOn_param.measurable_piecewise
    continuous_const.continuousOn measurableSet_Icc
  let T := I ∩ g ⁻¹' S
  have hTm : MeasurableSet T := measurableSet_Icc.inter (hgm hS)
  refine ⟨T, hTm, Set.inter_subset_left, ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hh := ht.2
    simpa [g, Set.mem_preimage, ht.1] using hh
  · intro hz
    obtain ⟨t, ht, rfl⟩ := hsub hz
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    simpa [g, Set.mem_preimage, I, ht] using hz
theorem AnalyticArc.crofton_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    (∀ θ, AEMeasurable (curveIntersectionCount S θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        curveIntersectionCount S θ h) = 2 * μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (Set.image_mono hTI)
  have hanT : ∀ z ∈ Complex.ofReal '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (Set.image_mono hTI hz)
  rw [← hT]
  exact ⟨projection_count_aemeasurable A.map T hTm hinjT hanT,
    projection_integral_measurable A.map T hTm hinjT hanT,
    crofton_analytic_arc_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero⟩
end EHP
end
-- ===== EHP.PolynomialLineCharts =====
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_chart_analytic (p : ℂ[X]) (hn : 0 < p.natDegree)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : (e : ℂ → ℂ) = p.eval)
    (w : ℂ) (hw : w ∈ e.target) (hcv : w ∉ criticalValues p) :
    AnalyticAt ℂ e.symm w := by
  let V := e.target ∩ (criticalValues p)ᶜ
  have hV : IsOpen V := e.open_target.inter (criticalValues_finite p hn).isClosed.isOpen_compl
  apply DifferentiableOn.analyticAt (s := V) _ (hV.mem_nhds ⟨hw, hcv⟩)
  intro v hv
  exact (inverse_chart_hasStrictDerivAt p e he v hv.1 hv.2).hasDerivAt.differentiableAt.differentiableWithinAt
/-- Near every point lying over a regular real value, the inverse real
line is contained in a compact injective analytic arc. -/
theorem exists_regular_inverse_line_arc (p : ℂ[X]) (hn : 0 < p.natDegree)
    (z : ℂ) (hz : (p.eval z).im = 0) (hcv : p.eval z ∉ criticalValues p) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace := by
  have hd : p.derivative.eval z ≠ 0 := fun hzero => hcv ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  let e := hf.toOpenPartialHomeomorph p.eval
  have he : (e : ℂ → ℂ) = p.eval := rfl
  have hzsource : z ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have hztarget : p.eval z ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target
  have hnhds : e.target ∩ (criticalValues p)ᶜ ∈ 𝓝 (p.eval z) :=
    Filter.inter_mem (e.open_target.mem_nhds hztarget)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hcv)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  have hzreal : (((p.eval z).re : ℝ) : ℂ) = p.eval z :=
    Complex.ext (by simp) (by simpa using hz.symm)
  let a := (p.eval z).re - r
  let b := (p.eval z).re + r
  have hinterval : Complex.ofReal '' Set.Icc a b ⊆ e.target ∩ (criticalValues p)ᶜ := by
    rintro w ⟨t, ht, rfl⟩
    apply hball
    change dist (t : ℂ) (p.eval z) ≤ r
    rw [← hzreal]
    simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2]
  let A : AnalyticArc := {
    map := e.symm
    left := a
    right := b
    injective := e.symm.injOn.mono (fun w hw => (hinterval hw).1)
    analytic := fun w hw => inverse_chart_analytic p hn e he w (hinterval hw).1 (hinterval hw).2
    derivative_ne_zero := by
      intro w hw
      rw [(inverse_chart_hasStrictDerivAt p e he w (hinterval hw).1 (hinterval hw).2).hasDerivAt.deriv]
      apply inv_ne_zero
      intro hzero
      apply (hinterval hw).2
      refine ⟨e.symm w, hzero, ?_⟩
      exact (congrFun he.symm _).trans (e.right_inv (hinterval hw).1)
  }
  let U := e.source ∩ p.eval ⁻¹' ball (p.eval z) r
  have hU : IsOpen U := e.open_source.inter (isOpen_ball.preimage p.continuous)
  refine ⟨A, U, hU, ⟨hzsource, by simpa using hr⟩, ?_⟩
  intro w hw
  have hwreal : (((p.eval w).re : ℝ) : ℂ) = p.eval w :=
    Complex.ext (by simp) (by simpa using hw.2.symm)
  have hdist : dist (p.eval w) (p.eval z) = |(p.eval w).re - (p.eval z).re| := by
    calc
      dist (p.eval w) (p.eval z) =
          dist (((p.eval w).re : ℝ) : ℂ) (((p.eval z).re : ℝ) : ℂ) :=
        congrArg₂ dist hwreal.symm hzreal.symm
      _ = _ := by simp [dist_eq_norm, ← Complex.ofReal_sub]
  have hwr : |(p.eval w).re - (p.eval z).re| < r := by
    simpa only [Set.mem_preimage, Metric.mem_ball, hdist] using hw.1.2
  refine ⟨(p.eval w).re, ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp hwr).1]
  · linarith [(abs_lt.mp hwr).2]
  · change e.symm (((p.eval w).re : ℝ) : ℂ) = w
    rw [hwreal]
    simpa only [he] using e.left_inv hw.1.1
end EHP
end
-- ===== EHP.EndIntegrals =====
section
open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem tendsto_unit_ray_cobounded (u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => u * (r : ℂ)) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa [norm_mul, hu, Real.norm_eq_abs] using
    (show Tendsto (fun r : ℝ => ‖r‖) atTop atTop from tendsto_norm_atTop_atTop)
end EHP
end
-- ===== EHP.LineLength =====
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
/-- Inverse images of compact subsets of a real line have finite length,
even when the line passes through a multiple critical value. -/
theorem inverse_real_compact_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hreal : ∀ w ∈ K, w.im = 0) :
    μH[1] (p.eval ⁻¹' K) < ⊤ := by
  apply ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage hK).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  let S := (fun z : ℂ => z ^ m) ⁻¹' (Complex.ofReal '' Set.Icc (-1) 1)
  have hfinite : μH[1] S < ⊤ := by
    have h := power_line_truncation_length m hm 1 (by norm_num)
    simp only [one_pow] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨U, hU, hUfinite⟩ := finiteAtFilter_preimage_of_nonzero_derivative
    φ ζ b hφ hb S hfinite
  refine ⟨U, ?_, hUfinite⟩
  rw [mem_nhdsWithin_iff_eventually] at hU ⊢
  have hbound : ∀ᶠ z in 𝓝 ζ, ‖φ z‖ < 1 :=
    hφ.hasDerivAt.continuousAt.norm.eventually (gt_mem_nhds (by simp [hφ0]))
  filter_upwards [hU, hbound] with z hz hzbound
  intro hzK
  apply hz
  have him : (φ z ^ m).im = 0 := by
    have h := congrArg Complex.im (hnormal z)
    simp only [Complex.add_im, hreal _ hzK, hreal _ hζ] at h
    linarith
  refine ⟨(φ z ^ m).re, ?_, ?_⟩
  · apply abs_le.mp
    calc
      |(φ z ^ m).re| ≤ ‖φ z ^ m‖ := Complex.abs_re_le_norm _
      _ = ‖φ z‖ ^ m := norm_pow _ _
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hzbound.le
  · exact Complex.ext (by simp) (by simpa using him.symm)
theorem inverse_line_segment_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) : μH[1] (p.eval ⁻¹' (Complex.ofReal '' Set.Icc a b)) < ⊤ := by
  apply inverse_real_compact_length_lt_top p hn _
    (isCompact_Icc.image Complex.continuous_ofReal)
  rintro w ⟨t, ht, rfl⟩
  simp
end EHP
end
-- ===== EHP.LineEnds =====
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem mem_real_symmetric_segment (z : ℂ) (T : ℝ) :
    z ∈ Complex.ofReal '' Set.Icc (-T) T ↔ z.im = 0 ∧ ‖z‖ ≤ T := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by simp, by simpa using (abs_le.mpr hr)⟩
  · rintro ⟨him, hnorm⟩
    have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using him.symm)
    refine ⟨z.re, ?_, hz⟩
    apply abs_le.mp
    have hnormeq : |z.re| = ‖z‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using congrArg norm hz
    exact hnormeq.le.trans hnorm
theorem power_line_shell (n : ℕ) (hn : 0 < n) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(b ^ n)) (b ^ n))) ∩
      {w | a ≤ ‖w‖} =
        ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ),
          (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b := by
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn b (ha.trans hab)]
  ext z
  constructor
  · rintro ⟨hz, hza⟩
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hsegment⟩ := Set.mem_iUnion.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, ⟨?_, hr.2⟩, rfl⟩⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg hr.1] using hza
  · intro hz
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hsegment⟩ := Set.mem_iUnion.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine ⟨Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, ⟨ha.trans hr.1, hr.2⟩, rfl⟩⟩, ?_⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg (ha.trans hr.1)] using hr.1
def inverseLineTruncation (p : ℂ[X]) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
theorem mem_inverseLineTruncation (p : ℂ[X]) (R : ℝ) (z : ℂ) :
    z ∈ inverseLineTruncation p R ↔ (p.eval z).im = 0 ∧ ‖p.eval z‖ ≤ R ^ p.natDegree :=
  mem_real_symmetric_segment (p.eval z) _
/-- A larger truncation is the bounded core together with the conformal
images of the 2n straight radial segments. -/
theorem inverse_line_core_and_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    inverseLineTruncation p b = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
  have hshell := power_line_shell p.natDegree hn a b ha.le hab
  have himage : f '' (((fun z : ℂ => z ^ p.natDegree) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(b ^ p.natDegree)) (b ^ p.natDegree))) ∩
      {w | a ≤ ‖w‖}) =
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
    rw [hshell]
    simp only [Set.image_iUnion, Set.image_image]
  rw [← himage]
  ext z
  constructor
  · intro hz
    by_cases hza : z ∈ inverseLineTruncation p a
    · exact Or.inl hza
    · right
      have hzb := (mem_inverseLineTruncation p b z).mp hz
      have hlarge : a ^ p.natDegree ≤ ‖p.eval z‖ := by
        have : ¬ ‖p.eval z‖ ≤ a ^ p.natDegree := fun h =>
          hza ((mem_inverseLineTruncation p a z).mpr ⟨hzb.1, h⟩)
        exact (lt_of_not_ge this).le
      have hzimage : z ∈ f '' {w | a ≤ ‖w‖} := by
        rw [← exterior_inverse_image p hn f a ha hinj hpower]
        exact hlarge
      obtain ⟨w, hw, rfl⟩ := hzimage
      refine ⟨w, ⟨?_, hw⟩, rfl⟩
      change w ^ p.natDegree ∈ Complex.ofReal '' Set.Icc _ _
      rw [← hpower w hw]
      exact hz
  · rintro (hz | ⟨w, ⟨hwline, hwa⟩, rfl⟩)
    · rw [mem_inverseLineTruncation] at hz ⊢
      exact ⟨hz.1, hz.2.trans (pow_le_pow_left₀ ha.le hab p.natDegree)⟩
    · change p.eval (f w) ∈ Complex.ofReal '' Set.Icc _ _
      rw [hpower w hwa]
      exact hwline
end EHP
end
-- ===== EHP.EndLengths =====
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem image_ray_segments_disjoint (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Icc a b) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hrr : 0 < r := ha.trans_le hr.1
  have hss : 0 < s := ha.trans_le hs.1
  have heq : u * (r : ℂ) = v * (s : ℂ) := hinj
    (by simpa [norm_mul, hu, abs_of_pos hrr] using hr.1)
    (by simpa [norm_mul, hv, abs_of_pos hss] using hs.1) (hzr.trans hzs.symm)
  have hrs : r = s := by
    simpa [norm_mul, hu, hv, abs_of_pos hrr, abs_of_pos hss] using congrArg norm heq
  subst s
  exact huv (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hrr.ne') heq)
theorem core_inter_end_subset_endpoint (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    inverseLineTruncation p a ∩ ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) ⊆
      {f (u * (a : ℂ))} := by
  rintro z ⟨hz, r, hr, rfl⟩
  have hrr : 0 < r := ha.trans_le hr.1
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos hrr] using hr.1
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos hrr] using hnorm
  have hra : r = a := le_antisymm (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow) hr.1
  simp [hra]
end EHP
end
-- ===== EHP.ProjectionBounds =====
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
theorem abs_normalProjection_le (θ : ℝ) (z : ℂ) : |normalProjection θ z| ≤ ‖z‖ := by
  have hunit : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-θ)
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, hunit, one_mul])
theorem AnalyticArc.projection_bound_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (Set.image_mono hTI)
  have hanT : ∀ z ∈ Complex.ofReal '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (Set.image_mono hTI hz)
  rw [← hT]
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => A.map t) '' T) θ h) ≤
    μH[1] ((fun t : ℝ => A.map t) '' T)
  rw [projection_count_integral_on A.map T hTm hinjT hanT,
    length_image_real_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero]
  apply lintegral_mono
  intro t
  exact (ENNReal.ofReal_le_ofReal (abs_normalProjection_le θ (deriv A.map t))).trans_eq
    (by simp [enorm_eq_nnnorm])
theorem projection_properties_of_countable_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => Set.inter_subset_right)
  have heq : (⋃ i, T i) = S := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    Set.inter_subset_right.trans (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have hsum (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (T i) θ h := by
    rw [← heq]
    simp_rw [curveIntersectionCount_iUnion T hdis]
    exact lintegral_tsum (fun i => (hdata i).1 θ)
  constructor
  · simp_rw [hsum]
    exact Measurable.tsum (fun i => (hdata i).2.1)
  · intro θ
    rw [hsum, ← heq, measure_iUnion hdis hTm]
    apply ENNReal.tsum_le_tsum
    intro i
    exact (A i).projection_bound_subset (T i) (hTm i) (hsub i) θ
theorem polynomial_projection_properties (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount G θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount G θ h) ≤ μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp only [he, curveIntersectionCount, Set.mem_empty_iff_false, false_and,
        Set.ofPred_false, Set.encard_empty, ENat.toENNReal_zero, lintegral_zero, measure_empty]
      exact ⟨measurable_const, fun _ => le_rfl⟩
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply projection_properties_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hproj (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount G θ h := by
    rw [← heq, projection_integral_union_countable G (S ∩ C) hD]
  constructor
  · simpa only [funext hproj] using hgood.1
  · intro θ
    rw [hproj]
    exact (hgood.2 θ).trans (measure_mono Set.sdiff_subset)
end EHP
end
-- ===== EHP.IntersectionBounds =====
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp
theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp
/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]
end EHP
end
-- ===== EHP.InverseDistanceDisk =====
section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_norm_integrable_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar volume]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul]
  apply IntegrableOn.congr_fun (f := fun _ : ℝ => (1 : ℝ))
    (integrable_const 1) _ measurableSet_Ioo
  intro r hr
  exact (mul_inv_cancel₀ hr.1.ne').symm
theorem integral_inverse_norm_ball (R : ℝ) (hR : 0 ≤ R) :
    (∫ z in ball (0 : ℂ) R, ‖z‖⁻¹) = 2*Real.pi*R := by
  let f : ℝ → ℝ := (Iio R).indicator (fun r => r⁻¹)
  have he : (fun z : ℂ => f ‖z‖) = (ball (0 : ℂ) R).indicator (fun z => ‖z‖⁻¹) := by
    funext z
    simp [f,Set.indicator,mem_ball_zero_iff]
  have hi := integral_fun_norm_addHaar (E := ℂ) volume f
  rw [he,integral_indicator measurableSet_ball] at hi
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul] at hi
  have hf : (∫ r in Ioi (0 : ℝ), r*f r) = R := by
    have heq : (fun r : ℝ => r*f r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (Iio R).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hrr : r < R
      · simp only [f,Set.indicator_of_mem (show r ∈ Iio R from hrr),mul_inv_cancel₀ (Set.mem_Ioi.mp hr).ne']
      · simp only [f,Set.indicator_of_notMem (show r ∉ Iio R from hrr),mul_zero]
    rw [integral_congr_ae heq,integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio R ∩ Ioi (0 : ℝ)=Ioo 0 R by ext r; simp; tauto]
    simp [hR]
  rw [hf] at hi
  simpa [Measure.real,Complex.volume_ball,NNReal.coe_real_pi,ENNReal.toReal_ofReal Real.pi_pos.le,
    nsmul_eq_mul,mul_assoc] using hi
theorem lintegral_inverse_norm_ball (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal ‖z‖⁻¹) = ENNReal.ofReal (2*Real.pi*R) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (inverse_norm_integrable_ball R)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg z))),
    integral_inverse_norm_ball R hR]
theorem inverse_distance_superlevel (a : ℂ) (t : ℝ) (ht : 0 < t) :
    {z : ℂ | t < ‖z-a‖⁻¹} = ball a t⁻¹ \ {a} := by
  ext z
  by_cases hz : z=a
  · simp [hz,ht.le]
  have hn : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  simp only [Set.mem_setOf_eq,Set.mem_sdiff,Set.mem_singleton_iff,mem_ball,dist_eq_norm,
    hz,not_false_eq_true,and_true]
  rw [inv_eq_one_div,lt_div_iff₀ hn,inv_eq_one_div,lt_div_iff₀ ht]
  constructor <;> intro h <;> nlinarith
theorem inverse_distance_superlevel_measure (a : ℂ) (t : ℝ) (ht : 0 < t)
    (S : Set ℂ) :
    (volume.restrict S) {z : ℂ | t < ‖z-a‖⁻¹} = volume (ball a t⁻¹ ∩ S) := by
  rw [inverse_distance_superlevel a t ht,
    Measure.restrict_apply (measurableSet_ball.diff (measurableSet_singleton a))]
  rw [show (ball a t⁻¹ \ {a}) ∩ S=(ball a t⁻¹ ∩ S) \ {a} by ext z; simp; tauto]
  exact measure_sdiff_null' (measure_mono_null Set.inter_subset_right (measure_singleton a))
theorem inverse_distance_rearrangement (a : ℂ) (R : ℝ) (hR : 0 < R)
    (S : Set ℂ) (hS : MeasurableSet S) (hvol : volume S ≤ volume (ball (0 : ℂ) R)) :
    (∫⁻ z in S, ENNReal.ofReal ‖z-a‖⁻¹) ≤ ENNReal.ofReal (2*Real.pi*R) := by
  rw [← lintegral_inverse_norm_ball R hR.le]
  have hm (a : ℂ) : Measurable (fun z : ℂ => ‖z-a‖⁻¹) := by fun_prop
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict S)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a)))) (hm a).aemeasurable,
    lintegral_eq_lintegral_meas_lt (volume.restrict (ball (0 : ℂ) R))
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg z)))
    (show Measurable (fun z : ℂ => ‖z‖⁻¹) by fun_prop).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [inverse_distance_superlevel_measure a t ht]
  have he := inverse_distance_superlevel_measure 0 t ht (ball (0 : ℂ) R)
  simp only [sub_zero] at he
  rw [he]
  by_cases htr : t⁻¹ ≤ R
  · rw [Set.inter_eq_left.mpr (ball_subset_ball htr)]
    calc
      _ ≤ volume (ball a t⁻¹) := measure_mono Set.inter_subset_left
      _ = volume (ball (0 : ℂ) t⁻¹) := by simp
  · have hrt : R ≤ t⁻¹ := (lt_of_not_ge htr).le
    rw [Set.inter_eq_right.mpr (ball_subset_ball hrt)]
    exact (measure_mono Set.inter_subset_right).trans hvol
end EHP
end
-- ===== EHP.ProjectiveArgument =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
/-- An argument modulo pi, in the chart excluding the imaginary axis. -/
def projectiveArgument (z : ℂ) : ℝ := Real.arctan (z.im / z.re)
theorem projectiveArgument_mem (z : ℂ) :
    projectiveArgument z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _
theorem projectiveArgument_fiber (z : ℂ) (hz : z ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (z.re ≠ 0 ∧ projectiveArgument z = φ) ↔
      (Complex.exp (-(φ : ℂ) * Complex.I) * z).im = 0 := by
  have hc : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  have he : (Complex.exp (-(φ : ℂ) * Complex.I) * z).im =
      Real.cos φ * z.im - Real.sin φ * z.re := by
    simp [Complex.mul_im, Complex.exp_re, Complex.exp_im]
    ring
  rw [he]
  constructor
  · rintro ⟨hr, ha⟩
    have ht : z.im / z.re = Real.tan φ := by
      rw [← ha, projectiveArgument, Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos] at ht
    exact sub_eq_zero.mpr (by
      have := (div_eq_div_iff hr hc).mp ht
      nlinarith)
  · intro heq
    have hr : z.re ≠ 0 := by
      intro hr
      have hi : z.im = 0 := by
        have : Real.cos φ * z.im = 0 := by simpa [hr] using heq
        exact (mul_eq_zero.mp this).resolve_left hc
      exact hz (Complex.ext hr hi)
    refine ⟨hr, Real.arctan_eq_of_tan_eq ?_ hφ⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hr]
    nlinarith
/-- Distinct parameters where a complex curve meets a target line through zero. -/
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)
end EHP
end
-- ===== EHP.ProjectionMeasurability =====
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem projection_count_ae_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    curveIntersectionCount (S ∪ D) θ =ᵐ[volume] curveIntersectionCount S θ := by
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩
theorem projection_count_measurable_of_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => Set.inter_subset_right)
  have heq : (⋃ i, T i) = S := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    Set.inter_subset_right.trans (disjointed_subset _ i)
  have heqf : curveIntersectionCount S θ =
      (fun h => ∑' i, curveIntersectionCount (T i) θ h) := by
    funext h
    rw [← heq, curveIntersectionCount_iUnion T hdis]
  rw [heqf]
  exact AEMeasurable.tsum (fun i => ((A i).crofton_subset (T i) (hTm i) (hsub i)).1 θ)
theorem polynomial_projection_count_aemeasurable (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : AEMeasurable (curveIntersectionCount G θ) volume := by
    rcases G.eq_empty_or_nonempty with he | hne
    · have hc : curveIntersectionCount G θ = (fun _ : ℝ => (0 : ℝ≥0∞)) := by
        funext h
        simp [he, curveIntersectionCount]
      rw [hc]
      exact aemeasurable_const
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply projection_count_measurable_of_analytic_cover G hG (fun i => A (v i)) ?_ θ
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hae := projection_count_ae_union_countable G (S ∩ C) hD θ
  rw [heq] at hae
  exact hgood.congr hae.symm
theorem curveIntersectionCount_union {S T : Set ℂ} (hdis : Disjoint S T) (θ h : ℝ) :
    curveIntersectionCount (S ∪ T) θ h =
      curveIntersectionCount S θ h + curveIntersectionCount T θ h := by
  have heq : {z : ℂ | z ∈ S ∪ T ∧ normalProjection θ z = h} =
      {z : ℂ | z ∈ S ∧ normalProjection θ z = h} ∪
      {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hd : Disjoint {z : ℂ | z ∈ S ∧ normalProjection θ z = h}
      {z : ℂ | z ∈ T ∧ normalProjection θ z = h} :=
    hdis.mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, Set.encard_union_eq hd, ENat.toENNReal_add]
/-- Intersections confined to a countable set do not obstruct additivity
of the integrated projection counts. -/
theorem projection_integral_union (S T : Set ℂ) (hinter : (S ∩ T).Countable)
    (θ : ℝ) (hS : AEMeasurable (curveIntersectionCount S θ) volume)
    (_hT : AEMeasurable (curveIntersectionCount T θ) volume) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ T) θ h) =
      (∫⁻ h : ℝ, curveIntersectionCount S θ h) +
        ∫⁻ h : ℝ, curveIntersectionCount T θ h := by
  have hnull : volume (normalProjection θ '' (S ∩ T)) = 0 :=
    (hinter.image _).measure_zero volume
  have hae : curveIntersectionCount (S ∪ T) θ =ᵐ[volume]
      fun h => curveIntersectionCount S θ h + curveIntersectionCount T θ h := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
    have heq : {z : ℂ | z ∈ S ∪ T ∧ normalProjection θ z = h} =
        {z : ℂ | z ∈ S ∧ normalProjection θ z = h} ∪
        {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto
    have hd : Disjoint {z : ℂ | z ∈ S ∧ normalProjection θ z = h}
        {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
      rw [Set.disjoint_left]
      intro z hz ht
      exact hh ⟨z, ⟨hz.1, ht.1⟩, hz.2⟩
    unfold curveIntersectionCount
    rw [heq, Set.encard_union_eq hd, ENat.toENNReal_add]
  rw [lintegral_congr_ae hae, lintegral_add_left' hS]
theorem curveIntersectionCount_biUnion_finset {ι : Type*} (I : Finset ι)
    (S : ι → Set ℂ) (hdis : Set.PairwiseDisjoint (I : Set ι) S) (θ h : ℝ) :
    curveIntersectionCount (⋃ i ∈ I, S i) θ h =
      ∑ i ∈ I, curveIntersectionCount (S i) θ h := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [curveIntersectionCount]
  | @insert i I hi ih =>
    have hd : Disjoint (S i) (⋃ j ∈ I, S j) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hdis (by simp) (by simp [hj]) (by intro he; exact hi (he ▸ hj))
    have hI : Set.PairwiseDisjoint (I : Set ι) S := by
      intro j hj k hk hjk
      exact hdis (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk
    simpa only [Finset.set_biUnion_insert, Finset.sum_insert hi,
      curveIntersectionCount_union hd] using congrArg
        (fun t => curveIntersectionCount (S i) θ h + t) (ih hI)
theorem projection_integral_biUnion_finset {ι : Type*} (I : Finset ι)
    (S : ι → Set ℂ) (hdis : Set.PairwiseDisjoint (I : Set ι) S)
    (θ : ℝ) (hm : ∀ i ∈ I, AEMeasurable (curveIntersectionCount (S i) θ) volume) :
    (∫⁻ h : ℝ, curveIntersectionCount (⋃ i ∈ I, S i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h := by
  simp_rw [curveIntersectionCount_biUnion_finset I S hdis]
  exact lintegral_finsetSum' I hm
end EHP
end
-- ===== EHP.ProjectedEnds =====
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_sub (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z - w) = normalProjection θ z - normalProjection θ w := by
  simp [normalProjection, mul_sub, Complex.sub_im]
/-- The projection error is controlled by the same derivative error in
every direction, including directions parallel to an asymptotic ray. -/
theorem projected_speed_error_bound (θ : ℝ) (u v : ℂ) (hu : ‖u‖ = 1) :
    abs (|normalProjection θ (u * v)| - |normalProjection θ u|) ≤ ‖v - 1‖ := by
  calc
    _ ≤ |normalProjection θ (u * v) - normalProjection θ u| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = |normalProjection θ (u * v - u)| := by rw [normalProjection_sub]
    _ ≤ ‖u * v - u‖ := abs_normalProjection_le θ _
    _ = ‖v - 1‖ := by rw [← mul_sub_one, norm_mul, hu, one_mul]
theorem projection_count_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : u ≠ 0)
    (a b θ : ℝ)
    (hinj : Set.InjOn f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (han : ∀ z ∈ (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ,
      curveIntersectionCount ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) θ h) =
      ∫⁻ r in Set.Icc a b, ENNReal.ofReal |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  let g : ℂ → ℂ := fun z => f (u * z)
  have hgi : Set.InjOn g (Complex.ofReal '' Set.Icc a b) := by
    rintro z ⟨r, hr, rfl⟩ w ⟨s, hs, rfl⟩ heq
    exact mul_left_cancel₀ hu (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hga : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ g z := by
    rintro z ⟨r, hr, rfl⟩
    exact (han _ ⟨r, hr, rfl⟩).comp (analyticAt_const.mul analyticAt_id)
  have hgd (r : ℝ) (hr : r ∈ Set.Icc a b) :
      deriv g (r : ℂ) = u * deriv f (u * (r : ℂ)) := by
    have h := (han _ ⟨r, hr, rfl⟩).hasStrictDerivAt.comp (r : ℂ)
      ((hasStrictDerivAt_id (r : ℂ)).const_mul u)
    simpa only [g, Function.comp_def, mul_one, mul_comm] using h.hasDerivAt.deriv
  have heq := projection_count_integral g a b θ hgi hga
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => g t) '' Set.Icc a b) θ h) = _
  rw [heq]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro r hr
  dsimp only
  rw [hgd r hr]
theorem ray_derivative_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) atTop := by
  have hm : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) :=
    (((measurable_deriv f).comp
      (continuous_const.mul Complex.continuous_ofReal).measurable).sub measurable_const).norm
  have hc : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow] using h
  have ho : (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [hC] with r hr
    simpa [norm_pow, norm_inv, hu] using hr
  exact ho.integrableAtFilter hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
/-- One starting radius works for all projection directions. -/
theorem projected_ray_error_integrable (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a) ∧
      ∀ θ : ℝ, IntegrableOn
        (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|) (Set.Ici a) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp
    (ray_derivative_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint := hR.mono_set (Set.Ici_subset_Ici.mpr ((le_max_left R 1).trans ha))
  refine ⟨hint, fun θ => ?_⟩
  have hm : Measurable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|) := by
    unfold normalProjection
    apply Measurable.sub _ measurable_const
    apply continuous_abs.measurable.comp
    apply Complex.continuous_im.measurable.comp
    exact measurable_const.mul (measurable_const.mul
      ((measurable_deriv f).comp (continuous_const.mul Complex.continuous_ofReal).measurable))
  apply hint.mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun r => by
    simpa only [Real.norm_eq_abs] using projected_speed_error_bound θ u
      (deriv f (u * (r : ℂ))) hu)
end EHP
end
-- ===== EHP.ProjectionDecomposition =====
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
/-- The projection version of the core/end decomposition. Each end
contributes its absolute projected velocity, and shared endpoints have
zero measure in the offset variable. -/
theorem inverse_line_projection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p b) θ h) =
      (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p a) θ h) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b,
          ENNReal.ofReal |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hbound (u : ℂ) (hu : u ∈ U) (r : ℝ) (hr : r ∈ Set.Icc a b) : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hunit u hu, abs_of_pos (ha.trans_le hr.1)] using hr.1
  have hcompact (u : ℂ) (hu : u ∈ U) : IsCompact (E u) := by
    apply isCompact_Icc.image_of_continuousOn
    intro r hr
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    exact ((hanalytic _ (hbound u hu r hr)).continuousAt.comp
      (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc).continuousWithinAt
  have heq : inverseLineTruncation p b = inverseLineTruncation p a ∪ ⋃ u ∈ U, E u :=
    inverse_line_core_and_ends p hn f a b ha hab hinj hpower
  have hreal (u : ℂ) (hu : u ∈ U) : ∀ z ∈ E u, (p.eval z).im = 0 := by
    intro z hz
    have hzΓ : z ∈ inverseLineTruncation p b := by
      rw [heq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, hz⟩⟩)
    exact ((mem_inverseLineTruncation p b z).mp hzΓ).1
  have hcount (u : ℂ) (hu : u ∈ U) : AEMeasurable (curveIntersectionCount (E u) θ) volume :=
    polynomial_projection_count_aemeasurable p hn (E u) (hcompact u hu).measurableSet
      (hreal u hu) θ
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hcountAll : AEMeasurable (curveIntersectionCount (⋃ u ∈ U, E u) θ) volume := by
    apply polynomial_projection_count_aemeasurable p hn _ hmeas ?_ θ
    intro z hz
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hzE⟩ := Set.mem_iUnion.mp hzu
    exact hreal u hu z hzE
  have hcore : AEMeasurable (curveIntersectionCount (inverseLineTruncation p a) θ) volume := by
    apply polynomial_projection_count_aemeasurable p hn
    · exact p.continuous.measurable
        ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
    · intro z hz
      exact ((mem_inverseLineTruncation p a z).mp hz).1
  have hinter : (inverseLineTruncation p a ∩ ⋃ u ∈ U, E u).Countable := by
    apply ((U.finite_toSet.image (fun u => f (u * (a : ℂ)))).countable).mono
    rintro z ⟨hz, hze⟩
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hze
    obtain ⟨hu, hzeu⟩ := Set.mem_iUnion.mp hzu
    have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
    exact ⟨u, hu, (Set.mem_singleton_iff.mp he).symm⟩
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [heq, projection_integral_union _ _ hinter θ hcore hcountAll,
    projection_integral_biUnion_finset U E hpair θ hcount]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply projection_count_ray_segment f u (by
    intro hz
    simpa [hz] using hunit u hu) a b θ
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)
end EHP
end
-- ===== EHP.ProjectedTail =====
section
open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem continuous_normalProjection (θ : ℝ) : Continuous (normalProjection θ) := by
  unfold normalProjection
  fun_prop
theorem normalProjection_mul_real (θ : ℝ) (u : ℂ) (r : ℝ) :
    normalProjection θ (u * (r : ℂ)) = r * normalProjection θ u := by
  simp [normalProjection, Complex.mul_im, mul_comm]
  ring
theorem exterior_derivative_tendsto_one (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2)) :
    Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto (by simpa using hi.pow 2)
  simpa using hd.add (tendsto_const_nhds (x := (1 : ℂ)))
theorem projected_ray_position_error_tendsto_zero (f : ℂ → ℂ)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (u : ℂ) (hu : ‖u‖ = 1) (θ : ℝ) :
    Tendsto (fun r : ℝ => normalProjection θ (f (u * (r : ℂ))) -
      r * normalProjection θ u) atTop (𝓝 0) := by
  have hz : Tendsto (fun w : ℂ => f w - w) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto tendsto_inv₀_cobounded
  have h := (continuous_normalProjection θ).continuousAt.tendsto.comp
    (hz.comp (tendsto_unit_ray_cobounded u hu))
  change Tendsto (fun r : ℝ => normalProjection θ (f (u * (r : ℂ)) - u * (r : ℂ)))
    atTop (𝓝 (normalProjection θ 0)) at h
  have hzero : normalProjection θ 0 = 0 := by simp [normalProjection]
  simpa only [normalProjection_sub, normalProjection_mul_real, hzero] using h
theorem hasStrictDerivAt_projected_ray (f : ℂ → ℂ) (u : ℂ) (θ r : ℝ)
    (hf : AnalyticAt ℂ f (u * (r : ℂ))) :
    HasStrictDerivAt (fun t : ℝ => normalProjection θ (f (u * (t : ℂ))))
      (normalProjection θ (u * deriv f (u * (r : ℂ)))) r := by
  have h := (hf.hasStrictDerivAt.comp (r : ℂ)
    ((hasStrictDerivAt_id (r : ℂ)).const_mul u)).const_mul
      (Complex.exp (-(θ : ℂ) * Complex.I))
  have hh := hasStrictDerivAt_im_comp_ofReal h
  simpa only [Function.comp_def, normalProjection, mul_one, mul_comm (deriv f _) u] using hh
/-- In any direction not parallel to the asymptotic ray, its oriented
projection is strictly increasing sufficiently far out. -/
theorem projected_ray_eventually_strictMono (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici R) ∧
      ContinuousOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici R) := by
  have hd := (exterior_derivative_tendsto_one f hO).comp (tendsto_unit_ray_cobounded u hu)
  have hc : Continuous (fun v : ℂ => ε * normalProjection θ (u * v)) := by
    exact continuous_const.mul ((continuous_normalProjection θ).comp (continuous_const.mul continuous_id))
  have hpos : ∀ᶠ r : ℝ in atTop,
      0 < ε * normalProjection θ (u * deriv f (u * (r : ℂ))) := by
    have ht := hc.continuousAt.tendsto.comp hd
    apply ht.eventually
    simpa using lt_mem_nhds hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  let R := max 1 (max R₀ R₁)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₁' : R₁ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hder (r : ℝ) (hr : r ∈ Set.Ici R) :
      HasStrictDerivAt (fun t : ℝ => ε * normalProjection θ (f (u * (t : ℂ))))
        (ε * normalProjection θ (u * deriv f (u * (r : ℂ)))) r := by
    apply (hasStrictDerivAt_projected_ray f u θ r ?_).const_mul ε
    apply han
    simpa [norm_mul, hu, abs_of_pos (hR.trans_le hr)] using hR₀.trans hr
  have hcont : ContinuousOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ))))
      (Set.Ici R) := fun r hr => (hder r hr).hasDerivAt.continuousAt.continuousWithinAt
  refine ⟨R, hR, hR₀, ?_, hcont⟩
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici R) hcont
  · intro r hr
    exact (hder r (interior_subset hr)).hasDerivAt.hasDerivWithinAt
  · intro r hr
    exact hR₁ r (hR₁'.trans (interior_subset hr))
theorem projected_ray_tendsto_atTop (f : ℂ → ℂ)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    Tendsto (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) atTop atTop := by
  have herr := (projected_ray_position_error_tendsto_zero f hO u hu θ).const_mul ε
  have hlin : Tendsto (fun r : ℝ => (ε * normalProjection θ u) * r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hε).mpr tendsto_id
  have h := hlin.atTop_add herr
  convert h using 1
  funext r
  ring
end EHP
end
-- ===== EHP.ProjectionReal =====
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def projectionLength (S : Set ℂ) (θ : ℝ) : ℝ :=
  (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal
theorem projectionLength_nonneg (S : Set ℂ) (θ : ℝ) : 0 ≤ projectionLength S θ :=
  ENNReal.toReal_nonneg
theorem inverse_line_real_projection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    projectionLength (inverseLineTruncation p b) θ =
      projectionLength (inverseLineTruncation p a) θ +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  have heq := inverse_line_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower
  have hmeas : MeasurableSet (inverseLineTruncation p b) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hreal : ∀ z ∈ inverseLineTruncation p b, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1
  have hfinite : (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p b) θ h) < ⊤ :=
    ((polynomial_projection_properties p hn _ hmeas hreal).2 θ).trans_lt
      (inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree))
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := ENNReal.add_lt_top.mp hfinite
  unfold projectionLength
  rw [heq, ENNReal.toReal_add hcore.ne hsum.ne,
    ENNReal.toReal_sum (fun u hu => (ENNReal.sum_lt_top.mp hsum u hu).ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hm : Measurable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|) :=
    continuous_abs.measurable.comp ((continuous_normalProjection θ).measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp
        (continuous_const.mul Complex.continuous_ofReal).measurable)))
  have hi := integral_eq_lintegral_of_nonneg_ae
    (μ := volume.restrict (Set.Icc a b))
    (Filter.Eventually.of_forall (fun r : ℝ => abs_nonneg
      (normalProjection θ (u * deriv f (u * (r : ℂ)))))) hm.aestronglyMeasurable
  rw [← hi, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
end EHP
end
-- ===== EHP.ProjectionDeficitLimit =====
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
def modelProjectionSlope (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), |normalProjection θ u|
theorem modelProjectionSlope_le (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    modelProjectionSlope n θ ≤ 2 * n := by
  have hn2 : 0 < 2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset
  calc
    _ ≤ ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      exact (abs_normalProjection_le θ u).trans_eq
        (Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne')
    _ = 2 * n := by simp [hcard]
theorem inverse_line_projection_renormalized_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ =
      modelProjectionSlope p.natDegree θ * a - projectionLength (inverseLineTruncation p a) θ -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
            |normalProjection θ u|) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|)
        volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunit, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact (continuous_abs.continuousAt.comp
      ((continuous_normalProjection θ).continuousAt.comp (hd.const_mul u))).continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * |normalProjection θ u| := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum :
      (∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∑ u ∈ U, ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * modelProjectionSlope p.natDegree θ := by
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [inverse_line_real_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring
/-- Every direction has a finite renormalized projection limit. The
radius for the integral representation is independent of the direction. -/
theorem exists_centered_projection_deficit_limits (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, ∀ θ : ℝ, Tendsto
      (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
        projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ)) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U, ∀ θ : ℝ,
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact (hlim a ha).2
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0 < a := hR₀.trans_le ha.2
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  let D : ℝ → ℝ := fun θ => modelProjectionSlope p.natDegree θ * a -
    projectionLength (inverseLineTruncation p a) θ -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|)
  refine ⟨D, fun θ => ?_⟩
  have ht : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * a -
      projectionLength (inverseLineTruncation p a) θ -
      ∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) atTop (𝓝 (D θ)) := by
    apply tendsto_const_nhds.sub
    apply tendsto_finsetSum U
    intro u hu
    exact intervalIntegral_tendsto_integral_Ioi a
      ((ha.1 u hu θ).mono_set Set.Ioi_subset_Ici_self) tendsto_id
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_projection_renormalized_identity p hn f a b θ hap hab hinja hana hpowa).symm
end EHP
end
-- ===== EHP.InfiniteEnds =====
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_real_eq_core_and_infinite_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | (p.eval z).im = 0} = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ici a := by
  ext z
  constructor
  · intro hz
    let b := max a (1 + ‖p.eval z‖)
    have hab : a ≤ b := le_max_left _ _
    have hb : 1 ≤ b := (by linarith [norm_nonneg (p.eval z)] : 1 ≤ 1 + ‖p.eval z‖).trans
      (le_max_right _ _)
    have hzb : z ∈ inverseLineTruncation p b := by
      rw [mem_inverseLineTruncation]
      refine ⟨hz, ?_⟩
      exact (le_trans (by linarith : ‖p.eval z‖ ≤ 1 + ‖p.eval z‖)
        (le_max_right _ _)).trans (le_self_pow₀ hb hn.ne')
    rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower] at hzb
    rcases hzb with hcore | hends
    · exact Or.inl hcore
    · right
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, hr.1, rfl⟩⟩
  · rintro (hcore | hends)
    · exact ((mem_inverseLineTruncation p a z).mp hcore).1
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      have hzr : f (u * (r : ℂ)) ∈ inverseLineTruncation p r := by
        rw [inverse_line_core_and_ends p hn f a r ha hr hinj hpower]
        exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
          ⟨hu, r, ⟨hr, le_rfl⟩, rfl⟩⟩)
      exact ((mem_inverseLineTruncation p r _).mp hzr).1
theorem inverse_real_eq_core_and_open_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | (p.eval z).im = 0} = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a := by
  rw [inverse_real_eq_core_and_infinite_ends p hn f a ha hinj hpower]
  apply Set.Subset.antisymm
  · rintro z (hcore | hends)
    · exact Or.inl hcore
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      rcases lt_or_eq_of_le (Set.mem_Ici.mp hr) with hlt | heq
      · exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, hlt, rfl⟩⟩)
      · subst r
        left
        rw [inverse_line_core_and_ends p hn f a a ha le_rfl hinj hpower]
        exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
          ⟨hu, a, ⟨le_rfl, le_rfl⟩, rfl⟩⟩)
  · rintro z (hcore | hends)
    · exact Or.inl hcore
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le, rfl⟩⟩)
end EHP
end
-- ===== EHP.RootDirections =====
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_eq_norm_mul_sin (θ : ℝ) (v : ℂ) :
    normalProjection θ v = ‖v‖ * Real.sin (v.arg - θ) := by
  have hc : Complex.exp (-(θ : ℂ) * Complex.I) * v =
      (‖v‖ : ℂ) * Complex.exp (((v.arg - θ : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp (-(θ : ℂ) * Complex.I) *
          ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) :=
        congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
      _ = (‖v‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
          Complex.exp ((v.arg : ℂ) * Complex.I)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  unfold normalProjection
  rw [hc]
  simp [Complex.mul_im, Complex.exp_im]
theorem countable_zero_projection_directions (u : ℂ) (hu : u ≠ 0) :
    {θ : ℝ | normalProjection θ u = 0}.Countable := by
  apply (Set.countable_range (fun k : ℤ => u.arg - (k : ℝ) * Real.pi)).mono
  intro θ hθ
  change normalProjection θ u = 0 at hθ
  rw [normalProjection_eq_norm_mul_sin] at hθ
  have hs : Real.sin (u.arg - θ) = 0 := (mul_eq_zero.mp hθ).resolve_left (norm_ne_zero_iff.mpr hu)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k, by linarith⟩
theorem integral_modelProjectionSlope (n : ℕ) (hn : 0 < n) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, modelProjectionSlope n θ) = 4 * n := by
  have hn2 : 0 < 2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset
  have hi (u : ℂ) : IntegrableOn (fun θ : ℝ => |normalProjection θ u|)
      (Set.Icc (0 : ℝ) Real.pi) := by
    have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
      unfold normalProjection
      fun_prop
    exact hc.continuousOn.integrableOn_Icc
  unfold modelProjectionSlope
  rw [integral_finsetSum _ (fun u _ => hi u)]
  have heach (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
      (∫ θ in Set.Icc (0 : ℝ) Real.pi, |normalProjection θ u|) = 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have h := integral_absolute_normal_projection u
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    simpa only [normalProjection, hunorm, mul_one] using h
  rw [Finset.sum_congr rfl heach]
  simp [hcard]
  ring
end EHP
end
-- ===== EHP.TailIntersections =====
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem projected_ray_eventually_halfline (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (hO' : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧ ∀ a : ℝ, R ≤ a →
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε * normalProjection θ (f (u * (a : ℂ)))) := by
  obtain ⟨R, hR, hR₀, hmono, hcont⟩ :=
    projected_ray_eventually_strictMono f R₀ han hO' u hu θ ε hε
  refine ⟨R, hR, hR₀, fun a ha => ?_⟩
  have hsub : Set.Ici a ⊆ Set.Ici R := Set.Ici_subset_Ici.mpr ha
  have hma := hmono.mono hsub
  exact ⟨hma, (hcont.mono hsub).image_Ioi_of_strictMonoOn hma
    (projected_ray_tendsto_atTop f hO u hu θ ε hε)⟩
/-- An open monotone end meets a projected line once precisely when its
offset lies beyond the projected endpoint. -/
theorem monotone_end_intersection_count (g : ℝ → ℂ) (a θ ε : ℝ) (hε : ε ≠ 0)
    (hmono : StrictMonoOn (fun r => ε * normalProjection θ (g r)) (Set.Ici a))
    (himage : (fun r => ε * normalProjection θ (g r)) '' Set.Ioi a =
      Set.Ioi (ε * normalProjection θ (g a))) (h : ℝ) :
    curveIntersectionCount (g '' Set.Ioi a) θ h =
      if ε * normalProjection θ (g a) < ε * h then 1 else 0 := by
  classical
  by_cases hh : ε * normalProjection θ (g a) < ε * h
  · rw [if_pos hh]
    obtain ⟨r, hr, her⟩ : ∃ r ∈ Set.Ioi a, ε * normalProjection θ (g r) = ε * h := by
      have hi : ε * h ∈ Set.Ioi (ε * normalProjection θ (g a)) := hh
      rw [← himage] at hi
      exact hi
    have hpr : normalProjection θ (g r) = h := mul_left_cancel₀ hε her
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = {g r} := by
      ext z
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hps⟩
        have hrs : s = r := hmono.injOn (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le) (by rw [hps, hpr])
        simp [hrs]
      · intro hz
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨⟨r, hr, rfl⟩, hpr⟩
    unfold curveIntersectionCount
    rw [heq]
    simp
  · rw [if_neg hh]
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨r, hr, rfl⟩, hpr⟩
      apply hh
      have hi := hmono (show a ∈ Set.Ici a from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le) (Set.mem_Ioi.mp hr)
      simpa [hpr] using hi
    unfold curveIntersectionCount
    rw [heq]
    simp
theorem core_disjoint_open_end (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    Disjoint (inverseLineTruncation p a)
      ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨r, hr, rfl⟩
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos (ha.trans hr)] using hr.le
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos (ha.trans hr)] using hnorm
  exact (not_le_of_gt hr) (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow)
theorem image_open_rays_disjoint (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Ioi a) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hd := image_ray_segments_disjoint f a (max r s) ha hinj u v hu hv huv
  exact Set.disjoint_left.mp hd
    ⟨r, ⟨hr.le, le_max_left _ _⟩, hzr⟩ ⟨s, ⟨hs.le, le_max_right _ _⟩, hzs⟩
theorem inverse_real_intersection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a θ : ℝ) (ha : 0 < a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (ε : ℂ → ℝ)
    (hε : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ), ε u ≠ 0)
    (hmono : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a))
    (himage : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ))))) (h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      curveIntersectionCount (inverseLineTruncation p a) θ h +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        if ε u * normalProjection θ (f (u * (a : ℂ))) < ε u * h then 1 else 0 := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcore : Disjoint (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    rw [Set.disjoint_iUnion_right]
    intro u
    rw [Set.disjoint_iUnion_right]
    intro hu
    exact core_disjoint_open_end p hn f a ha hpower u (hunit u hu)
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_open_rays_disjoint f a ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_real_eq_core_and_open_ends p hn f a ha hinj hpower,
    curveIntersectionCount_union hcore,
    curveIntersectionCount_biUnion_finset U E hpair]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  exact monotone_end_intersection_count (fun r => f (u * (r : ℂ))) a θ (ε u)
    (hε u hu) (hmono u hu) (himage u hu) h
end EHP
end
-- ===== EHP.HalflineIntegrals =====
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def halflineCount (ε c h : ℝ) : ℝ≥0∞ := if ε * c < ε * h then 1 else 0
theorem halflineCount_measurable (ε c : ℝ) : Measurable (halflineCount ε c) := by
  exact measurable_const.ite
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id)) measurable_const
theorem lintegral_halflineCount (ε c H : ℝ) (hε : ε = 1 ∨ ε = -1) (hc : |c| ≤ H) :
    (∫⁻ h in Set.Icc (-H) H, halflineCount ε c h) = ENNReal.ofReal (H - ε * c) := by
  have hc' := abs_le.mp hc
  rcases hε with rfl | rfl
  · have hf : halflineCount 1 c = (Set.Ioi c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      simp [halflineCount, Set.indicator]
    have hset : Set.Ioi c ∩ Set.Icc (-H) H = Set.Ioc c H := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · exact fun hh => ⟨hh.1, hh.2.2⟩
      · exact fun hh => ⟨hh.1, hc'.1.trans hh.1.le, hh.2⟩
    rw [hf, lintegral_indicator measurableSet_Ioi, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ioi, hset, Real.volume_Ioc]
    simp
  · have hf : halflineCount (-1) c = (Set.Iio c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      simp [halflineCount, Set.indicator]
    have hset : Set.Iio c ∩ Set.Icc (-H) H = Set.Ico (-H) c := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · exact fun hh => ⟨hh.2.1, hh.1⟩
      · exact fun hh => ⟨hh.2, hh.1, hh.2.le.trans hc'.2⟩
    rw [hf, lintegral_indicator measurableSet_Iio, setLIntegral_one,
      Measure.restrict_apply measurableSet_Iio, hset, Real.volume_Ico]
    congr 1
    ring
theorem projection_count_support_bound (S : Set ℂ) (θ H : ℝ)
    (hS : ∀ z ∈ S, |normalProjection θ z| ≤ H) :
    Function.support (curveIntersectionCount S θ) ⊆ Set.Icc (-H) H := by
  intro h hh
  by_contra hn
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = h} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, he⟩
    exact hn (abs_le.mp (he ▸ hS z hz))
  apply hh
  simp [curveIntersectionCount, heq]
/-- A global intersection bound controls the core by the signed
positions of its outward monotone ends. -/
theorem projectionLength_le_signed_endpoints {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (hS : IsCompact S) (θ : ℝ)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    projectionLength S θ ≤ ∑ i ∈ I, ε i * c i := by
  classical
  obtain ⟨B, hB, hBS⟩ := hS.isBounded.exists_pos_norm_le
  let H := B + ∑ i ∈ I, |c i|
  have hsum : 0 ≤ ∑ i ∈ I, |c i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hH : 0 ≤ H := (hB.le.trans (by dsimp [H]; linarith))
  have hcs (i : ι) (hi : i ∈ I) : |c i| ≤ H := by
    have hh := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) hi
    dsimp [H]
    linarith
  have hproj : ∀ z ∈ S, |normalProjection θ z| ≤ H := by
    intro z hz
    exact (abs_normalProjection_le θ z).trans ((hBS z hz).trans (by dsimp [H]; linarith))
  have hle : (∫⁻ h in Set.Icc (-H) H, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h) ≤
      ∫⁻ _ in Set.Icc (-H) H, (n : ℝ≥0∞) :=
    lintegral_mono hcount
  rw [lintegral_add_left' hm.restrict,
    lintegral_finsetSum I (fun i _ => halflineCount_measurable (ε i) (c i)),
    setLIntegral_eq_of_support_subset (projection_count_support_bound S θ H hproj),
    setLIntegral_const, Real.volume_Icc] at hle
  have heach (i : ι) (hi : i ∈ I) := lintegral_halflineCount (ε i) (c i) H (hε i hi) (hcs i hi)
  rw [Finset.sum_congr rfl heach] at hle
  have hright : (n : ℝ≥0∞) * ENNReal.ofReal (H - -H) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
  have hleft := hle.trans_lt hright
  have hr := ENNReal.toReal_mono hright.ne hle
  rw [ENNReal.toReal_add (ENNReal.add_lt_top.mp hleft).1.ne
    (ENNReal.add_lt_top.mp hleft).2.ne,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at hr
  have hnonneg (i : ι) (hi : i ∈ I) : 0 ≤ H - ε i * c i := by
    rcases hε i hi with he | he <;> rw [he] <;> have hc := abs_le.mp (hcs i hi) <;> linarith
  have hsreal : (∑ i ∈ I, (ENNReal.ofReal (H - ε i * c i)).toReal) =
      ∑ i ∈ I, (H - ε i * c i) :=
    Finset.sum_congr rfl (fun i hi => ENNReal.toReal_ofReal (hnonneg i hi))
  rw [hsreal] at hr
  rw [Finset.sum_sub_distrib] at hr
  have hcst : (∑ _i ∈ I, H) = (2 * n : ℝ) * H := by simp [hcard]
  rw [hcst] at hr
  change (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal ≤ _
  nlinarith
end EHP
end
-- ===== EHP.MissingIntersections =====
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem missing_intersections_on_window {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (θ H : ℝ) (hH : 0 ≤ H)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (hproj : ∀ z ∈ S, |normalProjection θ z| ≤ H)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hc : ∀ i ∈ I, |c i| ≤ H)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    (∫⁻ h in Set.Icc (-H) H, (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) =
      ENNReal.ofReal ((∑ i ∈ I, ε i * c i) - projectionLength S θ) := by
  classical
  let N : ℝ → ℝ≥0∞ := fun h => curveIntersectionCount S θ h +
    ∑ i ∈ I, halflineCount (ε i) (c i) h
  let μ := volume.restrict (Set.Icc (-H) H)
  have hNm : AEMeasurable N μ := hm.restrict.add
    ((Finset.measurable_sum I (fun i _ => halflineCount_measurable (ε i) (c i))).aemeasurable)
  have htop : (∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ) < ⊤ := by
    change (∫⁻ _ : ℝ in Set.Icc (-H) H, (n : ℝ≥0∞)) < ⊤
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
  have hle : (∫⁻ h, N h ∂μ) ≤ ∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ := lintegral_mono hcount
  have hNfinite := hle.trans_lt htop
  have heq : (∫⁻ h, N h ∂μ) =
      (∫⁻ h : ℝ, curveIntersectionCount S θ h) +
        ∑ i ∈ I, ENNReal.ofReal (H - ε i * c i) := by
    dsimp only [N, μ]
    rw [lintegral_add_left' hm.restrict,
      lintegral_finsetSum I (fun i _ => halflineCount_measurable (ε i) (c i)),
      setLIntegral_eq_of_support_subset (projection_count_support_bound S θ H hproj)]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => lintegral_halflineCount (ε i) (c i) H (hε i hi) (hc i hi))
  have hcoretop : (∫⁻ h : ℝ, curveIntersectionCount S θ h) < ⊤ := by
    rw [heq] at hNfinite
    exact (ENNReal.add_lt_top.mp hNfinite).1
  have hsumtop : (∑ i ∈ I, ENNReal.ofReal (H - ε i * c i)) < ⊤ :=
    ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  have hnonneg (i : ι) (hi : i ∈ I) : 0 ≤ H - ε i * c i := by
    rcases hε i hi with he | he <;> rw [he] <;> have hh := abs_le.mp (hc i hi) <;> linarith
  have hrealN : (∫⁻ h, N h ∂μ).toReal = projectionLength S θ +
      (2 * n : ℝ) * H - ∑ i ∈ I, ε i * c i := by
    rw [heq, ENNReal.toReal_add hcoretop.ne hsumtop.ne,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    have hsreal : (∑ i ∈ I, (ENNReal.ofReal (H - ε i * c i)).toReal) =
        ∑ i ∈ I, (H - ε i * c i) :=
      Finset.sum_congr rfl (fun i hi => ENNReal.toReal_ofReal (hnonneg i hi))
    rw [hsreal, Finset.sum_sub_distrib]
    have hcst : (∑ _i ∈ I, H) = (2 * n : ℝ) * H := by simp [hcard]
    rw [hcst]
    unfold projectionLength
    ring
  have hconst : (∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ).toReal = (2 * n : ℝ) * H := by
    change (∫⁻ _ : ℝ in Set.Icc (-H) H, (n : ℝ≥0∞)).toReal = _
    rw [setLIntegral_const, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  change (∫⁻ h, (n : ℝ≥0∞) - N h ∂μ) = _
  have hfinite : (∫⁻ h, (n : ℝ≥0∞) - N h ∂μ) < ⊤ :=
    (lintegral_mono (fun _ => tsub_le_self)).trans_lt htop
  rw [← ENNReal.ofReal_toReal hfinite.ne]
  congr 1
  rw [lintegral_sub' hNm hNfinite.ne (Filter.Eventually.of_forall hcount),
    ENNReal.toReal_sub_of_le hle htop.ne, hrealN, hconst]
  unfold projectionLength
  ring
/-- Exhausting the offset axis removes the artificial window. The
missing-intersection integral is finite and equals the endpoint deficit. -/
theorem missing_intersections_integral {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (hS : IsCompact S) (θ : ℝ)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    (∫⁻ h : ℝ, (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) =
      ENNReal.ofReal ((∑ i ∈ I, ε i * c i) - projectionLength S θ) := by
  classical
  obtain ⟨B, hB, hBS⟩ := hS.isBounded.exists_pos_norm_le
  let K := B + ∑ i ∈ I, |c i|
  have hsum : 0 ≤ ∑ i ∈ I, |c i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hKB : B ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := hB.trans_le hKB
  have hcK (i : ι) (hi : i ∈ I) : |c i| ≤ K := by
    have hh := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) hi
    dsimp [K]
    linarith
  have hN : AEMeasurable (fun h : ℝ => (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) volume :=
    aemeasurable_const.sub (hm.add
      (Finset.measurable_sum I (fun i _ => halflineCount_measurable (ε i) (c i))).aemeasurable)
  apply (aecover_Icc (μ := volume) tendsto_neg_atTop_atBot tendsto_id).lintegral_eq_of_tendsto _ hN
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with H hH
  exact (missing_intersections_on_window I n hcard S θ H (hK.le.trans hH) hm
    (fun z hz => (abs_normalProjection_le θ z).trans ((hBS z hz).trans (hKB.trans hH)))
    ε c hε (fun i hi => (hcK i hi).trans hH) hcount).symm
end EHP
end
-- ===== EHP.ProjectionDomination =====
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem interval_integral_bound_by_tail {e g : ℝ → ℝ} (a b : ℝ) (hab : a ≤ b)
    (he : IntegrableOn e (Set.Ici a)) (hg : IntegrableOn g (Set.Ici a))
    (hbound : ∀ r ∈ Set.Ici a, |e r| ≤ g r) :
    |∫ r in a..b, e r| ≤ ∫ r in Set.Ici a, g r := by
  have hsub : Set.Ioc a b ⊆ Set.Ici a := fun r hr => hr.1.le
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ r in Set.Ioc a b, ‖e r‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ioc a b)) e
    _ ≤ ∫ r in Set.Ioc a b, g r :=
      integral_mono_ae (he.mono_set hsub).norm (hg.mono_set hsub)
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => by
          simpa only [Real.norm_eq_abs] using hbound r (hsub hr)))
    _ ≤ ∫ r in Set.Ici a, g r :=
      setIntegral_mono_set hg
        (ae_restrict_of_forall_mem measurableSet_Ici (fun r hr =>
          (abs_nonneg _).trans (hbound r hr))) (Filter.Eventually.of_forall hsub)
end EHP
end
-- ===== EHP.GeneralSlices =====
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem realSlice_top_coeff_general (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (p.leadingCoeff * u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, leadingCoeff_linear hu] at hc
  exact congrArg Complex.im hc
theorem countable_sine_zero_directions (n : ℕ) (hn : 0 < n) (α : ℝ) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ + α) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * Real.pi - α) / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  refine ⟨k, (div_eq_iff hnz).mpr ?_⟩
  linarith
theorem ae_realSlice_ne_zero_general (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_sine_zero_directions p.natDegree hn p.leadingCoeff.arg).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (p.leadingCoeff * Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      ‖p.leadingCoeff‖ * Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.leadingCoeff]
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p.leadingCoeff.arg : ℂ) * Complex.I +
        (p.natDegree : ℂ) * ((θ : ℂ) * Complex.I) =
        (((p.natDegree : ℝ) * θ + p.leadingCoeff.arg : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_im, zero_mul, Complex.ofReal_re, add_zero,
      Complex.exp_ofReal_mul_I_im]
  intro h hz
  have H := realSlice_top_coeff_general p (Complex.exp_ne_zero ((θ : ℂ) * Complex.I)) h
  rw [he, hz, coeff_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hlead) hθ) H.symm
end EHP
end
-- ===== EHP.PolynomialAngleVariation =====
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem ae_source_lines_miss_roots (P : ℂ[X]) (hP : P ≠ 0) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ 0 := by
  let Z : Set ℂ := {z | P.IsRoot z}
  have hZ : Z.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hae : ∀ᵐ h : ℝ, h ∉ normalProjection θ '' Z := by
    rw [ae_iff]
    convert (hZ.image (normalProjection θ)).measure_zero volume using 1
    congr 1
    ext a
    simp
  filter_upwards [hae] with h hh
  intro x hx
  exact hh ⟨_, hx, normalProjection_rotated_line θ h x⟩
end EHP
end
-- ===== EHP.ZeroCountMeasurability =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
/-- A locally closed subset of a sigma-compact perfectly normal space
has Borel image under a continuous map to a Hausdorff space. -/
theorem le_encard_iff_exists_fin_injective_port {α : Type*} (s : Set α) (n : ℕ) :
    (n : ℕ∞) ≤ s.encard ↔ ∃ f : Fin n → α, (∀ i, f i ∈ s) ∧ Function.Injective f := by
  constructor
  · intro h
    obtain ⟨t, hts, hte⟩ := Set.exists_subset_encard_eq h
    let := (Set.finite_of_encard_eq_coe hte).fintype
    let e := Fintype.equivFinOfCardEq <| ENat.natCast_inj.mp <| (Set.coe_fintypeCard t).trans hte
    exact ⟨Subtype.val ∘ e.symm, fun i ↦ hts (e.symm i).2,
      (Equiv.injective_comp e.symm Subtype.val).mpr Subtype.val_injective⟩
  · rintro ⟨f, hf, hfi⟩
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ENat.card_coe_set_eq] using ENat.card_le_card_of_injective
        (f := fun i : Fin n ↦ (⟨f i, hf i⟩ : s)) (fun _ _ hi ↦ hfi (Subtype.ext_iff.mp hi))


theorem measurable_image_closed_inter_open
    {X Y : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [SigmaCompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (f : X → Y) (hf : Continuous f) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) : MeasurableSet (f '' (C ∩ U)) := by
  obtain ⟨V, hV, he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have hu : U = ⋃ n, (V n)ᶜ := by
    rw [← compl_iInter, ← he, compl_compl]
  have hcover : C ∩ U = ⋃ n : ℕ, ⋃ m : ℕ,
      C ∩ (V n)ᶜ ∩ compactCovering X m := by
    rw [hu]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨hx, n, hn⟩
      obtain ⟨m, hm⟩ := exists_mem_compactCovering x
      exact ⟨n, m, ⟨hx, hn⟩, hm⟩
    · rintro ⟨n, m, ⟨hx, hn⟩, _⟩
      exact ⟨hx, n, hn⟩
  rw [hcover, image_iUnion]
  apply MeasurableSet.iUnion
  intro n
  rw [image_iUnion]
  apply MeasurableSet.iUnion
  intro m
  exact (((isCompact_compactCovering X m).inter_left
    (hC.inter (hV n).isClosed_compl)).image hf).measurableSet
/-- Geometric zero counts of a continuous real family are measurable
jointly in all parameters. Collisions and identically zero fibers are included. -/
theorem measurable_zero_encard
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℕ∞)) := by
  have hge (k : ℕ) : MeasurableSet {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    let C : Set (A × (Fin k → ℝ)) := {v | ∀ i, F v.1 (v.2 i) = 0}
    let U : Set (A × (Fin k → ℝ)) := {v | Function.Injective v.2}
    have hC : IsClosed C := by
      have he : C = ⋂ i : Fin k, {v : A × (Fin k → ℝ) | F v.1 (v.2 i) = 0} := by
        ext v
        simp [C]
      rw [he]
      apply isClosed_iInter
      intro i
      apply isClosed_eq _ continuous_const
      exact hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have hU : IsOpen U := by
      have he : U = ⋂ i : Fin k, ⋂ j : Fin k,
          {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} := by
        ext v
        simp [U, Function.Injective]
      rw [he]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases hij : i = j
      · simp [hij]
      · have he : {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} =
            {v : A × (Fin k → ℝ) | v.2 i = v.2 j}ᶜ := by
          ext v
          simp [hij]
        rw [he]
        exact (isClosed_eq
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 i) by fun_prop)
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 j) by fun_prop)).isOpen_compl
    have he : {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} =
        Prod.fst '' (C ∩ U) := by
      ext a
      simp only [Set.mem_ofPred_eq, le_encard_iff_exists_fin_injective_port,
        Set.mem_image, Set.mem_inter_iff, C, U]
      constructor
      · rintro ⟨v, hv, hi⟩
        exact ⟨(a, v), ⟨hv, hi⟩, rfl⟩
      · rintro ⟨⟨a', v⟩, ⟨hv, hi⟩, ha⟩
        cases ha
        exact ⟨v, hv, hi⟩
    rw [he]
    exact measurable_image_closed_inter_open Prod.fst continuous_fst C U hC hU
  apply ENat.measurable_iff.mpr
  intro k
  have he : (fun a => {x : ℝ | F a x = 0}.encard) ⁻¹' {(k : ℕ∞)} =
      {a | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} \
      {a | ((k + 1 : ℕ) : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    cases h : {x : ℝ | F a x = 0}.encard with
    | top => simp
    | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
  rw [he]
  exact (hge k).diff (hge (k + 1))
theorem measurable_zero_count
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℝ≥0∞)) :=
  Measurable.of_discrete.comp (measurable_zero_encard F hF)
end EHP
end
-- ===== EHP.RootEnumeration =====
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _
theorem root_enumeration_logarithmic_derivative (P : ℂ[X]) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots)
    (z : ℂ) (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = ∑ j, 1 / (z - ξ j) := by
  rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz, ← hξ]
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn,
    Function.comp_apply]
end EHP
end
-- ===== EHP.LogDerivativeDisk =====
section
open Polynomial MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem lintegral_logDerivative_disk_le (p : ℂ[X]) (hp : p≠0)
    (b : ℂ) (R : ℝ) (hR : 0 < R) :
    (∫⁻ z in closedBall b R, ENNReal.ofReal ‖p.derivative.eval z/p.eval z‖) ≤
      ENNReal.ofReal (2*Real.pi*(p.natDegree : ℝ)*R) := by
  classical
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration p
  have hz : ∀ᵐ z : ℂ, p.eval z≠0 :=
    compl_mem_ae_iff.mpr ((Polynomial.finite_setOfPred_isRoot hp).measure_zero volume)
  calc
    _ ≤ ∫⁻ z in closedBall b R, ∑ j : Fin p.natDegree, ENNReal.ofReal ‖z-ξ j‖⁻¹ := by
      apply lintegral_mono_ae
      filter_upwards [hz.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
      rw [root_enumeration_logarithmic_derivative p ξ hξ z hz,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => inv_nonneg.mpr (norm_nonneg (z-ξ j)))]
      apply ENNReal.ofReal_le_ofReal
      simpa only [norm_div,norm_one,one_div,norm_inv] using norm_sum_le (Finset.univ : Finset (Fin p.natDegree))
        (fun j => 1/(z-ξ j))
    _ = ∑ j : Fin p.natDegree, ∫⁻ z in closedBall b R, ENNReal.ofReal ‖z-ξ j‖⁻¹ := by
      rw [lintegral_finsetSum _ (fun j _ => by fun_prop)]
    _ ≤ ∑ _j : Fin p.natDegree, ENNReal.ofReal (2*Real.pi*R) := by
      apply Finset.sum_le_sum
      intro j hj
      apply inverse_distance_rearrangement (ξ j) R hR _ measurableSet_closedBall
      simp
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ p.natDegree)]
      congr 1
      ring
theorem integrable_logDerivative_norm_disk (p : ℂ[X]) (hp : p≠0)
    (b : ℂ) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖)
      (volume.restrict (closedBall b R)) from (by fun_prop : Measurable
        (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => norm_nonneg _))).mp
  exact ne_of_lt ((lintegral_logDerivative_disk_le p hp b R hR).trans_lt ENNReal.ofReal_lt_top)
end EHP
end
-- ===== EHP.PlaneMultiplicity =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem plane_injective_open_of_strictFDeriv (f : ℂ → ℂ) (x : ℂ)
    (d : ℂ →L[ℝ] ℂ) (hf : HasStrictFDerivAt f d x) (hd : d.det ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U := by
  let e := d.toContinuousLinearEquivOfDetNeZero hd
  have he : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) x := by simpa [e] using hf
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp he.eventually_left_inverse
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb hab
  calc
    a = he.localInverse f e x (f a) := (hsub ha).symm
    _ = he.localInverse f e x (f b) := congrArg _ hab
    _ = b := hsub hb
theorem plane_injective_measurable_partition (f : ℂ → ℂ) (S : Set ℂ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ T : ℕ → Set ℂ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, Set.InjOn f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℂ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => Set.inter_subset_right)
  · rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hv]
  · intro i
    exact (hinj (v i)).mono (Set.inter_subset_right.trans (disjointed_subset V i))
def planeFiberCount (f : ℂ → ℂ) (S : Set ℂ) (y : ℂ) : ℝ≥0∞ :=
  ({x : ℂ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)
theorem planeFiberCount_eq_tsum (f : ℂ → ℂ) (S : Set ℂ) (T : ℕ → Set ℂ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, Set.InjOn f (T i)) (y : ℂ) :
    planeFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℂ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℂ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ Set.mem_iUnion.mpr ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : Function.Surjective e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    let j : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨j, Subtype.ext ?_⟩
    exact hinj i (hmem j) hi ((hvalue j).trans x.2.2.symm)
  calc
    planeFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [Set.indicator, I, Set.mem_ofPred_eq]
theorem plane_area_formula_regular (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x)
    (hd : ∀ x ∈ S, (d x).det ≠ 0) :
    (∫⁻ y : ℂ, planeFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := plane_injective_measurable_partition f S hS
    (fun x hx => plane_injective_open_of_strictFDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasFDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, ENNReal.ofReal |(d x).det| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasFDerivAt.hasFDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℂ, planeFiberCount f S y) =
        ∫⁻ y : ℂ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact planeFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℂ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, ENNReal.ofReal |(d x).det| := by simp only [hpiece]
    _ = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
      rw [← hcover, lintegral_iUnion hTm hdis]
theorem planeFiberCount_measurable_regular (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x)
    (hd : ∀ x ∈ S, (d x).det ≠ 0) :
    Measurable (planeFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := plane_injective_measurable_partition f S hS
    (fun x hx => plane_injective_open_of_strictFDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ Set.mem_iUnion.mpr ⟨i,hx⟩
    exact (hf x hxS).hasFDerivAt.continuousAt.continuousWithinAt
  have heq : planeFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (planeFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))
theorem plane_area_formula (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hdm : Measurable (fun x => (d x).det))
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x) :
    (∫⁻ y : ℂ, planeFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |(d x).det| := by
  classical
  let C : Set ℂ := {x | x ∈ S ∧ (d x).det = 0}
  let G : Set ℂ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  have hcount : (fun y => planeFiberCount f S y) =ᵐ[volume]
      (fun y => planeFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx,heq⟩
      exact ⟨⟨hx,fun hxC => hy ⟨x,hxC,heq⟩⟩,heq⟩
    · rintro ⟨hx,heq⟩
      exact ⟨hx.1,heq⟩
  have hzero : (∫⁻ x in C, ENNReal.ofReal |(d x).det|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, plane_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1,hdx⟩)]
  have hsplit : G ∪ C = S := Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]
theorem planeFiberCount_aemeasurable (f : ℂ → ℂ) (d : ℂ → (ℂ →L[ℝ] ℂ))
    (S : Set ℂ) (hS : MeasurableSet S)
    (hdm : Measurable (fun x => (d x).det))
    (hf : ∀ x ∈ S, HasStrictFDerivAt f (d x) x) :
    AEMeasurable (planeFiberCount f S) volume := by
  classical
  let C : Set ℂ := {x | x ∈ S ∧ (d x).det = 0}
  let G : Set ℂ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  have hm := planeFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1,hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx,hxy⟩
    exact ⟨hx.1,hxy⟩
  · rintro ⟨hx,hxy⟩
    exact ⟨⟨hx,fun hxC => hy ⟨x,hxC,hxy⟩⟩,hxy⟩
end EHP
end
-- ===== EHP.SamplingJacobian =====
section
open Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem complex_real_linear_det (d : ℂ →L[ℝ] ℂ) :
    d.det = (d 1).re*(d Complex.I).im-(d Complex.I).re*(d 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
def complexRowPair (a b : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp a + (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp b
@[simp] theorem complexRowPair_apply (a b : ℂ →L[ℝ] ℝ) (z : ℂ) :
    complexRowPair a b z = (a z : ℂ)+(b z : ℂ)*Complex.I := by
  simp [complexRowPair, Complex.real_smul]
theorem complexRowPair_det (a b : ℂ →L[ℝ] ℝ) :
    (complexRowPair a b).det = a 1*b Complex.I-a Complex.I*b 1 := by
  rw [complex_real_linear_det]
  simp
def imaginaryProductCLM (V : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ V).restrictScalars ℝ)
@[simp] theorem imaginaryProductCLM_apply (V z : ℂ) :
    imaginaryProductCLM V z = (z*V).im := rfl

theorem projectiveArgument_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) :
    HasStrictFDerivAt (fun x => projectiveArgument (f x))
      (imaginaryProductCLM (d/f z)) z := by
  let D := (ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ
  have hD : HasStrictFDerivAt f D z := hf.hasStrictFDerivAt.restrictScalars ℝ
  have hr := Complex.reCLM.hasStrictFDerivAt.comp z hD
  have hi := Complex.imCLM.hasStrictFDerivAt.comp z hD
  have hquot := hi.mul ((hasStrictDerivAt_inv hz).comp_hasStrictFDerivAt z hr)
  have h := (Real.hasStrictDerivAt_arctan ((f z).im/(f z).re)).comp_hasStrictFDerivAt z
    hquot
  convert! h using 1
  ext v
  dsimp [imaginaryProductCLM,D]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  have hDv : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) v = v*d := rfl
  rw [hDv]
  rw [Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have hsq : (f z).re*(f z).re+(f z).im*(f z).im ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hz,sq_nonneg (f z).im]
  simp only [Complex.mul_re,Complex.mul_im]
  field_simp
  ring
def samplingDirectionDerivative (k : ℕ) (V : ℂ) : ℂ →L[ℝ] ℝ :=
  (-((k : ℝ)⁻¹)) • imaginaryProductCLM V
def samplingPlaneDerivative (k : ℕ) (θ : ℝ) (z V : ℂ) : ℂ →L[ℝ] ℂ :=
  complexRowPair (samplingDirectionDerivative k V)
    (imaginaryProductCLM (Complex.exp (-(θ : ℂ)*Complex.I))-
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).re • samplingDirectionDerivative k V)
theorem samplingPlaneDerivative_det (k : ℕ) (θ : ℝ) (z V : ℂ) :
    (samplingPlaneDerivative k θ z V).det =
      -(Complex.exp ((θ : ℂ)*Complex.I)*V).im/(k : ℝ) := by
  rw [samplingPlaneDerivative,complexRowPair_det]
  simp only [samplingDirectionDerivative, ContinuousLinearMap.smul_apply,
    imaginaryProductCLM_apply, ContinuousLinearMap.sub_apply, smul_eq_mul,
    one_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.exp_re,Complex.exp_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,mul_zero,sub_zero,
    zero_sub,mul_one,add_zero,Real.exp_zero,Real.cos_neg,Real.sin_neg]
  ring_nf
  try simp [Real.exp_zero]
end EHP
end
-- ===== EHP.PlaneLineCoordinates =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
/-- Source coordinates (distance along a line, signed normal offset)
have unit planar Jacobian in every direction. -/
theorem lintegral_source_lines_eq_plane (f : ℂ → ℝ≥0∞) (hf : Measurable f) (θ : ℝ) :
    (∫⁻ h : ℝ, ∫⁻ x : ℝ,
      f (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) =
        ∫⁻ z : ℂ, f z := by
  let g : ℝ × ℝ → ℂ := fun v =>
    Complex.exp ((θ : ℂ) * Complex.I) * ((v.1 : ℂ) + (v.2 : ℂ) * Complex.I)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have he : g = (rotation (Circle.exp θ)) ∘ Complex.measurableEquivRealProd.symm := by
    funext v
    simp only [g, Function.comp_apply, rotation_apply, Circle.coe_exp,
      Complex.measurableEquivRealProd_symm_apply]
    congr 1
    apply Complex.ext <;> simp
  have hp : MeasurePreserving g (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) := by
    rw [he]
    exact (rotation (Circle.exp θ)).measurePreserving.comp
      (Complex.volume_preserving_equiv_real_prod.symm _)
  calc
    _ = ∫⁻ v : ℝ × ℝ, f (g v) ∂(volume.prod volume) :=
      (lintegral_prod_symm _ (hf.comp hg).aemeasurable).symm
    _ = ∫⁻ v : ℝ × ℝ, f (g v) := by rw [Measure.volume_eq_prod]
    _ = _ := hp.lintegral_comp hf
end EHP
end
-- ===== EHP.InverseLinePlaneNull =====
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem polynomial_inverse_real_line_volume_zero (p : ℂ[X]) (hn : 0 < p.natDegree) :
    volume {z : ℂ | (p.eval z).im = 0} = 0 := by
  classical
  let S : Set ℂ := {z | (p.eval z).im = 0}
  have hS : MeasurableSet S := (Complex.continuous_im.comp p.continuous).measurable
    (measurableSet_singleton 0)
  obtain ⟨θ,hθ⟩ := (ae_realSlice_ne_zero_general p hn).exists
  have hinner (h : ℝ) :
      (∫⁻ x : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞))
        (Complex.exp ((θ : ℂ)*Complex.I)*((x : ℂ)+(h : ℂ)*Complex.I))) = 0 := by
    let T : Set ℝ := {x | (realSlice p (Complex.exp ((θ : ℂ)*Complex.I)) h).eval x = 0}
    have hT : T.Finite := Polynomial.finite_setOfPred_isRoot (hθ h)
    have he (x : ℝ) : S.indicator (fun _ => (1 : ℝ≥0∞))
        (Complex.exp ((θ : ℂ)*Complex.I)*((x : ℂ)+(h : ℂ)*Complex.I)) =
        T.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      simp only [Set.indicator,S,T,Set.mem_setOf_eq,realSlice_eval]
    simp_rw [he]
    rw [lintegral_indicator hT.measurableSet,lintegral_one,Measure.restrict_apply_univ]
    exact hT.measure_zero volume
  have he := lintegral_source_lines_eq_plane (S.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hS) θ
  simp_rw [hinner] at he
  simpa only [lintegral_zero,lintegral_indicator hS,lintegral_one,
    Measure.restrict_apply_univ] using he.symm
theorem polynomial_inverse_imaginary_line_volume_zero (p : ℂ[X]) (hn : 0 < p.natDegree) :
    volume {z : ℂ | (p.eval z).re = 0} = 0 := by
  have hdeg : (C Complex.I*p).natDegree=p.natDegree :=
    natDegree_C_mul Complex.I_ne_zero
  have h := polynomial_inverse_real_line_volume_zero (C Complex.I*p) (hdeg ▸ hn)
  simpa only [eval_mul,eval_C,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] using h
end EHP
end
-- ===== EHP.SamplingMap =====
section
open Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def samplingDirection (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) : ℝ :=
  (Real.pi/2-projectiveArgument (f z)+(j : ℝ)*Real.pi)/(k : ℝ)
def samplingPlaneMap (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) : ℂ :=
  (samplingDirection f k j z : ℂ)+
    ((Complex.exp (-(samplingDirection f k j z : ℂ)*Complex.I)*z).im : ℂ)*Complex.I
theorem samplingDirection_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) (k j : ℕ) :
    HasStrictFDerivAt (samplingDirection f k j)
      (samplingDirectionDerivative k (d/f z)) z := by
  have ha := projectiveArgument_hasStrictFDerivAt hf hz
  have h := ((ha.const_sub (Real.pi/2)).add_const ((j : ℝ)*Real.pi)).const_smul
    ((k : ℝ)⁻¹)
  convert! h using 1
  · funext x
    simp only [samplingDirection,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · ext v
    simp [samplingDirectionDerivative,imaginaryProductCLM,smul_eq_mul]
theorem samplingPlaneMap_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) (k j : ℕ) :
    HasStrictFDerivAt (samplingPlaneMap f k j)
      (samplingPlaneDerivative k (samplingDirection f k j z) z (d/f z)) z := by
  let θ := samplingDirection f k j
  have ht := samplingDirection_hasStrictFDerivAt hf hz k j
  have hc := Complex.ofRealCLM.hasStrictFDerivAt.comp z ht
  have hp := hc.mul_const (-Complex.I)
  have he := ((Complex.hasStrictDerivAt_exp ((θ z : ℂ)*(-Complex.I))).hasStrictFDerivAt.restrictScalars ℝ).comp z hp
  have hm := he.mul (hasStrictFDerivAt_id (𝕜 := ℝ) z)
  have hi := Complex.imCLM.hasStrictFDerivAt.comp z hm
  have hv := (Complex.ofRealCLM.hasStrictFDerivAt.comp z hi).mul_const Complex.I
  have h := hc.add hv
  convert! h using 1
  · funext w
    dsimp [samplingPlaneMap,θ]
    congr 3
    congr 1
    ring
  · ext w
    dsimp [samplingPlaneDerivative,complexRowPair,θ]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply,Complex.imCLM_apply,ContinuousLinearMap.coe_restrictScalars,
      ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    rw [show ((samplingDirection f k j z : ℂ)*(-Complex.I)) =
      -(samplingDirection f k j z : ℂ)*Complex.I by ring]
    apply Complex.ext <;>
      simp [imaginaryProductCLM,samplingDirectionDerivative,Complex.mul_re,Complex.mul_im,
        Complex.real_smul] <;> ring
end EHP
end
-- ===== EHP.SampledSine =====
section
open Real Finset Set
namespace EHP
def sampledSine (k : ℕ) (v : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|)/(k : ℝ)
theorem continuous_sampledSine (k : ℕ) : Continuous (sampledSine k) := by
  unfold sampledSine
  fun_prop
theorem sampledSine_nonneg (k : ℕ) (v : ℝ) : 0 ≤ sampledSine k v := by
  unfold sampledSine
  positivity
theorem sampledSine_periodic (k : ℕ) (hk : 0 < k) :
    Function.Periodic (sampledSine k) Real.pi := by
  intro v
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  let f (j : ℕ) : ℝ := |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|
  have hshift (j : ℕ) :
      |Real.sin ((v+Real.pi+(j : ℝ)*Real.pi)/(k : ℝ))| = f (j+1) := by
    dsimp [f]
    push_cast
    congr 2
    ring
  have hf : f k = f 0 := by
    dsimp [f]
    rw [show (v+(k : ℝ)*Real.pi)/(k : ℝ) = v/(k : ℝ)+Real.pi by field_simp,
      Real.sin_add_pi, abs_neg]
    simp
  have hs₁ := Finset.sum_range_succ f k
  have hs₂ := Finset.sum_range_succ' f k
  rw [hf] at hs₁
  unfold sampledSine
  simp_rw [hshift]
  change (∑ j ∈ Finset.range k, f (j+1))/(k : ℝ) =
    (∑ j ∈ Finset.range k, f j)/(k : ℝ)
  congr 1
  linarith
theorem sampledSine_formula (k : ℕ) (hk : 0 < k) (v : ℝ)
    (hv : v ∈ Icc (0 : ℝ) Real.pi) :
    sampledSine k v = Real.cos ((v-Real.pi/2)/(k : ℝ)) /
      ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsin : 0 < Real.sin (Real.pi/(2*(k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
      nlinarith [Real.pi_pos]
  have habs (j : ℕ) (hj : j ∈ Finset.range k) :
      |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))| =
        Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ)) := by
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · apply div_nonneg _ hkR.le
      have hv0 := hv.1
      positivity
    · apply (div_le_iff₀ hkR).mpr
      have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast (Finset.mem_range.mp hj)
      nlinarith [hv.2, Real.pi_pos]
  have hs := Real.sin_mul_sum_sin k (Real.pi/(k : ℝ)) (v/(k : ℝ))
  have harg (j : ℕ) : Real.pi/(k : ℝ)*(j : ℝ)+v/(k : ℝ) =
      (v+(j : ℝ)*Real.pi)/(k : ℝ) := by ring
  have harg₁ : (k : ℝ)*(Real.pi/(k : ℝ))/2 = Real.pi/2 := by field_simp
  have harg₂ : ((k : ℝ)-1)*(Real.pi/(k : ℝ))/2+v/(k : ℝ) =
      Real.pi/2+(v-Real.pi/2)/(k : ℝ) := by field_simp; ring
  simp_rw [harg] at hs
  rw [harg₁, harg₂, Real.sin_pi_div_two, one_mul] at hs
  simp only [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
    one_mul, zero_mul, add_zero] at hs
  rw [show (Real.pi/(k : ℝ))/2 = Real.pi/(2*(k : ℝ)) by ring] at hs
  unfold sampledSine
  rw [Finset.sum_congr rfl habs]
  apply (eq_div_iff (mul_ne_zero hkR.ne' hsin.ne')).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ hkR.ne']
  simpa only [mul_comm] using hs
theorem sampledSine_denominator_pos (k : ℕ) (hk : 0 < k) :
    0 < (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply mul_pos hkR
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
theorem sampledSine_bounds (k : ℕ) (hk : 0 < k) (v : ℝ) :
    Real.cos (Real.pi/(2*(k : ℝ)))/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) ≤
      sampledSine k v ∧
    sampledSine k v ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  obtain ⟨u,hu,he⟩ := (sampledSine_periodic k hk).exists_mem_Ico₀ Real.pi_pos v
  rw [he, sampledSine_formula k hk u ⟨hu.1,hu.2.le⟩]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : |(u-Real.pi/2)/(k : ℝ)| ≤ Real.pi/(2*(k : ℝ)) := by
    rw [abs_div, abs_of_pos hkR, show Real.pi/(2*(k : ℝ)) = (Real.pi/2)/(k : ℝ) by ring]
    apply (div_le_div_iff_of_pos_right hkR).mpr
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  have hδ : Real.pi/(2*(k : ℝ)) ≤ Real.pi := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((u-Real.pi/2)/(k : ℝ))) hδ ha
  rw [Real.cos_abs] at hc
  exact ⟨div_le_div_of_nonneg_right hc (sampledSine_denominator_pos k hk).le,
    div_le_div_of_nonneg_right (Real.cos_le_one _) (sampledSine_denominator_pos k hk).le⟩
end EHP
end
-- ===== EHP.SamplingDensity =====
section
open Complex Polynomial MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem imaginary_rotated_product (V : ℂ) (θ : ℝ) :
    (Complex.exp ((θ : ℂ)*Complex.I)*V).im = ‖V‖*Real.sin (θ+V.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I V]
  rw [mul_left_comm,← Complex.exp_add]
  rw [show (θ : ℂ)*Complex.I+(V.arg : ℂ)*Complex.I =
    ((θ+V.arg : ℝ) : ℂ)*Complex.I by push_cast; ring]
  rw [Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_im]
theorem sum_sampling_jacobians (f : ℂ → ℂ) (k : ℕ) (z V : ℂ) :
    (∑ j ∈ Finset.range k, |(samplingPlaneDerivative k (samplingDirection f k j z) z V).det|) =
      ‖V‖*sampledSine k (Real.pi/2-projectiveArgument (f z)+(k : ℝ)*V.arg) := by
  by_cases hk : k=0
  · simp [hk,sampledSine]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp_rw [samplingPlaneDerivative_det,abs_div,abs_neg,abs_of_nonneg (show (0 : ℝ) ≤ k by positivity),
    imaginary_rotated_product,abs_mul,abs_of_nonneg (norm_nonneg V)]
  unfold sampledSine
  rw [← Finset.sum_div,← Finset.mul_sum]
  rw [mul_div_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  congr 2
  dsimp [samplingDirection]
  field_simp
  ring
end EHP
end
-- ===== EHP.SamplingArea =====
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem measurable_samplingDirection (f : ℂ → ℂ) (hf : Measurable f) (k j : ℕ) :
    Measurable (samplingDirection f k j) := by
  unfold samplingDirection projectiveArgument
  exact ((measurable_const.sub (Real.continuous_arctan.measurable.comp
    ((Complex.measurable_im.comp hf).div (Complex.measurable_re.comp hf)))).add
    measurable_const).div_const _
theorem measurable_sampling_jacobian (p : ℂ[X]) (k j : ℕ) :
    Measurable (fun z : ℂ =>
      (samplingPlaneDerivative k (samplingDirection p.eval k j z) z
        (p.derivative.eval z/p.eval z)).det) := by
  simp_rw [samplingPlaneDerivative_det]
  have hθ := measurable_samplingDirection p.eval p.continuous.measurable k j
  have hv : Measurable (fun z : ℂ => p.derivative.eval z/p.eval z) := by fun_prop
  exact ((Complex.measurable_im.comp
    ((Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp hθ).mul_const Complex.I)).mul hv)).neg).div_const _
theorem sampling_branch_area (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k j : ℕ) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ y : ℂ, planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re = 0}) y) =
      ∫⁻ z in S, ENNReal.ofReal |(samplingPlaneDerivative k
        (samplingDirection p.eval k j z) z (p.derivative.eval z/p.eval z)).det| := by
  let C : Set ℂ := {z | (p.eval z).re = 0}
  have hC : MeasurableSet C := (Complex.continuous_re.comp p.continuous).measurable
    (measurableSet_singleton 0)
  have hnC : volume C = 0 := polynomial_inverse_imaginary_line_volume_zero p hn
  have he : S \ C =ᵐ[volume] S := by
    filter_upwards [compl_mem_ae_iff.mpr hnC] with z hz
    apply propext
    change (z ∈ S ∧ z ∉ C) ↔ z ∈ S
    exact and_iff_left (show z ∉ C from hz)
  rw [plane_area_formula (samplingPlaneMap p.eval k j)
    (fun z => samplingPlaneDerivative k (samplingDirection p.eval k j z) z
      (p.derivative.eval z/p.eval z)) (S \ C) (hS.diff hC)
    (measurable_sampling_jacobian p k j)
    (fun z hz => samplingPlaneMap_hasStrictFDerivAt (p.hasStrictDerivAt z) hz.2 k j)]
  exact congrArg (fun μ : Measure ℂ => ∫⁻ z : ℂ, ENNReal.ofReal |(samplingPlaneDerivative k (samplingDirection p.eval k j z) z (p.derivative.eval z/p.eval z)).det| ∂μ) (Measure.restrict_congr_set he)
theorem sampling_branch_count_aemeasurable (p : ℂ[X]) (k j : ℕ)
    (S : Set ℂ) (hS : MeasurableSet S) :
    AEMeasurable (planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re = 0})) volume := by
  have hC : MeasurableSet {z : ℂ | (p.eval z).re = 0} :=
    (Complex.continuous_re.comp p.continuous).measurable (measurableSet_singleton 0)
  exact planeFiberCount_aemeasurable (samplingPlaneMap p.eval k j)
    (fun z => samplingPlaneDerivative k (samplingDirection p.eval k j z) z
      (p.derivative.eval z/p.eval z)) _ (hS.diff hC)
    (measurable_sampling_jacobian p k j)
    (fun z hz => samplingPlaneMap_hasStrictFDerivAt (p.hasStrictDerivAt z) hz.2 k j)
theorem sampling_area_density (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ y : ℂ, ∑ j ∈ Finset.range k,
      planeFiberCount (samplingPlaneMap p.eval k j)
        (S \ {z : ℂ | (p.eval z).re = 0}) y) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [lintegral_finsetSum' _ (fun j _ => sampling_branch_count_aemeasurable p k j S hS)]
  simp_rw [sampling_branch_area p hn k _ S hS]
  have hd (j : ℕ) : Measurable (fun z : ℂ => ENNReal.ofReal
      |(samplingPlaneDerivative k (samplingDirection p.eval k j z) z
        (p.derivative.eval z/p.eval z)).det|) := by
    simpa only [Function.comp_def] using! ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_sampling_jacobian p k j))
  rw [← lintegral_finsetSum _ (fun j _ => hd j)]
  apply setLIntegral_congr_fun hS
  intro z hz
  dsimp only
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _),sum_sampling_jacobians]
end EHP
end
-- ===== EHP.SamplingFibers =====
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
def samplingAngleCell (k j : ℕ) : Set ℝ :=
  Ioo ((j : ℝ)*Real.pi/(k : ℝ)) (((j : ℝ)+1)*Real.pi/(k : ℝ))
theorem samplingDirection_mem_cell (f : ℂ → ℂ) (k j : ℕ) (hk : 0 < k) (z : ℂ) :
    samplingDirection f k j z ∈ samplingAngleCell k j := by
  have ha := projectiveArgument_mem (f z)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  dsimp [samplingDirection,samplingAngleCell]
  constructor
  · apply (div_lt_div_iff_of_pos_right hkR).mpr
    linarith [ha.2]
  · apply (div_lt_div_iff_of_pos_right hkR).mpr
    linarith [ha.1]
theorem rotated_target_line_periodic (z : ℂ) :
    Function.Periodic (fun φ : ℝ =>
      (Complex.exp (-(φ : ℂ)*Complex.I)*z).im=0) Real.pi := by
  intro φ
  have he : Complex.exp (-((φ+Real.pi : ℝ) : ℂ)*Complex.I)=
      -Complex.exp (-(φ : ℂ)*Complex.I) := by
    rw [show -((φ+Real.pi : ℝ) : ℂ)*Complex.I =
      -(φ : ℂ)*Complex.I-(Real.pi : ℂ)*Complex.I by push_cast; ring,
      Complex.exp_sub_pi_mul_I]
  have he' : Complex.exp (-(((φ+Real.pi : ℝ) : ℂ)*Complex.I))=
      -Complex.exp (-((φ : ℂ)*Complex.I)) := by simpa only [neg_mul] using he
  simp only [he',neg_mul,Complex.neg_im,neg_eq_zero]
theorem samplingDirection_fiber (f : ℂ → ℂ) (k j : ℕ) (hk : 0 < k)
    (θ : ℝ) (hθ : θ ∈ samplingAngleCell k j) (z : ℂ) :
    ((f z).re ≠ 0 ∧ samplingDirection f k j z=θ) ↔
      (f z ≠ 0 ∧ (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let a := Real.pi/2+(j : ℝ)*Real.pi-(k : ℝ)*θ
  have ha : a ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    have h₁ := (div_lt_iff₀ hkR).mp hθ.1
    have h₂ := (lt_div_iff₀ hkR).mp hθ.2
    dsimp [a]
    constructor <;> linarith
  have hperiod : ((Complex.exp (-(a : ℂ)*Complex.I)*f z).im=0) =
      ((Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0) := by
    have h := ((rotated_target_line_periodic (f z)).nat_mul j) (Real.pi/2-(k : ℝ)*θ)
    convert h using 1 <;> dsimp [a] <;> congr 3 <;> push_cast <;> ring
  have heq : samplingDirection f k j z=θ ↔ projectiveArgument (f z)=a := by
    unfold samplingDirection
    rw [div_eq_iff hkR.ne']
    dsimp [a]
    constructor <;> intro h <;> linarith
  rw [heq]
  constructor
  · rintro ⟨hre,he⟩
    have hn : f z≠0 := fun hz => hre (by rw [hz]; rfl)
    refine ⟨hn,?_⟩
    rw [← hperiod]
    exact (projectiveArgument_fiber (f z) hn a ha).mp ⟨hre,he⟩
  · rintro ⟨hn,he⟩
    apply (projectiveArgument_fiber (f z) hn a ha).mpr
    rwa [hperiod]
theorem samplingPlaneMap_fiber (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) (θ h : ℝ) :
    samplingPlaneMap f k j z=(θ : ℂ)+(h : ℂ)*Complex.I ↔
      samplingDirection f k j z=θ ∧ (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h := by
  constructor
  · intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [samplingPlaneMap,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,zero_add,add_zero,mul_one,sub_zero] at hr hi
    refine ⟨hr,?_⟩
    simpa only [Complex.mul_im,hr] using hi
  · rintro ⟨hθ,hh⟩
    simp only [samplingPlaneMap,hθ,hh]
def sampledPointCount (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ f z ≠ 0 ∧
    (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*f z).im=0 ∧
    (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞)
theorem sampling_branch_count_eq (f : ℂ → ℂ) (S : Set ℂ)
    (k j : ℕ) (hk : 0 < k) (θ h : ℝ) (hθ : θ ∈ samplingAngleCell k j) :
    planeFiberCount (samplingPlaneMap f k j) (S \ {z : ℂ | (f z).re=0})
      ((θ : ℂ)+(h : ℂ)*Complex.I) = sampledPointCount f S k θ h := by
  apply congrArg (fun T : Set ℂ => (T.encard : ℝ≥0∞))
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_sdiff,samplingPlaneMap_fiber]
  rw [show ((z ∈ S ∧ (f z).re≠0) ∧ samplingDirection f k j z=θ ∧
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h) ↔
    (z ∈ S ∧ ((f z).re≠0 ∧ samplingDirection f k j z=θ) ∧
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).im=h) by tauto,
    samplingDirection_fiber f k j hk θ hθ z]
  tauto
theorem sampling_branch_count_zero (f : ℂ → ℂ) (S : Set ℂ)
    (k j : ℕ) (hk : 0 < k) (θ h : ℝ) (hθ : θ ∉ samplingAngleCell k j) :
    planeFiberCount (samplingPlaneMap f k j) (S \ {z : ℂ | (f z).re=0})
      ((θ : ℂ)+(h : ℂ)*Complex.I) = 0 := by
  have he : {z : ℂ | z ∈ S \ {z : ℂ | (f z).re=0} ∧
      samplingPlaneMap f k j z=(θ : ℂ)+(h : ℂ)*Complex.I} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have heq := ((samplingPlaneMap_fiber f k j z θ h).mp hz.2).1
    exact hθ (heq ▸ samplingDirection_mem_cell f k j hk z)
  simp only [planeFiberCount,he,Set.encard_empty,ENat.toENNReal_zero]
end EHP
end
-- ===== EHP.SamplingCells =====
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem samplingAngleCell_unique (k i j : ℕ) (hk : 0 < k) (θ : ℝ)
    (hi : θ ∈ samplingAngleCell k i) (hj : θ ∈ samplingAngleCell k j) : i=j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hi₁ := (div_lt_iff₀ hkR).mp hi.1
  have hi₂ := (lt_div_iff₀ hkR).mp hi.2
  have hj₁ := (div_lt_iff₀ hkR).mp hj.1
  have hj₂ := (lt_div_iff₀ hkR).mp hj.2
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hR : (i : ℝ)+1 ≤ j := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  · have hR : (j : ℝ)+1 ≤ i := by exact_mod_cast h
    nlinarith [Real.pi_pos]
theorem samplingAngleCell_cover (k : ℕ) (hk : 0 < k) (θ : ℝ)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (he : θ ∉ Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ))) :
    ∃ j ∈ Finset.range k, θ ∈ samplingAngleCell k j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let t := (k : ℝ)*θ/Real.pi
  have ht : 0 ≤ t := le_of_lt (div_pos (mul_pos hkR hθ.1) Real.pi_pos)
  let j := ⌊t⌋₊
  have hj₁ : (j : ℝ) ≤ t := Nat.floor_le ht
  have hj₂ : t < (j : ℝ)+1 := Nat.lt_floor_add_one t
  have hjk : j < k := by
    apply (Nat.floor_lt ht).mpr
    apply (div_lt_iff₀ Real.pi_pos).mpr
    nlinarith [hθ.2]
  have hjstrict : (j : ℝ) < t := by
    refine lt_of_le_of_ne hj₁ ?_
    intro h
    apply he
    refine ⟨j,?_⟩
    apply (div_eq_iff hkR.ne').mpr
    have hh := (eq_div_iff Real.pi_ne_zero).mp h
    nlinarith [hh]
  refine ⟨j,Finset.mem_range.mpr hjk,?_⟩
  constructor
  · apply (div_lt_iff₀ hkR).mpr
    have hh := (lt_div_iff₀ Real.pi_pos).mp hjstrict
    nlinarith [hh]
  · apply (lt_div_iff₀ hkR).mpr
    have hh := (div_lt_iff₀ Real.pi_pos).mp hj₂
    nlinarith [hh]
theorem samplingAngleCell_subset (k j : ℕ) (hk : 0 < k) (hj : j < k) :
    samplingAngleCell k j ⊆ Ioo (0 : ℝ) Real.pi := by
  intro θ hθ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast hj
  constructor
  · exact lt_of_le_of_lt (by positivity) hθ.1
  · apply lt_of_lt_of_le hθ.2
    apply (div_le_iff₀ hkR).mpr
    nlinarith [Real.pi_pos]
theorem sampling_count_sum (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k)
    (θ h : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (he : θ ∉ Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ))) :
    (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
      (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) =
      sampledPointCount f S k θ h := by
  obtain ⟨j,hjk,hjθ⟩ := samplingAngleCell_cover k hk θ hθ he
  rw [Finset.sum_eq_single j]
  · exact sampling_branch_count_eq f S k j hk θ h hjθ
  · intro i hi hij
    apply sampling_branch_count_zero f S k i hk θ h
    exact fun hθi => hij (samplingAngleCell_unique k i j hk θ hθi hjθ)
  · exact fun hj => (hj hjk).elim
theorem sampling_count_sum_outside (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k)
    (θ h : ℝ) (hθ : θ ∉ Ioo (0 : ℝ) Real.pi) :
    (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
      (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply sampling_branch_count_zero f S k j hk θ h
  exact fun he => hθ (samplingAngleCell_subset k j hk (Finset.mem_range.mp hj) he)
theorem sampling_count_sum_ae (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k) :
    ∀ᵐ θ : ℝ ∂volume, ∀ h : ℝ,
      (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
        (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) =
        (Ioo (0 : ℝ) Real.pi).indicator (fun θ => sampledPointCount f S k θ h) θ := by
  classical
  have hn : volume (Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ)))=0 :=
    (Set.countable_range _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hn] with θ hθ h
  by_cases hi : θ ∈ Ioo (0 : ℝ) Real.pi
  · rw [Set.indicator_of_mem hi]
    exact sampling_count_sum f S k hk θ h hi hθ
  · rw [Set.indicator_of_notMem hi]
    exact sampling_count_sum_outside f S k hk θ h hi
end EHP
end
-- ===== EHP.SamplingMultiplicity =====
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem lintegral_plane_real_coordinates (g : ℂ → ℝ≥0∞)
    (hg : AEMeasurable g volume) :
    (∫⁻ z : ℂ, g z) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g ((x : ℂ)+(y : ℂ)*Complex.I) := by
  let e := Complex.measurableEquivRealProd.symm
  have hp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hm : AEMeasurable (fun v : ℝ × ℝ => g (e v)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hg.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  calc
    _ = ∫⁻ v : ℝ × ℝ, g (e v) :=
      (hp.lintegral_comp_emb e.measurableEmbedding g).symm
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g (e (x,y)) := by
      rw [Measure.volume_eq_prod,lintegral_prod _ hm]
    _ = _ := by
      congr 1
      funext x
      congr 1
      funext y
      congr 1
      apply Complex.ext <;> simp [e]
theorem sampledPointCount_integral (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sampledPointCount p.eval S k θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  let g : ℂ → ℝ≥0∞ := fun y => ∑ j ∈ Finset.range k,
    planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re=0}) y
  have hg : AEMeasurable g volume := by
    exact Finset.aemeasurable_fun_sum (Finset.range k)
      (fun j _ => sampling_branch_count_aemeasurable p k j S hS)
  have he : (fun θ : ℝ => ∫⁻ h : ℝ, g ((θ : ℂ)+(h : ℂ)*Complex.I)) =ᵐ[volume]
      (Ioo (0 : ℝ) Real.pi).indicator (fun θ => ∫⁻ h : ℝ, sampledPointCount p.eval S k θ h) := by
    filter_upwards [sampling_count_sum_ae p.eval S k hk] with θ hθ
    by_cases hi : θ ∈ Ioo (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hi]
      apply lintegral_congr
      intro h
      simpa only [Set.indicator_of_mem hi] using hθ h
    · rw [Set.indicator_of_notMem hi]
      have hz : (fun h : ℝ => g ((θ : ℂ)+(h : ℂ)*Complex.I)) = fun _ => 0 := by
        funext h
        simpa only [Set.indicator_of_notMem hi] using hθ h
      rw [hz,lintegral_zero]
  rw [← sampling_area_density p hn k S hS]
  change _ = ∫⁻ y : ℂ, g y
  rw [lintegral_plane_real_coordinates g hg,lintegral_congr_ae he,
    lintegral_indicator measurableSet_Ioo]
end EHP
end
-- ===== EHP.AngularInvariance =====
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_rotation (θ α : ℝ) (z : ℂ) :
    normalProjection (θ + α) (Complex.exp ((α : ℂ) * Complex.I) * z) =
      normalProjection θ z := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  have he : -((θ + α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I =
      -(θ : ℂ) * Complex.I := by push_cast; ring
  rw [he]
theorem curveIntersectionCount_preimage_rotation (S : Set ℂ) (α θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' S) θ h =
      curveIntersectionCount S (θ + α) h := by
  let v := Complex.exp ((α : ℂ) * Complex.I)
  have hv : v ≠ 0 := Complex.exp_ne_zero _
  have heq : {z : ℂ | z ∈ S ∧ normalProjection (θ + α) z = h} =
      (fun z : ℂ => v * z) '' {z : ℂ | v * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨v⁻¹ * z, ⟨by simpa [← mul_assoc, hv] using hz, ?_⟩,
        by simp [hv]⟩
      have he : normalProjection (θ + α) (v * (v⁻¹ * z)) =
          normalProjection θ (v⁻¹ * z) := normalProjection_rotation θ α (v⁻¹ * z)
      simpa only [← mul_assoc, mul_inv_cancel₀ hv, one_mul, hh] using he.symm
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_rotation, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | v * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hv).encard_image]
end EHP
end
-- ===== EHP.AffineCrofton =====
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u * (t : ℂ)))
theorem affine_real_membership (w w₀ u : ℂ) (hu : u ≠ 0) :
    w ∈ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)) ↔ (u⁻¹ * (w - w₀)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hu]
  · intro h
    let a := u⁻¹ * (w - w₀)
    have ha : (a.re : ℂ) = a := by
      apply Complex.ext
      · rfl
      · simp [a, h]
    refine ⟨a.re, ?_⟩
    change w₀ + u * (a.re : ℂ) = w
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    ring
end EHP
end
-- ===== EHP.PolynomialAngularCount =====
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ
theorem measurable_polynomialAngularCount (P : ℂ[X]) :
    Measurable (fun v : ℝ × (ℝ × ℝ) => polynomialAngularCount P v.1 v.2.1 v.2.2) := by
  apply measurable_zero_count
  dsimp [Function.uncurry]
  fun_prop
theorem polynomialAngularCount_eq_intersections (P : ℂ[X]) (φ θ h : ℝ) :
    polynomialAngularCount P φ θ h =
      curveIntersectionCount (affineRealInverse P 0
        (Complex.exp ((φ : ℂ) * Complex.I))) θ h := by
  have he : affineRealInverse P 0 (Complex.exp ((φ : ℂ) * Complex.I)) =
      {z : ℂ | ((C (Complex.exp (-(φ : ℂ) * Complex.I)) * P).eval z).im = 0} := by
    ext z
    simp only [affineRealInverse, Set.mem_preimage, Set.mem_ofPred_eq,
      affine_real_membership _ _ _ (Complex.exp_ne_zero _), sub_zero,
      eval_mul, eval_C]
    rw [← Complex.exp_neg]
    congr 3
    ring
  rw [he, polynomial_intersection_count_eq]
  unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters
  simp only [eval_mul, eval_C]
end EHP
end
-- ===== EHP.SamplingIntersectionArea =====
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampledPointCount_eq_curve_ae (p : ℂ[X]) (hp : p ≠ 0)
    (S : Set ℂ) (k : ℕ) (θ : ℝ) :
    ∀ᵐ h : ℝ, sampledPointCount p.eval S k θ h =
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h := by
  filter_upwards [ae_source_lines_miss_roots p hp θ] with h hh
  apply congrArg (fun A : Set ℂ => (A.encard : ℝ≥0∞))
  ext z
  constructor
  · rintro ⟨hz,hn,he,hproj⟩
    exact ⟨⟨hz,he⟩,hproj⟩
  · rintro ⟨⟨hz,he⟩,hproj⟩
    obtain ⟨x,hx⟩ := exists_rotated_line_parameter θ h z hproj
    refine ⟨hz,?_,he,hproj⟩
    simpa only [hx] using hh x
theorem sampling_intersection_area (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [← sampledPointCount_integral p hn k hk S hS]
  apply lintegral_congr
  intro θ
  apply lintegral_congr_ae
  filter_upwards [sampledPointCount_eq_curve_ae p (ne_zero_of_natDegree_gt hn) S k θ]
    with h hh
  exact hh.symm
theorem sampledSine_projectiveArgument (k : ℕ) (hk : 0 < k)
    (z : ℂ) (hz : z.re ≠ 0) (w : ℝ) :
    sampledSine k (w-projectiveArgument z) = sampledSine k (w-z.arg) := by
  have hn : z≠0 := fun he => hz (by rw [he]; rfl)
  have hzero := (projectiveArgument_fiber z hn (projectiveArgument z)
    (projectiveArgument_mem z)).mp ⟨hz,rfl⟩
  have hs : Real.sin (-projectiveArgument z+z.arg)=0 := by
    have he := imaginary_rotated_product z (-projectiveArgument z)
    have hh : ‖z‖*Real.sin (-projectiveArgument z+z.arg)=0 := by
      rw [← he]
      simpa only [Complex.ofReal_neg] using hzero
    exact (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hn)
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hs
  rw [show w-projectiveArgument z=(w-z.arg)+(j : ℝ)*Real.pi by linarith]
  exact ((sampledSine_periodic k hk).int_mul j) (w-z.arg)
theorem sampling_intersection_area_arg (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-(p.eval z).arg+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [sampling_intersection_area p hn k hk S hS]
  apply lintegral_congr_ae
  have ha : ∀ᵐ z : ℂ, (p.eval z).re≠0 := by
    exact compl_mem_ae_iff.mpr (polynomial_inverse_imaginary_line_volume_zero p hn)
  filter_upwards [ha.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
  congr 2
  convert sampledSine_projectiveArgument k hk (p.eval z) hz
    (Real.pi/2+(k : ℝ)*(p.derivative.eval z/p.eval z).arg) using 1 <;> congr 1 <;> ring
end EHP
end
-- ===== EHP.SamplingPhase =====
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampledSine_target_phase (k : ℕ) (hk : 0 < k) (z : ℂ) (hz : z≠0)
    (a w : ℝ) (ha : (Complex.exp (-(a : ℂ)*Complex.I)*z).im=0) :
    sampledSine k (w-a) = sampledSine k (w-z.arg) := by
  have he := imaginary_rotated_product z (-a)
  have hh : ‖z‖*Real.sin (-a+z.arg)=0 := by
    rw [← he]
    simpa only [Complex.ofReal_neg] using ha
  have hs := (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hz)
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hs
  rw [show w-a=(w-z.arg)+(j : ℝ)*Real.pi by linarith]
  exact ((sampledSine_periodic k hk).int_mul j) (w-z.arg)
theorem sampledSine_exp_mul_arg (k : ℕ) (hk : 0 < k) (z : ℂ) (hz : z≠0)
    (t w : ℝ) :
    sampledSine k (w-(Complex.exp ((t : ℂ)*Complex.I)*z).arg) =
      sampledSine k (w-t-z.arg) := by
  have he : Complex.exp (-((t+z.arg : ℝ) : ℂ)*Complex.I)*
      (Complex.exp ((t : ℂ)*Complex.I)*z)=(‖z‖ : ℂ) := by
    rw [← mul_assoc,← Complex.exp_add]
    rw [show -((t+z.arg : ℝ) : ℂ)*Complex.I+(t : ℂ)*Complex.I =
      -(z.arg : ℂ)*Complex.I by push_cast; ring]
    calc
      _ = Complex.exp (-(z.arg : ℂ)*Complex.I)*
          ((‖z‖ : ℂ)*Complex.exp ((z.arg : ℂ)*Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ)*(Complex.exp (-(z.arg : ℂ)*Complex.I)*
          Complex.exp ((z.arg : ℂ)*Complex.I)) := by ring
      _ = _ := by rw [← Complex.exp_add]; simp
  have hm := sampledSine_target_phase k hk (Complex.exp ((t : ℂ)*Complex.I)*z)
    (mul_ne_zero (Complex.exp_ne_zero _) hz) (t+z.arg) w (by rw [he]; rfl)
  convert hm.symm using 1 <;> congr 1 <;> ring
theorem sampling_intersection_area_phase (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (ψ : ℝ) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount {z : ℂ | z ∈ S ∧
        (Complex.exp (-((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z).im=0} θ h) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  let c : ℂ := Complex.exp (((Real.pi/2-ψ : ℝ) : ℂ)*Complex.I)
  have hc : c≠0 := Complex.exp_ne_zero _
  let Q : ℂ[X] := C c*p
  have hQn : Q.natDegree=p.natDegree := natDegree_C_mul hc
  have hQeval (z : ℂ) : Q.eval z=c*p.eval z := by simp [Q]
  have hQratio (z : ℂ) : Q.derivative.eval z/Q.eval z = p.derivative.eval z/p.eval z := by
    simp only [Q,derivative_C_mul,eval_mul,eval_C]
    exact mul_div_mul_left _ _ hc
  have hphase (θ : ℝ) (z : ℂ) :
      Complex.exp (-((Real.pi/2-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*Q.eval z =
      Complex.exp (-((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)*p.eval z := by
    rw [hQeval,← mul_assoc]
    dsimp [c]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  have ha := sampling_intersection_area_arg Q (by simpa [hQn] using hn) k hk S hS
  simp_rw [hphase,hQratio] at ha
  rw [ha]
  have hzero : volume {z : ℂ | p.eval z=0}=0 :=
    (Polynomial.finite_setOfPred_isRoot (ne_zero_of_natDegree_gt hn)).measure_zero volume
  have hz : ∀ᵐ z : ℂ, p.eval z≠0 := compl_mem_ae_iff.mpr hzero
  apply lintegral_congr_ae
  filter_upwards [hz.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
  rw [hQeval]
  congr 2
  have he := sampledSine_exp_mul_arg k hk (p.eval z) hz (Real.pi/2-ψ)
    (Real.pi/2+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)
  convert he using 1 <;> congr 1 <;> ring
end EHP
end
-- ===== EHP.SampledInterior =====
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampled_interior_integrable (p : ℂ[X]) (hp : p≠0) (k : ℕ) (hk : 0 < k)
    (ψ R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)-
        2/Real.pi)) (closedBall 0 R) := by
  have hm : Measurable (fun z : ℂ => sampledSine k
      (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)) :=
    (continuous_sampledSine k).measurable.comp (by fun_prop)
  let C := 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))+2/Real.pi
  apply ((integrable_logDerivative_norm_disk p hp 0 R hR).mul_const C).mono'
    ((show Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) by fun_prop).mul
      (hm.sub measurable_const)).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ |sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)|+
        |2/Real.pi| := abs_sub _ _
    _ ≤ C := by
      rw [abs_of_nonneg (sampledSine_nonneg _ _),abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2/Real.pi)]
      dsimp only [C]
      linarith [(sampledSine_bounds k hk (ψ-(p.eval z).arg+
        (k : ℝ)*(p.derivative.eval z/p.eval z).arg)).2]
end EHP
end
-- ===== EHP.RootResolvent =====
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
def rootProduct {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  ∏ j, (1-ξ j*t)
def rootResolvent {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  (∑ j, (1-ξ j*t)⁻¹)/(m : ℂ)
theorem inverse_disk_nonzero (v : ℂ) (r : ℝ) (hr1 : r < 1) (hv : ‖v‖ ≤ r) :
    1-v≠0 := by
  intro h
  have he : v=1 := (sub_eq_zero.mp h).symm
  rw [he,norm_one] at hv
  linarith
theorem inverse_disk_realpart_bound (v : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hv : ‖v‖ ≤ r) :
    1/(1+r) ≤ ((1-v)⁻¹).re := by
  have hne := inverse_disk_nonzero v r hr1 hv
  have hd : 0 < Complex.normSq (1-v) := Complex.normSq_pos.mpr hne
  have hs : Complex.normSq v ≤ r^2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg v]
  have hre : -r ≤ v.re := by
    have hh := (abs_le.mp ((Complex.abs_re_le_norm v).trans hv)).1
    exact hh
  have hprod : 0 ≤ (1-r)*(v.re+r) := mul_nonneg (by linarith) (by linarith)
  have he : Complex.normSq (1-v)=1-2*v.re+Complex.normSq v := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  rw [Complex.inv_re]
  change 1/(1+r) ≤ (1-v).re/Complex.normSq (1-v)
  apply (div_le_div_iff₀ (by positivity : 0 < 1+r) hd).mpr
  rw [he,Complex.sub_re,Complex.one_re]
  nlinarith
theorem inverse_disk_norm_bound (v : ℂ) (r : ℝ)
    (hr1 : r < 1) (hv : ‖v‖ ≤ r) :
    ‖(1-v)⁻¹‖ ≤ 1/(1-r) := by
  have hnorm : 1-r ≤ ‖1-v‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one] at hh
    linarith
  rw [norm_inv,one_div]
  exact inv_anti₀ (by linarith : 0 < 1-r) hnorm
theorem rootProduct_bounds {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (ht : ‖t‖ ≤ r) :
    (1-r)^m ≤ ‖rootProduct ξ t‖ ∧ ‖rootProduct ξ t‖ ≤ (1+r)^m := by
  have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
    rw [norm_mul]
    nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
  have hlow (j : Fin m) : 1-r ≤ ‖1-ξ j*t‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (ξ j*t)
    rw [norm_one] at hh
    linarith [hv j]
  have hupp (j : Fin m) : ‖1-ξ j*t‖ ≤ 1+r := by
    have hh := norm_sub_le (1 : ℂ) (ξ j*t)
    rw [norm_one] at hh
    linarith [hv j]
  unfold rootProduct
  rw [norm_prod]
  constructor
  · have he := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => 1-r)
      (g := fun j => ‖1-ξ j*t‖) (fun _ _ => by linarith : ∀ j ∈ Finset.univ, 0 ≤ (fun _ : Fin m => 1-r) j)
      (fun j _ => hlow j)
    simpa using he
  · have he := Finset.prod_le_prod (s := Finset.univ) (f := fun j : Fin m => ‖1-ξ j*t‖)
      (g := fun _ => 1+r) (fun j _ => norm_nonneg _) (fun j _ => hupp j)
    simpa using he
theorem rootResolvent_realpart_bound {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (ht : ‖t‖ ≤ r) :
    1/(1+r) ≤ (rootResolvent ξ t).re := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
    rw [norm_mul]
    nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => inverse_disk_realpart_bound (ξ j*t) r hr hr1 (hv j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (rootResolvent ξ t).re = (∑ j, ((1-ξ j*t)⁻¹).re)/(m : ℝ) := by
    simp only [rootResolvent,Complex.div_natCast_re,Complex.re_sum]
  rw [he]
  apply (le_div_iff₀ hmR).mpr
  nlinarith
theorem rootResolvent_norm_bounds {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (ht : ‖t‖ ≤ r) :
    1/(1+r) ≤ ‖rootResolvent ξ t‖ ∧ ‖rootResolvent ξ t‖ ≤ 1/(1-r) := by
  constructor
  · exact (rootResolvent_realpart_bound hm ξ hξ t r hr hr1 ht).trans (Complex.re_le_norm _)
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
      rw [norm_mul]
      nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => inverse_disk_norm_bound (ξ j*t) r hr1 (hv j))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    rw [rootResolvent,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hmR).mpr
    exact (norm_sum_le _ _).trans (by nlinarith [hs])
end EHP
end
-- ===== EHP.RootResolventAnalytic =====
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem rootProduct_ne_zero {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (ht : ‖t‖ < 1) : rootProduct ξ t≠0 := by
  have h := (rootProduct_bounds ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl).1
  exact norm_ne_zero_iff.mp (ne_of_gt ((pow_pos (by linarith : 0 < 1-‖t‖) m).trans_le h))
theorem rootProduct_polynomial_identity (p : ℂ[X]) (hp : p.Monic)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (z : ℂ) (hz : z≠0) : p.eval z=z^p.natDegree*rootProduct ξ z⁻¹ := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  have he (j : Fin p.natDegree) : z-ξ j=z*(1-ξ j*z⁻¹) := by field_simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp [rootProduct]
theorem rootResolvent_logDerivative (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1 < ‖z‖) :
    p.derivative.eval z/p.eval z = (p.natDegree : ℂ)*rootResolvent ξ z⁻¹/z := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hpz : p.eval z≠0 := by
    rw [rootProduct_polynomial_identity p hp ξ hξ z hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) (rootProduct_ne_zero ξ hunit _ ht)
  have hm : (p.natDegree : ℂ)≠0 := by exact_mod_cast hn.ne'
  rw [root_enumeration_logarithmic_derivative p ξ hξ z hpz,rootResolvent,
    mul_div_cancel₀ _ hm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : z-ξ j≠0 := by
    intro he
    have heq := sub_eq_zero.mp he
    rw [heq] at hz
    linarith [hunit j]
  have hden : 1-ξ j*z⁻¹≠0 := inverse_disk_nonzero _ ‖z⁻¹‖ ht (by
    rw [norm_mul]; nlinarith [hunit j,norm_nonneg (ξ j),norm_nonneg z⁻¹])
  field_simp
end EHP
end
-- ===== EHP.SampledDensityBounds =====
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem sampled_density_integrable (p : ℂ[X]) (hp : p≠0) (k : ℕ) (hk : 0<k)
    (ψ R : ℝ) (hR : 0<R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
      sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))
      (closedBall 0 R) := by
  have h := (sampled_interior_integrable p hp k hk ψ R hR).add
    ((integrable_logDerivative_norm_disk p hp 0 R hR).mul_const (2/Real.pi))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext z
  simp only [Pi.add_apply]
  ring
theorem logDerivative_unit_root_tail (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (z : ℂ) (hz : 2≤‖z‖) :
    ‖p.derivative.eval z/p.eval z‖≤2*(p.natDegree:ℝ)/‖z‖ := by
  have ht : ‖z⁻¹‖≤(1/2:ℝ) := by
    rw [norm_inv]
    simpa only [one_div] using (inv_le_inv₀ (by linarith) (by norm_num)).mpr hz
  have hb := (rootResolvent_norm_bounds hn ξ hunit z⁻¹ (1/2)
    (by norm_num) (by norm_num) ht).2
  norm_num at hb
  rw [rootResolvent_logDerivative p hp hn ξ hξ hunit z (by linarith),
    norm_div,norm_mul,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (norm_nonneg z)
  nlinarith [show (0:ℝ)≤p.natDegree by positivity]
theorem sampled_density_unit_root_tail (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) (z : ℂ) (hz : 2≤‖z‖) :
    |‖p.derivative.eval z/p.eval z‖*
      sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)|≤
      (2*(p.natDegree:ℝ)/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))/‖z‖ := by
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (sampledSine_nonneg _ _))]
  have h := mul_le_mul (logDerivative_unit_root_tail p hp hn ξ hξ hunit z hz)
    (sampledSine_bounds k hk (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)).2
    (sampledSine_nonneg _ _) (by positivity)
  convert h using 1 <;> first | with_reducible_and_instances rfl | rfl | ring
end EHP
end
-- ===== EHP.CenteredPolynomialTails =====
section
open Polynomial
namespace EHP
theorem norm_eval_le_of_coeff_bound (q : ℂ[X]) (d : ℕ) (hd : q.natDegree ≤ d)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j ≤ d, ‖q.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖q.eval z‖ ≤ (d + 1 : ℝ) * C₀ * ‖z‖ ^ d := by
  rw [eval_eq_sum_range' (hd.trans_lt (Nat.lt_succ_self d))]
  calc
    _ ≤ ∑ j ∈ Finset.range (d + 1), ‖q.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (d + 1), C₀ * ‖z‖ ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_pow]
      apply mul_le_mul (hc j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj))
        (pow_le_pow_right₀ hz (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj))
        (by positivity) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; ring
theorem centered_remainder_natDegree_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) :
    (p - X ^ p.natDegree).natDegree ≤ p.natDegree - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub, coeff_X_pow]
  by_cases he : j = p.natDegree
  · rw [he, hp.coeff_natDegree]
    simp
  · rw [if_neg he]
    by_cases hnext : j = p.natDegree - 1
    · simpa only [hnext, sub_zero, IsCentered] using hc
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
def eulerResidual (p : ℂ[X]) : ℂ[X] :=
  X * p.derivative - C (p.natDegree : ℂ) * p
theorem eulerResidual_coeff (p : ℂ[X]) (j : ℕ) :
    (eulerResidual p).coeff j = ((j : ℂ) - p.natDegree) * p.coeff j := by
  cases j with
  | zero => simp [eulerResidual]
  | succ j =>
    simp only [eulerResidual, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul,
      Nat.cast_add, Nat.cast_one]
    ring
theorem eulerResidual_natDegree_le (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) : (eulerResidual p).natDegree ≤ p.natDegree - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [eulerResidual_coeff]
  by_cases he : j = p.natDegree
  · simp [he]
  · by_cases hnext : j = p.natDegree - 1
    · rw [hnext, show p.coeff (p.natDegree - 1) = 0 from hc, mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
/-- Explicit coefficient bounds, uniform over a centered monic family.
Centering is exactly what yields two powers of decay. -/
theorem centered_polynomial_tail_bounds (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖p.eval z - z ^ p.natDegree‖ ≤
        (p.natDegree - 1 : ℝ) * C₀ * ‖z‖ ^ (p.natDegree - 2) ∧
    ‖z * p.derivative.eval z - (p.natDegree : ℂ) * p.eval z‖ ≤
        (p.natDegree : ℝ) * ((p.natDegree - 1 : ℝ) * C₀) * ‖z‖ ^ (p.natDegree - 2) := by
  have hncast : ((p.natDegree - 2 : ℕ) : ℝ) + 1 = p.natDegree - 1 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  constructor
  · have H := norm_eval_le_of_coeff_bound (p - X ^ p.natDegree) (p.natDegree - 2)
      (centered_remainder_natDegree_le p hp hn hcenter) C₀ hC (fun j hj => by
        have hjn : j < p.natDegree := by omega
        simpa only [coeff_sub, coeff_X_pow, if_neg hjn.ne, sub_zero] using hc j hjn) z hz
    simpa only [eval_sub, eval_pow, eval_X, hncast] using H
  · have H := norm_eval_le_of_coeff_bound (eulerResidual p) (p.natDegree - 2)
      (eulerResidual_natDegree_le p hn hcenter) ((p.natDegree : ℝ) * C₀) (by positivity)
      (fun j hj => by
        have hjn : j < p.natDegree := by omega
        rw [eulerResidual_coeff, norm_mul]
        have hjr : (j : ℝ) ≤ p.natDegree := by exact_mod_cast hjn.le
        have hnorm : ‖(j : ℂ) - p.natDegree‖ ≤ (p.natDegree : ℝ) := by
          rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast p.natDegree,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr hjr)]
          linarith [Nat.cast_nonneg (α := ℝ) j]
        exact mul_le_mul hnorm (hc j hjn) (norm_nonneg _) (by positivity)) z hz
    simp only [eulerResidual, eval_sub, eval_mul, eval_X, eval_C, hncast] at H
    convert H using 1; ring
end EHP
end
-- ===== EHP.RadialShellMeasure =====
section
open Complex Set Metric MeasureTheory
open scoped ENNReal
namespace EHP
def radialShell (T δ : ℝ) : Set ℂ := {z | |‖z‖-T|≤δ}
theorem radialShell_eq (T δ : ℝ) :
    radialShell T δ=closedBall (0:ℂ) (T+δ) \ ball (0:ℂ) (T-δ) := by
  ext z
  simp only [radialShell,mem_ofPred_eq,Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
theorem measurableSet_radialShell (T δ : ℝ) : MeasurableSet (radialShell T δ) := by
  rw [radialShell_eq]
  exact measurableSet_closedBall.diff measurableSet_ball
theorem radialShell_measure_lt_top (T δ : ℝ) : volume (radialShell T δ)<⊤ := by
  rw [radialShell_eq]
  exact (measure_mono sdiff_subset).trans_lt
    (isCompact_closedBall (0:ℂ) (T+δ)).measure_lt_top
theorem radialShell_real_volume (T δ : ℝ) (hδ : 0≤δ) (hδT : δ≤T) :
    (volume (radialShell T δ)).toReal=4*Real.pi*T*δ := by
  have hsub : ball (0:ℂ) (T-δ)⊆closedBall (0:ℂ) (T+δ) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hfinite : volume (closedBall (0:ℂ) (T+δ))<⊤ :=
    (isCompact_closedBall (0:ℂ) (T+δ)).measure_lt_top
  rw [radialShell_eq,measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      ((measure_mono hsub).trans_lt hfinite).ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfinite.ne,
    Complex.volume_closedBall,Complex.volume_ball]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,NNReal.coe_real_pi,
    ENNReal.toReal_ofReal (by linarith : 0≤T+δ),ENNReal.toReal_ofReal (by linarith : 0≤T-δ)]
  ring
theorem setIntegral_difference_bound_shell (f : ℂ → ℝ) (S V W : Set ℂ)
    (hS : MeasurableSet S) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hWf : volume W<⊤) (hiS : IntegrableOn f S) (hiV : IntegrableOn f V)
    (hsub : ∀ z, ¬ (z ∈ S ↔ z ∈ V) → z ∈ W)
    (K : ℝ) (hK : 0≤K) (hb : ∀ z ∈ W, |f z|≤K) :
    |(∫ z in S, f z)-(∫ z in V, f z)|≤K*(volume W).toReal := by
  classical
  let g : ℂ → ℝ := fun z => S.indicator f z-V.indicator f z
  have hs : Integrable (S.indicator f) volume := hiS.integrable_indicator hS
  have hv : Integrable (V.indicator f) volume := hiV.integrable_indicator hV
  have he : (∫ z, g z)=(∫ z in S, f z)-(∫ z in V, f z) := by
    change (∫ z, S.indicator f z-V.indicator f z)=_
    rw [integral_sub hs hv,
      integral_indicator hS,integral_indicator hV]
  have hsupport : (∫ z, g z)=∫ z in W, g z := by
    rw [← integral_indicator hW]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z∈W
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hiff : z∈S ↔ z∈V := by
        by_contra hh
        exact hz (hsub z hh)
      simp only [g,indicator_apply,hiff,sub_self]
  rw [← he,hsupport,← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hWf
  intro z hz
  by_cases hs : z∈S <;> by_cases hv : z∈V <;>
    simp only [g,indicator_apply,hs,hv,if_true,if_false,sub_self,sub_zero,zero_sub,norm_neg,
      norm_zero,Real.norm_eq_abs]
  · exact hK
  · exact hb z hz
  · exact hb z hz
  · exact hK
end EHP
end
-- ===== EHP.UniformExteriorRays =====
section
open MeasureTheory Filter Metric Asymptotics Set
open scoped Topology
namespace EHP
theorem exterior_uniform_position_derivative (f : ℂ → ℂ)
    (hO : (fun w => f w-w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (hO' : (fun w => deriv f w-1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      ‖f w-w‖ ≤ C/‖w‖ ∧ ‖deriv f w-1‖ ≤ C/‖w‖^2 := by
  obtain ⟨C₁,hC₁,hb₁⟩ := hO.exists_pos
  obtain ⟨C₂,hC₂,hb₂⟩ := hO'.exists_pos
  obtain ⟨R₁,_,hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp hb₁.bound
  obtain ⟨R₂,_,hR₂⟩ := hasBasis_cobounded_norm.mem_iff.mp hb₂.bound
  let C := max C₁ C₂
  let R := max 1 (max R₁ R₂)
  refine ⟨C,R,hC₁.trans_le (le_max_left _ _),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro w hw
  have hw₁ : R₁ ≤ ‖w‖ := (le_max_left R₁ R₂).trans ((le_max_right 1 _).trans hw)
  have hw₂ : R₂ ≤ ‖w‖ := (le_max_right R₁ R₂).trans ((le_max_right 1 _).trans hw)
  constructor
  · calc
      _ ≤ C₁*‖w⁻¹‖ := hR₁ hw₁
      _ ≤ C*‖w⁻¹‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = _ := by rw [norm_inv,div_eq_mul_inv]
  · calc
      _ ≤ C₂*‖(w⁻¹)^2‖ := hR₂ hw₂
      _ ≤ C*‖(w⁻¹)^2‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ = _ := by rw [norm_pow,norm_inv,inv_pow,div_eq_mul_inv]
theorem inverse_square_tail_integral (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun r : ℝ => (r⁻¹)^2) (Ioi T) ∧
      (∫ r : ℝ in Ioi T, (r⁻¹)^2)=T⁻¹ := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hT
  have he := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hT
  refine ⟨?_,?_⟩
  · simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using hi
  · norm_num [Real.rpow_neg_one] at he
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using he
theorem uniform_ray_derivative_tail (f : ℂ → ℂ) (C R : ℝ) (hC : 0 ≤ C)
    (hb : ∀ w : ℂ, R ≤ ‖w‖ → ‖deriv f w-1‖ ≤ C/‖w‖^2)
    (u : ℂ) (hu : ‖u‖=1) (T : ℝ) (hT : 0 < T) (hRT : R ≤ T) :
    IntegrableOn (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) (Ioi T) ∧
      (∫ r : ℝ in Ioi T, ‖deriv f (u*(r:ℂ))-1‖) ≤ C/T := by
  have hpow := inverse_square_tail_integral T hT
  have hm : Measurable (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) := by
    exact (((measurable_deriv f).comp (by fun_prop)).sub measurable_const).norm
  have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioi T),
      ‖deriv f (u*(r:ℂ))-1‖ ≤ C*(r⁻¹)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hT.trans hr
    have hn : ‖u*(r:ℂ)‖=r := by simp [norm_mul,hu,abs_of_pos hr0]
    have h := hb (u*(r:ℂ)) (by rw [hn]; exact hRT.trans hr.le)
    simpa only [hn,div_eq_mul_inv,inv_pow] using h
  have hi : IntegrableOn (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) (Ioi T) :=
    (hpow.1.const_mul C).mono' hm.aestronglyMeasurable (by simpa only [norm_norm] using hbound)
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi (hpow.1.const_mul C) hbound
  rw [integral_const_mul,hpow.2] at h
  exact h.trans_eq (div_eq_mul_inv C T).symm
end EHP
end
-- ===== EHP.CriticalValueScaling =====
section
open Polynomial Complex Set Metric
open scoped Topology
namespace EHP
theorem centered_scaleRoots (p : ℂ[X]) (hp : IsCentered p) (t : ℂ) :
    IsCentered (p.scaleRoots t) := by
  change p.coeff (p.natDegree-1) = 0 at hp
  simp only [IsCentered, natDegree_scaleRoots, coeff_scaleRoots, hp, zero_mul]
end EHP
end
-- ===== EHP.RotatedExteriorInverse =====
section
open Polynomial Complex Set Metric
open scoped Topology
namespace EHP
def rotatedExteriorInverse (f : ℂ → ℂ) (v w : ℂ) : ℂ := v⁻¹*f (v*w)
theorem rotatedExteriorInverse_analytic (f : ℂ → ℂ) (v w : ℂ)
    (hf : AnalyticAt ℂ f (v*w)) : AnalyticAt ℂ (rotatedExteriorInverse f v) w := by
  exact analyticAt_const.mul (hf.comp (analyticAt_const.mul analyticAt_id))
theorem rotatedExteriorInverse_derivative (f : ℂ → ℂ) (v w : ℂ) (hv : v≠0)
    (hf : AnalyticAt ℂ f (v*w)) : deriv (rotatedExteriorInverse f v) w=deriv f (v*w) := by
  have h := (hf.hasStrictDerivAt.hasDerivAt.comp w ((hasDerivAt_id w).const_mul v)).const_mul v⁻¹
  have he : v⁻¹*(deriv f (v*w)*(v*1))=deriv f (v*w) := by field_simp
  simpa only [rotatedExteriorInverse,he,Function.comp_def] using! h.deriv
theorem rotatedExteriorInverse_injective (f : ℂ → ℂ) (v : ℂ) (hv : ‖v‖=1)
    (R : ℝ) (hf : InjOn f {w | R ≤ ‖w‖}) :
    InjOn (rotatedExteriorInverse f v) {w | R ≤ ‖w‖} := by
  have hv0 : v≠0 := by intro h; simp [h] at hv
  intro w hw z hz he
  change R ≤ ‖w‖ at hw
  change R ≤ ‖z‖ at hz
  apply mul_left_cancel₀ hv0
  apply hf
  · change R ≤ ‖v*w‖
    simpa only [norm_mul,hv,one_mul] using hw
  · change R ≤ ‖v*z‖
    simpa only [norm_mul,hv,one_mul] using hz
  · exact mul_left_cancel₀ (inv_ne_zero hv0) he
theorem rotatedExteriorInverse_power (p : ℂ[X]) (f : ℂ → ℂ) (v w : ℂ) (hv : v≠0)
    (hf : p.eval (f (v*w))=(v*w)^p.natDegree) :
    (p.scaleRoots v⁻¹).eval (rotatedExteriorInverse f v w)=w^p.natDegree := by
  rw [rotatedExteriorInverse,scaleRoots_eval_mul,hf,mul_pow,← mul_assoc,
    inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hv),one_mul]
theorem rotatedExteriorInverse_derivative_bound (f : ℂ → ℂ) (C R : ℝ)
    (han : ∀ w : ℂ, R ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hb : ∀ w : ℂ, R ≤ ‖w‖ → ‖deriv f w-1‖ ≤ C/‖w‖^2)
    (v : ℂ) (hv : ‖v‖=1) (w : ℂ) (hw : R ≤ ‖w‖) :
    ‖deriv (rotatedExteriorInverse f v) w-1‖ ≤ C/‖w‖^2 := by
  have hv0 : v≠0 := by intro h; simp [h] at hv
  have hn : ‖v*w‖=‖w‖ := by rw [norm_mul,hv,one_mul]
  have hR : R ≤ ‖v*w‖ := by rwa [hn]
  rw [rotatedExteriorInverse_derivative f v w hv0 (han _ hR)]
  simpa only [hn] using hb (v*w) hR
end EHP
end
-- ===== EHP.RotatedProjectionData =====
section
open Polynomial Complex Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
def rotatedMonic (p : ℂ[X]) (a : ℝ) : ℂ[X] :=
  p.scaleRoots (Complex.exp ((a:ℂ)*Complex.I))⁻¹
theorem rotatedMonic_natDegree (p : ℂ[X]) (a : ℝ) :
    (rotatedMonic p a).natDegree=p.natDegree := natDegree_scaleRoots _ _
theorem rotatedMonic_monic (p : ℂ[X]) (hp : p.Monic) (a : ℝ) :
    (rotatedMonic p a).Monic := (monic_scaleRoots_iff _).mpr hp
theorem rotatedMonic_centered (p : ℂ[X]) (hc : IsCentered p) (a : ℝ) :
    IsCentered (rotatedMonic p a) := centered_scaleRoots p hc _
theorem rotatedMonic_eval (p : ℂ[X]) (a : ℝ) (z : ℂ) :
    (rotatedMonic p a).eval z=
      Complex.exp (-((p.natDegree:ℝ)*a:ℝ)*Complex.I)*
        p.eval (Complex.exp ((a:ℂ)*Complex.I)*z) := by
  let v := Complex.exp ((a:ℂ)*Complex.I)
  have hv : v≠0 := Complex.exp_ne_zero _
  have h := scaleRoots_eval_mul p (v*z) v⁻¹
  have he : v⁻¹^p.natDegree=Complex.exp (-((p.natDegree:ℝ)*a:ℝ)*Complex.I) := by
    dsimp [v]
    rw [inv_pow,← Complex.exp_nat_mul,← Complex.exp_neg]
    congr 1
    push_cast
    ring
  simpa only [rotatedMonic,← mul_assoc,inv_mul_cancel₀ hv,one_mul,he] using! h
theorem rotatedMonic_real_inverse (p : ℂ[X]) (a : ℝ) :
    {z : ℂ | ((rotatedMonic p a).eval z).im=0}=
      (fun z : ℂ => Complex.exp ((a:ℂ)*Complex.I)*z) ⁻¹'
        affineRealInverse p 0 (Complex.exp ((((p.natDegree:ℝ)*a:ℝ):ℂ)*Complex.I)) := by
  ext z
  simp only [mem_setOf_eq,mem_preimage,rotatedMonic_eval,affineRealInverse,
    affine_real_membership _ _ _ (Complex.exp_ne_zero _),sub_zero]
  rw [← Complex.exp_neg]
  congr 3
  push_cast
  ring
theorem rotatedMonic_intersection_count (p : ℂ[X]) (a θ h : ℝ) :
    curveIntersectionCount {z : ℂ | ((rotatedMonic p a).eval z).im=0} (θ-a) h=
      polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h := by
  rw [rotatedMonic_real_inverse,curveIntersectionCount_preimage_rotation,
    sub_add_cancel,polynomialAngularCount_eq_intersections]
theorem projectionLength_preimage_rotation (S : Set ℂ) (a θ : ℝ) :
    projectionLength ((fun z : ℂ => Complex.exp ((a:ℂ)*Complex.I)*z) ⁻¹' S) θ=
      projectionLength S (θ+a) := by
  unfold projectionLength
  simp only [curveIntersectionCount_preimage_rotation]
def targetDiskLineSlice (p : ℂ[X]) (φ T : ℝ) : Set ℂ :=
  {z : ℂ | ‖p.eval z‖ ≤ T^p.natDegree ∧
    (Complex.exp (-(φ:ℂ)*Complex.I)*p.eval z).im=0}
theorem rotatedMonic_truncation (p : ℂ[X]) (a T : ℝ) :
    inverseLineTruncation (rotatedMonic p a) T=
      (fun z : ℂ => Complex.exp ((a:ℂ)*Complex.I)*z) ⁻¹'
        targetDiskLineSlice p ((p.natDegree:ℝ)*a) T := by
  ext z
  rw [mem_inverseLineTruncation,rotatedMonic_eval,rotatedMonic_natDegree]
  have hn : ‖Complex.exp (-((p.natDegree:ℝ)*a:ℝ)*Complex.I)‖=1 := by
    simpa only [Complex.ofReal_neg] using
      Complex.norm_exp_ofReal_mul_I (-((p.natDegree:ℝ)*a))
  simp only [norm_mul,hn,one_mul,mem_preimage,targetDiskLineSlice,mem_ofPred_eq]
  exact and_comm
theorem rotatedMonic_truncated_projection (p : ℂ[X]) (a θ T : ℝ) :
    projectionLength (inverseLineTruncation (rotatedMonic p a) T) (θ-a)=
      projectionLength (targetDiskLineSlice p ((p.natDegree:ℝ)*a) T) θ := by
  rw [rotatedMonic_truncation,projectionLength_preimage_rotation,sub_add_cancel]
end EHP
end
-- ===== EHP.PointwiseProjectionDeficit =====
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
/-- A pointwise form is needed when the target angle itself depends on the
source angle. An almost-everywhere statement for each fixed target does
not justify restriction to that diagonal. -/
theorem centered_projection_deficit_spec_of_direction (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (θ : ℝ)
    (hcount : ∀ h : ℝ, curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h ≤ p.natDegree)
    (hθ : ∀ u ∈ nthRootsFinset (2*p.natDegree) (1:ℂ), normalProjection θ u≠0)
    (D : ℝ)
    (hD : Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ*R-
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 D)) :
    0 ≤ D ∧ ENNReal.ofReal D = ∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  let ε : ℂ → ℝ := fun u => if 0 < normalProjection θ u then 1 else -1
  have heps (u : ℂ) : ε u = 1 ∨ ε u = -1 := by
    dsimp [ε]
    split_ifs <;> simp
  have hsign (u : ℂ) : ε u * normalProjection θ u = |normalProjection θ u| := by
    dsimp [ε]
    split_ifs with hpos
    · simp [abs_of_pos hpos]
    · simp [abs_of_nonpos (le_of_not_gt hpos)]
  have hepspos (u : ℂ) (hu : u ∈ U) : 0 < ε u * normalProjection θ u := by
    rw [hsign]
    exact abs_pos.mpr (hθ u hu)
  have hepsne (u : ℂ) (hu : u ∈ U) : ε u ≠ 0 := by
    intro hz
    have hh := hepspos u hu
    simp [hz] at hh
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ)))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    obtain ⟨R, hR, hRbase, hh⟩ := projected_ray_eventually_halfline f R₀
      (fun w hw => (hall w hw).1) hO hO' u (hunit u hu) θ (ε u) (hepspos u hu)
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hh a ha
  have hbound : ∀ᶠ b : ℝ in atTop,
      (projectionLength (inverseLineTruncation p b) θ ≤
        ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) ∧
      (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) =
      ENNReal.ofReal ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) := by
    filter_upwards [hevent, eventually_ge_atTop R₀] with b hb hbR
    have hbp : 0 < b := hR₀.trans_le hbR
    have hinjb : Set.InjOn f {w | b ≤ ‖w‖} := hinj.mono (fun w hw => hbR.trans hw)
    have hpowerb : ∀ w, b ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
      fun w hw => (hall w (hbR.trans hw)).2
    have hcompact : IsCompact (inverseLineTruncation p b) :=
      (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
        (isCompact_Icc.image Complex.continuous_ofReal)
    have hmeas := polynomial_projection_count_aemeasurable p hn _ hcompact.measurableSet
      (fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1) θ
    have heq (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h =
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h :=
      (inverse_real_intersection_decomposition p hn f b θ hbp hinjb hpowerb ε
        hepsne (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2) h).symm
    have hcount' (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h ≤ p.natDegree := by
      rw [heq]
      exact hcount h
    refine ⟨projectionLength_le_signed_endpoints U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount', ?_⟩
    have hh := missing_intersections_integral U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount'
    simpa only [heq] using hh
  have herror : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * b -
      ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) atTop (𝓝 0) := by
    have hterm (u : ℂ) (hu : u ∈ U) : Tendsto
        (fun b : ℝ => ε u * (b * normalProjection θ u - normalProjection θ (f (u * (b : ℂ)))))
        atTop (𝓝 0) := by
      have ht := (projected_ray_position_error_tendsto_zero f hO u (hunit u hu) θ).neg.const_mul (ε u)
      simpa only [neg_sub, neg_zero, mul_zero] using ht
    have ht := tendsto_finsetSum U hterm
    simp only [Finset.sum_const_zero] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro b
    dsimp only [modelProjectionSlope]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← hsign u]
    ring
  have hnonneg : 0 ≤ D := by
    apply le_of_tendsto_of_tendsto herror hD
    filter_upwards [hbound] with b hb
    exact sub_le_sub_left hb.1 _
  refine ⟨hnonneg, ?_⟩
  have hrealend : Tendsto (fun b : ℝ =>
      (∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) atTop (𝓝 (D)) := by
    have ht := hD.sub herror
    rw [sub_zero] at ht
    apply ht.congr'
    exact Filter.Eventually.of_forall (fun _ => by ring)
  have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrealend
  have hconst : Tendsto (fun b : ℝ => ENNReal.ofReal
      ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ)) atTop
      (𝓝 (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hbound] with b hb
    exact hb.2
  exact tendsto_nhds_unique hof hconst
end EHP
end
-- ===== EHP.TruncatedCountMeasurability =====
section
open Polynomial Complex Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem curveIntersectionCount_eq_parameter_count (S : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount S θ h=
      ({x : ℝ | Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I) ∈ S}.encard : ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I)
  have hinj : Function.Injective g := by
    intro x y he
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) he))
  have he : {z : ℂ | z ∈ S ∧ normalProjection θ z=h}=g '' {x : ℝ | g x ∈ S} := by
    ext z
    constructor
    · rintro ⟨hz,hproj⟩
      obtain ⟨x,hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x,by simpa only [g,hx,mem_ofPred_eq] using hz,hx⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [he,hinj.encard_image]
theorem targetDiskLineSlice_zero (p : ℂ[X]) (φ T : ℝ) (z : ℂ) :
    z ∈ targetDiskLineSlice p φ T ↔
      |(Complex.exp (-(φ:ℂ)*Complex.I)*p.eval z).im|+
        max (‖p.eval z‖-T^p.natDegree) 0=0 := by
  simp only [targetDiskLineSlice,mem_ofPred_eq]
  constructor
  · rintro ⟨hn,hi⟩
    rw [hi,abs_zero,max_eq_right (sub_nonpos.mpr hn),add_zero]
  · intro he
    have hmax : 0 ≤ max (‖p.eval z‖ - T^p.natDegree) 0 := le_max_right _ _
    have ha : |(Complex.exp (-(φ:ℂ)*Complex.I)*p.eval z).im| = 0 :=
      le_antisymm (by linarith) (abs_nonneg _)
    refine ⟨?_,abs_eq_zero.mp ha⟩
    have hm := le_max_left (‖p.eval z‖-T^p.natDegree) 0
    linarith
theorem measurable_targetDiskLineSlice_count (p : ℂ[X]) (T : ℝ) :
    Measurable (fun v : ℝ × (ℝ × ℝ) =>
      curveIntersectionCount (targetDiskLineSlice p v.1 T) v.2.1 v.2.2) := by
  simp_rw [curveIntersectionCount_eq_parameter_count,targetDiskLineSlice_zero]
  apply measurable_zero_count
  fun_prop
theorem measurable_sampled_truncated_count (p : ℂ[X]) (k : ℕ) (ψ T : ℝ) :
    Measurable (fun v : ℝ × ℝ =>
      curveIntersectionCount (targetDiskLineSlice p (ψ-(k:ℝ)*v.1) T) v.1 v.2) := by
  simpa only [Function.comp_def] using!
    (measurable_targetDiskLineSlice_count p T).comp
      (show Measurable (fun v : ℝ × ℝ => (ψ-(k:ℝ)*v.1,v)) by fun_prop)
theorem measurable_sampled_truncated_projection (p : ℂ[X]) (k : ℕ) (ψ T : ℝ) :
    Measurable (fun θ : ℝ => projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ) :=
  (measurable_sampled_truncated_count p k ψ T).lintegral_prod_right.ennreal_toReal
end EHP
end
-- ===== EHP.PowerCutoffError =====
section
open Polynomial Complex Set Metric
namespace EHP
theorem power_gap_radius_lower (n : ℕ) (hn : 2≤n) (r T : ℝ)
    (hr : 0≤r) (hT : 0≤T) :
    T * |r-T| * r^(n-2) ≤ |r^n-T^n| := by
  have hnr : n=(n-1)+1 := by omega
  have hnr' : n-1=(n-2)+1 := by omega
  have hrn : r^n=r^(n-1)*r := by conv_lhs => rw [hnr,pow_succ]
  have hTn : T^n=T^(n-1)*T := by conv_lhs => rw [hnr,pow_succ]
  have hrn' : r^(n-1)=r^(n-2)*r := by conv_lhs => rw [hnr',pow_succ]
  have hTn' : T^(n-1)=T^(n-2)*T := by conv_lhs => rw [hnr',pow_succ]
  rcases le_total r T with hrt | hTr
  · rw [abs_of_nonpos (sub_nonpos.mpr hrt),
      abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr hrt n))]
    have hp := pow_le_pow_left₀ hr hrt (n-2)
    have hp' := pow_le_pow_left₀ hr hrt (n-1)
    calc
      _ = (T-r)*(T*r^(n-2)) := by ring
      _ ≤ (T-r)*(T*T^(n-2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hT) (sub_nonneg.mpr hrt)
      _ = (T-r)*T^(n-1) := by rw [hTn']; ring
      _ ≤ -(r^n-T^n) := by
        rw [hrn,hTn]
        nlinarith [mul_le_mul_of_nonneg_right hp' hr]
  · rw [abs_of_nonneg (sub_nonneg.mpr hTr),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hT hTr n))]
    have hp' := pow_le_pow_left₀ hT hTr (n-1)
    calc
      _ ≤ r*(r-T)*r^(n-2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hTr (sub_nonneg.mpr hTr)) (pow_nonneg hr _)
      _ = (r-T)*r^(n-1) := by rw [hrn']; ring
      _ ≤ r^n-T^n := by
        rw [hrn,hTn]
        nlinarith [mul_le_mul_of_nonneg_right hp' hT]
theorem power_cutoff_radius_error (n : ℕ) (hn : 2≤n) (A r T s : ℝ)
    (hr : 0<r) (hT : 0<T)
    (he : |s-r^n|≤A*r^(n-2))
    (hcross : (s ≤ T^n ∧ T ≤ r) ∨ (T^n ≤ s ∧ r ≤ T)) :
    |r-T|≤A/T := by
  have hpow : |r^n-T^n|≤A*r^(n-2) := by
    rcases hcross with ⟨hs,hTr⟩ | ⟨hs,hrt⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hT.le hTr n))]
      have hh := neg_le_abs (s-r^n)
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr.le hrt n))]
      have hh := le_abs_self (s-r^n)
      linarith
  have hg := (power_gap_radius_lower n hn r T hr.le hT.le).trans hpow
  have hh : T*|r-T|≤A := (mul_le_mul_iff_left₀ (pow_pos hr _)).mp hg
  exact (le_div_iff₀ hT).mpr (by simpa only [mul_comm] using hh)
end EHP
end
-- ===== EHP.CenteredCutoffShell =====
section
open Polynomial Complex Set Metric Finset
namespace EHP
theorem centered_cutoff_shell (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ T : ℝ, B≤T → ∀ z : ℂ,
      ¬ (‖p.eval z‖≤T^p.natDegree ↔ ‖z‖≤T) → |‖z‖-T|≤A/T := by
  classical
  let C : ℝ := 1+∑ j ∈ range p.natDegree, ‖p.coeff j‖
  have hC : 0<C := by dsimp [C]; positivity
  have hcoeff (j : ℕ) (hj : j<p.natDegree) : ‖p.coeff j‖≤C := by
    have hh := single_le_sum (fun i hi => norm_nonneg (p.coeff i)) (mem_range.mpr hj)
    dsimp [C]
    linarith
  have hcompact := (isCompact_closedBall (0:ℂ) 1).image p.continuous
  obtain ⟨B,hB,hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  let A : ℝ := ((p.natDegree:ℝ)-1)*C
  have hnR : (2:ℝ)≤p.natDegree := by exact_mod_cast hn
  have hA : 0<A := mul_pos (by linarith) hC
  refine ⟨A,max 2 (B+1),hA,by positivity,?_⟩
  intro T hT z hz
  have hT2 : 2≤T := (le_max_left _ _).trans hT
  have hBT : B+1≤T := (le_max_right _ _).trans hT
  have hTpow : T≤T^p.natDegree := by
    have hh := pow_le_pow_right₀ (by linarith : 1≤T) (by omega : 1≤p.natDegree)
    simpa only [pow_one] using hh
  have hz1 : 1<‖z‖ := by
    by_contra h
    have hzle : ‖z‖≤1 := le_of_not_gt h
    have hnorm : ‖p.eval z‖≤B := hbound _ ⟨z,by simpa only [mem_closedBall,dist_zero_right] using hzle,rfl⟩
    apply hz
    constructor
    · intro _
      linarith
    · intro _
      exact hnorm.trans (by linarith)
  have he : |‖p.eval z‖-‖z‖^p.natDegree|≤A*‖z‖^(p.natDegree-2) := by
    have hh := (centered_polynomial_tail_bounds p hp hn hc C hC.le hcoeff z hz1.le).1
    have hnorm := abs_norm_sub_norm_le (p.eval z) (z^p.natDegree)
    rw [norm_pow] at hnorm
    exact hnorm.trans hh
  apply power_cutoff_radius_error p.natDegree hn A ‖z‖ T ‖p.eval z‖
    (by linarith) (by linarith) he
  by_cases hpz : ‖p.eval z‖≤T^p.natDegree
  · left
    refine ⟨hpz,?_⟩
    by_contra ht
    apply hz
    exact ⟨fun _ => le_of_not_ge ht,fun _ => hpz⟩
  · right
    refine ⟨(lt_of_not_ge hpz).le,?_⟩
    by_contra ht
    apply hz
    exact ⟨fun h => (hpz h).elim,fun h => (ht h).elim⟩
end EHP
end
-- ===== EHP.TruncatedProjectionArea =====
section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem targetDiskLineSlice_eq_truncation (p : ℂ[X]) (φ T : ℝ) :
    targetDiskLineSlice p φ T=
      inverseLineTruncation (C (Complex.exp (-(φ:ℂ)*Complex.I))*p) T := by
  have hc : Complex.exp (-(φ:ℂ)*Complex.I)≠0 := Complex.exp_ne_zero _
  have hnorm : ‖Complex.exp (-(φ:ℂ)*Complex.I)‖=1 := by
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-φ)
  ext z
  rw [mem_inverseLineTruncation,natDegree_C_mul hc]
  simp only [targetDiskLineSlice,mem_ofPred_eq,eval_mul,eval_C,norm_mul,hnorm,one_mul]
  exact and_comm
theorem targetDiskLineSlice_projection_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (φ θ T : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount (targetDiskLineSlice p φ T) θ h)<⊤ := by
  let q := C (Complex.exp (-(φ:ℂ)*Complex.I))*p
  have hq : 0 < q.natDegree := by
    dsimp [q]
    rwa [natDegree_C_mul (Complex.exp_ne_zero _)]
  rw [targetDiskLineSlice_eq_truncation]
  have hm : MeasurableSet (inverseLineTruncation q T) := q.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  exact ((polynomial_projection_properties q hq _ hm
    (fun z hz => ((mem_inverseLineTruncation q T z).mp hz).1)).2 θ).trans_lt
      (inverse_line_segment_length_lt_top q hq _ _)
theorem integral_sampled_truncated_projection (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (ψ T : ℝ) :
    (∫ θ in Icc (0:ℝ) Real.pi,
      projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ)=
      ∫ z in {z : ℂ | ‖p.eval z‖ ≤ T^p.natDegree},
        ‖p.derivative.eval z/p.eval z‖*
          sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by
  have hm : Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      curveIntersectionCount (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ h) :=
    (measurable_sampled_truncated_count p k ψ T).lintegral_prod_right
  have hf : ∀ᵐ θ : ℝ ∂volume.restrict (Icc (0:ℝ) Real.pi),
      (∫⁻ h : ℝ, curveIntersectionCount (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ h)<⊤ :=
    Eventually.of_forall (fun θ => targetDiskLineSlice_projection_lt_top p hn _ θ T)
  unfold projectionLength
  rw [integral_toReal hm.aemeasurable hf]
  have hS : MeasurableSet {z : ℂ | ‖p.eval z‖≤T^p.natDegree} :=
    measurableSet_le (by fun_prop) measurable_const
  have ha := sampling_intersection_area_phase p hn k hk ψ _ hS
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Icc] at ha
  change (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
    curveIntersectionCount (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ h)=_ at ha
  rw [ha]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · exact Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _) (sampledSine_nonneg _ _))
  · have hm' : Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
      exact (show Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) by fun_prop).mul
        ((continuous_sampledSine k).measurable.comp (by fun_prop))
    exact hm'.aestronglyMeasurable
end EHP
end
-- ===== EHP.SampledDirections =====
section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem polynomial_intersection_bound_of_sin (p : ℂ[X]) (hp : p.Monic)
    (θ : ℝ) (hθ : Real.sin ((p.natDegree:ℝ)*θ)≠0) (h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h ≤ p.natDegree := by
  have he : (Complex.exp ((θ:ℂ)*Complex.I)^p.natDegree).im=
      Real.sin ((p.natDegree:ℝ)*θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul,mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree:ℝ)*θ)
  obtain ⟨hf,hc⟩ := realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h
  rw [polynomial_intersection_count_eq,← hf.cast_ncard_eq]
  exact_mod_cast hc
theorem sampled_direction_injective (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    Function.Injective (fun θ : ℝ => θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  intro x y h
  have he : ((m:ℝ)+(k:ℝ))*(x-y)=0 := by
    have hh := congrArg (fun t : ℝ => t*(m:ℝ)) h
    field_simp at hh
    nlinarith
  have hmk : (m:ℝ)+(k:ℝ)≠0 := ne_of_gt (by positivity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hmk)
theorem ae_sampled_directions (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    ∀ᵐ θ : ℝ,
      Real.sin ((m:ℝ)*(θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))≠0 ∧
      ∀ u ∈ nthRootsFinset (2*m) (1:ℂ),
        normalProjection (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) u≠0 := by
  have hinj := sampled_direction_injective m k hm ψ
  have hs : ∀ᵐ θ : ℝ, Real.sin ((m:ℝ)*(θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))≠0 := by
    rw [ae_iff]
    simpa only [not_not,mem_preimage,mem_ofPred_eq] using!
      ((countable_zero_slice_directions m hm).preimage hinj).measure_zero volume
  have hu : ∀ᵐ θ : ℝ, ∀ u ∈ nthRootsFinset (2*m) (1:ℂ),
      normalProjection (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) u≠0 := by
    apply (eventually_all_finset _).mpr
    intro u hum
    have hn2 : 0 < 2*m := by omega
    have hunorm : ‖u‖=1 := Complex.norm_eq_one_of_pow_eq_one
      ((mem_nthRootsFinset hn2 1).mp hum) hn2.ne'
    have hun : u≠0 := by intro hz; simp [hz] at hunorm
    rw [ae_iff]
    simpa only [not_not,mem_preimage,mem_ofPred_eq] using!
      ((countable_zero_projection_directions u hun).preimage hinj).measure_zero volume
  exact hs.and hu
end EHP
end
-- ===== EHP.ProjectionSlopeSampling =====
section
open Polynomial Complex MeasureTheory Set
open scoped Topology
namespace EHP
theorem continuous_modelProjectionSlope (m : ℕ) : Continuous (modelProjectionSlope m) := by
  unfold modelProjectionSlope normalProjection
  fun_prop
theorem modelProjectionSlope_periodic (m : ℕ) (hm : 0 < m) :
    Function.Periodic (modelProjectionSlope m) (Real.pi/(m:ℝ)) := by
  classical
  let a := Real.pi/(m:ℝ)
  let v := Complex.exp ((a:ℂ)*Complex.I)
  let U := nthRootsFinset (2*m) (1:ℂ)
  have hm0 : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hn : 0 < 2*m := by omega
  have hv0 : v≠0 := Complex.exp_ne_zero _
  have hv : v^(2*m)=1 := by
    dsimp [v,a]
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 1
    congr 1
    push_cast
    field_simp
  intro θ
  have hperm : (∑ u ∈ U, |normalProjection (θ+a) (v*u)|)=
      ∑ u ∈ U, |normalProjection (θ+a) u| := by
    apply Finset.sum_bij (fun u _ => v*u)
    · intro u hu
      apply (mem_nthRootsFinset hn 1).mpr
      rw [mul_pow,hv,(mem_nthRootsFinset hn 1).mp hu,one_mul]
    · intro u hu w hw he
      exact mul_left_cancel₀ hv0 he
    · intro w hw
      refine ⟨v⁻¹*w,?_,by simp [hv0]⟩
      apply (mem_nthRootsFinset hn 1).mpr
      rw [mul_pow,inv_pow,hv,inv_one,one_mul]
      exact (mem_nthRootsFinset hn 1).mp hw
    · intro u hu
      rfl
  change (∑ u ∈ U, |normalProjection (θ+a) u|)=∑ u ∈ U, |normalProjection θ u|
  rw [← hperm]
  apply Finset.sum_congr rfl
  intro u hu
  exact congrArg abs (normalProjection_rotation θ a u)
theorem integral_modelProjectionSlope_period (m : ℕ) (hm : 0 < m) :
    (∫ θ in (0:ℝ)..Real.pi/(m:ℝ), modelProjectionSlope m θ)=4 := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hi (a b : ℝ) : IntervalIntegrable (modelProjectionSlope m) volume a b :=
    (continuous_modelProjectionSlope m).intervalIntegrable a b
  have h := (modelProjectionSlope_periodic m hm).intervalIntegral_add_zsmul_eq (m:ℤ) 0 hi
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast,mul_div_cancel₀ _ hmR] at h
  have ht := integral_modelProjectionSlope m hm
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le] at ht
  rw [ht] at h
  exact (mul_left_cancel₀ hmR (by nlinarith : (m:ℝ)*
    (∫ θ in (0:ℝ)..Real.pi/(m:ℝ), modelProjectionSlope m θ)=(m:ℝ)*4))
theorem integral_modelProjectionSlope_sampled (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    (∫ θ in Icc (0:ℝ) Real.pi,
      modelProjectionSlope m (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))=4*m := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < m+k := by positivity
  let c : ℝ := ((m:ℝ)+(k:ℝ))/(m:ℝ)
  let d : ℝ := -ψ/(m:ℝ)
  have hc : c≠0 := ne_of_gt (div_pos hnR hmR)
  have harg (θ : ℝ) : θ-(ψ-(k:ℝ)*θ)/(m:ℝ)=c*θ+d := by
    dsimp [c,d]
    field_simp
    ring
  have hi (a b : ℝ) : IntervalIntegrable (modelProjectionSlope m) volume a b :=
    (continuous_modelProjectionSlope m).intervalIntegrable a b
  have hp := modelProjectionSlope_periodic m hm
  have hmul := hp.intervalIntegral_add_zsmul_eq ((m+k):ℤ) d hi
  have hbase := hp.intervalIntegral_add_eq d 0
  rw [zero_add,integral_modelProjectionSlope_period m hm] at hbase
  rw [hbase] at hmul
  simp only [zsmul_eq_mul,Int.cast_add,Int.cast_natCast,Nat.cast_add] at hmul
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_add _ hc d,mul_zero,zero_add]
  rw [show c*Real.pi+d=d+((m:ℝ)+(k:ℝ))*(Real.pi/(m:ℝ)) by dsimp [c]; ring,hmul]
  simp only [smul_eq_mul]
  dsimp [c]
  field_simp
end EHP
end
-- ===== EHP.ProjectionConvergenceRate =====
section
open Polynomial MeasureTheory Filter Metric Asymptotics Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem projection_renormalized_limit_rate (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (C T θ D : ℝ) (hC : 0 ≤ C) (hT : 0 < T)
    (hinj : InjOn f {w | T ≤ ‖w‖})
    (han : ∀ w : ℂ, T ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w : ℂ, T ≤ ‖w‖ → p.eval (f w)=w^p.natDegree)
    (hb : ∀ w : ℂ, T ≤ ‖w‖ → ‖deriv f w-1‖ ≤ C/‖w‖^2)
    (hD : Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ*R-
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 D)) :
    |modelProjectionSlope p.natDegree θ*T-projectionLength (inverseLineTruncation p T) θ-D| ≤
      2*(p.natDegree:ℝ)*C/T := by
  classical
  let U := nthRootsFinset (2*p.natDegree) (1:ℂ)
  have hn2 : 0 < 2*p.natDegree := by omega
  have hcard : U.card=2*p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2*p.natDegree) hn2.ne').card_nthRootsFinset
  have hu (u : ℂ) (hum : u ∈ U) : ‖u‖=1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hum) hn2.ne'
  have htail (u : ℂ) (hum : u ∈ U) :=
    uniform_ray_derivative_tail f C T hC hb u (hu u hum) T hT le_rfl
  have hgi (u : ℂ) (hum : u ∈ U) :
      IntegrableOn (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) (Ici T) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (htail u hum).1
  have hei (u : ℂ) (hum : u ∈ U) : IntegrableOn
      (fun r : ℝ => |normalProjection θ (u*deriv f (u*(r:ℂ)))|-|normalProjection θ u|)
      (Ici T) := by
    have hm : Measurable (fun r : ℝ =>
        |normalProjection θ (u*deriv f (u*(r:ℂ)))|-|normalProjection θ u|) := by
      unfold normalProjection
      fun_prop
    apply (hgi u hum).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun r => by
      simpa only [Real.norm_eq_abs] using
        (projected_speed_error_bound θ u (deriv f (u*(r:ℂ))) (hu u hum)))
  have hbound (b : ℝ) (hTb : T ≤ b) :
      |(modelProjectionSlope p.natDegree θ*T-projectionLength (inverseLineTruncation p T) θ)-
        (modelProjectionSlope p.natDegree θ*b-projectionLength (inverseLineTruncation p b) θ)| ≤
        2*(p.natDegree:ℝ)*C/T := by
    have he := inverse_line_projection_renormalized_identity p hn f T b θ hT hTb hinj han hpower
    rw [he,sub_sub_cancel]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _u ∈ U, C/T := by
        apply Finset.sum_le_sum
        intro u hum
        have h := interval_integral_bound_by_tail T b hTb (hei u hum) (hgi u hum)
          (fun r _ => projected_speed_error_bound θ u (deriv f (u*(r:ℂ))) (hu u hum))
        rw [integral_Ici_eq_integral_Ioi] at h
        exact h.trans (htail u hum).2
      _ = _ := by simp only [Finset.sum_const,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]; ring
  apply le_of_tendsto ((tendsto_const_nhds.sub hD).abs)
  filter_upwards [eventually_ge_atTop T] with b hbT
  exact hbound b hbT
end EHP
end
-- ===== EHP.RotatedProjectionRate =====
section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem exists_rotated_projection_uniform_rate (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ a θ T : ℝ, R ≤ T →
      Real.sin ((p.natDegree:ℝ)*(θ-a))≠0 →
      (∀ u ∈ nthRootsFinset (2*p.natDegree) (1:ℂ), normalProjection (θ-a) u≠0) →
      (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
        polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h)<⊤ ∧
      |modelProjectionSlope p.natDegree (θ-a)*T-
        projectionLength (targetDiskLineSlice p ((p.natDegree:ℝ)*a) T) θ-
        (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
          polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h).toReal| ≤ C/T := by
  obtain ⟨f,R₀,hR₀,hinj,hall,_,hO,hO'⟩ := exists_centered_exterior_cover p hp hn hc
  obtain ⟨C,R₁,hC,hR₁,hb⟩ := exterior_uniform_position_derivative f hO hO'
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hnr : (0:ℝ)<p.natDegree := by exact_mod_cast hn
  refine ⟨2*(p.natDegree:ℝ)*C,R,by positivity,hR,?_⟩
  intro a θ T hRT hs hdir
  let v := Complex.exp ((a:ℂ)*Complex.I)
  let q := rotatedMonic p a
  let g := rotatedExteriorInverse f v
  have hv : ‖v‖=1 := Complex.norm_exp_ofReal_mul_I a
  have hv0 : v≠0 := Complex.exp_ne_zero _
  have hqdeg : q.natDegree=p.natDegree := rotatedMonic_natDegree p a
  have hqn : 0 < q.natDegree := by rwa [hqdeg]
  have hqm : q.Monic := rotatedMonic_monic p hp a
  have hqc : IsCentered q := rotatedMonic_centered p hc a
  have hT : 0 < T := hR.trans_le hRT
  have h0T : R₀ ≤ T := (le_max_left _ _).trans hRT
  have h1T : R₁ ≤ T := (le_max_right _ _).trans hRT
  have hfinj : InjOn f {w | T ≤ ‖w‖} := hinj.mono (fun w hw => h0T.trans hw)
  have hginj : InjOn g {w | T ≤ ‖w‖} := rotatedExteriorInverse_injective f v hv T hfinj
  have hgan (w : ℂ) (hw : T ≤ ‖w‖) : AnalyticAt ℂ g w := by
    apply rotatedExteriorInverse_analytic
    apply (hall _ ?_).1
    rw [norm_mul,hv,one_mul]
    exact h0T.trans hw
  have hgp (w : ℂ) (hw : T ≤ ‖w‖) : q.eval (g w)=w^q.natDegree := by
    rw [hqdeg]
    apply rotatedExteriorInverse_power p f v w hv0
    apply (hall _ ?_).2
    rw [norm_mul,hv,one_mul]
    exact h0T.trans hw
  have hgb (w : ℂ) (hw : T ≤ ‖w‖) : ‖deriv g w-1‖≤C/‖w‖^2 := by
    apply rotatedExteriorInverse_derivative_bound f C T
      (fun w hw => (hall w (h0T.trans hw)).1)
      (fun w hw => (hb w (h1T.trans hw)).2) v hv w hw
  obtain ⟨D,hD⟩ := exists_centered_projection_deficit_limits q hqm hqn hqc
  have hcount : ∀ h : ℝ, curveIntersectionCount {z : ℂ | (q.eval z).im=0} (θ-a) h≤q.natDegree :=
    fun h => polynomial_intersection_bound_of_sin q hqm (θ-a) (by simpa [hqdeg] using hs) h
  have hspec := centered_projection_deficit_spec_of_direction q hqm hqn hqc (θ-a)
    hcount (by simpa only [hqdeg] using hdir) (D (θ-a)) (hD (θ-a))
  have he : (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h).toReal=D (θ-a) := by
    have hh := hspec.2
    dsimp only [q] at hh
    simp only [rotatedMonic_natDegree,rotatedMonic_intersection_count] at hh
    rw [← hh,ENNReal.toReal_ofReal hspec.1]
  have hr := projection_renormalized_limit_rate q hqn g C T (θ-a) (D (θ-a))
    hC.le hT hginj hgan hgp hgb (hD (θ-a))
  dsimp only [q] at hr
  refine ⟨?_,?_⟩
  · have hh := hspec.2
    dsimp only [q] at hh
    simp only [rotatedMonic_natDegree,rotatedMonic_intersection_count] at hh
    rw [← hh]
    exact ENNReal.ofReal_lt_top
  · simpa only [he,rotatedMonic_natDegree,rotatedMonic_truncated_projection] using! hr
end EHP
end
-- ===== EHP.SampledIntersections =====
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
def sampledLineDeficit (G : ℂ[X]) (k : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
    (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h
end EHP
end
-- ===== EHP.SampledProjectionRate =====
section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
def sampledProjectionDeficit (p : ℂ[X]) (k : ℕ) (ψ θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h
theorem measurable_sampledProjectionDeficit (p : ℂ[X]) (k : ℕ) (ψ : ℝ) :
    Measurable (sampledProjectionDeficit p k ψ) := by
  have hm : Measurable (fun v : ℝ × ℝ =>
      polynomialAngularCount p (ψ-(k:ℝ)*v.1) v.1 v.2) := by
    simpa only [Function.comp_def] using! (measurable_polynomialAngularCount p).comp
      (show Measurable (fun v : ℝ × ℝ => (ψ-(k:ℝ)*v.1,v)) by fun_prop)
  exact (measurable_const.sub hm).lintegral_prod_right
theorem sampled_projection_uniform_rate (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (k : ℕ) (ψ : ℝ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᵐ θ : ℝ,
      sampledProjectionDeficit p k ψ θ<⊤ ∧ ∀ T : ℝ, R ≤ T →
        |modelProjectionSlope p.natDegree (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))*T-
          projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ-
          (sampledProjectionDeficit p k ψ θ).toReal|≤C/T := by
  obtain ⟨C,R,hC,hR,hr⟩ := exists_rotated_projection_uniform_rate p hp hn hc
  refine ⟨C,R,hC,hR,?_⟩
  filter_upwards [ae_sampled_directions p.natDegree k hn ψ] with θ hθ
  have hm : (p.natDegree:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : (p.natDegree:ℝ)*((ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))=ψ-(k:ℝ)*θ := by field_simp
  have hh (T : ℝ) (hT : R≤T) := hr ((ψ-(k:ℝ)*θ)/(p.natDegree:ℝ)) θ T hT hθ.1 hθ.2
  simp only [he] at hh
  exact ⟨(hh R le_rfl).1,fun T hT => (hh T hT).2⟩
end EHP
end
-- ===== EHP.CenteredCutoffIntegral =====
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem centered_cutoff_integral_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (f : ℂ → ℝ)
    (hi : ∀ R : ℝ, 0<R → IntegrableOn f (closedBall 0 R))
    (C R : ℝ) (hC : 0≤C) (hR : 0<R)
    (htail : ∀ z : ℂ, R≤‖z‖ → |f z|≤C/‖z‖) :
    Tendsto (fun T : ℝ => (∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree}, f z)-
      (∫ z in closedBall (0:ℂ) T, f z)) atTop (𝓝 0) := by
  obtain ⟨A,B,hA,hB,hshell⟩ := centered_cutoff_shell p hp hn hc
  let T₀ := max B (max (2*R) (max 2 (2*A)))
  have hbound : ∀ᶠ T : ℝ in atTop,
      |(∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree}, f z)-
        (∫ z in closedBall (0:ℂ) T, f z)|≤(8*Real.pi*C*A)/T := by
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hBT : B≤T := (le_max_left _ _).trans hT
    have hRT : 2*R≤T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    have h2T : 2≤T := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
    have hAT : 2*A≤T := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
    have hTp : 0<T := by linarith
    have hδ : 0≤A/T := div_nonneg hA.le hTp.le
    have hδhalf : A/T≤T/2 := by
      have hh : A/T≤A := (div_le_iff₀ hTp).mpr (by nlinarith)
      linarith
    let S : Set ℂ := {z : ℂ | ‖p.eval z‖≤T^p.natDegree}
    have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have hcompact : IsCompact S := by
      have hh := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp (by omega))).isCompact_preimage
        (isCompact_closedBall (0:ℂ) (T^p.natDegree))
      convert hh using 1
      ext z
      simp only [S,mem_preimage,mem_closedBall,dist_zero_right,mem_ofPred_eq]
    obtain ⟨b,hb,hSb⟩ := hcompact.isBounded.exists_pos_norm_le
    have hiS : IntegrableOn f S := (hi b hb).mono_set (fun z hz => by
      rw [mem_closedBall,dist_zero_right]
      exact hSb z hz)
    have hs : ∀ z, ¬ (z ∈ S ↔ z ∈ closedBall (0:ℂ) T) → z ∈ radialShell T (A/T) := by
      intro z hz
      apply hshell T hBT z
      simpa only [S,mem_ofPred_eq,mem_closedBall,dist_zero_right] using hz
    have hf : ∀ z ∈ radialShell T (A/T), |f z|≤2*C/T := by
      intro z hz
      change |‖z‖-T|≤A/T at hz
      have hrz : T-A/T≤‖z‖ := by
        have hh := (abs_le.mp hz).1
        linarith
      have hzr : R≤‖z‖ := by linarith
      apply (htail z hzr).trans
      apply (div_le_div_iff₀ (hR.trans_le hzr) hTp).mpr
      nlinarith
    have hh := setIntegral_difference_bound_shell f S (closedBall (0:ℂ) T) (radialShell T (A/T))
      hS measurableSet_closedBall (measurableSet_radialShell _ _) (radialShell_measure_lt_top _ _)
      hiS (hi T hTp) hs (2*C/T) (by positivity) hf
    rw [radialShell_real_volume T (A/T) hδ (by linarith)] at hh
    convert hh using 1 <;> field_simp <;> ring
  have hzero : Tendsto (fun T : ℝ => (8*Real.pi*C*A)/T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.const_mul (8*Real.pi*C*A) :
        Tendsto (fun T : ℝ => (8*Real.pi*C*A)*T⁻¹) atTop (𝓝 ((8*Real.pi*C*A)*0)))
  apply squeeze_zero_norm' _ hzero
  simpa only [Real.norm_eq_abs] using hbound
end EHP
end
-- ===== EHP.SampledTruncatedLimit =====
section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
set_option maxHeartbeats 800000 in
theorem sampled_target_truncation_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (k : ℕ) (hk : 0 < k) (ψ : ℝ) :
    sampledLineDeficit p k ψ<⊤ ∧
      Tendsto (fun T : ℝ => 2*(p.natDegree:ℝ)*T-
        (1/2:ℝ)*(∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree},
          ‖p.derivative.eval z/p.eval z‖*
            sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)))
        atTop (𝓝 (sampledLineDeficit p k ψ).toReal) := by
  let μ := volume.restrict (Icc (0:ℝ) Real.pi)
  let M := sampledProjectionDeficit p k ψ
  let D : ℝ → ℝ := fun θ => (M θ).toReal
  let A : ℝ → ℝ := fun θ => modelProjectionSlope p.natDegree
    (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))
  let J : ℝ → ℝ → ℝ := fun T θ =>
    projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ
  let G : ℝ → ℝ → ℝ := fun T θ => A θ*T-J T θ
  obtain ⟨C,R,hC,hR,hgood⟩ := sampled_projection_uniform_rate p hp hn hc k ψ
  have hgoodμ : ∀ᵐ θ : ℝ ∂μ, M θ<⊤ ∧ ∀ T : ℝ, R≤T → |G T θ-D θ|≤C/T :=
    hgood.filter_mono (ae_mono Measure.restrict_le_self)
  let B : ℝ := 2*(p.natDegree:ℝ)*R+C/R
  let K : ℝ := B+C/R
  have hM : Measurable M := measurable_sampledProjectionDeficit p k ψ
  have hD : Measurable D := hM.ennreal_toReal
  have hA : Continuous A := (continuous_modelProjectionSlope p.natDegree).comp (by fun_prop)
  have hAi : Integrable A μ := hA.continuousOn.integrableOn_Icc
  have hG (T : ℝ) : Measurable (G T) :=
    (hA.measurable.mul_const T).sub (measurable_sampled_truncated_projection p k ψ T)
  have hDnon (θ : ℝ) : 0≤D θ := ENNReal.toReal_nonneg
  have hDb : ∀ᵐ θ : ℝ ∂μ, D θ≤B := by
    filter_upwards [hgoodμ] with θ hθ
    have hb := hθ.2 R le_rfl
    have hs := mul_le_mul_of_nonneg_right
      (modelProjectionSlope_le p.natDegree hn (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))) hR.le
    have hj := projectionLength_nonneg (targetDiskLineSlice p (ψ-(k:ℝ)*θ) R) θ
    have hh := (abs_le.mp hb).1
    dsimp only [G,J,A] at hh
    dsimp only [B]
    linarith
  have hDi : Integrable D μ := (integrable_const B).mono' hD.aestronglyMeasurable (by
    filter_upwards [hDb] with θ hθ
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hDnon θ)] using hθ)
  have hMf : (∫⁻ θ, M θ ∂μ)<⊤ := by
    have hb : ∀ᵐ θ ∂μ, M θ≤ENNReal.ofReal B := by
      filter_upwards [hgoodμ,hDb] with θ hθ hb
      rw [← ENNReal.ofReal_toReal hθ.1.ne]
      exact ENNReal.ofReal_le_ofReal hb
    apply (lintegral_mono_ae hb).trans_lt
    rw [lintegral_const]
    finiteness
  have hGb (T : ℝ) (hT : R≤T) : ∀ᵐ θ ∂μ, ‖G T θ‖≤K := by
    filter_upwards [hgoodμ,hDb] with θ hθ hb
    have hrate := abs_le.mp (hθ.2 T hT)
    have hdiv := div_le_div_of_nonneg_left hC.le hR hT
    have hnon := hDnon θ
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    dsimp only [K]
    constructor <;> linarith
  have hGi (T : ℝ) (hT : R≤T) : Integrable (G T) μ :=
    (integrable_const K).mono' (hG T).aestronglyMeasurable (hGb T hT)
  have hzero : Tendsto (fun T : ℝ => C/T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.const_mul C : Tendsto (fun T : ℝ => C*T⁻¹) atTop (𝓝 (C*0)))
  have hlimθ : ∀ᵐ θ ∂μ, Tendsto (fun T : ℝ => G T θ) atTop (𝓝 (D θ)) := by
    filter_upwards [hgoodμ] with θ hθ
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun T => norm_nonneg (G T θ-D θ))) _ hzero
    filter_upwards [eventually_ge_atTop R] with T hT
    simpa only [Real.norm_eq_abs] using hθ.2 T hT
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => K)
    (Eventually.of_forall (fun T => (hG T).aestronglyMeasurable))
    (by filter_upwards [eventually_ge_atTop R] with T hT; exact hGb T hT)
    (integrable_const K : Integrable (fun _ : ℝ => K) μ) hlimθ
  have hDint : (∫ θ, D θ ∂μ)=(∫⁻ θ, M θ ∂μ).toReal :=
    integral_toReal hM.aemeasurable (hgoodμ.mono (fun _ h => h.1))
  have hval : (∫ θ, D θ ∂μ)/2=(sampledLineDeficit p k ψ).toReal := by
    rw [hDint]
    change (∫⁻ θ, M θ ∂μ).toReal/2=((2:ℝ≥0∞)⁻¹*(∫⁻ θ, M θ ∂μ)).toReal
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv]
    norm_num
    ring
  constructor
  · change (2:ℝ≥0∞)⁻¹*(∫⁻ θ, M θ ∂μ)<⊤
    exact ENNReal.mul_lt_top (by norm_num) hMf
  · have hh := hlim.div_const 2
    rw [hval] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop R] with T hT
    have hJi : Integrable (J T) μ := by
      convert (hAi.mul_const T).sub (hGi T hT) using 1
      ext θ
      simp only [Pi.sub_apply,Pi.mul_apply,G]
      ring
    change (∫ θ in Icc (0:ℝ) Real.pi, (A θ*T-J T θ))/2=_
    rw [integral_sub (hAi.mul_const T) hJi,integral_mul_const]
    change ((∫ θ in Icc (0:ℝ) Real.pi,
      modelProjectionSlope p.natDegree (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ)))*T-
        (∫ θ in Icc (0:ℝ) Real.pi,
          projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ))/2=_
    rw [integral_modelProjectionSlope_sampled p.natDegree k hn ψ,
      integral_sampled_truncated_projection p hn k hk ψ T]
    ring
end EHP
end
-- ===== EHP.SampledSourceDiskLimit =====
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem sampled_source_disk_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    Tendsto (fun T : ℝ => 2*(p.natDegree:ℝ)*T-
      (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)))
      atTop (𝓝 (sampledLineDeficit p k ψ).toReal) := by
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
    sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)
  have hD := (sampled_target_truncation_limit p hp (by omega) hc k hk ψ).2
  have hd := sampledSine_denominator_pos k hk
  have he := centered_cutoff_integral_limit p hp hn hc f
    (sampled_density_integrable p hp.ne_zero k hk ψ)
    (2*(p.natDegree:ℝ)/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))) 2
    (by positivity) (by norm_num)
    (sampled_density_unit_root_tail p hp (by omega) ξ hξ hunit k hk ψ)
  have h := hD.add (he.const_mul (1/2:ℝ))
  simp only [mul_zero,add_zero] at h
  convert h using 1
  funext T
  dsimp only [f]
  ring
end EHP
end

open EHP Polynomial MeasureTheory Filter Set Metric
open scoped ENNReal Topology
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1]
  intro m k hm hk q hq hd hc ξ hξ hunit ψ
  subst m
  simpa only [sampledSine, sampledLineDeficit, polynomialAngularCount, targetAngleCount, neg_mul] using
    sampled_source_disk_limit q hq hm hc ξ hξ hunit k hk ψ
