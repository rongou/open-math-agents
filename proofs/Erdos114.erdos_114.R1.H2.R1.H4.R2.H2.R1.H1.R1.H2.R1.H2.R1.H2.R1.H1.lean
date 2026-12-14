import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

noncomputable section
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
end EHP
end
section
open Polynomial
open MeasureTheory
namespace EHP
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
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).Finite ∧
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).ncard ≤
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
end EHP
end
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
section
open Polynomial
open scoped MeasureTheory
namespace EHP
theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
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
section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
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
section
open Polynomial
namespace EHP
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
    simp [hgv]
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
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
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
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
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
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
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
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter] at hmass
  exact hmass.symm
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
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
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
def realFiberCount (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)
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
theorem image_derivative_zero_null (f : ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ x ∈ S, HasDerivAt f 0 x) : volume (f '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  simp only [ContinuousLinearMap.det_toSpanSingleton]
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
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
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
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp
theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]
theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree
def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (centeredPolynomial p).Monic ∧
      (centeredPolynomial p).natDegree = p.natDegree ∧
      IsCentered (centeredPolynomial p) ∧
      length (centeredPolynomial p) = length p := by
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
    length_comp_translate p _⟩
  unfold IsCentered
  rw [← nextCoeff_of_natDegree_pos (by simpa [centeredPolynomial,
    natDegree_comp_translate] using hn)]
  rw [centeredPolynomial, nextCoeff_comp_translate p hp, centeringShift]
  field_simp
  ring
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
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
theorem reciprocalCoordinate_power (p : ℂ[X]) (hn : 0 < p.natDegree)
    (t : ℂ) (ht : t ≠ 0) :
    p.eval t⁻¹ = (reciprocalCoordinate p t)⁻¹ ^ p.natDegree := by
  rw [reciprocalCoordinate, inv_div, div_pow,
    Complex.cpow_nat_inv_pow _ hn.ne', ← reverse_eval_inverse p t ht]
  rw [div_eq_mul_inv, inv_pow]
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
section
open Polynomial Filter Metric
open scoped Topology
namespace EHP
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
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem map_real_isometry_restrict (e : ℝ → ℂ) (he : Isometry e) (S : Set ℝ) :
    Measure.map e (volume.restrict S) = (μH[1] : Measure ℂ).restrict (e '' S) := by
  ext A hA
  rw [Measure.map_apply he.continuous.measurable hA,
    Measure.restrict_apply (he.continuous.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real,
    ← he.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem isometry_unit_ray (u : ℂ) (hu : ‖u‖ = 1) :
    Isometry (fun r : ℝ => u * (r : ℂ)) := by
  apply isometry_iff_dist_eq.mpr
  intro r s
  simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
theorem length_image_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (a b : ℝ)
    (hinj : Set.InjOn f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (ha : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), AnalyticAt ℂ f z)
    (hd : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), deriv f z ≠ 0) :
    μH[1] ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) =
      ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  let e : ℝ → ℂ := fun r => u * (r : ℂ)
  have he : Isometry e := isometry_unit_ray u hu
  have hS : IsCompact (e '' Set.Icc a b) := isCompact_Icc.image he.continuous
  have hfinite : μH[1] (e '' Set.Icc a b) < ⊤ := by
    rw [he.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have h := hausdorffMeasure_image_eq_lintegral_deriv f (deriv f) _ hS hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map e (volume.restrict (Set.Icc a b))) =
        ∫⁻ r in Set.Icc a b, (‖deriv f (e r)‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm he.continuous.measurable
  rw [← map_real_isometry_restrict e he, hmap, Set.image_image] at h
  exact h
end EHP
end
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
theorem crofton_disjoint_union (S : ℕ → Set ℂ)
    (hS : ∀ i, MeasurableSet (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcount : ∀ i θ, AEMeasurable (curveIntersectionCount (S i) θ) volume)
    (houter : ∀ i, Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h))
    (hcrofton : ∀ i, (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S i) θ h) = 2 * μH[1] (S i)) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (⋃ i, S i) θ h) = 2 * μH[1] (⋃ i, S i) := by
  simp_rw [curveIntersectionCount_iUnion S hdis]
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, ∑' i, curveIntersectionCount (S i) θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h :=
    lintegral_tsum (fun i => hcount i θ)
  simp_rw [hinner]
  rw [lintegral_tsum (fun i => (houter i).aemeasurable)]
  simp_rw [hcrofton]
  rw [ENNReal.tsum_mul_left, measure_iUnion hdis hS]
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
theorem crofton_union_countable (S D : Set ℂ) (hD : D.Countable)
    (h : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S ∪ D) θ h) = 2 * μH[1] (S ∪ D) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  simp_rw [projection_integral_union_countable S D hD]
  have hnull := hD.measure_zero (μH[1] : Measure ℂ)
  have heq : μH[1] (S ∪ D) = μH[1] S :=
    le_antisymm ((measure_union_le S D).trans_eq (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [h, heq]
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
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
theorem crofton_of_countable_analytic_cover (S : Set ℂ) (hS : MeasurableSet S)
    (A : ℕ → AnalyticArc) (hcover : S ⊆ ⋃ i, (A i).trace) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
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
  have h := crofton_disjoint_union T hTm hdis (fun i => (hdata i).1)
    (fun i => (hdata i).2.1) (fun i => (hdata i).2.2)
  simpa only [heq] using h
end EHP
end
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
section
open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem tendsto_unit_ray_cobounded (u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => u * (r : ℂ)) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa [norm_mul, hu, Real.norm_eq_abs] using
    (show Tendsto (fun r : ℝ => ‖r‖) atTop atTop from tendsto_norm_atTop_atTop)
theorem ray_speed_error_isBigO (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [hC] with r hr
  calc
    ‖‖deriv f (u * (r : ℂ))‖ - 1‖ ≤ ‖deriv f (u * (r : ℂ)) - 1‖ := by
      simpa only [Real.norm_eq_abs, norm_one] using abs_norm_sub_norm_le (deriv f (u * (r : ℂ))) 1
    _ ≤ C * ‖((u * (r : ℂ))⁻¹)^2‖ := hr
    _ = C * ‖(r⁻¹)^2‖ := by simp [norm_pow, norm_inv, hu]
theorem ray_speed_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) atTop := by
  have hmeas : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) :=
    (((measurable_deriv f).comp
      (continuous_const.mul Complex.continuous_ofReal).measurable).norm).sub measurable_const
  have hcomparison : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow] using h
  exact (ray_speed_error_isBigO f hO u hu).integrableAtFilter
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcomparison
theorem ray_speed_correction_limit (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp (ray_speed_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint : IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) :=
    hR.mono_set (Set.Ici_subset_Ici.mpr ((le_max_left R 1).trans ha))
  exact ⟨hint, intervalIntegral_tendsto_integral_Ioi a
    (hint.mono_set Set.Ioi_subset_Ici_self) tendsto_id⟩
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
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
theorem inverse_line_length_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    μH[1] (inverseLineTruncation p b) = μH[1] (inverseLineTruncation p a) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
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
    have hcf : ContinuousAt (fun t : ℝ => f (u * (t : ℂ))) r :=
      (hanalytic _ (hbound u hu r hr)).continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hcf.continuousWithinAt
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hdis : AEDisjoint (μH[1] : Measure ℂ) (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    apply measure_mono_null (t := (fun u => f (u * (a : ℂ))) '' (U : Set ℂ))
    · rintro z ⟨hz, hze⟩
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hze
      obtain ⟨hu, hzeu⟩ := Set.mem_iUnion.mp hzu
      have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
      exact ⟨u, hu, (Set.mem_singleton_iff.mp he).symm⟩
    · exact (U.finite_toSet.image _).measure_zero _
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower,
    measure_union₀ hmeas.nullMeasurableSet hdis,
    measure_biUnion_finset hpair (fun u hu => (hcompact u hu).measurableSet)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply length_image_ray_segment f u (hunit u hu) a b
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)
  · rintro z ⟨r, hr, rfl⟩
    exact hderiv _ (hbound u hu r hr)
theorem inverse_line_real_length_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (μH[1] (inverseLineTruncation p b)).toReal = (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖ := by
  have heq := inverse_line_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower
  have hfinite := inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree)
  change μH[1] (inverseLineTruncation p b) < ⊤ at hfinite
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := ENNReal.add_lt_top.mp hfinite
  rw [heq, ENNReal.toReal_add hcore.ne hsum.ne,
    ENNReal.toReal_sum (fun u hu => (ENNReal.sum_lt_top.mp hsum u hu).ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hmeas : AEStronglyMeasurable (fun r : ℝ => deriv f (u * (r : ℂ)))
      (volume.restrict (Set.Icc a b)) :=
    ((measurable_deriv f).comp (continuous_const.mul Complex.continuous_ofReal).measurable).aestronglyMeasurable
  have hi := integral_norm_eq_lintegral_enorm hmeas
  have hi' : (∫ r in Set.Icc a b, ‖deriv f (u * (r : ℂ))‖) =
      (∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞)).toReal := by
    simpa only [enorm_eq_nnnorm] using hi
  rw [← hi', integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_line_renormalized_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    2 * p.natDegree * b - (μH[1] (inverseLineTruncation p b)).toReal =
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunorm : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunorm, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hd.norm.continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
        (∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) - (b - a) := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum : (∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
      (∑ u ∈ U, ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) -
        (2 * p.natDegree : ℝ) * (b - a) := by
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib]
    simp [hcard, nsmul_eq_mul]
    ring
  rw [inverse_line_real_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring
theorem exists_centered_line_deficit_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd0 : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO'.trans_tendsto (by simpa using hi.pow 2)
  have hd1 : Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using hd0.add (tendsto_const_nhds (x := (1 : ℂ)))
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hd1.eventually_ne one_ne_zero)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlimit⟩ := ray_speed_correction_limit f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlimit a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop (max R₀ R₁))).exists
  have hRa : R₀ ≤ a := (le_max_left _ _).trans ha.2
  have hR'a : R₁ ≤ a := (le_max_right _ _).trans ha.2
  have hap : 0 < a := hR₀.trans_le hRa
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact hRa.trans hw
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (hRa.trans hw)).1
  have hdera : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0 := fun w hw => hR₁ (hR'a.trans hw)
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (hRa.trans hw)).2
  let D : ℝ := 2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1)
  have hlimit : Tendsto (fun b : ℝ =>
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) atTop (𝓝 D) :=
    tendsto_const_nhds.sub (tendsto_finsetSum U (fun u hu => (ha.1 u hu).2))
  refine ⟨D, hlimit.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_renormalized_identity p hn f a b hap hab hinja hana hdera hpowa).symm
theorem inverse_line_length_comp_translate (p : ℂ[X]) (c : ℂ) (R : ℝ) :
    μH[1] (inverseLineTruncation (p.comp (X + C c)) R) =
      μH[1] (inverseLineTruncation p R) := by
  have heq : inverseLineTruncation (p.comp (X + C c)) R =
      (fun z : ℂ => z + c) ⁻¹' inverseLineTruncation p R := by
    ext z
    simp [inverseLineTruncation, natDegree_comp_translate, eval_comp]
  have hi : Isometry (fun z : ℂ => z + c) := isometry_add_right c
  have hs : Function.Surjective (fun z : ℂ => z + c) := add_right_surjective c
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem exists_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨D, hD⟩ := exists_centered_line_deficit_limit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨D, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hD
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
theorem crofton_polynomial_real_subset (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount G θ h) = 2 * μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [he, curveIntersectionCount]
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
    apply crofton_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have h := crofton_union_countable G (S ∩ C) hD hgood
  simpa only [heq] using h
end EHP
end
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
theorem ae_polynomial_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_intersection_bound p hp hn] with θ hθ
  intro h
  obtain ⟨hfinite, hcard⟩ := hθ h
  rw [polynomial_intersection_count_eq, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _
theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr < 0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  linarith
theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp
end EHP
end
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
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_sub (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z - w) = normalProjection θ z - normalProjection θ w := by
  simp [normalProjection, mul_sub, Complex.sub_im]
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
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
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
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def projectionLength (S : Set ℂ) (θ : ℝ) : ℝ :=
  (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal
theorem projectionLength_nonneg (S : Set ℂ) (θ : ℝ) : 0 ≤ projectionLength S θ :=
  ENNReal.toReal_nonneg
theorem polynomial_projectionLength_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) (θ : ℝ) :
    projectionLength S θ ≤ (μH[1] S).toReal :=
  ENNReal.toReal_mono hfinite.ne ((polynomial_projection_properties p hn S hS hreal).2 θ)
theorem polynomial_projectionLength_integrable (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) :
    IntegrableOn (projectionLength S) (Set.Icc (0 : ℝ) Real.pi) := by
  apply integrable_toReal_of_lintegral_ne_top
    (polynomial_projection_properties p hn S hS hreal).1.aemeasurable
  rw [crofton_polynomial_real_subset p hn S hS hreal]
  exact ENNReal.mul_ne_top (by norm_num) hfinite.ne
theorem integral_polynomial_projectionLength (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, projectionLength S θ) = 2 * (μH[1] S).toReal := by
  have hdata := polynomial_projection_properties p hn S hS hreal
  unfold projectionLength
  rw [integral_toReal hdata.1.aemeasurable
    (Filter.Eventually.of_forall (fun θ => (hdata.2 θ).trans_lt hfinite)),
    crofton_polynomial_real_subset p hn S hS hreal, ENNReal.toReal_mul]
  norm_num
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
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
def modelProjectionSlope (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), |normalProjection θ u|
theorem modelProjectionSlope_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ modelProjectionSlope n θ :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)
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
      exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, Set.mem_Ici.mpr hr.le, rfl⟩⟩)
end EHP
end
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
theorem ae_root_directions_nondegenerate (n : ℕ) (hn : 0 < n) :
    ∀ᵐ θ : ℝ, ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0 := by
  apply (eventually_all_finset _).mpr
  intro u hu
  have hn2 : 0 < 2 * n := by omega
  have hunit : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hunz : u ≠ 0 := by intro hz; simp [hz] at hunit
  rw [ae_iff]
  simpa using (countable_zero_projection_directions u hunz).measure_zero volume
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
        have hrs : s = r := hmono.injOn (Set.mem_Ici.mpr hs.le) (Set.mem_Ici.mpr hr.le) (by rw [hps, hpr])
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
      have hi := hmono (show a ∈ Set.Ici a from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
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
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem modelProjectionSlope_integrable (n : ℕ) :
    IntegrableOn (modelProjectionSlope n) (Set.Icc (0 : ℝ) Real.pi) := by
  apply integrable_finsetSum
  intro u hu
  have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
    unfold normalProjection
    fun_prop
  exact hc.continuousOn.integrableOn_Icc
theorem integral_renormalized_projection (p : ℂ[X]) (hn : 0 < p.natDegree) (R : ℝ) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi,
      (modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ)) =
      2 * (2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal) := by
  have hm : MeasurableSet (inverseLineTruncation p R) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hr : ∀ z ∈ inverseLineTruncation p R, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p R z).mp hz).1
  have hf : μH[1] (inverseLineTruncation p R) < ⊤ :=
    inverse_line_segment_length_lt_top p hn _ _
  rw [integral_sub ((modelProjectionSlope_integrable p.natDegree).mul_const R)
    (polynomial_projectionLength_integrable p hn _ hm hr hf),
    integral_mul_const, integral_modelProjectionSlope p.natDegree hn,
    integral_polynomial_projectionLength p hn _ hm hr hf]
  ring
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
theorem renormalized_projection_uniform_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (han : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (hg : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a))
    (he : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a)) :
    |modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ| ≤
      2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hterm (u : ℂ) (hu : u ∈ U) :
      |∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)| ≤ ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
    apply interval_integral_bound_by_tail a b hab (he u hu) (hg u hu)
    intro r hr
    apply projected_speed_error_bound
    exact Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hm : MeasurableSet (inverseLineTruncation p a) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hr : ∀ z ∈ inverseLineTruncation p a, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p a z).mp hz).1
  have hcore := polynomial_projectionLength_bound p hn _ hm hr
    (inverse_line_segment_length_lt_top p hn _ _) θ
  have hlead : |modelProjectionSlope p.natDegree θ * a| ≤ 2 * p.natDegree * a := by
    rw [abs_of_nonneg (mul_nonneg (modelProjectionSlope_nonneg _ _) ha.le)]
    exact mul_le_mul_of_nonneg_right (modelProjectionSlope_le _ hn θ) ha.le
  rw [inverse_line_projection_renormalized_identity p hn f a b θ ha hab hinj han hpower]
  calc
    _ ≤ |modelProjectionSlope p.natDegree θ * a| +
        |projectionLength (inverseLineTruncation p a) θ| +
        |∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
        ∑ u ∈ U, ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
      apply add_le_add
      · rw [abs_of_nonneg (projectionLength_nonneg _ _)]
        exact add_le_add hlead hcore
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem renormalized_projection_integrable (p : ℂ[X]) (hn : 0 < p.natDegree) (R : ℝ) :
    IntegrableOn (fun θ : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) (Set.Icc (0 : ℝ) Real.pi) := by
  apply ((modelProjectionSlope_integrable p.natDegree).mul_const R).sub
  apply polynomial_projectionLength_integrable p hn
  · exact p.continuous.measurable
      ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  · intro z hz
    exact ((mem_inverseLineTruncation p R z).mp hz).1
  · exact inverse_line_segment_length_lt_top p hn _ _
theorem exists_centered_projection_uniform_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ θ : ℝ,
      |modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ| ≤ C := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a) ∧
      ∀ θ : ℝ, IntegrableOn
        (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlim a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0 < a := hR₀.trans_le ha.2
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  refine ⟨2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
    ∑ u ∈ U, ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖, ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  intro θ
  exact renormalized_projection_uniform_bound p hn f a b θ hap hab hinja hana hpowa
    (fun u hu => (ha.1 u hu).1) (fun u hu => (ha.1 u hu).2 θ)
theorem centered_deficit_is_angular_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, IntegrableOn D (Set.Icc (0 : ℝ) Real.pi) ∧
      (∀ θ : ℝ, Tendsto
        (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
          projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) ∧
      Tendsto (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (inverseLineTruncation p R)).toReal) atTop
        (𝓝 ((∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2)) := by
  obtain ⟨D, hD⟩ := exists_centered_projection_deficit_limits p hp hn hcenter
  obtain ⟨C, hC⟩ := exists_centered_projection_uniform_bound p hp hn hcenter
  let μ := volume.restrict (Set.Icc (0 : ℝ) Real.pi)
  let G : ℝ → ℝ → ℝ := fun R θ => modelProjectionSlope p.natDegree θ * R -
    projectionLength (inverseLineTruncation p R) θ
  have hG (R : ℝ) : AEStronglyMeasurable (G R) μ :=
    (renormalized_projection_integrable p hn R).aestronglyMeasurable
  have hDae : ∀ᵐ θ ∂μ, Tendsto (fun R : ℝ => G R θ) atTop (𝓝 (D θ)) :=
    Filter.Eventually.of_forall hD
  have hDm : AEStronglyMeasurable D μ := aestronglyMeasurable_of_tendsto_ae atTop hG hDae
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ᵐ θ ∂μ, ‖G R θ‖ ≤ C := by
    filter_upwards [hC] with R hR
    exact Filter.Eventually.of_forall (fun θ => by simpa only [Real.norm_eq_abs] using hR θ)
  have hCD (θ : ℝ) : ‖D θ‖ ≤ C := by
    apply le_of_tendsto (hD θ).norm
    filter_upwards [hC] with R hR
    simpa only [Real.norm_eq_abs] using hR θ
  have hconst : Integrable (fun _ : ℝ => C) μ := integrable_const C
  have hDi : Integrable D μ := hconst.mono' hDm (Filter.Eventually.of_forall hCD)
  have hlim : Tendsto (fun R : ℝ => ∫ θ, G R θ ∂μ) atTop (𝓝 (∫ θ, D θ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Filter.Eventually.of_forall hG) hbound hconst hDae
  refine ⟨D, hDi, hD, ?_⟩
  have hl := hlim.div_const 2
  apply hl.congr'
  apply Filter.Eventually.of_forall
  intro R
  change (∫ θ in Set.Icc (0 : ℝ) Real.pi,
    (modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ)) / 2 = _
  rw [integral_renormalized_projection p hn R]
  ring
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem centered_projection_deficit_spec_ae (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (D : ℝ → ℝ)
    (hD : ∀ θ : ℝ, Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) :
    ∀ᵐ θ : ℝ, 0 ≤ D θ ∧ ENNReal.ofReal (D θ) =
      ∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  filter_upwards [ae_polynomial_intersection_bound p hp hn,
    ae_root_directions_nondegenerate p.natDegree hn] with θ hcount hθ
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
  have hnonneg : 0 ≤ D θ := by
    apply le_of_tendsto_of_tendsto herror (hD θ)
    filter_upwards [hbound] with b hb
    exact sub_le_sub_left hb.1 _
  refine ⟨hnonneg, ?_⟩
  have hrealend : Tendsto (fun b : ℝ =>
      (∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) atTop (𝓝 (D θ)) := by
    have ht := (hD θ).sub herror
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
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def lineDeficit (p : ℂ[X]) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (inverseLineTruncation p R)).toReal)
theorem tendsto_lineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (inverseLineTruncation p R)).toReal) atTop (𝓝 (lineDeficit p)) :=
  tendsto_nhds_limUnder (exists_line_deficit_limit p hp hn)
theorem centered_lineDeficit_crofton (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ENNReal.ofReal (2 * lineDeficit p) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) -
          curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  obtain ⟨D, hDi, hD, hlim⟩ := centered_deficit_is_angular_limit p hp hn hcenter
  have hspec := centered_projection_deficit_spec_ae p hp hn hcenter D hD
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) Real.pi)] D :=
    ae_restrict_of_ae (hspec.mono (fun _ h => h.1))
  have hid : lineDeficit p = (∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2 :=
    tendsto_nhds_unique (tendsto_lineDeficit p hp hn) hlim
  rw [hid, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [ofReal_integral_eq_lintegral_ofReal hDi hnonneg]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae (hspec.mono (fun _ h => h.2))
theorem lineDeficit_comp_translate (p : ℂ[X]) (c : ℂ) :
    lineDeficit (p.comp (X + C c)) = lineDeficit p := by
  simp only [lineDeficit, natDegree_comp_translate, inverse_line_length_comp_translate]
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]
theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]
theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring
theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit
end EHP
end
section
open Polynomial
namespace EHP
theorem centered_cubic_derivative_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) :
    derivative^[p.natDegree - 3] p =
      (Cubic.mk (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) 0
        (((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2))
        (((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3))).toPoly := by
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hdeg : (derivative^[p.natDegree - 3] p).natDegree ≤ 3 := by
    have hh := natDegree_iterate_derivative p (p.natDegree - 3)
    omega
  have h3 : 3 + (p.natDegree - 3) = p.natDegree := by omega
  have h2 : 2 + (p.natDegree - 3) = p.natDegree - 1 := by omega
  have h1 : 1 + (p.natDegree - 3) = p.natDegree - 2 := by omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j
    · simp [coeff_iterate_derivative, nsmul_eq_mul]
    · simp [coeff_iterate_derivative, h1, nsmul_eq_mul]
    · simp [coeff_iterate_derivative, h2, hc]
    · simp [coeff_iterate_derivative, h3, hp.coeff_natDegree, nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Cubic.coeff_eq_zero (by omega)]
theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]
theorem imaginaryPart_translated_cubic (E J K : ℂ) (h : ℝ) :
    imaginaryPart (C E * (X + C ((h : ℂ) * Complex.I)) ^ 3 +
      C J * (X + C ((h : ℂ) * Complex.I)) + C K) =
    (Cubic.mk E.im (3 * h * E.re) (J.im - 3 * h ^ 2 * E.im)
      (K.im + h * J.re - h ^ 3 * E.re)).toPoly := by
  apply Polynomial.funext
  intro x
  rw [imaginaryPart_eval]
  simp only [Cubic.toPoly, eval_add, eval_mul, eval_C, eval_X, eval_one,
    pow_succ, pow_zero, mul_one, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  ring
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem two_le_missing_of_count_bound (n : ℕ) (hn : 2 ≤ n) (N : ℝ≥0∞)
    (hN : N ≤ (n - 2 : ℕ)) : (2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) - N := by
  apply ENNReal.le_sub_of_add_le_left (ne_of_lt (hN.trans_lt (ENNReal.natCast_lt_top _)))
  calc
    N + 2 ≤ ((n - 2 : ℕ) : ℝ≥0∞) + 2 := add_le_add hN le_rfl
    _ = (n : ℝ≥0∞) := by exact_mod_cast Nat.sub_add_cancel hn
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def cubicSliceTest (E J : ℂ) (c h : ℝ) : ℝ :=
  (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
    h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 +
      4 * h ^ 2 * ((E * star J).re - h ^ 2))
theorem cubicSliceTest_discriminant (E J : ℂ) (c h : ℝ) (hE : ‖E‖ = 1) :
    (Cubic.mk E.im (3 * h * E.re) (J.im - 3 * h ^ 2 * E.im)
      (c + h * J.re - h ^ 3 * E.re)).discr = -27 * cubicSliceTest E J c h := by
  have hu : E.re ^ 2 + E.im ^ 2 = 1 := by
    have hh := Complex.sq_norm E
    rw [hE, Complex.normSq_apply] at hh
    nlinarith
  rw [cubic_slice_discriminant_identity E.re E.im J.re J.im c h hu]
  simp only [cubicSliceTest, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]
  ring
end EHP
end
section
namespace EHP
namespace ComplexDyadicInterval
end ComplexDyadicInterval
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_add (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z + w) = normalProjection θ z + normalProjection θ w := by
  simp [normalProjection, mul_add]
theorem curveIntersectionCount_preimage_translate (S : Set ℂ) (c : ℂ) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => z + c) ⁻¹' S) θ h =
      curveIntersectionCount S θ (h + normalProjection θ c) := by
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = h + normalProjection θ c} =
      (fun z : ℂ => z + c) ''
        {z : ℂ | z + c ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨z - c, ⟨by simpa using hz, ?_⟩, by simp⟩
      rw [normalProjection_sub, hh]
      ring
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_add, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | z + c ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (add_left_injective c).encard_image]
theorem missing_intersections_comp_translate (p : ℂ[X]) (c : ℂ) (θ : ℝ) :
    (∫⁻ h : ℝ, ((p.comp (X + C c)).natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | ((p.comp (X + C c)).eval z).im = 0} θ h) =
    ∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  have hset : {z : ℂ | ((p.comp (X + C c)).eval z).im = 0} =
      (fun z : ℂ => z + c) ⁻¹' {z : ℂ | (p.eval z).im = 0} := by
    ext z
    simp
  simp only [natDegree_comp_translate, hset, curveIntersectionCount_preimage_translate]
  exact lintegral_add_right_eq_self (μ := volume)
    (fun h : ℝ => (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) (normalProjection θ c)
theorem lineDeficit_crofton (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ENNReal.ofReal (2 * lineDeficit p) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) -
          curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  have hh := centered_lineDeficit_crofton (centeredPolynomial p) hm (by simpa [hdeg] using hn) hc
  simpa only [centeredPolynomial, lineDeficit_comp_translate, missing_intersections_comp_translate] using hh
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem periodic_setLIntegral (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0 < T)
    (hf : Function.Periodic f T) (a b : ℝ) :
    (∫⁻ x in Set.Icc a (a + T), f x) = ∫⁻ x in Set.Icc b (b + T), f x := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have H := IsAddFundamentalDomain.setLIntegral_eq
    (isAddFundamentalDomain_Ioc hT a) (isAddFundamentalDomain_Ioc hT b)
    f hf.map_vadd_zmultiples
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using H
theorem periodic_lintegral_comp_add (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0 < T)
    (hf : Function.Periodic f T) (a : ℝ) :
    (∫⁻ x in Set.Icc (0 : ℝ) T, f (x + a)) = ∫⁻ x in Set.Icc (0 : ℝ) T, f x := by
  have hm (x : ℝ) : x + a ∈ Set.Icc a (a + T) ↔ x ∈ Set.Icc (0 : ℝ) T := by
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  calc
    (∫⁻ x in Set.Icc (0 : ℝ) T, f (x + a)) =
        ∫⁻ x : ℝ, (Set.Icc a (a + T)).indicator f (x + a) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply, hm]
    _ = ∫⁻ x : ℝ, (Set.Icc a (a + T)).indicator f x :=
      lintegral_add_right_eq_self (μ := volume) _ a
    _ = ∫⁻ x in Set.Icc a (a + T), f x := lintegral_indicator measurableSet_Icc _
    _ = ∫⁻ x in Set.Icc (0 : ℝ) T, f x := by
      simpa only [zero_add] using periodic_setLIntegral f T hT hf a 0
theorem normalProjection_add_pi (θ : ℝ) (z : ℂ) :
    normalProjection (θ + Real.pi) z = -normalProjection θ z := by
  unfold normalProjection
  have he : -((θ + Real.pi : ℝ) : ℂ) * Complex.I =
      -(θ : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp
theorem curveIntersectionCount_add_pi (S : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount S (θ + Real.pi) h = curveIntersectionCount S θ (-h) := by
  unfold curveIntersectionCount
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq, normalProjection_add_pi, neg_eq_iff_eq_neg]
theorem missing_intersections_periodic (S : Set ℂ) (n : ℕ) :
    Function.Periodic (fun θ : ℝ => ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h) Real.pi := by
  intro θ
  simp only [curveIntersectionCount_add_pi]
  exact lintegral_neg_eq_self (μ := volume)
    (fun h : ℝ => (n : ℝ≥0∞) - curveIntersectionCount S θ h)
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
theorem missing_intersections_rotation (S : Set ℂ) (n : ℕ) (α : ℝ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' S) θ h) =
    ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  simp only [curveIntersectionCount_preimage_rotation]
  exact periodic_lintegral_comp_add _ Real.pi Real.pi_pos (missing_intersections_periodic S n) α
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u * (t : ℂ)))
def affineLineDeficit (p : ℂ[X]) (w₀ u : ℂ) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (affineLineTruncation p w₀ u R)).toReal)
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
theorem affine_line_normalization_data (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ (q : ℂ[X]) (α : ℝ), q.Monic ∧ q.natDegree = p.natDegree ∧
      {z : ℂ | (q.eval z).im = 0} =
        (fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' affineRealInverse p w₀ u ∧
      lineDeficit q = affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  have hvexp : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
    simpa only [hvnorm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I v
  let q : ℂ[X] := C u⁻¹ * ((p - C w₀).comp (C v * X))
  have hdeg : q.natDegree = p.natDegree := by
    simp [q, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C]
  have hmon : q.Monic := by
    have hl : (p - C w₀).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hp.leadingCoeff, leadingCoeff_C_mul_X,
      natDegree_sub_C, one_mul, hv, inv_mul_cancel₀ hu0]
  have hqeval (z : ℂ) : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
  refine ⟨q, v.arg, hmon, hdeg, ?_, ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, affineRealInverse, hvexp,
      affine_real_membership _ _ _ hu0, hqeval]
  · have heq (R : ℝ) : inverseLineTruncation q R =
        (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
      ext z
      change q.eval z ∈ Complex.ofReal '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
      rw [hdeg]
      change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
        ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
      constructor
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [he, hqeval, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
        ring
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [hqeval, ← he]
        simp [inv_mul_cancel₀ hu0, ← mul_assoc]
    have hi : Isometry (fun z : ℂ => v * z) := by
      apply isometry_iff_dist_eq.mpr
      intro z w
      simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
    have hs : Function.Surjective (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
    have hlen (R : ℝ) : μH[1] (inverseLineTruncation q R) =
        μH[1] (affineLineTruncation p w₀ u R) := by
      rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
      simp [hs.range_eq]
    simp only [lineDeficit, affineLineDeficit, hdeg, hlen]
theorem affineLineDeficit_crofton (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ENNReal.ofReal (2 * affineLineDeficit p w₀ u) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) - curveIntersectionCount (affineRealInverse p w₀ u) θ h := by
  obtain ⟨q, α, hq, hdeg, hset, hD⟩ := affine_line_normalization_data p hp hn w₀ u hu
  have H := lineDeficit_crofton q hq (by simpa [hdeg] using hn)
  simpa only [hD, hdeg, hset, missing_intersections_rotation] using H
end EHP
end
section
open Polynomial
namespace EHP
def quarticG (ζ : ℂ) : ℂ[X] :=
  X ^ 4 - C ((4 / 3 : ℂ) * ζ) * X ^ 3 - C 2 * X ^ 2 + C (4 * ζ) * X
end EHP
end
section
open Polynomial
namespace EHP
def quarticCentered (ζ : ℂ) : ℂ[X] :=
  (quarticG ζ).comp (X + C (ζ / 3)) - C ((quarticG ζ).eval (-1))
theorem quarticCentered_expansion (ζ : ℂ) :
    quarticCentered ζ = X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 +
      C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) := by
  apply Polynomial.funext
  intro z
  simp only [quarticCentered, quarticG, eval_comp, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, eval_X]
  ring
theorem quarticCentered_normalization (ζ : ℂ) :
    (quarticCentered ζ).Monic ∧ (quarticCentered ζ).natDegree = 4 ∧
      IsCentered (quarticCentered ζ) := by
  have hlow : (C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 +
      C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).degree < 4 := by
    apply (degree_add_le _ _).trans_lt
    apply max_lt_iff.mpr
    constructor
    · apply (degree_add_le _ _).trans_lt
      apply max_lt_iff.mpr
      constructor
      · exact (degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
      · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have he : quarticCentered ζ = X ^ 4 +
      (C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)) := by
    rw [quarticCentered_expansion]
    ring
  have hm : (quarticCentered ζ).Monic := by
    rw [he]
    exact (monic_X_pow 4).add_of_left (by simpa using hlow)
  have hd : (quarticCentered ζ).natDegree = 4 := by
    rw [he, natDegree_add_eq_left_of_degree_lt (by simpa using hlow), natDegree_X_pow]
  refine ⟨hm, hd, ?_⟩
  unfold IsCentered
  rw [hd, quarticCentered_expansion]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num
theorem quarticCentered_coefficients (ζ : ℂ) :
    3 * (quarticCentered ζ).coeff 2 / (Nat.choose 4 2 : ℂ) = -1 - ζ ^ 2 / 3 ∧
      (quarticCentered ζ).coeff 1 / (Nat.choose 4 3 : ℂ) = 2 * ζ / 3 - 2 * ζ ^ 3 / 27 := by
  rw [quarticCentered_expansion]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num [Nat.choose]
  constructor <;> ring
end EHP
end
section
namespace EHP
theorem quartic_unit_inverse (ζ : ℂ) (hζ : ζ ≠ 0) :
    ‖ζ / (‖ζ‖ : ℂ)‖ = 1 ∧
      (ζ / (‖ζ‖ : ℂ))⁻¹ = (‖ζ‖⁻¹ : ℝ) * star ζ := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  constructor
  · simp [norm_div, Complex.norm_real, abs_of_nonneg (norm_nonneg ζ), hn]
  · have H : ζ / (‖ζ‖ : ℂ) * ((‖ζ‖⁻¹ : ℝ) * star ζ) = 1 := by
      rw [Complex.ofReal_inv, div_eq_mul_inv]
      calc
        ζ * (‖ζ‖ : ℂ)⁻¹ * ((‖ζ‖ : ℂ)⁻¹ * star ζ) =
            (ζ * star ζ) / (‖ζ‖ : ℂ) ^ 2 := by ring
        _ = 1 := by
          rw [Complex.star_def, Complex.mul_conj']
          exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn))
    exact inv_eq_of_mul_eq_one_right H
end EHP
end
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
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def affineLinePolynomial (p : ℂ[X]) (w₀ u : ℂ) : ℂ[X] := C u⁻¹ * (p - C w₀)
theorem affineLinePolynomial_natDegree (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    (affineLinePolynomial p w₀ u).natDegree = p.natDegree := by
  simp [affineLinePolynomial, natDegree_C_mul (inv_ne_zero hu), natDegree_sub_C]
theorem affineLinePolynomial_real_inverse (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    {z : ℂ | ((affineLinePolynomial p w₀ u).eval z).im = 0} = affineRealInverse p w₀ u := by
  ext z
  simp only [affineLinePolynomial, eval_mul, eval_C, eval_sub, Set.mem_ofPred_eq,
    affineRealInverse, Set.mem_preimage, affine_real_membership _ _ _ hu]
theorem affineLineDeficit_ge_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1) (B : ℝ → ℝ → ℝ≥0∞)
    (hB : ∀ᵐ θ : ℝ, ∀ h : ℝ, 2 * B θ h ≤ (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount (affineRealInverse p w₀ u) θ h) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤
      ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hh : (2 : ℝ≥0∞) * (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤
      ENNReal.ofReal (2 * affineLineDeficit p w₀ u) := by
    rw [affineLineDeficit_crofton p hp hn w₀ u hu]
    rw [← lintegral_const_mul' _ _ htwo]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hB] with θ hθ
    rw [← lintegral_const_mul' _ _ htwo]
    exact lintegral_mono hθ
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have hcancel := mul_le_mul_of_nonneg_left hh (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) htwo,
    one_mul] using hcancel
theorem realSlice_general_cubic_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ)
    (L : ℝ) (E J K : ℂ)
    (hder : derivative^[k] p = C (L : ℂ) * (C E * X ^ 3 + C J * X + C K)) :
    derivative^[k] (realSlice p u h) =
      C L * (Cubic.mk (u ^ k * E * u ^ 3).im (3 * h * (u ^ k * E * u ^ 3).re)
        ((u ^ k * J * u).im - 3 * h ^ 2 * (u ^ k * E * u ^ 3).im)
        ((u ^ k * K).im + h * (u ^ k * J * u).re -
          h ^ 3 * (u ^ k * E * u ^ 3).re)).toPoly := by
  rw [realSlice_iterated_derivative, hder]
  have heq : C (u ^ k) * (C (L : ℂ) * (C E * X ^ 3 + C J * X + C K)).comp
      (C u * X + C (u * (h : ℂ) * Complex.I)) =
      C (L : ℂ) * (C (u ^ k * E * u ^ 3) * (X + C ((h : ℂ) * Complex.I)) ^ 3 +
        C (u ^ k * J * u) * (X + C ((h : ℂ) * Complex.I)) + C (u ^ k * K)) := by
    simp only [mul_comp, add_comp, pow_comp, C_comp, X_comp, C_mul, C_pow]
    ring
  rw [heq, imaginaryPart_C_ofReal_mul, imaginaryPart_translated_cubic]
theorem intersection_bound_of_general_cubicSliceTest (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree) (L : ℝ) (E J K : ℂ) (hL : L ≠ 0) (hE : ‖E‖ = 1)
    (hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (C E * X ^ 3 + C J * X + C K))
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hpos : 0 < cubicSliceTest
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * E *
        Complex.exp ((θ : ℂ) * Complex.I) ^ 3)
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * J *
        Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * K).im h) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let e := u ^ (p.natDegree - 3) * E * u ^ 3
  let j := u ^ (p.natDegree - 3) * J * u
  let c := (u ^ (p.natDegree - 3) * K).im
  let P : Cubic ℝ := ⟨e.im, 3 * h * e.re, j.im - 3 * h ^ 2 * e.im,
    c + h * j.re - h ^ 3 * e.re⟩
  have he : ‖e‖ = 1 := by simp [e, u, norm_pow, Complex.norm_exp_ofReal_mul_I, hE]
  have hd : P.discr < 0 := by
    rw [show P.discr = -27 * cubicSliceTest e j c h from cubicSliceTest_discriminant e j c h he]
    exact mul_neg_of_neg_of_pos (by norm_num) hpos
  have hR := real_root_count_le_iterated_derivative (realSlice p u h) (p.natDegree - 3)
  have hpoly : derivative^[p.natDegree - 3] (realSlice p u h) = C L * P.toPoly :=
    realSlice_general_cubic_derivative p u h (p.natDegree - 3) L E J K hder
  rw [hpoly, roots_C_mul _ hL] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  have hcard : (realSlice p u h).roots.toFinset.card ≤ p.natDegree - 2 := by omega
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast hcard
theorem affineLineDeficit_ge_expanded_cubic_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 4 ≤ p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (L : ℝ) (A B : ℂ) (hL : L ≠ 0)
    (hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B)) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicSliceTest
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * u⁻¹ *
          Complex.exp ((θ : ℂ) * Complex.I) ^ 3)
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * (u⁻¹ * A) *
          Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) ^ (p.natDegree - 3) * (u⁻¹ * B)).im h
      then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  classical
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hdeg := affineLinePolynomial_natDegree p w₀ u hu0
  have hnorm : ‖u⁻¹‖ = 1 := by simp [hu]
  have hd : derivative^[(affineLinePolynomial p w₀ u).natDegree - 3]
      (affineLinePolynomial p w₀ u) =
        C (L : ℂ) * (C u⁻¹ * X ^ 3 + C (u⁻¹ * A) * X + C (u⁻¹ * B)) := by
    rw [hdeg, affineLinePolynomial, iterate_derivative_C_mul, iterate_derivative_sub,
      iterate_derivative_C (by omega : 0 < p.natDegree - 3), sub_zero, hder]
    simp only [C_mul]
    ring
  apply affineLineDeficit_ge_intersection_bound p hp (by omega) w₀ u hu
  filter_upwards [ae_realSlice_ne_zero_general (affineLinePolynomial p w₀ u) (by omega)] with θ hθ
  intro h
  split_ifs with hh
  · simp only [mul_one]
    apply two_le_missing_of_count_bound p.natDegree (by omega)
    have H := intersection_bound_of_general_cubicSliceTest (affineLinePolynomial p w₀ u)
      θ h (by omega) L u⁻¹ (u⁻¹ * A) (u⁻¹ * B) hL hnorm hd (hθ h)
      (by simpa only [hdeg] using hh)
    simpa only [hdeg, affineLinePolynomial_real_inverse p w₀ u hu0] using H
  · simp
end EHP
end
section
open Polynomial MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
theorem cubic_derivative_factorials (n : ℕ) (hn : 3 ≤ n) :
    3 * n.descFactorial (n - 3) = n.choose 2 * (n - 2).descFactorial (n - 3) ∧
    n.descFactorial (n - 3) = n.choose 3 * (n - 3).descFactorial (n - 3) := by
  have hL := Nat.factorial_mul_descFactorial (show n - 3 ≤ n by omega)
  have hd₂ := Nat.factorial_mul_descFactorial (show n - 3 ≤ n - 2 by omega)
  have hk : n - (n - 3) = 3 := by omega
  have hk₂ : n - 2 - (n - 3) = 1 := by omega
  rw [hk] at hL
  rw [hk₂] at hd₂
  norm_num at hL hd₂
  have hchoose₂ := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ n by omega)
  have hchoose₃ := Nat.choose_mul_factorial_mul_factorial hn
  rw [← hd₂] at hchoose₂
  norm_num at hchoose₂ hchoose₃
  constructor
  · nlinarith
  · rw [Nat.descFactorial_self]
    nlinarith
theorem centered_cubic_derivative_choose (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) :
    derivative^[p.natDegree - 3] p =
      C (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
        (X ^ 3 + C (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)) * X +
          C (p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ))) := by
  have H := cubic_derivative_factorials p.natDegree hn
  have htwo : (p.natDegree.choose 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hthree : (p.natDegree.choose 3 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hA : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
      (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)) =
      ((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2) := by
    have hrel : (3 : ℂ) * p.natDegree.descFactorial (p.natDegree - 3) =
        (p.natDegree.choose 2 : ℂ) * (p.natDegree - 2).descFactorial (p.natDegree - 3) := by
      exact_mod_cast H.1
    calc
      ((p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
        (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ))) =
        ((3 : ℂ) * p.natDegree.descFactorial (p.natDegree - 3) * p.coeff (p.natDegree - 2)) /
          (p.natDegree.choose 2 : ℂ) := by ring
      _ = _ := by rw [hrel]; field_simp
  have hB : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
      (p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)) =
      ((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3) := by
    have hrel : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) =
        (p.natDegree.choose 3 : ℂ) * (p.natDegree - 3).descFactorial (p.natDegree - 3) := by
      exact_mod_cast H.2
    rw [hrel]
    field_simp
  rw [centered_cubic_derivative_coefficients p hp hn hc]
  simp only [Cubic.toPoly, C_0, zero_mul, add_zero]
  rw [mul_add, mul_add, ← mul_assoc (C (p.natDegree.descFactorial (p.natDegree - 3) : ℂ)),
    ← C_mul, ← C_mul, hA, hB]
def cubicLineTest (p : ℂ[X]) (u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  cubicSliceTest (u⁻¹ * v ^ p.natDegree) (u⁻¹ * A * v ^ (p.natDegree - 2))
    (u⁻¹ * B * v ^ (p.natDegree - 3)).im h
theorem cubic_line_area_bound (p : ℂ[X]) (hp : p.Monic) (hn : 4 ≤ p.natDegree)
    (hc : IsCentered p) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicLineTest p u θ h then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  classical
  let L : ℝ := p.natDegree.descFactorial (p.natDegree - 3)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  have hL : L ≠ 0 := by
    dsimp [L]
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B) := by
    simpa only [L, A, B, Complex.ofReal_natCast] using
      centered_cubic_derivative_choose p hp (by omega) hc
  have HE (v : ℂ) : v ^ (p.natDegree - 3) * u⁻¹ * v ^ 3 = u⁻¹ * v ^ p.natDegree := by
    rw [show p.natDegree = (p.natDegree - 3) + 3 from by omega]
    simp only [Nat.add_sub_cancel, pow_add]
    ring
  have HJ (v : ℂ) : v ^ (p.natDegree - 3) * (u⁻¹ * A) * v = u⁻¹ * A * v ^ (p.natDegree - 2) := by
    rw [show p.natDegree - 2 = (p.natDegree - 3) + 1 from by omega, pow_succ]
    ring
  have HB (v : ℂ) : v ^ (p.natDegree - 3) * (u⁻¹ * B) = u⁻¹ * B * v ^ (p.natDegree - 3) := by ring
  have H := affineLineDeficit_ge_expanded_cubic_area p hp hn w₀ u hu L A B hL hder
  convert H using 1
  apply lintegral_congr
  intro θ
  apply lintegral_congr
  intro h
  simp only [HE, HJ, HB, cubicLineTest, A, B]
  rfl
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def cubicCoordinateTest (n : ℕ) (A B u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  cubicSliceTest (u⁻¹ * v ^ n) (u⁻¹ * A * v ^ (n - 2))
    (u⁻¹ * B * v ^ (n - 3)).im h
end EHP
end

end

open Polynomial MeasureTheory Filter in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
  intro ζ w₀ hζ0
  have hu := (EHP.quartic_unit_inverse ζ hζ0).1
  obtain ⟨hm, hd, hc⟩ := EHP.quarticCentered_normalization ζ
  obtain ⟨hA, hB⟩ := EHP.quarticCentered_coefficients ζ
  have H' := EHP.cubic_line_area_bound (EHP.quarticCentered ζ) hm (by rw [hd]) hc w₀ _ hu
  have heq (θ h : ℝ) : EHP.cubicLineTest (EHP.quarticCentered ζ) (ζ / (‖ζ‖ : ℂ)) θ h =
      EHP.cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3) (2 * ζ / 3 - 2 * ζ ^ 3 / 27)
        (ζ / (‖ζ‖ : ℂ)) θ h := by
    dsimp only [EHP.cubicLineTest, EHP.cubicCoordinateTest]
    rw [hd]
    norm_num only [Nat.reduceSub]
    rw [hA, hB]
  simp_rw [heq] at H'
  have hdef : EHP.affineLineDeficit (EHP.quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ)) =
      limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
            C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)).eval ⁻¹'
          ((fun x : ℝ => w₀ + ζ / (‖ζ‖ : ℂ) * (x : ℂ)) '' Set.Icc (-(R ^ 4)) (R ^ 4)))).toReal) := by
    unfold EHP.affineLineDeficit EHP.affineLineTruncation
    rw [hd]
    congr 1
    funext R
    rw [EHP.quarticCentered_expansion]
    congr 1
    norm_num
  rw [hdef] at H'
  exact H'
