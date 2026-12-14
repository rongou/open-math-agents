import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos114.erdos_114.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 (directions with a negative deficit are close to conjugate critical values).

This ports Zhang's Lean development `EHP` (arXiv:2611.12830, written for Lean 4.35.0) to Lean 4.33.1
and the pinned Mathlib. Only the declarations in the dependency closure of the cited theorems are
kept, in the import order of `EHP`, with comments removed. The cited theorem is
`exists_exceptional_direction_support`: away from the conjugates of the critical values of F 0,
the normalized polynomial is compared with the model by the uniform comparison outside poles.
A negative deficit N(r, ξ) means that the normalized length exceeds the finite model length.
The final theorem `OMA.solution` restates the result with Mathlib notions only.
-/
noncomputable section
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def model (n : ℕ) : ℂ[X] := X ^ n - 1
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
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
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)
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
theorem regular_fiber_nodup (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : (p - C w).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra h
  have hmult : 1 < (p - C w).rootMultiplicity z := by omega
  obtain ⟨hz, hdz⟩ := (one_lt_rootMultiplicity_iff_isRoot (fiber_polynomial_ne_zero p hn w)).mp hmult
  apply hw
  refine ⟨z, ?_, ?_⟩
  · simpa [IsCriticalPoint, IsRoot] using hdz
  · simpa [IsRoot, sub_eq_zero] using hz
theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)
theorem regular_fiber_ncard (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : {z : ℂ | p.eval z = w}.ncard = p.natDegree := by
  classical
  have hset : {z : ℂ | p.eval z = w} = ↑(p - C w).roots.toFinset := by
    ext z
    simp [mem_roots (fiber_polynomial_ne_zero p hn w), IsRoot, sub_eq_zero]
  rw [hset, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (regular_fiber_nodup p hn w hw),
    ← (IsAlgClosed.splits (p - C w)).natDegree_eq_card_roots, natDegree_sub_C]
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
theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
  simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h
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
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p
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
    all_goals first | rfl | simp [hgv]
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
theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)
theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]
theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ Complex.slitPlane := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'
theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    μH[1] ((radialArm m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image Complex.continuous_ofReal
  · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.normSq_eq_norm_sq (z ^ m)
  have hcircle := Complex.normSq_eq_norm_sq (z ^ m + 1)
  rw [hz] at hcircle
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      rw [radialBase_real m Complex.I r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-Complex.I) r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm
theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hS
theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m Complex.I (Or.inl rfl))
    (radialArm_image_finite m (-Complex.I) (Or.inr rfl))
  have hroots : Set.Finite {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩
theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; exact hm),
      natDegree_X_pow]
    exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
    rwa [← lemniscate_eq_preimage_sphere] at h
theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm
theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h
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
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹
section Branches
variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)
def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)
theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw
theorem inverseBranch_injOn (i : I) : Set.InjOn (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq
theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv
theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    simpa only [Set.mem_preimage, eval_inverseBranch p e i w (hS hw)] using hw
theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm
theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm
end Branches
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (Set.inter_subset_right.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (Set.inter_subset_right.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono Set.inter_subset_right)
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)
end EHP
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))
theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply Set.Subset.antisymm _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)
theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change Set.Finite {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w
theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv
theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    Filter.inter_mem (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono Set.inter_subset_right).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono Set.inter_subset_left)
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null Set.inter_subset_left ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV
theorem inverse_length_compact_inter (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤)
    (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ K)) =
      ∫⁻ w in A ∩ K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ A)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K A hA,
    withDensity_apply _ hA, Measure.restrict_restrict hA] using h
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
open Polynomial
namespace EHP
theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]
theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩
theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a
theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j (by omega)
    rw [he]
    exact continuous_const
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]
theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]
theorem continuous_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => scaledCoefficients n s a) := by
  apply continuous_pi
  intro j
  exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem scaledCoefficients_centered (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : IsCentered (monicFromCoefficients n a)) :
    IsCentered (monicFromCoefficients n (scaledCoefficients n s a)) := by
  rw [monicFromCoefficients_centered n hn] at hc ⊢
  simp [scaledCoefficients, hc]
theorem monicFromCoefficients_scaled (n : ℕ) (s : ℝ) (hs : s ≠ 0)
    (a : Fin n → ℂ) :
    monicFromCoefficients n (scaledCoefficients n s a) =
      C ((s : ℂ) ^ n) * (monicFromCoefficients n a).comp (C (s : ℂ)⁻¹ * X) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hj : j < n
  · rw [monicFromCoefficients_coeff_low n (scaledCoefficients n s a) ⟨j, hj⟩,
      monicFromCoefficients_coeff_low n a ⟨j, hj⟩]
    simp only [scaledCoefficients, pow_sub₀ _ hsc hj.le, inv_pow]
    ring
  · rw [monicFromCoefficients_coeff_high n _ j (by omega),
      monicFromCoefficients_coeff_high n _ j (by omega)]
    split_ifs with h
    · subst j
      simp [inv_pow, pow_ne_zero n hsc]
    · simp
theorem scaledCoefficients_critical_bound (n : ℕ) (s : ℝ) (hs : 0 < s)
    (a : Fin n → ℂ) (M : ℝ)
    (hM : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ζ →
      ‖(monicFromCoefficients n (scaledCoefficients n s a)).eval ζ‖ ≤ s ^ n * M := by
  intro ζ hζ
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [IsCriticalPoint, monicFromCoefficients_scaled n s hs.ne',
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
  have hcrit : IsCriticalPoint (monicFromCoefficients n a) ((s : ℂ)⁻¹ * ζ) := by
    simpa [IsCriticalPoint, hsc] using hζ
  rw [monicFromCoefficients_scaled n s hs.ne', eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hM _ hcrit) (pow_nonneg hs.le n)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
theorem normalize_affine_line (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      ∀ R : ℝ, μH[1] (inverseLineTruncation q R) = μH[1] (affineLineTruncation p w₀ u R) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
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
  refine ⟨q, hmon, hdeg, ?_⟩
  intro R
  have heq : inverseLineTruncation q R =
      (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
    ext z
    change q.eval z ∈ Complex.ofReal '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
    rw [hdeg]
    change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
      ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
    have hqeval : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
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
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem exists_affine_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 D) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨D, hD⟩ := exists_line_deficit_limit q hq (by simpa [hdeg] using hn)
  exact ⟨D, by simpa only [hdeg, heq] using hD⟩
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
      exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, Set.mem_Ici.mpr (le_of_lt hr), rfl⟩⟩)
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
        have hrs : s = r := hmono.injOn (Set.mem_Ici.mpr (le_of_lt hs)) (Set.mem_Ici.mpr (le_of_lt hr)) (by rw [hps, hpr])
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
      have hi := hmono (show a ∈ Set.Ici a from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hr)) hr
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
theorem centered_projection_deficit_nonneg_ae (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (D : ℝ → ℝ)
    (hD : ∀ θ : ℝ, Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) :
    ∀ᵐ θ : ℝ, 0 ≤ D θ :=
  (centered_projection_deficit_spec_ae p hp hn hcenter D hD).mono (fun _ h => h.1)
theorem exists_centered_nonnegative_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 d) := by
  obtain ⟨D, hDi, hD, hlim⟩ := centered_deficit_is_angular_limit p hp hn hcenter
  refine ⟨(∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2, ?_, hlim⟩
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg_of_ae
  exact ae_restrict_of_ae (centered_projection_deficit_nonneg_ae p hp hn hcenter D hD)
theorem exists_nonnegative_line_deficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 d) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨d, hd, hlim⟩ := exists_centered_nonnegative_line_deficit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨d, hd, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hlim
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_nonnegative_affine_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 d) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨d, hd, hlim⟩ := exists_nonnegative_line_deficit q hq (by simpa [hdeg] using hn)
  exact ⟨d, hd, by simpa only [hdeg, heq] using hlim⟩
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
theorem tendsto_affineLineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop
        (𝓝 (affineLineDeficit p w₀ u)) :=
  tendsto_nhds_limUnder (exists_affine_line_deficit_limit p hp hn w₀ u hu)
theorem affineLineDeficit_nonneg (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) : 0 ≤ affineLineDeficit p w₀ u := by
  obtain ⟨D, hD, hlim⟩ := exists_nonnegative_affine_line_deficit p hp hn w₀ u hu
  rwa [tendsto_nhds_unique (tendsto_affineLineDeficit p hp hn w₀ u hu) hlim]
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
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def realPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.re (by simp)⟩
@[simp] theorem realPart_coeff (p : ℂ[X]) (j : ℕ) :
    (realPart p).coeff j = (p.coeff j).re := rfl
theorem realPart_natDegree_le (p : ℂ[X]) : (realPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]
theorem realPart_eval (p : ℂ[X]) (x : ℝ) :
    (realPart p).eval x = (p.eval (x : ℂ)).re := by
  rw [eval_eq_sum_range' ((realPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [realPart_coeff, Complex.re_sum, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
def circleSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  let q := p.comp (C u * X + C (u * (h : ℂ) * Complex.I))
  realPart q ^ 2 + imaginaryPart q ^ 2 - 1
theorem circleSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (circleSlice p u h).eval x =
      ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 - 1 := by
  simp only [circleSlice, eval_sub, eval_add, eval_pow, eval_one, realPart_eval, imaginaryPart_eval]
  have H := Complex.normSq_eq_norm_sq
    ((p.comp (C u * X + C (u * (h : ℂ) * Complex.I))).eval (x : ℂ))
  simp only [Complex.normSq_apply] at H
  have he : (p.comp (C u * X + C (u * (h : ℂ) * Complex.I))).eval (x : ℂ) =
      p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  rw [he] at H ⊢
  nlinarith
theorem circleSlice_degree_and_top_coeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (circleSlice p u h).natDegree ≤ 2 * p.natDegree ∧
      (circleSlice p u h).coeff (2 * p.natDegree) = 1 := by
  let q := p.comp (C u * X + C (u * (h : ℂ) * Complex.I))
  have hq : q.natDegree ≤ p.natDegree := by
    refine natDegree_comp_le.trans ?_
    have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 := natDegree_linear_le
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.natDegree hl
  have hre : (realPart q).natDegree ≤ p.natDegree := (realPart_natDegree_le q).trans hq
  have him : (imaginaryPart q).natDegree ≤ p.natDegree := (imaginaryPart_natDegree_le q).trans hq
  have hu0 : u ≠ 0 := by intro he; simp only [he, norm_zero, zero_ne_one] at hu
  have htop : q.coeff p.natDegree = u ^ p.natDegree := by
    have H := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
      (by rw [natDegree_linear (b := u * (h : ℂ) * Complex.I) hu0]; decide)
    simpa only [natDegree_linear (b := u * (h : ℂ) * Complex.I) hu0, Nat.mul_one,
      hp.leadingCoeff, leadingCoeff_linear hu0, one_mul] using H
  constructor
  · change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).natDegree ≤ 2 * p.natDegree
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le <;> apply natDegree_pow_le.trans <;> omega
    · simp
  · change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).coeff _ = 1
    rw [coeff_sub, coeff_add, coeff_pow_of_natDegree_le hre,
      coeff_pow_of_natDegree_le him, realPart_coeff, imaginaryPart_coeff, htop,
      coeff_one, if_neg (by omega), sub_zero]
    have H := Complex.normSq_eq_norm_sq (u ^ p.natDegree)
    rw [norm_pow, hu, one_pow, one_pow] at H
    simpa only [Complex.normSq_apply, ← pow_two] using H
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem coeff_comp_eq_sum_of_degree_le (p q : ℂ[X]) (d j : ℕ) (hp : p.natDegree ≤ d) :
    (p.comp q).coeff j = ∑ i ∈ Finset.range (d + 1), p.coeff i * (q ^ i).coeff j := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (hp.trans_lt (Nat.lt_succ_self d))]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
theorem tendsto_coeff_comp_fixed (P : ℕ → ℂ[X]) (p q : ℂ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (j : ℕ) :
    Tendsto (fun k => ((P k).comp q).coeff j) atTop (𝓝 ((p.comp q).coeff j)) := by
  simp_rw [coeff_comp_eq_sum_of_degree_le _ q d j (hP _),
    coeff_comp_eq_sum_of_degree_le p q d j hp]
  exact tendsto_finsetSum _ (fun i _ => (hc i).mul tendsto_const_nhds)
theorem tendsto_circleSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (circleSlice (P k) u h).coeff j) atTop
      (𝓝 ((circleSlice p u h).coeff j)) := by
  let q := C u * X + C (u * (h : ℂ) * Complex.I)
  have hr (i : ℕ) := Complex.continuous_re.tendsto ((p.comp q).coeff i) |>.comp
    (tendsto_coeff_comp_fixed P p q d hP hp hc i)
  have hi (i : ℕ) := Complex.continuous_im.tendsto ((p.comp q).coeff i) |>.comp
    (tendsto_coeff_comp_fixed P p q d hP hp hc i)
  simp only [circleSlice, pow_two, coeff_sub, coeff_add, coeff_mul,
    realPart_coeff, imaginaryPart_coeff]
  apply Filter.Tendsto.sub _ tendsto_const_nhds
  apply Filter.Tendsto.add
  · exact tendsto_finsetSum _ (fun k _ => (hr k.1).mul (hr k.2))
  · exact tendsto_finsetSum _ (fun k _ => (hi k.1).mul (hi k.2))
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_regular_analytic_real_arc_in (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) (hz : (f z).im = 0)
    (V : Set ℂ) (hV : IsOpen V) (hzV : z ∈ V) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w : ℂ | w ∈ U ∧ (f w).im = 0} ⊆ A.trace ∧ A.trace ⊆ V ∧
      ∀ t ∈ Icc A.left A.right, f (A.map (t : ℂ)) = t := by
  let H := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := H.toOpenPartialHomeomorph f
  have he : (e : ℂ → ℂ) = f := rfl
  have hzs : z ∈ e.source := H.mem_toOpenPartialHomeomorph_source
  have hzt : f z ∈ e.target := H.image_mem_toOpenPartialHomeomorph_target
  have hga : AnalyticAt ℂ e.symm (f z) := hf.analyticAt_localInverse hd
  have hgd : deriv e.symm (f z) ≠ 0 := by
    have h : HasDerivAt e.symm (deriv f z)⁻¹ (f z) :=
      (hf.hasStrictDerivAt.to_localInverse hd).hasDerivAt
    rw [h.deriv]
    exact inv_ne_zero hd
  have hzback : e.symm (f z) = z := by simpa only [he] using e.left_inv hzs
  have hback : e.symm ⁻¹' V ∈ 𝓝 (f z) :=
    hga.continuousAt.preimage_mem_nhds (by rw [hzback]; exact hV.mem_nhds hzV)
  have hnhds : (e.target ∩ {w | AnalyticAt ℂ e.symm w} ∩
      {w | deriv e.symm w ≠ 0}) ∩ e.symm ⁻¹' V ∈ 𝓝 (f z) :=
    inter_mem (inter_mem (inter_mem (e.open_target.mem_nhds hzt) hga.eventually_analyticAt)
      (hga.deriv.continuousAt.eventually_ne hgd)) hback
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  have hzreal : (((f z).re : ℝ) : ℂ) = f z :=
    Complex.ext (by simp) (by simpa using hz.symm)
  let a := (f z).re - r
  let b := (f z).re + r
  have hinterval : Complex.ofReal '' Icc a b ⊆
      (e.target ∩ {w | AnalyticAt ℂ e.symm w} ∩ {w | deriv e.symm w ≠ 0}) ∩
        e.symm ⁻¹' V := by
    rintro w ⟨t, ht, rfl⟩
    apply hball
    change dist (t : ℂ) (f z) ≤ r
    rw [← hzreal]
    simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2]
  let A : AnalyticArc := {
    map := e.symm
    left := a
    right := b
    injective := e.symm.injOn.mono (fun w hw => (hinterval hw).1.1.1)
    analytic := fun w hw => (hinterval hw).1.1.2
    derivative_ne_zero := fun w hw => (hinterval hw).1.2
  }
  have hN : e.source ∩ f ⁻¹' ball (f z) r ∈ 𝓝 z :=
    inter_mem (e.open_source.mem_nhds hzs)
      (hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))
  obtain ⟨U, hUN, hU, hzU⟩ := _root_.mem_nhds_iff.mp hN
  refine ⟨A, U, hU, hzU, ?_, ?_, ?_⟩
  rotate_left
  · rintro w ⟨t, ht, rfl⟩
    exact (hinterval ⟨t, ht, rfl⟩).2
  · intro t ht
    exact e.right_inv (hinterval ⟨t, ht, rfl⟩).1.1.1
  intro w hw
  have hwN := hUN hw.1
  have hwreal : (((f w).re : ℝ) : ℂ) = f w :=
    Complex.ext (by simp) (by simpa using hw.2.symm)
  have hdist : dist (f w) (f z) = |(f w).re - (f z).re| := by
    calc
      dist (f w) (f z) =
          dist (((f w).re : ℝ) : ℂ) (((f z).re : ℝ) : ℂ) :=
        congrArg₂ dist hwreal.symm hzreal.symm
      _ = _ := by simp [dist_eq_norm, ← Complex.ofReal_sub]
  have hwr : |(f w).re - (f z).re| < r := by
    simpa only [mem_preimage, mem_ball, hdist] using hwN.2
  refine ⟨(f w).re, ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp hwr).1]
  · linarith [(abs_lt.mp hwr).2]
  · change e.symm (((f w).re : ℝ) : ℂ) = w
    rw [hwreal]
    simpa only [he] using e.left_inv hwN.1
theorem exists_regular_analytic_real_arc (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) (hz : (f z).im = 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w : ℂ | w ∈ U ∧ (f w).im = 0} ⊆ A.trace := by
  obtain ⟨A, U, hU, hzU, hcover, _, _⟩ :=
    exists_regular_analytic_real_arc_in f z hf hd hz univ isOpen_univ (mem_univ z)
  exact ⟨A, U, hU, hzU, hcover⟩
end EHP
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
namespace EHP
theorem exists_regular_inverse_circle_arc (p : ℂ[X]) (z : ℂ)
    (hz : z ∈ lemniscate p) (hd : p.derivative.eval z ≠ 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      U ∩ lemniscate p ⊆ A.trace := by
  have hpz : p.eval z ≠ 0 := by
    intro he
    have H : ‖p.eval z‖ = 1 := hz
    simp only [he, norm_zero, zero_ne_one] at H
  let f : ℂ → ℂ := fun w => I * log (p.eval w / p.eval z)
  have hslit : p.eval z / p.eval z ∈ slitPlane := by simp [hpz, slitPlane]
  have hfa : AnalyticAt ℂ f z :=
    analyticAt_const.mul (((AnalyticOnNhd.eval_polynomial p) z (mem_univ _)).div_const.clog hslit)
  have hfd : deriv f z ≠ 0 := by
    have H := (((p.hasDerivAt z).div_const (p.eval z)).clog hslit).const_mul I
    have he : deriv f z = I * (p.derivative.eval z / p.eval z) := by
      simpa only [div_self hpz, div_one] using H.deriv
    rw [he]
    exact mul_ne_zero I_ne_zero (div_ne_zero hd hpz)
  have hreal (w : ℂ) (hw : w ∈ lemniscate p) : (f w).im = 0 := by
    have hw1 : ‖p.eval w‖ = 1 := hw
    have hz1 : ‖p.eval z‖ = 1 := hz
    simp only [f, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      log_re, norm_div, hw1, hz1, div_one, Real.log_one]
  obtain ⟨A, U, hU, hzU, hsub⟩ := exists_regular_analytic_real_arc f z hfa hfd (hreal z hz)
  exact ⟨A, U, hU, hzU, fun w hw => hsub ⟨hw.1, hreal w hw.2⟩⟩
end EHP
end
section
open Polynomial Complex
namespace EHP
theorem derivative_imaginaryPart (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, mul_im]
theorem normalProjection_zero_of_log_tangency (θ : ℝ) (a b : ℂ)
    (hab : a * b = 1) (ha : (a * exp ((θ : ℂ) * I)).im = 0) :
    normalProjection θ b = 0 := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at hab
  have hb : b = a⁻¹ := by apply (mul_left_cancel₀ ha0); rw [hab, mul_inv_cancel₀ ha0]
  have he : exp (-(θ : ℂ) * I) = (exp ((θ : ℂ) * I))⁻¹ := by
    rw [neg_mul, exp_neg]
  rw [normalProjection, hb, he, ← mul_inv_rev, inv_im, ha]
  simp
end EHP
end
section
open Polynomial MeasureTheory Set Metric Filter Complex
open scoped Topology ENNReal
namespace EHP
theorem AnalyticArc.projection_tangent_values_null (A : AnalyticArc) (θ : ℝ)
    (a : ℂ → ℂ)
    (ha : ∀ t ∈ Ioo A.left A.right, a (A.map t) * deriv A.map t = 1) :
    volume (normalProjection θ '' {z | z ∈ A.trace ∧
      (a z * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
  let T := {t : ℝ | t ∈ Ioo A.left A.right ∧ normalProjection θ (deriv A.map t) = 0}
  let g : ℝ → ℝ := fun t => normalProjection θ (A.map t)
  have hnull : volume (g '' T) = 0 := by
    apply image_derivative_zero_null g T
    intro t ht
    have htcc : t ∈ Icc A.left A.right := ⟨ht.1.1.le, ht.1.2.le⟩
    have H := hasStrictDerivAt_im_comp_ofReal
      ((A.analytic (t : ℂ) ⟨t, htcc, rfl⟩).hasStrictDerivAt.const_mul
        (exp (-(θ : ℂ) * I)))
    change HasStrictDerivAt g (normalProjection θ (deriv A.map t)) t at H
    simpa only [ht.2] using H.hasDerivAt
  let E : Set ℝ := {g A.left, g A.right}
  have hE : volume E = 0 := (Set.toFinite E).countable.measure_zero volume
  apply measure_mono_null (t := E ∪ g '' T) ?_
    (measure_union_null hE hnull)
  rintro h ⟨z, ⟨hz, htan⟩, rfl⟩
  obtain ⟨t, ht, rfl⟩ := hz
  by_cases hl : t = A.left
  · exact Or.inl (by simp [E, g, hl, AnalyticArc.param])
  by_cases hr : t = A.right
  · exact Or.inl (by simp [E, g, hr, AnalyticArc.param])
  have hti : t ∈ Ioo A.left A.right := ⟨lt_of_le_of_ne ht.1 (Ne.symm hl),
    lt_of_le_of_ne ht.2 hr⟩
  exact Or.inr ⟨t, ⟨hti, normalProjection_zero_of_log_tangency θ _ _ (ha t hti) htan⟩, rfl⟩
end EHP
end
section
open Polynomial MeasureTheory Set Metric Filter Complex
open scoped Topology ENNReal
namespace EHP
theorem exists_regular_line_tangent_arc (p : ℂ[X]) (z : ℂ)
    (hz : (p.eval z).im = 0) (hd : p.derivative.eval z ≠ 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right, p.derivative.eval (A.map t) * deriv A.map t = 1 := by
  obtain ⟨A, U, hU, hzU, hcover, _, hidentity⟩ :=
    exists_regular_analytic_real_arc_in p.eval z
      (AnalyticOnNhd.eval_polynomial p z (mem_univ _))
      (by simpa only [p.hasDerivAt z |>.deriv] using hd) hz univ isOpen_univ (mem_univ z)
  refine ⟨A, U, hU, hzU, hcover, ?_⟩
  intro t ht
  have htcc : t ∈ Icc A.left A.right := ⟨ht.1.le, ht.2.le⟩
  have H := ((p.hasDerivAt _).comp (t : ℂ)
    (A.analytic (t : ℂ) ⟨t, htcc, rfl⟩).hasStrictDerivAt.hasDerivAt).comp_ofReal
  have heq : (fun s : ℝ => p.eval (A.map (s : ℂ))) =ᶠ[𝓝 t] (fun s : ℝ => (s : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hidentity s ⟨hs.1.le, hs.2.le⟩
  exact (H.congr_of_eventuallyEq heq.symm).unique Complex.ofRealCLM.hasDerivAt
theorem line_tangent_offsets_null (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    volume (normalProjection θ '' {z | (p.eval z).im = 0 ∧
      (p.derivative.eval z * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := {z : ℂ | (p.eval z).im = 0} \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hnullC : volume (normalProjection θ '' C) = 0 :=
    (hC.image _).countable.measure_zero volume
  rcases G.eq_empty_or_nonempty with he | hne
  · apply measure_mono_null (t := normalProjection θ '' C) ?_ hnullC
    rintro h ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    by_contra hnot
    have H : z ∈ G := ⟨hz.1, hnot⟩
    simp only [he, mem_empty_iff_false] at H
  let : Nonempty G := hne.to_subtype
  have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
      {w | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right, p.derivative.eval (A.map t) * deriv A.map t = 1 := by
    apply exists_regular_line_tangent_arc p z.1 z.2.1
    intro hz
    exact z.2.2 ⟨z.1, hz, rfl⟩
  choose A U hU hzU hcover htan using hloc
  have hGcover : G ⊆ ⋃ z : G, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
    U hU hGcover
  let S : ℕ → Set ℝ := fun j => normalProjection θ ''
    {z | z ∈ (A (v j)).trace ∧ (p.derivative.eval z * exp ((θ : ℂ) * I)).im = 0}
  have hSj (j : ℕ) : volume (S j) = 0 :=
    (A (v j)).projection_tangent_values_null θ p.derivative.eval (htan (v j))
  apply measure_mono_null (t := normalProjection θ '' C ∪ ⋃ j, S j) ?_
    (measure_union_null hnullC (measure_iUnion_null hSj))
  rintro h ⟨z, hz, rfl⟩
  by_cases hzC : z ∈ C
  · exact Or.inl ⟨z, hzC, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hv (show z ∈ G from ⟨hz.1, hzC⟩))
  exact Or.inr (mem_iUnion.mpr ⟨j, ⟨z, ⟨hcover (v j) ⟨hj, hz.1⟩, hz.2⟩, rfl⟩⟩)
theorem realSlice_derivative_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).derivative.eval x =
      (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).im := by
  rw [realSlice, derivative_imaginaryPart, imaginaryPart_eval]
  simp only [derivative_comp, derivative_add, derivative_mul, derivative_C,
    derivative_X, zero_mul, mul_one, add_zero, eval_mul, eval_comp, eval_add, eval_C, eval_X,
    zero_add]
  rw [show u * (x : ℂ) + u * (h : ℂ) * I = u * ((x : ℂ) + (h : ℂ) * I) by ring]
  rw [mul_comm]
theorem ae_realSlice_simple_real_roots (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (realSlice p (exp ((θ : ℂ) * I)) h).eval x = 0 →
      (realSlice p (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (line_tangent_offsets_null p hn θ)] with h hh
  intro x hx hd
  rw [realSlice_eval] at hx
  rw [realSlice_derivative_eval] at hd
  exact hh ⟨exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I), ⟨hx, hd⟩,
    normalProjection_rotated_line θ h x⟩
end EHP
end
section
open Polynomial Filter Set
open scoped Topology
namespace EHP
theorem tendsto_real_eval_of_coeff_tendsto (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (x : ℕ → ℝ) (a : ℝ) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (x k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (x k) =
      ∑ j ∈ Finset.range (d + 1), (P k).coeff j * x k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self d)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self d))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hx.pow j)
theorem derivative_zero_of_colliding_real_roots (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (x y : ℕ → ℝ) (a : ℝ)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a))
    (hzero : ∀ k, (P k).eval (x k) = 0 ∧ (P k).eval (y k) = 0)
    (hne : ∀ k, x k ≠ y k) : p.derivative.eval a = 0 := by
  have hex (k : ℕ) : ∃ c ∈ Ioo (min (x k) (y k)) (max (x k) (y k)),
      (P k).derivative.eval c = 0 := by
    have hlt : min (x k) (y k) < max (x k) (y k) := min_lt_max.mpr (hne k)
    have he : (P k).eval (min (x k) (y k)) = (P k).eval (max (x k) (y k)) := by
      rcases le_total (x k) (y k) with h | h
      · rw [min_eq_left h, max_eq_right h, (hzero k).1, (hzero k).2]
      · rw [min_eq_right h, max_eq_left h, (hzero k).1, (hzero k).2]
    exact exists_hasDerivAt_eq_zero hlt (P k).continuous.continuousOn he
      (fun c _ => (P k).hasDerivAt c)
  choose c hcint hczero using hex
  have hcconv : Tendsto c atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hx.min hy) (by simpa using hx.max hy)
      (fun k => (hcint k).1.le) (fun k => (hcint k).2.le)
  have hdP (k : ℕ) : (P k).derivative.natDegree ≤ d :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP k))
  have hdp : p.derivative.natDegree ≤ d :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hp)
  have hcoeff (j : ℕ) : Tendsto (fun k => (P k).derivative.coeff j) atTop
      (𝓝 (p.derivative.coeff j)) := by
    simp only [coeff_derivative]
    exact (hc (j + 1)).mul tendsto_const_nhds
  have H := tendsto_real_eval_of_coeff_tendsto (fun k => (P k).derivative)
    p.derivative d hdP hdp hcoeff c a hcconv
  exact tendsto_nhds_unique H (by simpa only [hczero] using
    (tendsto_const_nhds (x := (0 : ℝ))))
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology
namespace EHP
theorem eventually_real_root_count_le (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ k x, (P k).eval x = 0 → |x| ≤ B)
    (hsimple : ∀ x, p.eval x = 0 → p.derivative.eval x ≠ 0) :
    ∀ᶠ k in atTop, (P k).roots.toFinset.card ≤ p.roots.toFinset.card := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, p.roots.toFinset.card < (P k).roots.toFinset.card := by
    simpa only [Filter.Frequently, not_lt] using hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  let m := p.roots.toFinset.card + 1
  have hex (k : ℕ) : ∃ f : Fin m ↪ ℝ, Set.range f ⊆ (P (φ k)).roots.toFinset := by
    apply Function.Embedding.exists_of_card_le_finset
    simp only [Fintype.card_fin]
    exact hbad k
  choose f hf using hex
  have hzero (k : ℕ) (i : Fin m) : (P (φ k)).eval (f k i) = 0 :=
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp (hf k ⟨i, rfl⟩))
  have hmem (k : ℕ) : (fun i : Fin m => f k i) ∈ closedBall 0 B := by
    rw [mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    simpa only [Real.norm_eq_abs] using hbound (φ k) (f k i) (hzero k i)
  obtain ⟨v, hv, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) B).tendsto_subseq hmem
  have hlimi (i : Fin m) : Tendsto (fun k => f (ψ k) i) atTop (𝓝 (v i)) :=
    (continuous_apply i).tendsto v |>.comp hlim
  have hcoeff (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
      (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
  have hvroot (i : Fin m) : p.eval (v i) = 0 := by
    have H := tendsto_real_eval_of_coeff_tendsto (fun k => P (φ (ψ k))) p d
      (fun k => hP _) hp hcoeff (fun k => f (ψ k) i) (v i) (hlimi i)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hcoll := derivative_zero_of_colliding_real_roots
      (fun k => P (φ (ψ k))) p d (fun k => hP _) hp hcoeff
      (fun k => f (ψ k) i) (fun k => f (ψ k) j) (v i)
      (hlimi i) (by simpa only [hij] using hlimi j)
      (fun k => ⟨hzero (ψ k) i, hzero (ψ k) j⟩)
      (fun k he => hne ((f (ψ k)).injective he))
    exact hsimple (v i) (hvroot i) hcoll
  let g : Fin m → {x // x ∈ p.roots.toFinset} :=
    fun i => ⟨v i, Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr (hvroot i))⟩
  have hgi : Function.Injective g := by
    intro i j he
    exact hinj (congrArg Subtype.val he)
  have hcard := Fintype.card_le_of_injective g hgi
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  dsimp [m] at hcard
  omega
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
theorem real_simple_root_sign_change (p : ℝ[X]) (r : ℝ)
    (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, r - ε < a ∧ a < r ∧ r < b ∧ b < r + ε ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot (p := p) (a := r)).mpr hr
  have hqr : q.eval r ≠ 0 := by
    have he : p.derivative.eval r = q.eval r := by
      rw [hq]
      simp
    rwa [he] at hd
  have hcont : ContinuousAt (fun x : ℝ => q.eval x * q.eval r) r :=
    q.continuous.continuousAt.mul continuousAt_const
  have hnear : ∀ᶠ x in 𝓝 r, 0 < q.eval x * q.eval r :=
    hcont.eventually (Ioi_mem_nhds (by nlinarith [sq_pos_of_ne_zero hqr]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let η := min δ ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ := by have := min_le_left δ ε; dsimp [η]; linarith
  have hηε : η < ε := by have := min_le_right δ ε; dsimp [η]; linarith
  have ha : 0 < q.eval (r - η) * q.eval r := hball (by
    rw [mem_ball, Real.dist_eq]
    have he : r - η - r = -η := by ring
    simpa only [he, abs_neg, abs_of_pos hη] using hηδ)
  have hb : 0 < q.eval (r + η) * q.eval r := hball (by
    simpa only [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη] using hηδ)
  have hab : 0 < q.eval (r - η) * q.eval (r + η) := by
    rcases lt_or_gt_of_ne hqr with hs | hs
    · have ha' : q.eval (r - η) < 0 := by nlinarith
      have hb' : q.eval (r + η) < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg ha' hb'
    · have ha' : 0 < q.eval (r - η) := by nlinarith
      have hb' : 0 < q.eval (r + η) := by nlinarith
      exact mul_pos ha' hb'
  refine ⟨r - η, r + η, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have he : p.eval (r - η) * p.eval (r + η) =
      -(η ^ 2 * (q.eval (r - η) * q.eval (r + η))) := by
    rw [hq]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [he]
  exact neg_neg_of_pos (mul_pos (sq_pos_of_pos hη) hab)
theorem eventually_exists_real_root_near
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (r : ℝ) (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (U : Set ℝ) (hU : U ∈ 𝓝 r) :
    ∀ᶠ k in atTop, (P k) ≠ 0 ∧ ∃ x ∈ U, (P k).eval x = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨a, b, ha, har, hrb, hb', hsign⟩ := real_simple_root_sign_change p r hr hd ε hε
  have hab : a ≤ b := le_of_lt (har.trans hrb)
  have hca := tendsto_real_eval_of_coeff_tendsto P p d hP hp hc (fun _ => a) a tendsto_const_nhds
  have hcb := tendsto_real_eval_of_coeff_tendsto P p d hP hp hc (fun _ => b) b tendsto_const_nhds
  have hneg : ∀ᶠ k in atTop, (P k).eval a * (P k).eval b < 0 :=
    (hca.mul hcb).eventually (Iio_mem_nhds hsign)
  filter_upwards [hneg] with k hk
  have hpk : P k ≠ 0 := by intro he; simp [he] at hk
  have hx : ∃ x ∈ Icc a b, (P k).eval x = 0 := by
    rcases mul_neg_iff.mp hk with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
    · exact intermediate_value_Icc' hab (P k).continuous.continuousOn ⟨hright.le, hleft.le⟩
    · exact intermediate_value_Icc hab (P k).continuous.continuousOn ⟨hleft.le, hright.le⟩
  obtain ⟨x, hx, hz⟩ := hx
  refine ⟨hpk, x, hb ?_, hz⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]
theorem eventually_real_root_count_in_open_le
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (S : Finset ℝ) (hs : ∀ r ∈ S, p.eval r = 0 ∧ p.derivative.eval r ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hSU : (S : Set ℝ) ⊆ U) :
    ∀ᶠ k in atTop, S.card ≤ ((P k).roots.toFinset.filter (fun x => x ∈ U)).card := by
  classical
  rcases S.eq_empty_or_nonempty with he | ⟨r₀, hr₀⟩
  · simp only [he, Finset.card_empty]
    exact Eventually.of_forall (fun _ => Nat.zero_le _)
  obtain ⟨V, hV, hdis⟩ := (Finset.finite_toSet S).t2_separation
  have H : ∀ᶠ k in atTop, ∀ r ∈ S, (P k) ≠ 0 ∧
      ∃ x ∈ V r ∩ U, (P k).eval x = 0 := by
    apply (eventually_all_finset S).mpr
    intro r hr
    apply eventually_exists_real_root_near P p d hP hp hc r (hs r hr).1 (hs r hr).2
    exact inter_mem ((hV r).2.mem_nhds (hV r).1) (hU.mem_nhds (hSU hr))
  filter_upwards [H] with k hk
  have hpk := (hk r₀ hr₀).1
  choose f hf hz using (fun r : S => (hk r r.property).2)
  let T := (P k).roots.toFinset.filter (fun x => x ∈ U)
  let g : S → T := fun r => ⟨f r, Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_roots hpk).mpr (hz r)), (hf r).2⟩⟩
  have hgi : Function.Injective g := by
    intro r s he
    apply Subtype.ext
    by_contra hne
    have hfs : f r = f s := congrArg Subtype.val he
    have hd := hdis r.property s.property hne
    exact Set.disjoint_left.mp hd (hf r).1 (by rw [hfs]; exact (hf s).1)
  have Hcard := Fintype.card_le_of_injective g hgi
  simpa only [Fintype.card_coe] using Hcard
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
def realRootsIn (p : ℝ[X]) (K : Set ℝ) : Finset ℝ :=
  p.roots.toFinset.filter (fun x => x ∈ K)
theorem mem_realRootsIn (p : ℝ[X]) (hp : p ≠ 0) (K : Set ℝ) (x : ℝ) :
    x ∈ realRootsIn p K ↔ p.eval x = 0 ∧ x ∈ K := by
  simp only [realRootsIn, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot]
theorem eventually_realRootsIn_card_le
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0) :
    ∀ᶠ k in atTop, (realRootsIn (P k) K).card ≤ (realRootsIn p K).card := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, (realRootsIn p K).card < (realRootsIn (P k) K).card := by
    simpa only [Filter.Frequently, not_lt] using hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  let m := (realRootsIn p K).card + 1
  have hex (k : ℕ) : ∃ f : Fin m ↪ ℝ, range f ⊆ realRootsIn (P (φ k)) K := by
    apply Function.Embedding.exists_of_card_le_finset
    simp only [Fintype.card_fin]
    exact hbad k
  choose f hf using hex
  have hzero (k : ℕ) (i : Fin m) : (P (φ k)).eval (f k i) = 0 :=
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hf k ⟨i, rfl⟩)).1)
  have hKin (k : ℕ) (i : Fin m) : f k i ∈ K :=
    (Finset.mem_filter.mp (hf k ⟨i, rfl⟩)).2
  obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hmem (k : ℕ) : (fun i : Fin m => f k i) ∈ closedBall 0 B := by
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hB.le).mpr (fun i => hbound _ (hKin k i))
  obtain ⟨v, _, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) B).tendsto_subseq hmem
  have hlimi (i : Fin m) : Tendsto (fun k => f (ψ k) i) atTop (𝓝 (v i)) :=
    (continuous_apply i).tendsto v |>.comp hlim
  have hvK (i : Fin m) : v i ∈ K :=
    hK.isClosed.mem_of_tendsto (hlimi i) (Eventually.of_forall (fun k => hKin (ψ k) i))
  have hcoeff (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
      (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
  have hvroot (i : Fin m) : p.eval (v i) = 0 := by
    have H := tendsto_real_eval_of_coeff_tendsto (fun k => P (φ (ψ k))) p d
      (fun k => hP _) hp hcoeff (fun k => f (ψ k) i) (v i) (hlimi i)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hcoll := derivative_zero_of_colliding_real_roots
      (fun k => P (φ (ψ k))) p d (fun k => hP _) hp hcoeff
      (fun k => f (ψ k) i) (fun k => f (ψ k) j) (v i)
      (hlimi i) (by simpa only [hij] using hlimi j)
      (fun k => ⟨hzero (ψ k) i, hzero (ψ k) j⟩)
      (fun k he => hne ((f (ψ k)).injective he))
    exact hsimple (v i) (hvK i) (hvroot i) hcoll
  let g : Fin m → realRootsIn p K :=
    fun i => ⟨v i, (mem_realRootsIn p hp0 K (v i)).mpr ⟨hvroot i, hvK i⟩⟩
  have hgi : Function.Injective g := by
    intro i j he
    exact hinj (congrArg Subtype.val he)
  have hcard := Fintype.card_le_of_injective g hgi
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  dsimp [m] at hcard
  omega
theorem eventually_realRootsIn_card_eq
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0)
    (hinterior : ∀ x ∈ K, p.eval x = 0 → x ∈ interior K) :
    ∀ᶠ k in atTop, (realRootsIn (P k) K).card = (realRootsIn p K).card := by
  have hle := eventually_realRootsIn_card_le P p d hP hp hp0 hc K hK hsimple
  have hge := eventually_real_root_count_in_open_le P p d hP hp hc (realRootsIn p K)
    (fun r hr => by
      obtain ⟨hzero, hmem⟩ := (mem_realRootsIn p hp0 K r).mp hr
      exact ⟨hzero, hsimple r hmem hzero⟩) (interior K) isOpen_interior
    (by
      intro r hr
      obtain ⟨hzero, hmem⟩ := (mem_realRootsIn p hp0 K r).mp hr
      exact hinterior r hmem hzero)
  filter_upwards [hle, hge] with k hk hk'
  apply Nat.le_antisymm hk
  apply hk'.trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxroot, hxint⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxroot, interior_subset hxint⟩
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
theorem eventually_same_sign_at_roots
    (P G : ℕ → ℝ[X]) (p g : ℝ[X]) (d e : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hG : ∀ k, (G k).natDegree ≤ e) (hg : g.natDegree ≤ e)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (hgc : ∀ j, Tendsto (fun k => (G k).coeff j) atTop (𝓝 (g.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hboundary : ∀ x ∈ K, p.eval x = 0 → g.eval x ≠ 0) :
    ∀ᶠ k in atTop, ∀ x ∈ K, (P k).eval x = 0 →
      (0 ≤ (G k).eval x ↔ 0 ≤ g.eval x) := by
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ∃ x ∈ K, (P k).eval x = 0 ∧
      ¬ (0 ≤ (G k).eval x ↔ 0 ≤ g.eval x) := by
    simpa only [Filter.Frequently, not_exists, not_and, not_not] using hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  choose x hx hz hsign using hbad
  obtain ⟨a, haK, ψ, hψ, hlim⟩ := hK.tendsto_subseq hx
  have hcoeff (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
      (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
  have hroot : p.eval a = 0 := by
    have H := tendsto_real_eval_of_coeff_tendsto (fun k => P (φ (ψ k))) p d
      (fun k => hP _) hp hcoeff (fun k => x (ψ k)) a hlim
    exact tendsto_nhds_unique H (by simpa only [hz] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  have hGlim := tendsto_real_eval_of_coeff_tendsto (fun k => G (φ (ψ k))) g e
    (fun k => hG _) hg (fun j => (hgc j).comp (hφ.comp hψ).tendsto_atTop)
    (fun k => x (ψ k)) a hlim
  have hglim : Tendsto (fun k => g.eval (x (ψ k))) atTop (𝓝 (g.eval a)) :=
    g.continuous.continuousAt.tendsto.comp hlim
  have hevent : ∀ᶠ k in atTop,
      (0 ≤ (G (φ (ψ k))).eval (x (ψ k)) ↔ 0 ≤ g.eval (x (ψ k))) := by
    rcases lt_or_gt_of_ne (hboundary a haK hroot) with hneg | hpos
    · filter_upwards [hGlim.eventually (Iio_mem_nhds hneg),
        hglim.eventually (Iio_mem_nhds hneg)] with k hk hk'
      exact iff_of_false (not_le_of_gt hk) (not_le_of_gt hk')
    · filter_upwards [hGlim.eventually (Ioi_mem_nhds hpos),
        hglim.eventually (Ioi_mem_nhds hpos)] with k hk hk'
      exact iff_of_true hk.le hk'.le
  obtain ⟨k, hk⟩ := hevent.exists
  exact hsign (ψ k) hk
theorem eventually_clipped_real_root_count_eq
    (P G : ℕ → ℝ[X]) (p g : ℝ[X]) (d e : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hG : ∀ k, (G k).natDegree ≤ e) (hg : g.natDegree ≤ e)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (hgc : ∀ j, Tendsto (fun k => (G k).coeff j) atTop (𝓝 (g.coeff j)))
    (K : Set ℝ) (hK : IsCompact K)
    (hsimple : ∀ x ∈ K, p.eval x = 0 → p.derivative.eval x ≠ 0)
    (hinterior : ∀ x ∈ K, p.eval x = 0 → 0 ≤ g.eval x → x ∈ interior K)
    (hboundary : ∀ x ∈ K, p.eval x = 0 → g.eval x ≠ 0) :
    ∀ᶠ k in atTop,
      ((P k).roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (G k).eval x)).card =
        (p.roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ g.eval x)).card := by
  let S := K ∩ g.eval ⁻¹' Ici 0
  have hS : IsCompact S := hK.inter_right (isClosed_Ici.preimage g.continuous)
  have hstab := eventually_realRootsIn_card_eq P p d hP hp hp0 hc S hS
    (fun x hx hz => hsimple x hx.1 hz) (fun x hx hz => by
      have hpos : 0 < g.eval x := lt_of_le_of_ne hx.2 (Ne.symm (hboundary x hx.1 hz))
      have hnb : S ∈ 𝓝 x := inter_mem
        (mem_interior_iff_mem_nhds.mp (hinterior x hx.1 hz hx.2))
        (g.continuous.continuousAt.preimage_mem_nhds (Ici_mem_nhds hpos))
      exact mem_interior_iff_mem_nhds.mpr hnb)
  have hsign := eventually_same_sign_at_roots P G p g d e hP hp hG hg hc hgc K hK hboundary
  filter_upwards [hstab, hsign] with k hk hks
  have heq : (P k).roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (G k).eval x) =
      realRootsIn (P k) S := by
    ext x
    simp only [Finset.mem_filter, realRootsIn, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ici, S]
    constructor
    · rintro ⟨hx, hxK, hxg⟩
      exact ⟨hx, hxK, (hks x hxK (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))).mp hxg⟩
    · rintro ⟨hx, hxK, hxg⟩
      exact ⟨hx, hxK, (hks x hxK (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))).mpr hxg⟩
  rw [heq, hk]
  simp only [realRootsIn, S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
end EHP
end
section
open Polynomial Complex Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace EHP
def circleThroughZero (a : ℂ) (t : ℝ) : Set ℂ :=
  {w | t * ‖w‖ ^ 2 = 2 * (a * w).im}
def clippedCircleInverse (p : ℂ[X]) (a : ℂ) (t R : ℝ) : Set ℂ :=
  {z | p.eval z ∈ circleThroughZero a t ∧ ‖p.eval z‖ ≤ R}
def movingCircleSlice (p : ℂ[X]) (a : ℂ) (t : ℝ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C t * (circleSlice p u h + 1) - C 2 * realSlice (C a * p) u h
def targetDiskSlice (p : ℂ[X]) (R : ℝ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C (R ^ 2) - (circleSlice p u h + 1)
theorem movingCircleSlice_eval (p : ℂ[X]) (a : ℂ) (t : ℝ) (u : ℂ) (h x : ℝ) :
    (movingCircleSlice p a t u h).eval x =
      t * ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ^ 2 -
        2 * (a * p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im := by
  simp only [movingCircleSlice, eval_sub, eval_mul, eval_C, eval_add, eval_one,
    circleSlice_eval, realSlice_eval, sub_add_cancel]
theorem targetDiskSlice_eval (p : ℂ[X]) (R : ℝ) (u : ℂ) (h x : ℝ) :
    (targetDiskSlice p R u h).eval x =
      R ^ 2 - ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ^ 2 := by
  simp only [targetDiskSlice, eval_sub, eval_C, eval_add, eval_one,
    circleSlice_eval, sub_add_cancel]
theorem movingCircleSlice_natDegree_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (movingCircleSlice p a t u h).natDegree ≤ 2 * p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_add_le _ _).trans (max_le (circleSlice_degree_and_top_coeff p hp hn u hu h).1
      (by rw [natDegree_one]; omega))
  · exact (natDegree_C_mul_le _ _).trans ((realSlice_natDegree_le _ _ _).trans
      ((natDegree_C_mul_le _ _).trans (by omega)))
theorem targetDiskSlice_natDegree_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (R : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (targetDiskSlice p R u h).natDegree ≤ 2 * p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · exact (natDegree_add_le _ _).trans (max_le (circleSlice_degree_and_top_coeff p hp hn u hu h).1
      (by rw [natDegree_one]; omega))
theorem movingCircleSlice_top_coeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (movingCircleSlice p a t u h).coeff (2 * p.natDegree) = t := by
  have hb : (realSlice (C a * p) u h).natDegree < 2 * p.natDegree :=
    ((realSlice_natDegree_le _ _ _).trans (natDegree_C_mul_le _ _)).trans_lt (by omega)
  simp only [movingCircleSlice, coeff_sub, coeff_C_mul, coeff_add,
    (circleSlice_degree_and_top_coeff p hp hn u hu h).2,
    coeff_one, if_neg (by omega : 2 * p.natDegree ≠ 0),
    coeff_eq_zero_of_natDegree_lt hb, add_zero, mul_one, mul_zero, sub_zero]
theorem movingCircleSlice_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (ht : t ≠ 0)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) : movingCircleSlice p a t u h ≠ 0 := by
  intro he
  have H := movingCircleSlice_top_coeff p hp hn a t u hu h
  rw [he, coeff_zero] at H
  exact ht H.symm
theorem tendsto_scaled_realSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : Tendsto A atTop (𝓝 a)) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (realSlice (C (A k) * P k) u h).coeff j) atTop
      (𝓝 ((realSlice (C a * p) u h).coeff j)) := by
  apply Complex.continuous_im.continuousAt.tendsto.comp
  apply tendsto_coeff_comp_fixed (fun k => C (A k) * P k) (C a * p) _ n
    (fun k => (natDegree_C_mul_le _ _).trans (hP k)) ((natDegree_C_mul_le _ _).trans hp)
  intro i
  simp only [coeff_C_mul]
  exact ha.mul (hc i)
theorem tendsto_movingCircleSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (t : ℝ) (ht : Tendsto T atTop (𝓝 t)) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (movingCircleSlice (P k) (A k) (T k) u h).coeff j) atTop
      (𝓝 ((movingCircleSlice p a t u h).coeff j)) := by
  simp only [movingCircleSlice, coeff_sub, coeff_C_mul, coeff_add]
  exact (ht.mul ((tendsto_circleSlice_coeff P p n hP hp hc u h j).add tendsto_const_nhds)).sub
    (tendsto_const_nhds.mul (tendsto_scaled_realSlice_coeff P p n hP hp hc A a ha u h j))
theorem tendsto_targetDiskSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (R : ℝ) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (targetDiskSlice (P k) R u h).coeff j) atTop
      (𝓝 ((targetDiskSlice p R u h).coeff j)) := by
  simp only [targetDiskSlice, coeff_sub, coeff_add]
  exact tendsto_const_nhds.sub
    ((tendsto_circleSlice_coeff P p n hP hp hc u h j).add tendsto_const_nhds)
theorem mem_clippedCircleInverse_slice (p : ℂ[X]) (a : ℂ) (t R : ℝ)
    (hR : 0 ≤ R) (u : ℂ) (h x : ℝ) :
    u * ((x : ℂ) + (h : ℂ) * I) ∈ clippedCircleInverse p a t R ↔
      (movingCircleSlice p a t u h).eval x = 0 ∧ 0 ≤ (targetDiskSlice p R u h).eval x := by
  simp only [clippedCircleInverse, circleThroughZero, mem_ofPred_eq,
    movingCircleSlice_eval, targetDiskSlice_eval]
  rw [sub_eq_zero]
  exact and_congr_right (fun _ => by
    have hn := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * I)))
    constructor <;> intro H <;> nlinarith)
theorem ae_movingCircleSlice_zero_simple (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : a ≠ 0) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (movingCircleSlice p a 0 (exp ((θ : ℂ) * I)) h).eval x = 0 →
      (movingCircleSlice p a 0 (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
  have hdeg : 0 < (C a * p).natDegree := by rw [natDegree_C_mul ha]; exact hn
  filter_upwards [ae_realSlice_simple_real_roots (C a * p) hdeg θ] with h hh
  intro x hx hd
  simp only [movingCircleSlice, C_0, zero_mul, zero_sub, eval_neg,
    eval_mul, eval_C, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hx
  apply hh x hx
  simpa only [movingCircleSlice, C_0, zero_mul, zero_sub, derivative_neg,
    derivative_C_mul, eval_neg, eval_mul, eval_C, neg_eq_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] using hd
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem crofton_polynomial_circle_subset (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hcircle : S ⊆ lemniscate p) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount G θ h) = 2 * μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [he, curveIntersectionCount]
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        U ∩ lemniscate p ⊆ A.trace := by
      apply exists_regular_inverse_circle_arc p z.1 (hcircle z.2.1)
      intro hz
      exact z.2.2 ⟨z.1, hz, rfl⟩
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover U hU hcover
    apply crofton_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hv hz)
    exact mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hcircle hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, mem_union, mem_sdiff, mem_inter_iff]
    tauto
  simpa only [heq] using crofton_union_countable G (S ∩ C) hD hgood
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem circle_projection_measurability (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hcircle : S ⊆ lemniscate p) :
    (∀ θ : ℝ, AEMeasurable (curveIntersectionCount S θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∀ θ : ℝ, AEMeasurable (curveIntersectionCount G θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount G θ h) := by
    rcases G.eq_empty_or_nonempty with he | hne
    · have hc : curveIntersectionCount G = (fun (_θ _h : ℝ) => (0 : ℝ≥0∞)) := by
        funext θ h
        simp [he, curveIntersectionCount]
      rw [hc]
      simp only [lintegral_zero]
      exact ⟨fun _ => aemeasurable_const, measurable_const⟩
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        U ∩ lemniscate p ⊆ A.trace := by
      apply exists_regular_inverse_circle_arc p z.1 (hcircle z.2.1)
      intro hz
      exact z.2.2 ⟨z.1, hz, rfl⟩
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    have hcover' : G ⊆ ⋃ j, (A (v j)).trace := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hv hz)
      exact mem_iUnion.mpr ⟨j, hsub (v j) ⟨hj, hcircle hz.1⟩⟩
    exact ⟨projection_count_measurable_of_analytic_cover G hG _ hcover',
      (projection_properties_of_countable_analytic_cover G hG _ hcover').1⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have hae (θ : ℝ) : curveIntersectionCount S θ =ᵐ[volume] curveIntersectionCount G θ := by
    simpa only [heq] using projection_count_ae_union_countable G (S ∩ C) hD θ
  have hproj (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount G θ h := lintegral_congr_ae (hae θ)
  exact ⟨fun θ => (hgood.1 θ).congr (hae θ).symm,
    by simpa only [funext hproj] using hgood.2⟩
end EHP
end
section
open Polynomial Complex Filter Set MeasureTheory Metric
open scoped Topology ENNReal Classical ComplexConjugate
namespace EHP
theorem curveIntersectionCount_eq_realRootsIn (S : Set ℂ) (θ h : ℝ)
    (q : ℝ[X]) (hq : q ≠ 0) (K : Set ℝ)
    (he : ∀ x : ℝ, exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I) ∈ S ↔
      q.eval x = 0 ∧ x ∈ K) :
    curveIntersectionCount S θ h = ((realRootsIn q K).card : ℝ≥0∞) := by
  let u := exp ((θ : ℂ) * I)
  let f : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have hset : {z | z ∈ S ∧ normalProjection θ z = h} =
      f '' (realRootsIn q K : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (mem_realRootsIn q hq K x).mpr ((he x).mp ?_), hx⟩
      simpa only [hx] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(he x).mpr ((mem_realRootsIn q hq K x).mp hx),
        normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [hset, hinj.encard_image, ← (Finset.finite_toSet _).cast_ncard_eq]
  simp [Set.ncard_coe_finset]
theorem clippedCircle_count_eq (p : ℂ[X]) (a : ℂ) (t R θ h : ℝ)
    (hR : 0 ≤ R)
    (hq : movingCircleSlice p a t (exp ((θ : ℂ) * I)) h ≠ 0) :
    curveIntersectionCount (clippedCircleInverse p a t R) θ h =
      ((realRootsIn (movingCircleSlice p a t (exp ((θ : ℂ) * I)) h)
        {x | 0 ≤ (targetDiskSlice p R (exp ((θ : ℂ) * I)) h).eval x}).card : ℝ≥0∞) := by
  apply curveIntersectionCount_eq_realRootsIn _ _ _ _ hq
  intro x
  exact mem_clippedCircleInverse_slice p a t R hR _ h x
theorem clippedCircle_count_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (a : ℂ) (t R θ h : ℝ) (ht : t ≠ 0) (hR : 0 ≤ R) :
    curveIntersectionCount (clippedCircleInverse p a t R) θ h ≤ 2 * p.natDegree := by
  have hu := norm_exp_ofReal_mul_I θ
  rw [clippedCircle_count_eq p a t R θ h hR (movingCircleSlice_ne_zero p hp hn a t ht _ hu h)]
  have H := (Finset.card_filter_le (s := (movingCircleSlice p a t (exp ((θ : ℂ) * I)) h).roots.toFinset)
    (p := fun x => 0 ≤ (targetDiskSlice p R (exp ((θ : ℂ) * I)) h).eval x)).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (movingCircleSlice_natDegree_le p hp hn a t _ hu h)))
  exact_mod_cast H
theorem circleThroughZero_norm_equivalence (a w : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) :
    w ∈ circleThroughZero a t ↔ ‖(t : ℂ) * w - I * conj a‖ = 1 := by
  have H : ‖(t : ℂ) * w - I * conj a‖ ^ 2 =
      t ^ 2 * ‖w‖ ^ 2 + ‖a‖ ^ 2 - 2 * t * (a * w).im := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im,
      mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]
    ring
  rw [ha] at H
  change t * ‖w‖ ^ 2 = 2 * (a * w).im ↔ _
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · intro he
    linear_combination H + t * he
  · intro he
    have hf : t * (t * ‖w‖ ^ 2 - 2 * (a * w).im) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left ht)
theorem clippedCircleInverse_subset_lemniscate (p : ℂ[X]) (a : ℂ)
    (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    clippedCircleInverse p a t R ⊆ lemniscate (C (t : ℂ) * p - C (I * conj a)) := by
  intro z hz
  simp only [mem_lemniscate, eval_sub, eval_mul, eval_C]
  exact (circleThroughZero_norm_equivalence a (p.eval z) ha t ht).mp hz.1
theorem isClosed_clippedCircleInverse (p : ℂ[X]) (a : ℂ) (t R : ℝ) :
    IsClosed (clippedCircleInverse p a t R) := by
  apply IsClosed.inter
  · exact isClosed_eq (continuous_const.mul (p.continuous.norm.pow 2))
      (continuous_const.mul (continuous_im.comp (continuous_const.mul p.continuous)))
  · exact isClosed_le p.continuous.norm continuous_const
theorem clippedCircle_crofton (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (clippedCircleInverse p a t R) θ h) =
        2 * μH[1] (clippedCircleInverse p a t R) := by
  apply crofton_polynomial_circle_subset (C (t : ℂ) * p - C (I * conj a))
  · simpa only [natDegree_sub_C, natDegree_C_mul (ofReal_ne_zero.mpr ht)] using hn
  · exact (isClosed_clippedCircleInverse p a t R).measurableSet
  · exact clippedCircleInverse_subset_lemniscate p a ha t R ht
theorem clippedCircle_projection_measurability (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    (∀ θ, AEMeasurable (curveIntersectionCount (clippedCircleInverse p a t R) θ) volume) ∧
      Measurable (fun θ => ∫⁻ h : ℝ, curveIntersectionCount (clippedCircleInverse p a t R) θ h) := by
  apply circle_projection_measurability (C (t : ℂ) * p - C (I * conj a))
  · simpa only [natDegree_sub_C, natDegree_C_mul (ofReal_ne_zero.mpr ht)] using hn
  · exact (isClosed_clippedCircleInverse p a t R).measurableSet
  · exact clippedCircleInverse_subset_lemniscate p a ha t R ht
theorem finite_line_clipping_boundary (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    {z | (a * p.eval z).im = 0 ∧ ‖p.eval z‖ = R}.Finite := by
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha
  have hdeg : 0 < (C a * p).natDegree := by rw [natDegree_C_mul ha0]; exact hn
  apply ((fiber_finite (C a * p) hdeg (R : ℂ)).union
    (fiber_finite (C a * p) hdeg (-(R : ℂ)))).subset
  intro z hz
  have hsq : (a * p.eval z).re ^ 2 = R ^ 2 := by
    have H := normSq_eq_norm_sq (a * p.eval z)
    simp only [normSq_apply, hz.1, mul_zero, add_zero, norm_mul, ha, one_mul, hz.2] at H
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · left
    simp only [eval_mul, eval_C, mem_ofPred_eq]
    exact Complex.ext (by simpa using he) (by simpa using hz.1)
  · right
    simp only [eval_mul, eval_C, mem_ofPred_eq]
    exact Complex.ext (by simpa using he) (by simpa using hz.1)
theorem ae_no_line_clipping_boundary (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (R θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (a * p.eval (exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I))).im = 0 →
      ‖p.eval (exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I))‖ ≠ R := by
  have hnull : volume (normalProjection θ ''
      {z | (a * p.eval z).im = 0 ∧ ‖p.eval z‖ = R}) = 0 :=
    ((finite_line_clipping_boundary p hn a ha R).image _).countable.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  intro x hx he
  exact hh ⟨_, ⟨hx, he⟩, normalProjection_rotated_line θ h x⟩
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem norm_le_of_monic_eval_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
    ‖z‖ ≤ C₀ + R + 1 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + R
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  exact_mod_cast H
theorem exists_uniform_sublevel_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hp : p.Monic) (hdp : p.natDegree = n)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ (∀ k z, ‖(P k).eval z‖ ≤ R → ‖z‖ < B) ∧
      ∀ z, ‖p.eval z‖ ≤ R → ‖z‖ < B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  have hlimit : ‖fun j : Fin n => p.coeff j‖ ≤ C₀ :=
    le_of_tendsto ha.norm (Eventually.of_forall (fun k => hbound (a k) ⟨k, rfl⟩))
  refine ⟨C₀ + R + 2, by linarith, ?_, ?_⟩
  · intro k z hz
    apply (norm_le_of_monic_eval_le (P k) (hP k) (by rw [hd k]; exact hn)
      C₀ R hC.le hR ?_ z hz).trans_lt (by linarith)
    intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · intro z hz
    apply (norm_le_of_monic_eval_le p hp (by rw [hdp]; exact hn)
      C₀ R hC.le hR ?_ z hz).trans_lt (by linarith)
    intro j hj
    have hjn : j < n := by rwa [hdp] at hj
    exact (norm_le_pi_norm (fun j : Fin n => p.coeff j) ⟨j, hjn⟩).trans hlimit
end EHP
end
section
open Polynomial Complex Filter Set MeasureTheory Metric
open scoped Topology ENNReal Classical
namespace EHP
theorem ae_eventually_clippedCircle_count_eq
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : ‖a‖ = 1) (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (clippedCircleInverse (P k) (A k) (T k) R) θ h =
        curveIntersectionCount (clippedCircleInverse p a 0 R) θ h := by
  obtain ⟨B, hB, hbound, hboundp⟩ := exists_uniform_sublevel_bound P p p.natDegree
    hn hp rfl hP hd hc R hR
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  let K := closedBall (0 : ℝ) B
  have hinK (q : ℂ[X]) (hb : ∀ z, ‖q.eval z‖ ≤ R → ‖z‖ < B) (h x : ℝ)
      (hx : 0 ≤ (targetDiskSlice q R u h).eval x) : x ∈ interior K := by
    have hv : ‖q.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ≤ R := by
      rw [targetDiskSlice_eval] at hx
      have H := norm_nonneg (q.eval (u * ((x : ℂ) + (h : ℂ) * I)))
      nlinarith
    apply ball_subset_interior_closedBall
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    have H : |x| ≤ ‖u * ((x : ℂ) + (h : ℂ) * I)‖ := by
      simpa only [norm_mul, hu, one_mul, add_re, ofReal_re, mul_re,
        ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero] using
        abs_re_le_norm ((x : ℂ) + (h : ℂ) * I)
    exact H.trans_lt (hb _ hv)
  filter_upwards [ae_movingCircleSlice_zero_simple p hn a ha0 θ,
    ae_no_line_clipping_boundary p hn a ha R θ] with h hsimple hboundary
  let q := movingCircleSlice p a 0 u h
  let g := targetDiskSlice p R u h
  let Q := fun k => movingCircleSlice (P k) (A k) (T k) u h
  let G := fun k => targetDiskSlice (P k) R u h
  have hq0 : q ≠ 0 := by
    intro he
    have H := hsimple 0 (show q.eval 0 = 0 by rw [he]; simp)
    change q.derivative.eval 0 ≠ 0 at H
    simp [he] at H
  have hns (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  have hstab := eventually_clipped_real_root_count_eq Q G q g (2 * p.natDegree)
    (2 * p.natDegree)
    (fun k => by simpa only [hd k] using (movingCircleSlice_natDegree_le
      (P k) (hP k) (hns k) (A k) (T k) u hu h))
    (movingCircleSlice_natDegree_le p hp hn a 0 u hu h) hq0
    (fun k => by simpa only [hd k] using (targetDiskSlice_natDegree_le
      (P k) (hP k) (hns k) R u hu h))
    (targetDiskSlice_natDegree_le p hp hn R u hu h)
    (fun j => tendsto_movingCircleSlice_coeff P p p.natDegree
      (fun k => (hd k).le) le_rfl hc A a haT T 0 hTlim u h j)
    (fun j => tendsto_targetDiskSlice_coeff P p p.natDegree
      (fun k => (hd k).le) le_rfl hc R u h j)
    K (isCompact_closedBall _ _) (fun x _ hx => hsimple x hx)
    (fun x _ _ hx => hinK p hboundp h x hx) (fun x _ hx hgzero => by
      have hzero : (a * p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im = 0 := by
        change (movingCircleSlice p a 0 u h).eval x = 0 at hx
        rw [movingCircleSlice_eval] at hx
        nlinarith
      apply hboundary x hzero
      change (targetDiskSlice p R u h).eval x = 0 at hgzero
      rw [targetDiskSlice_eval] at hgzero
      have H := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * I)))
      nlinarith)
  have hfilter (q' : ℝ[X]) (p' : ℂ[X])
      (hb : ∀ z, ‖p'.eval z‖ ≤ R → ‖z‖ < B) :
      realRootsIn q' {x | 0 ≤ (targetDiskSlice p' R u h).eval x} =
        q'.roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (targetDiskSlice p' R u h).eval x) := by
    ext x
    simp only [realRootsIn, Finset.mem_filter, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hg⟩
      exact ⟨hx, interior_subset (hinK p' hb h x hg), hg⟩
    · rintro ⟨hx, _, hg⟩
      exact ⟨hx, hg⟩
  filter_upwards [hstab] with k hk
  rw [clippedCircle_count_eq (P k) (A k) (T k) R θ h hR
      (movingCircleSlice_ne_zero (P k) (hP k) (hns k) (A k) (T k) (hT k) u hu h),
    clippedCircle_count_eq p a 0 R θ h hR hq0,
    hfilter _ (P k) (hbound k), hfilter _ p hboundp]
  exact_mod_cast hk
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem curveIntersectionCount_eq_zero_of_projection (S : Set ℂ) (θ h : ℝ)
    (hh : ∀ z ∈ S, normalProjection θ z ≠ h) :
    curveIntersectionCount S θ h = 0 := by
  have he : {z : ℂ | z ∈ S ∧ normalProjection θ z = h} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact hh z
  simp only [curveIntersectionCount, he, Set.encard_empty, ENat.toENNReal_zero]
theorem projection_count_support_closedBall (S : Set ℂ) (a : ℂ) (r θ : ℝ)
    (hS : S ⊆ closedBall a r) :
    Function.support (curveIntersectionCount S θ) ⊆
      Icc (normalProjection θ a - r) (normalProjection θ a + r) := by
  intro h hh
  by_contra hnot
  apply hh
  apply curveIntersectionCount_eq_zero_of_projection
  intro z hz he
  have hb : ‖z - a‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hS hz
  have hp := (abs_normalProjection_le θ (z - a)).trans hb
  rw [normalProjection_sub, he] at hp
  exact hnot (by have := abs_le.mp hp; constructor <;> linarith)
end EHP
end
section
open Polynomial MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem tendsto_length_of_crofton_counts
    (S : ℕ → Set ℂ) (s : Set ℂ) (B : ℝ) (C₀ : ℝ≥0∞) (hC : C₀ ≠ ⊤)
    (hbound : ∀ k, S k ⊆ closedBall 0 B) (hbound₀ : s ⊆ closedBall 0 B)
    (hcount : ∀ k θ h, curveIntersectionCount (S k) θ h ≤ C₀)
    (hinner : ∀ k θ, AEMeasurable (curveIntersectionCount (S k) θ) volume)
    (houter : ∀ k, Measurable (fun θ => ∫⁻ h : ℝ, curveIntersectionCount (S k) θ h))
    (hlim : ∀ θ, ∀ᵐ h : ℝ, Tendsto (fun k => curveIntersectionCount (S k) θ h)
      atTop (𝓝 (curveIntersectionCount s θ h)))
    (hcrofton : ∀ k, (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S k) θ h) = 2 * μH[1] (S k))
    (hcrofton₀ : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount s θ h) = 2 * μH[1] s) :
    Tendsto (fun k => μH[1] (S k)) atTop (𝓝 (μH[1] s)) := by
  let T := Icc (-B) B
  let J (A : Set ℂ) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount A θ h
  have hsupport (A : Set ℂ) (hb : A ⊆ closedBall 0 B) (θ : ℝ) :
      Function.support (curveIntersectionCount A θ) ⊆ T := by
    simpa only [normalProjection, mul_zero, Complex.zero_im, zero_sub, zero_add] using
      projection_count_support_closedBall A 0 B θ hb
  have hJeq (A : Set ℂ) (hb : A ⊆ closedBall 0 B) (θ : ℝ) :
      J A θ = ∫⁻ h in T, curveIntersectionCount A θ h :=
    (setLIntegral_eq_of_support_subset (hsupport A hb θ)).symm
  have hJlim (θ : ℝ) : Tendsto (fun k => J (S k) θ) atTop (𝓝 (J s θ)) := by
    simp_rw [hJeq _ (hbound _) θ, hJeq _ hbound₀ θ]
    apply tendsto_lintegral_of_dominated_convergence' (fun _ => C₀)
      (fun k => (hinner k θ).restrict)
      (fun k => Eventually.of_forall (hcount k θ))
    · simp only [lintegral_const, Measure.restrict_apply_univ, T, Real.volume_Icc]
      exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
    · exact ae_mono (Measure.restrict_le_self (μ := volume) (s := T)) (hlim θ)
  have hJbound (k : ℕ) (θ : ℝ) : J (S k) θ ≤ C₀ * ENNReal.ofReal (2 * B) := by
    rw [hJeq _ (hbound k) θ]
    calc
      _ ≤ ∫⁻ _h in T, C₀ := lintegral_mono (hcount k θ)
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
  have H := tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : ℝ) Real.pi))
    (fun _ => C₀ * ENNReal.ofReal (2 * B)) houter
    (fun k => Eventually.of_forall (hJbound k))
    (by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
    (Eventually.of_forall hJlim)
  have H' := (ENNReal.continuous_const_mul (a := (2 : ℝ≥0∞)⁻¹)
    (by norm_num)).tendsto _ |>.comp H
  simp only [Function.comp_def, J, hcrofton, hcrofton₀, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] at H'
  exact H'
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem clippedCircle_zero_crofton (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : a ≠ 0) (R : ℝ) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (clippedCircleInverse p a 0 R) θ h) =
        2 * μH[1] (clippedCircleInverse p a 0 R) := by
  apply crofton_polynomial_real_subset (C a * p)
  · rwa [natDegree_C_mul ha]
  · exact (isClosed_clippedCircleInverse p a 0 R).measurableSet
  · intro z hz
    simp only [eval_mul, eval_C]
    have H := hz.1
    change (0 : ℝ) * ‖p.eval z‖ ^ 2 = 2 * (a * p.eval z).im at H
    linarith
theorem tendsto_clippedCircle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun k => μH[1] (clippedCircleInverse (P k) (A k) (T k) R)) atTop
      (𝓝 (μH[1] (clippedCircleInverse p a 0 R))) := by
  obtain ⟨B, _, hbound, hboundp⟩ := exists_uniform_sublevel_bound P p p.natDegree
    hn hp rfl hP hd hc R hR
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  apply tendsto_length_of_crofton_counts
    (fun k => clippedCircleInverse (P k) (A k) (T k) R)
    (clippedCircleInverse p a 0 R) B (2 * p.natDegree)
    (ENNReal.mul_ne_top (by norm_num) (by simp))
  · intro k z hz
    simpa only [mem_closedBall, dist_zero_right] using (hbound k z hz.2).le
  · intro z hz
    simpa only [mem_closedBall, dist_zero_right] using (hboundp z hz.2).le
  · intro k θ h
    simpa only [hd k] using clippedCircle_count_le (P k) (hP k) (hnP k)
      (A k) (T k) R θ h (hT k) hR
  · intro k
    exact (clippedCircle_projection_measurability (P k) (hnP k) (A k)
      (hA k) (T k) R (hT k)).1
  · intro k
    exact (clippedCircle_projection_measurability (P k) (hnP k) (A k)
      (hA k) (T k) R (hT k)).2
  · intro θ
    filter_upwards [ae_eventually_clippedCircle_count_eq P p hp hn hP hd hc A a ha haT
      T hT hTlim R hR θ] with h hh
    exact (tendsto_congr' hh).mpr tendsto_const_nhds
  · intro k
    exact clippedCircle_crofton (P k) (hnP k) (A k) (hA k) (T k) R (hT k)
  · exact clippedCircle_zero_crofton p hn a (by intro he; simp [he] at ha) R
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem lineThroughZero_clip_eq_segment (a : ℂ) (ha : ‖a‖ = 1)
    (R : ℝ) :
    circleThroughZero a 0 ∩ closedBall 0 R =
      (fun s : ℝ => conj a * (s : ℂ)) '' Icc (-R) R := by
  have hmul : a * conj a = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, ha]
    norm_num
  have hmul' : conj a * a = 1 := by rw [mul_comm]; exact hmul
  ext w
  constructor
  · rintro ⟨hw, hR⟩
    have him : (a * w).im = 0 := by
      change (0 : ℝ) * ‖w‖ ^ 2 = 2 * (a * w).im at hw
      linarith
    have hre : ((a * w).re : ℂ) = a * w :=
      Complex.ext rfl (by simp only [ofReal_im, him])
    refine ⟨(a * w).re, ?_, ?_⟩
    · apply abs_le.mp
      calc
        |(a * w).re| ≤ ‖a * w‖ := abs_re_le_norm _
        _ = ‖w‖ := by rw [norm_mul, ha, one_mul]
        _ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hR
    · dsimp only
      rw [hre, ← mul_assoc, hmul', one_mul]
  · rintro ⟨s, hs, rfl⟩
    constructor
    · change (0 : ℝ) * ‖conj a * (s : ℂ)‖ ^ 2 = 2 * (a * (conj a * (s : ℂ))).im
      rw [← mul_assoc, hmul, one_mul, ofReal_im]
      ring
    · simpa only [mem_closedBall, dist_zero_right, norm_mul, norm_conj, ha,
        one_mul, norm_real, Real.norm_eq_abs] using abs_le.mpr hs
theorem clippedCircle_zero_eq_affineLineTruncation (p : ℂ[X])
    (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    clippedCircleInverse p a 0 (R ^ p.natDegree) = affineLineTruncation p 0 (conj a) R := by
  have he : clippedCircleInverse p a 0 (R ^ p.natDegree) =
      p.eval ⁻¹' (circleThroughZero a 0 ∩ closedBall 0 (R ^ p.natDegree)) := by
    ext z
    simp only [clippedCircleInverse, mem_ofPred_eq, mem_preimage, mem_inter_iff,
      mem_closedBall, dist_zero_right]
  rw [he, lineThroughZero_clip_eq_segment a ha]
  simp only [affineLineTruncation, zero_add]
theorem clippedCircle_zero_length_lt_top (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree)) < ⊤ := by
  rw [clippedCircle_zero_eq_affineLineTruncation p a ha]
  obtain ⟨q, _, hdeg, hlen⟩ := normalize_affine_line p hp hn 0 (conj a) (by simpa using ha)
  rw [← hlen R]
  exact inverse_line_segment_length_lt_top q (by simpa only [hdeg] using hn) _ _
theorem tendsto_clippedLine_length_difference (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 0 < p.natDegree) (hd : q.natDegree = p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) :
    Tendsto (fun R : ℝ =>
      (μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree))).toReal -
      (μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a) - affineLineDeficit q 0 (conj a))) := by
  have Hp := tendsto_affineLineDeficit p hp hn 0 (conj a) (by simpa using ha)
  have Hq := tendsto_affineLineDeficit q hq (by rwa [hd]) 0 (conj a) (by simpa using ha)
  have H := Hp.sub Hq
  apply H.congr'
  apply Eventually.of_forall
  intro R
  dsimp only
  have heq : clippedCircleInverse q a 0 (R ^ p.natDegree) =
      affineLineTruncation q 0 (conj a) R := by
    rw [← hd]
    exact clippedCircle_zero_eq_affineLineTruncation q a ha R
  rw [heq, clippedCircle_zero_eq_affineLineTruncation p a ha, hd]
  ring
end EHP
end
section
open Polynomial
namespace EHP
def affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)
theorem affineNormalizedPolynomial_natDegree (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    (affineNormalizedPolynomial p a b).natDegree = p.natDegree := by
  simp [affineNormalizedPolynomial, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
    natDegree_comp, natDegree_C_mul_X a ha]
theorem affineNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (a b : ℂ) (ha : a ≠ 0) : (affineNormalizedPolynomial p a b).Monic := by
  have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
    rw [add_comm, leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
    one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]
theorem affineNormalizedPolynomial_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).eval z =
      (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, eval_comp]
theorem affineNormalizedPolynomial_derivative_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).derivative.eval z =
      (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, derivative_comp, eval_comp]
  ring
theorem affineNormalizedPolynomial_critical (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
    IsCriticalPoint (affineNormalizedPolynomial p a b) z ↔
      IsCriticalPoint p (a * z + b) := by
  simp only [IsCriticalPoint, affineNormalizedPolynomial_derivative_eval, mul_eq_zero,
    inv_eq_zero, pow_ne_zero _ ha, ha, false_or]
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem normalProjection_real_mul (θ r : ℝ) (z : ℂ) :
    normalProjection θ ((r : ℂ) * z) = r * normalProjection θ z := by
  unfold normalProjection
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * ((r : ℂ) * z) =
    (r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * z) from by ring]
  simp
theorem curveIntersectionCount_preimage_real_mul (S : Set ℂ) (r : ℝ) (hr : r ≠ 0) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => (r : ℂ) * z) ⁻¹' S) θ h =
      curveIntersectionCount S θ (r * h) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = r * h} =
      (fun z : ℂ => (r : ℂ) * z) ''
        {z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨(r⁻¹ : ℝ) * z, ⟨by simpa [Complex.ofReal_inv, ← mul_assoc, hrc] using hz, ?_⟩, ?_⟩
      · rw [normalProjection_real_mul, hh, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · simp [Complex.ofReal_inv, hrc]
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_real_mul, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hrc).encard_image]
theorem lintegral_comp_positive_mul (f : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
    (∫⁻ x : ℝ, f (r * x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
  have H := (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) f
  change (∫⁻ x, f x ∂Measure.map (fun x : ℝ => r * x) volume) =
    ∫⁻ x : ℝ, f (r * x) at H
  rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr hr)] at H
  exact H.symm
theorem missing_intersections_positive_scale (S : Set ℂ) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => (r : ℂ) * z) ⁻¹' S) θ h) =
    ENNReal.ofReal r⁻¹ * ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  simp only [curveIntersectionCount_preimage_real_mul S r hr.ne']
  calc
    _ = ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal r⁻¹ *
        ∫⁻ h : ℝ, (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
      apply lintegral_congr
      intro θ
      exact lintegral_comp_positive_mul
        (fun h : ℝ => (n : ℝ≥0∞) - curveIntersectionCount S θ h) r hr
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
theorem missing_intersections_translate (S : Set ℂ) (n : ℕ) (b : ℂ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => z + b) ⁻¹' S) θ h) =
    ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  apply lintegral_congr
  intro θ
  simp only [curveIntersectionCount_preimage_translate]
  exact lintegral_add_right_eq_self (μ := volume)
    (fun h : ℝ => (n : ℝ≥0∞) - curveIntersectionCount S θ h) (normalProjection θ b)
theorem missing_intersections_affine (S : Set ℂ) (n : ℕ) (a b : ℂ) (ha : a ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => a * z + b) ⁻¹' S) θ h) =
    ENNReal.ofReal ‖a‖⁻¹ * ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  let T := (fun z : ℂ => z + b) ⁻¹' S
  let U := (fun z : ℂ => (‖a‖ : ℂ) * z) ⁻¹' T
  have heq : (fun z : ℂ => a * z + b) ⁻¹' S =
      (fun z : ℂ => Complex.exp ((a.arg : ℂ) * Complex.I) * z) ⁻¹' U := by
    ext z
    simp only [Set.mem_preimage, U, T, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  rw [heq, missing_intersections_rotation, missing_intersections_positive_scale _ _ _ (norm_pos_iff.mpr ha),
    missing_intersections_translate]
end EHP
end
section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (MvPolynomial.eval a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [universalMonic, monicFromCoefficients,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (universalMonic n).derivative
theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, universalMonic_specialize]
theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (universalMonic n) %ₘ universalNormalizedDerivative n
theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he.symm
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z
theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)
theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  case e'_6 => funext z; rfl
  funext k z
  simp only [Pi.add_apply]
  rw [Finset.sum_range_sub (fun i => F i z), hinit]
  abel
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))
theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Polynomial Metric
namespace EHP
def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j
theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)
theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a) (by simpa only [monicFromCoefficients_natDegree])
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_eval_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (F t).eval (φ t))
      (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
  have H := HasDerivAt.fun_sum (u := Finset.range N)
    (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
  simp only [Pi.mul_apply, Pi.pow_apply] at H
  have he : (∑ j ∈ Finset.range N,
      (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
      R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
    rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hN] with t ht
  exact eval_eq_sum_range' ht (φ t)
theorem polynomial_source_flow_eval (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    omega
  have H := polynomial_family_eval_hasDerivAt F (targetRemainder G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, targetRemainder, add_comm] using he.symm
end EHP
end
section
open Polynomial
namespace EHP
def universalCriticalResultant (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.resultant (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n
def criticalResultant (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
  Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem universalCriticalResultant_specialize (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    MvPolynomial.eval a (universalCriticalResultant n w) =
      criticalResultant n (monicFromCoefficients n a) w := by
  have h₁ := universalNormalizedDerivative_specialize n a
  have h₂ : (universalMonic n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
      monicFromCoefficients n a - C w := by
    rw [Polynomial.map_sub, universalMonic_specialize, Polynomial.map_C, MvPolynomial.eval_C]
  exact (resultant_map_map (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem analytic_criticalResultant (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => criticalResultant n (monicFromCoefficients n a) w)
      Set.univ := by
  simpa only [universalCriticalResultant_specialize] using
    AnalyticOnNhd.eval_mvPolynomial (universalCriticalResultant n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = normalizedDerivative p := by
    simp only [normalizedDerivative, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (normalizedDerivative p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [normalizedDerivative_natDegree p hn0, hd,
    (normalizedDerivative_monic p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [normalizedDerivative, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]
theorem criticalResultant_eq_zero_of_critical (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
    criticalResultant n p (p.eval z) = 0 := by
  rw [criticalResultant_eq_product n (by omega) p hp hd]
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.mpr
  exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
theorem length_le_of_crofton_count_bound (S : Set ℂ) (N R : ℝ)
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hS : S ⊆ closedBall 0 R)
    (hcount : ∀ θ h, curveIntersectionCount S θ h ≤ ENNReal.ofReal N)
    (hcrofton : (∫⁻ θ in Icc (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, curveIntersectionCount S θ h) = 2 * μH[1] S) :
    μH[1] S ≤ ENNReal.ofReal (Real.pi * N * R) := by
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤
      ENNReal.ofReal N * ENNReal.ofReal (2 * R) := by
    have hsupport := projection_count_support_closedBall S 0 R θ hS
    rw [← setLIntegral_eq_of_support_subset hsupport]
    calc
      (∫⁻ h in Icc (normalProjection θ 0 - R) (normalProjection θ 0 + R),
          curveIntersectionCount S θ h) ≤
          ∫⁻ _h in Icc (normalProjection θ 0 - R) (normalProjection θ 0 + R),
            ENNReal.ofReal N := lintegral_mono (hcount θ)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc]
        congr 2
        ring
  have H := setLIntegral_mono' (μ := volume) (s := Icc (0 : ℝ) Real.pi)
    measurableSet_Icc (fun θ _ => hinner θ)
  rw [hcrofton, setLIntegral_const, Real.volume_Icc, sub_zero] at H
  have he : ENNReal.ofReal N * ENNReal.ofReal (2 * R) * ENNReal.ofReal Real.pi =
      2 * ENNReal.ofReal (Real.pi * N * R) := by
    rw [← ENNReal.ofReal_mul hN, ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [he] at H
  have H' := mul_le_mul_of_nonneg_left H (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'
theorem circleThroughZero_disk_length_le (a : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (circleThroughZero a t ∩ closedBall 0 R) ≤ ENNReal.ofReal (2 * Real.pi * R) := by
  have he : circleThroughZero a t ∩ closedBall (0 : ℂ) R =
      clippedCircleInverse X a t R := by
    ext z
    simp only [mem_inter_iff, mem_closedBall, dist_zero_right,
      clippedCircleInverse, mem_ofPred_eq, eval_X]
  rw [he, show 2 * Real.pi * R = Real.pi * 2 * R by ring]
  apply length_le_of_crofton_count_bound _ 2 R (by norm_num) hR
  · intro z hz
    simpa only [mem_closedBall, dist_zero_right, eval_X] using hz.2
  · intro θ h
    simpa only [natDegree_X, Nat.cast_one, mul_one, ENNReal.ofReal_ofNat] using
      clippedCircle_count_le X monic_X (by simp) a t R θ h ht hR
  · exact clippedCircle_crofton X (by simp) a ha t R ht
theorem circleThroughZero_measure_growth (a : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) (R : ℝ) (hR : 0 < R) :
    ((μH[1] : Measure ℂ).restrict (circleThroughZero a t)) (closedBall 0 R) ≤
      ENNReal.ofReal ((2 * Real.pi) * R) := by
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm]
  exact circleThroughZero_disk_length_le a ha t ht R hR.le
theorem inverse_circleThroughZero_eq_lemniscate (p : ℂ[X]) (a : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) :
    p.eval ⁻¹' circleThroughZero a t = lemniscate (C (t : ℂ) * p - C (Complex.I * conj a)) := by
  ext z
  simp only [mem_preimage, mem_lemniscate, eval_sub, eval_mul, eval_C]
  exact circleThroughZero_norm_equivalence a (p.eval z) ha t ht
theorem isCompact_circleThroughZero (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) :
    IsCompact (circleThroughZero a t) := by
  have he := inverse_circleThroughZero_eq_lemniscate X a ha t ht
  simp only [eval_X] at he
  change circleThroughZero a t = _ at he
  rw [he]
  apply isCompact_lemniscate
  simp only [natDegree_sub_C, natDegree_C_mul (Complex.ofReal_ne_zero.mpr ht), natDegree_X]
  norm_num
theorem circleThroughZero_length_lt_top (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) :
    μH[1] (circleThroughZero a t) < ⊤ := by
  have he := inverse_circleThroughZero_eq_lemniscate X a ha t ht
  simp only [eval_X] at he
  change circleThroughZero a t = _ at he
  rw [he]
  apply length_lt_top
  simp only [natDegree_sub_C, natDegree_C_mul (Complex.ofReal_ne_zero.mpr ht), natDegree_X]
  norm_num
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
theorem lineDeficit_ge_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (B : ℝ → ℝ → ℝ≥0∞)
    (hB : ∀ᵐ θ : ℝ, ∀ h : ℝ, 2 * B θ h ≤ (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤ ENNReal.ofReal (lineDeficit p) := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hh : (2 : ℝ≥0∞) * (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤
      ENNReal.ofReal (2 * lineDeficit p) := by
    rw [centered_lineDeficit_crofton p hp hn hcenter]
    rw [← lintegral_const_mul' _ _ htwo]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hB] with θ hθ
    rw [← lintegral_const_mul' _ _ htwo]
    exact lintegral_mono (hθ)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have hcancel := mul_le_mul_of_nonneg_left hh (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) htwo,
    one_mul] using hcancel
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem exists_positive_sine_product (N M a b : ℝ) (hN : 2 < N)
    (hM : 0 < M) (hMN : M < N) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ θ ∈ Ioo 0 Real.pi,
      0 < Real.sin (N * θ) * (a * Real.sin (M * θ) + b * Real.cos (M * θ)) := by
  by_contra hnot
  have hneg : ∀ θ ∈ Ioo 0 Real.pi,
      Real.sin (N * θ) * (a * Real.sin (M * θ) + b * Real.cos (M * θ)) ≤ 0 := by
    intro θ hθ
    exact le_of_not_gt (fun h => hnot ⟨θ, hθ, h⟩)
  let g := fun θ : ℝ => a * Real.sin (M * θ) + b * Real.cos (M * θ)
  let f := fun θ : ℝ => Real.sin (N * θ) * g θ
  have hNpos : 0 < N := by linarith
  have hd (θ : ℝ) : HasDerivAt f
      (Real.cos (N * θ) * N * g θ + Real.sin (N * θ) *
        (a * (Real.cos (M * θ) * M) + b * (-Real.sin (M * θ) * M))) θ := by
    simpa only [f, g, mul_one, id_eq, Pi.mul_apply, Pi.add_apply] using!
      (((hasDerivAt_id θ).const_mul N).sin).mul
      ((((hasDerivAt_id θ).const_mul M).sin.const_mul a).add
        (((hasDerivAt_id θ).const_mul M).cos.const_mul b))
  have hz (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi)
      (hs : Real.sin (N * θ) = 0) (hc : Real.cos (N * θ) ≠ 0) : g θ = 0 := by
    have hfzero : f θ = 0 := by simp only [f, hs, zero_mul]
    have hmax : IsLocalMax f θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      rw [hfzero]
      exact hneg t ht
    have H := hmax.deriv_eq_zero
    rw [(hd θ).deriv, hs, zero_mul, add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hc hNpos.ne')
  have hx1 : Real.pi / N ∈ Ioo 0 Real.pi := by
    constructor
    · positivity
    · apply (div_lt_iff₀ hNpos).mpr
      nlinarith [Real.pi_pos]
  have hx2 : 2 * Real.pi / N ∈ Ioo 0 Real.pi := by
    constructor
    · positivity
    · apply (div_lt_iff₀ hNpos).mpr
      nlinarith [Real.pi_pos]
  have hN1 : N * (Real.pi / N) = Real.pi := by field_simp
  have hN2 : N * (2 * Real.pi / N) = 2 * Real.pi := by field_simp
  have h1 := hz (Real.pi / N) hx1 (by rw [hN1, Real.sin_pi])
    (by rw [hN1, Real.cos_pi]; norm_num)
  have h2 := hz (2 * Real.pi / N) hx2 (by rw [hN2, Real.sin_two_pi])
    (by rw [hN2, Real.cos_two_pi]; norm_num)
  let δ := M * (Real.pi / N)
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδπ : δ < Real.pi := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hNpos).mpr
    nlinarith [Real.pi_pos]
  have hspos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  change a * Real.sin δ + b * Real.cos δ = 0 at h1
  change a * Real.sin (M * (2 * Real.pi / N)) + b * Real.cos (M * (2 * Real.pi / N)) = 0 at h2
  rw [show M * (2 * Real.pi / N) = 2 * δ by dsimp only [δ]; ring,
    Real.sin_two_mul, Real.cos_two_mul] at h2
  have hb : b = 0 := by linear_combination 2 * Real.cos δ * h1 - h2
  have ha : a = 0 := by rw [hb, zero_mul, add_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right hspos.ne'
  exact hab.elim (fun h => h ha) (fun h => h hb)
theorem exists_same_sign_slice_direction (n m : ℕ) (hn : 3 ≤ n) (hm : 0 < m)
    (hmn : m < n) (a : ℂ) (ha : a ≠ 0) :
    ∃ θ ∈ Ioo 0 Real.pi,
      0 < (Complex.exp ((θ : ℂ) * Complex.I) ^ n).im *
        (a * Complex.exp ((θ : ℂ) * Complex.I) ^ m).im := by
  have hab : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra h
    push_neg at h
    exact ha (Complex.ext h.1 h.2)
  obtain ⟨θ, hθ, hpos⟩ := exists_positive_sine_product n m a.re a.im
    (by exact_mod_cast hn) (by exact_mod_cast hm) (by exact_mod_cast hmn) hab
  refine ⟨θ, hθ, ?_⟩
  have he (k : ℕ) : Complex.exp ((θ : ℂ) * Complex.I) ^ k =
      Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simpa only [he, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] using hpos
end EHP
end
section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - β * w ≠ 0 := by
  intro h
  have hm : β * w = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖β * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
  simp [hm] at hlt
theorem mobius_inverse {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    mobius (-β) (mobius β w) = w := by
  have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
    dsimp [mobius]
    field_simp
    ring
  rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals first | rfl | (simp only [mobius, Pi.sub_apply, Pi.div_apply, id]; field_simp [hw]; ring)
theorem norm_sq_one_add (z : ℂ) :
    ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring
theorem norm_eq_norm_one_add_iff (β u : ℂ) :
    ‖u‖ = ‖1 + β * u‖ ↔
      (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
    norm_sq_one_add, norm_mul, mul_pow]
  constructor <;> intro h <;> nlinarith
theorem moving_circle_eq (β : ℂ) (hβ : ‖β‖ < 1) :
    mobius β '' {w : ℂ | ‖w‖ = 1} =
      {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (norm_eq_norm_one_add_iff β (mobius β w)).mp
    have hd := mobius_denominator_ne_zero hβ hw.le
    have he : mobius β w = w * (1 + β * mobius β w) := by
      have hcancel : mobius β w * (1 - β * w) = w := by
        exact div_mul_cancel₀ w hd
      linear_combination hcancel
    calc
      ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
      _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
  · intro h
    have he := (norm_eq_norm_one_add_iff β u).mpr h
    have hd : 1 + β * u ≠ 0 := by
      intro hz
      have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
      simp [hu] at hz
    refine ⟨mobius (-β) u, ?_, ?_⟩
    · dsimp [mobius]
      rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
    · simpa using mobius_inverse (β := -β) (w := u) (by simpa using hd)
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem moving_circle_norm_equation (β u : ℂ) (hβ : ‖β‖ < 1) :
    u ∈ mobius β '' sphere (0 : ℂ) 1 ↔
      ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ = 1 := by
  have hs : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
    ext w; simp only [mem_sphere, dist_zero_right, mem_ofPred_eq]
  rw [hs, moving_circle_eq β hβ]
  change (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 ↔ _
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have he : ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ ^ 2 - 1 =
      (1 - ‖β‖ ^ 2) * ((1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re - 1) := by
    change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - conj β‖ ^ 2 - 1 = _
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, zero_add]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at he
    linarith
  · intro h
    rw [h, sub_self] at he
    have H := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt ht)
    linarith
def circleNormalizedPolynomial (p : ℂ[X]) (β : ℂ) (a : ℝ) : ℂ[X] :=
  affineNormalizedPolynomial p (a : ℂ)⁻¹ 0 - C (star β)
theorem circleNormalizedPolynomial_eval (p : ℂ[X]) (β z : ℂ) (a : ℝ) :
    (circleNormalizedPolynomial p β a).eval z =
      (a : ℂ) ^ p.natDegree * p.eval ((a : ℂ)⁻¹ * z) - star β := by
  simp only [circleNormalizedPolynomial, eval_sub, eval_C, affineNormalizedPolynomial_eval,
    inv_pow, inv_inv, add_zero]
theorem circleNormalizedPolynomial_natDegree (p : ℂ[X]) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    (circleNormalizedPolynomial p β a).natDegree = p.natDegree := by
  rw [circleNormalizedPolynomial, natDegree_sub_C,
    affineNormalizedPolynomial_natDegree p _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))]
theorem circleNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    (circleNormalizedPolynomial p β a).Monic := by
  have hdeg := affineNormalizedPolynomial_natDegree p (a : ℂ)⁻¹ 0
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
  change (affineNormalizedPolynomial p (a : ℂ)⁻¹ 0 - C (star β)).leadingCoeff = 1
  rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.mp (by simpa only [hdeg] using hn)))]
  exact affineNormalizedPolynomial_monic p hp _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
theorem circleNormalizedPolynomial_centered (p : ℂ[X]) (hc : IsCentered p)
    (hn : 2 ≤ p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    IsCentered (circleNormalizedPolynomial p β a) := by
  unfold IsCentered at hc ⊢
  rw [circleNormalizedPolynomial_natDegree p β a ha]
  simp only [circleNormalizedPolynomial, affineNormalizedPolynomial, map_zero, add_zero, coeff_sub,
    coeff_C_mul, comp_C_mul_X_coeff, hc, zero_mul, mul_zero, coeff_C,
    if_neg (by omega : p.natDegree - 1 ≠ 0), sub_zero]
theorem circleNormalizedPolynomial_critical (p : ℂ[X]) (β ζ : ℂ) (a : ℝ) (ha : a ≠ 0) :
    IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
      IsCriticalPoint p ((a : ℂ)⁻¹ * ζ) := by
  have he : IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
      IsCriticalPoint (affineNormalizedPolynomial p (a : ℂ)⁻¹ 0) ζ := by
    simp only [circleNormalizedPolynomial, IsCriticalPoint, derivative_sub,
      derivative_C, sub_zero]
  rw [he, affineNormalizedPolynomial_critical p _ _ _
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha)), add_zero]
def circleNormalizationScale (n : ℕ) (β : ℂ) : ℝ :=
  (1 - ‖β‖ ^ 2) ^ ((n : ℝ)⁻¹)
theorem circleNormalizationScale_spec (n : ℕ) (hn : 0 < n) (β : ℂ) (hβ : ‖β‖ < 1) :
    0 < circleNormalizationScale n β ∧
      circleNormalizationScale n β ^ n = 1 - ‖β‖ ^ 2 := by
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  exact ⟨Real.rpow_pos_of_pos ht _, Real.rpow_inv_natCast_pow ht.le hn.ne'⟩
theorem circleNormalizedPolynomial_critical_on_unit_circle
    (p : ℂ[X]) (hn : 0 < p.natDegree) (β : ℂ) (hβ : ‖β‖ < 1)
    (hc : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ ∈ mobius β '' sphere (0 : ℂ) 1) :
    ∀ ζ, IsCriticalPoint
      (circleNormalizedPolynomial p β (circleNormalizationScale p.natDegree β)) ζ →
      ‖(circleNormalizedPolynomial p β (circleNormalizationScale p.natDegree β)).eval ζ‖ = 1 := by
  obtain ⟨ha, hapow⟩ := circleNormalizationScale_spec p.natDegree hn β hβ
  intro ζ hζ
  have hz := (circleNormalizedPolynomial_critical p β ζ _ ha.ne').mp hζ
  have H := (moving_circle_norm_equation β _ hβ).mp (hc _ hz)
  rw [circleNormalizedPolynomial_eval]
  have hapowc : (circleNormalizationScale p.natDegree β : ℂ) ^ p.natDegree =
      ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hapow
  rw [hapowc]
  exact H
end EHP
end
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
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))
theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Polynomial
namespace EHP
def universalTargetQuotient (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) *
    ((G.map MvPolynomial.C).comp (universalMonic n) /ₘ universalNormalizedDerivative n)
theorem universalTargetQuotient_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetQuotient n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative := by
  rw [universalTargetQuotient, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, map_divByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem analytic_universal_eval (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
      Set.univ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) Set.univ :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem analytic_targetQuotient_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).eval x.2) Set.univ := by
  simpa only [universalTargetQuotient_specialize n hn G] using
    analytic_universal_eval n (universalTargetQuotient n G)
end EHP
end
section
open Polynomial Metric
namespace EHP
def coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (targetVectorField n G x.1,
    (G.comp (monicFromCoefficients n x.1) /
      (monicFromCoefficients n x.1).derivative).eval x.2)
theorem analytic_coupledTargetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (coupledTargetVectorField n G) Set.univ := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => targetVectorField n G x.1) Set.univ :=
    (analytic_targetVectorField n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (Set.mapsTo_univ _ _)
  exact ha.prod (analytic_targetQuotient_eval n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    monicFromCoefficients n (Polynomial.toFn n p) = p := by
  subst n
  exact monicFromCoefficients_toFn p hp
theorem exists_local_source_trajectory (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := exists_holomorphic_ode (coupledTargetVectorField n G)
    (analytic_coupledTargetVectorField n (by omega) G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
      a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    · intro β hβ
      exact ha β (ball_subset_ball hρr hβ)
    · intro β hβ
      exact (hγ β (ball_subset_ball hρs hβ)).fst
    · rfl
    · simpa only [hγ0]
  refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
  · simpa only [hγ0]
  · intro β hβ
    have H := (hγ β (ball_subset_ball hρs hβ)).snd
    change HasDerivAt (fun β => (γ β).2)
      ((G.comp (monicFromCoefficients n (γ β).1) /
        (monicFromCoefficients n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_flows_unique (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((targetRemainder G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : Set.EqOn F H U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  let b : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (b β) = H β :=
    monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (targetVectorField n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
    (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem continuous_polynomial_power_coeff {E : Type*} [TopologicalSpace E]
    (P : E → ℂ[X]) (hc : ∀ j, Continuous (fun x => (P x).coeff j))
    (k j : ℕ) : Continuous (fun x => ((P x) ^ k).coeff j) := by
  induction k generalizing j with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ k ih =>
    simp only [pow_succ, coeff_mul]
    exact continuous_finset_sum _ (fun a _ => (ih a.1).mul (hc a.2))
theorem continuous_realSlice_coeff (p : ℂ[X]) (j : ℕ) :
    Continuous (fun t : ℝ × ℝ =>
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).coeff j) := by
  let q : ℝ × ℝ → ℂ[X] := fun t =>
    C (Complex.exp ((t.1 : ℂ) * Complex.I)) * X +
      C (Complex.exp ((t.1 : ℂ) * Complex.I) * (t.2 : ℂ) * Complex.I)
  have hq (i : ℕ) : Continuous (fun t => (q t).coeff i) := by
    dsimp only [q]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> fun_prop
  have hcomp : Continuous (fun t => (p.comp (q t)).coeff j) := by
    simp_rw [coeff_comp_eq_sum_of_degree_le p _ p.natDegree j le_rfl]
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul
      (continuous_polynomial_power_coeff q hq i j))
  exact Complex.continuous_im.comp hcomp
theorem continuous_realSlice_derivative_coeff (p : ℂ[X]) (m j : ℕ) :
    Continuous (fun t : ℝ × ℝ =>
      (derivative^[m] (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2)).coeff j) := by
  simp only [coeff_iterate_derivative, nsmul_eq_mul]
  exact continuous_const.mul (continuous_realSlice_coeff p (j + m))
@[simp] theorem realSlice_zero_coeff (p : ℂ[X]) (u : ℂ) (j : ℕ) :
    (realSlice p u 0).coeff j = (p.coeff j * u ^ j).im := by
  simp only [realSlice, Complex.ofReal_zero, mul_zero, zero_mul, map_zero,
    add_zero, imaginaryPart_coeff, comp_C_mul_X_coeff]
end EHP
end
section
namespace EHP
theorem power_difference_lower (n : ℕ) (hn : 0 < n) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |r - s| * r ^ (n - 1) ≤ |r ^ n - s ^ n| := by
  let A := ∑ j ∈ Finset.range n, s ^ j * r ^ (n - 1 - j)
  have hnonneg : 0 ≤ A := Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hs _) (pow_nonneg hr _))
  have hterm : r ^ (n - 1) ≤ A := by
    have H := Finset.single_le_sum (f := fun j => s ^ j * r ^ (n - 1 - j))
      (fun j _ => mul_nonneg (pow_nonneg hs _) (pow_nonneg hr _)) (Finset.mem_range.mpr hn)
    simpa only [pow_zero, Nat.sub_zero, one_mul] using H
  have he : A * (r - s) = r ^ n - s ^ n := by
    have H := geom_sum₂_mul s r n
    dsimp [A]
    linear_combination -H
  rw [← he, abs_mul, abs_of_nonneg hnonneg, mul_comm A]
  exact mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
theorem power_distance_bound (n : ℕ) (hn : 2 ≤ n) (r s K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2)) :
    |r - s| * r ≤ K := by
  have H := (power_difference_lower n (by omega) r s hr.le hs).trans he
  have hp : 0 < r ^ (n - 2) := pow_pos hr _
  have hpow : r ^ (n - 1) = r * r ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [hpow, ← mul_assoc] at H
  exact (mul_le_mul_iff_left₀ hp).mp H
theorem power_scale_comparison (n : ℕ) (hn : 2 ≤ n) (r s K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s) (_hK : 0 ≤ K)
    (hlarge : 4 * K ≤ r ^ 2)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2)) :
    0 < s ∧ r ≤ 2 * s ∧ s ≤ 2 * r ∧ |r - s| ≤ 2 * K / s := by
  have Hd := power_distance_bound n hn r s K hr hs he
  have hd : |r - s| ≤ r / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith
  have hab := abs_le.mp hd
  have hs0 : 0 < s := by linarith
  refine ⟨hs0, by linarith, by linarith, ?_⟩
  apply (le_div_iff₀ hs0).mpr
  have hsr : s ≤ 2 * r := by linarith
  have H := mul_le_mul_of_nonneg_left hsr (abs_nonneg (r - s))
  nlinarith
end EHP
end
section
namespace EHP
theorem inverse_speed_error_from_product (r d V E : ℝ)
    (hr : 0 < r) (hV : 0 < V) (hE : 0 ≤ E) (hsmall : 2 * E ≤ V)
    (he : |r * d - V| ≤ E) :
    0 < d ∧ |1 / d - r / V| ≤ 2 * r * E / V ^ 2 := by
  have hab := abs_le.mp he
  have hrd : V ≤ 2 * (r * d) := by linarith
  have hd : 0 < d := by nlinarith
  refine ⟨hd, ?_⟩
  have hform : |1 / d - r / V| = |r * d - V| / (d * V) := by
    have H : 1 / d - r / V = -(r * d - V) / (d * V) := by
      field_simp
      ring
    rw [H, abs_div, abs_neg, abs_of_pos (mul_pos hd hV)]
  have hden : V ^ 2 / (2 * r) ≤ d * V := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hrd hV.le]
  rw [hform]
  calc
    _ ≤ E / (d * V) := div_le_div_of_nonneg_right he (mul_pos hd hV).le
    _ ≤ E / (V ^ 2 / (2 * r)) :=
      div_le_div_of_nonneg_left hE (by positivity) hden
    _ = _ := by field_simp
theorem inverse_speed_error_power (n : ℕ) (hn : 2 ≤ n) (r s d K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s) (hK : 0 ≤ K) (hlarge : 4 * K ≤ r ^ 2)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2))
    (hd : |r * d - (n : ℝ) * s ^ n| ≤ (n : ℝ) * K * r ^ (n - 2)) :
    0 < s ∧ 0 < d ∧
      |1 / d - 1 / ((n : ℝ) * s ^ (n - 1))| ≤
        ((2 : ℝ) ^ n + 2) * K / ((n : ℝ) * s ^ (n + 1)) := by
  obtain ⟨hs0, hrs, hsr, hdist⟩ := power_scale_comparison n hn r s K hr hs hK hlarge he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR : (n : ℝ) ≠ 0 := hn0.ne'
  have hsR : s ≠ 0 := hs0.ne'
  have hrpow : r ^ n = r ^ 2 * r ^ (n - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hlow : 2 * K * r ^ (n - 2) ≤ s ^ n := by
    have H := (abs_le.mp he).2
    rw [hrpow] at H
    have H' := mul_le_mul_of_nonneg_right hlarge (pow_nonneg hr.le (n - 2))
    nlinarith [mul_nonneg hK (pow_nonneg hr.le (n - 2))]
  obtain ⟨hd0, herr⟩ := inverse_speed_error_from_product r d
    ((n : ℝ) * s ^ n) ((n : ℝ) * K * r ^ (n - 2)) hr (by positivity)
    (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hlow hn0.le]) hd
  have hshift : s / ((n : ℝ) * s ^ n) = 1 / ((n : ℝ) * s ^ (n - 1)) := by
    have hsn : s ^ n = s ^ (n - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    rw [hsn]
    field_simp
  have hdist' : |r / ((n : ℝ) * s ^ n) - s / ((n : ℝ) * s ^ n)| ≤
      2 * K / ((n : ℝ) * s ^ (n + 1)) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * s ^ n)]
    calc
      _ ≤ (2 * K / s) / ((n : ℝ) * s ^ n) :=
        div_le_div_of_nonneg_right hdist (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have hpowbound : r ^ (n - 1) ≤ (2 : ℝ) ^ (n - 1) * s ^ (n - 1) := by
    simpa only [mul_pow] using pow_le_pow_left₀ hr.le hrs (n - 1)
  have htail : 2 * r * ((n : ℝ) * K * r ^ (n - 2)) / ((n : ℝ) * s ^ n) ^ 2 ≤
      (2 : ℝ) ^ n * K / ((n : ℝ) * s ^ (n + 1)) := by
    have hrp : r * r ^ (n - 2) = r ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have H := mul_le_mul_of_nonneg_left hpowbound (show 0 ≤ 2 * (n : ℝ) * K by positivity)
    have hnp : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [hnp]
    have hsn : s ^ n = s ^ (n - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    have hsn1 : s ^ (n + 1) = s ^ (n - 1) * s ^ 2 := by
      rw [← pow_add]; congr 1; omega
    calc
      _ = (2 * (n : ℝ) * K * r ^ (n - 1)) *
          ((n : ℝ) * s ^ (n + 1)) := by rw [← hrp]; ring
      _ ≤ (2 * (n : ℝ) * K * ((2 : ℝ) ^ (n - 1) * s ^ (n - 1))) *
          ((n : ℝ) * s ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by rw [hsn, hsn1]; ring
  refine ⟨hs0, hd0, ?_⟩
  rw [← hshift]
  calc
    _ ≤ |1 / d - r / ((n : ℝ) * s ^ n)| +
        |r / ((n : ℝ) * s ^ n) - s / ((n : ℝ) * s ^ n)| := abs_sub_le _ _ _
    _ ≤ (2 : ℝ) ^ n * K / ((n : ℝ) * s ^ (n + 1)) +
        2 * K / ((n : ℝ) * s ^ (n + 1)) := add_le_add (herr.trans htail) hdist'
    _ = _ := by ring
end EHP
end
section
open Polynomial
namespace EHP
theorem norm_eval_le_on_ball (q : ℂ[X]) (d : ℕ) (hd : q.natDegree ≤ d)
    (C₀ B : ℝ) (hC : 0 ≤ C₀) (hB : 1 ≤ B)
    (hc : ∀ j ≤ d, ‖q.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖q.eval z‖ ≤ (d + 1 : ℝ) * C₀ * B ^ d := by
  rw [eval_eq_sum_range' (hd.trans_lt (Nat.lt_succ_self d))]
  calc
    _ ≤ ∑ j ∈ Finset.range (d + 1), ‖q.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (d + 1), C₀ * B ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      have hjd : j ≤ d := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc j hjd)
        ((pow_le_pow_left₀ (norm_nonneg z) hz j).trans (pow_le_pow_right₀ hB hjd))
        (by positivity) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; ring
theorem monic_norm_eval_on_ball (p : ℂ[X]) (hp : p.Monic)
    (C₀ B : ℝ) (hC : 0 ≤ C₀) (hB : 1 ≤ B)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖p.eval z‖ ≤ (p.natDegree + 1 : ℝ) * (C₀ + 1) * B ^ p.natDegree := by
  apply norm_eval_le_on_ball p p.natDegree le_rfl (C₀ + 1) B (by positivity) hB
    (fun j hj => ?_) z hz
  rcases hj.eq_or_lt with he | he
  · rw [he, hp.coeff_natDegree, norm_one]
    linarith
  · exact (hc j he).trans (by linarith)
theorem inverse_derivative_norm_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : 1 ≤ ‖z‖)
    (hlarge : 4 * ((p.natDegree - 1 : ℝ) * C₀) ≤ ‖z‖ ^ 2)
    (s : ℝ) (hs : 0 ≤ s) (hspow : s ^ p.natDegree = ‖p.eval z‖) :
    0 < s ∧ 0 < ‖p.derivative.eval z‖ ∧
      |1 / ‖p.derivative.eval z‖ - 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          ((p.natDegree : ℝ) * s ^ (p.natDegree + 1)) := by
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  obtain ⟨H₁, H₂⟩ := centered_polynomial_tail_bounds p hp hn hcenter C₀ hC hc z hz
  apply inverse_speed_error_power p.natDegree hn ‖z‖ s ‖p.derivative.eval z‖
    ((p.natDegree - 1 : ℝ) * C₀) (by linarith) hs (mul_nonneg (by linarith) hC) hlarge
  · have H := abs_norm_sub_norm_le (z ^ p.natDegree) (p.eval z)
    rw [norm_pow, ← hspow, norm_sub_rev] at H
    exact H.trans H₁
  · have H := abs_norm_sub_norm_le (z * p.derivative.eval z)
      ((p.natDegree : ℂ) * p.eval z)
    simp only [norm_mul, Complex.norm_natCast, ← hspow] at H
    exact H.trans (by simpa only [mul_assoc] using H₂)
theorem inverse_derivative_error_outside_target (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w z : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖)
    (hz : p.eval z = w) (s : ℝ) (hs : 0 ≤ s) (hspow : s ^ p.natDegree = ‖w‖) :
    0 < s ∧ 0 < ‖p.derivative.eval z‖ ∧
      |1 / ‖p.derivative.eval z‖ - 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          ((p.natDegree : ℝ) * s ^ (p.natDegree + 1)) := by
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  let K := (p.natDegree - 1 : ℝ) * C₀
  have hK : 0 ≤ K := mul_nonneg (by linarith) hC
  have hr : 2 * K + 2 < ‖z‖ := by
    by_contra hnot
    have H := monic_norm_eval_on_ball p hp C₀ (2 * K + 2) hC (by linarith)
      hc z (le_of_not_gt hnot)
    rw [hz] at H
    exact (not_lt_of_ge H) hw
  apply inverse_derivative_norm_error p hp hn hcenter C₀ hC hc z (by linarith)
    (by change 4 * K ≤ ‖z‖ ^ 2; nlinarith) s hs
  rwa [hz]
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped Topology ENNReal NNReal Classical
namespace EHP
theorem inverseSpeed_uniform_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖)
    (s : ℝ) (hs : 0 < s) (hspow : s ^ p.natDegree = ‖w‖) :
    w ∉ criticalValues p ∧ inverseSpeed p w < ⊤ ∧
      |(inverseSpeed p w).toReal - 1 / s ^ (p.natDegree - 1)| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          s ^ (p.natDegree + 1) := by
  have hpos : 0 < p.natDegree := by omega
  have hnR : (p.natDegree : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsR : s ≠ 0 := hs.ne'
  have H (z : ℂ) (hz : p.eval z = w) :=
    inverse_derivative_error_outside_target p hp hn hcenter C₀ hC hc w z hw hz s hs.le hspow
  have hregular : w ∉ criticalValues p := by
    rintro ⟨z, hz, he⟩
    have hnorm := (H z he).2.1
    change p.derivative.eval z = 0 at hz
    simp only [hz, norm_zero, lt_self_iff_false] at hnorm
  have hI : (p.eval ⁻¹' {w}).Finite := fiber_finite p hpos w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  have hcard : Fintype.card (p.eval ⁻¹' {w}) = p.natDegree := by
    rw [Set.fintypeCard_eq_ncard]
    exact regular_fiber_ncard p hpos w hregular
  have hterm (z : p.eval ⁻¹' {w}) :
      ((‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    have hd := (H z.1 z.2).2.1.ne'
    simpa using (norm_ne_zero_iff.mp hd)
  have hfinite : inverseSpeed p w < ⊤ := by
    rw [inverseSpeed, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun z _ => (hterm z).lt_top)
  have hsum : (inverseSpeed p w).toReal =
      ∑ z : p.eval ⁻¹' {w}, 1 / ‖p.derivative.eval z.1‖ := by
    rw [inverseSpeed, tsum_fintype, ENNReal.toReal_sum (fun z _ => hterm z)]
    simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnnorm, one_div]
  refine ⟨hregular, hfinite, ?_⟩
  let b := 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))
  let E := ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
    ((p.natDegree : ℝ) * s ^ (p.natDegree + 1))
  have hsumerr := (Finset.abs_sum_le_sum_abs
    (fun z : p.eval ⁻¹' {w} => 1 / ‖p.derivative.eval z.1‖ - b) Finset.univ).trans
    (Finset.sum_le_sum (fun z _ => (H z.1 z.2).2.2))
  have hb : (∑ _z : p.eval ⁻¹' {w}, b) = 1 / s ^ (p.natDegree - 1) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, b]
    field_simp
  have hE : (∑ _z : p.eval ⁻¹' {w}, E) =
      ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) / s ^ (p.natDegree + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, E]
    field_simp
  rw [Finset.sum_sub_distrib, hb, ← hsum] at hsumerr
  exact hsumerr.trans_eq hE
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_uniform_rpow_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖) :
    w ∉ criticalValues p ∧ inverseSpeed p w < ⊤ ∧
      |(inverseSpeed p w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| ≤
        (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
          ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
  have hn0 : p.natDegree ≠ 0 := by omega
  have hnR : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hn1 : 1 ≤ p.natDegree := by omega
  have hnR2 : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  have hK : 0 ≤ (p.natDegree - 1 : ℝ) * C₀ := mul_nonneg (by linarith) hC
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) hw
  let s := ‖w‖ ^ (p.natDegree : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos hw0 _
  have hspow : s ^ p.natDegree = ‖w‖ := Real.rpow_inv_natCast_pow hw0.le hn0
  obtain ⟨hr, hf, H⟩ := inverseSpeed_uniform_error p hp hn hcenter C₀ hC hc w hw s hs hspow
  refine ⟨hr, hf, ?_⟩
  have hm : 1 / s ^ (p.natDegree - 1) = ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hs.le]
    dsimp only [s]
    rw [← Real.rpow_mul hw0.le]
    congr 1
    rw [Nat.cast_sub hn1, Nat.cast_one]
    field_simp
    ring
  have he : (s ^ (p.natDegree + 1))⁻¹ = ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hs.le]
    dsimp only [s]
    rw [← Real.rpow_mul hw0.le]
    congr 1
    push_cast
    field_simp
    ring
  simpa only [hm, div_eq_mul_inv, he] using H
end EHP
end
section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem power_tail_lintegral_le (μ : Measure ℂ) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hgrowth : ∀ r > 0, μ (closedBall 0 r) ≤ ENNReal.ofReal (C₀ * r))
    (x R : ℝ) (hx : 0 < x) (hR : 0 < R) :
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
      ENNReal.ofReal (2 * C₀ * R ^ (-x) / (1 - (2 : ℝ) ^ (-x))) := by
  let A : ℕ → Set ℂ := fun k =>
    {w | (2 : ℝ) ^ k * R ≤ ‖w‖ ∧ ‖w‖ < 2 ^ (k + 1) * R}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcover : {w : ℂ | R ≤ ‖w‖} ⊆ ⋃ k, A k := by
    intro w hw
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
      ((le_div_iff₀ hR).mpr (by simpa using hw)) (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨k, (le_div_iff₀ hR).mp hk, (div_lt_iff₀ hR).mp hk'⟩
  let q : ℝ := 2 ^ (-x)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm (k : ℕ) :
      (∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
        ENNReal.ofReal (2 * C₀ * R ^ (-x) * q ^ k) := by
    have hrk : 0 < (2 : ℝ) ^ k * R := by positivity
    have hrk' : 0 < (2 : ℝ) ^ (k + 1) * R := by positivity
    calc
      (∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
          ∫⁻ _w in A k, ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-1 - x)) ∂μ := by
        apply setLIntegral_mono' (hA k)
        intro w hw
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hrk hw.1 (by linarith))
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-1 - x)) *
          ENNReal.ofReal (C₀ * (2 ^ (k + 1) * R)) := by
        rw [setLIntegral_const]
        apply mul_le_mul_of_nonneg_left _ zero_le
        exact (measure_mono (fun w hw =>
          show w ∈ closedBall (0 : ℂ) (2 ^ (k + 1) * R) by
            simpa only [mem_closedBall, dist_zero_right] using hw.2.le)).trans
              (hgrowth _ hrk')
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : -1 - x = -1 + (-x) := by ring
        rw [Real.mul_rpow (by positivity) hR.le, hexp,
          Real.rpow_add (by positivity : (0 : ℝ) < 2 ^ k),
          Real.rpow_add hR, Real.rpow_neg_one, Real.rpow_neg_one,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (k : ℝ) (-x), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          pow_succ]
        dsimp only [q]
        field_simp
  have hs : Summable (fun k : ℕ => 2 * C₀ * R ^ (-x) * q ^ k) :=
    (summable_geometric_of_abs_lt_one (by rwa [abs_of_pos hq0])).mul_left _
  calc
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
        ∫⁻ w in ⋃ k, A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ :=
      lintegral_mono_set hcover
    _ ≤ ∑' k, ∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * C₀ * R ^ (-x) * q ^ k) :=
      ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
        tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_of_pos hq0])]
      rfl
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_pair_rpow_error (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖) :
    |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ≤
      2 * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
  have Hp := (inverseSpeed_uniform_rpow_error p hp hn hcp C₀ hC hpc w hw).2.2
  have Hq := (inverseSpeed_uniform_rpow_error q hq (by rwa [hd]) hcq C₀ hC hqc w
    (by simpa only [hd] using hw)).2.2
  rw [hd] at Hq
  calc
    |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ≤
        |(inverseSpeed p w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| +
        |(inverseSpeed q w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| := by
      simpa only [abs_sub_comm (‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1))] using
        abs_sub_le (inverseSpeed p w).toReal
          (‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)) (inverseSpeed q w).toReal
    _ ≤ _ := by linarith
theorem inverseSpeed_pair_circle_tail (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0)
    (R : ℝ) (hR : 0 < R)
    (hlarge : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < R) :
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖},
      ENNReal.ofReal |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
        ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t))) ≤
      ENNReal.ofReal (8 * Real.pi *
        (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        R ^ (-(p.natDegree : ℝ)⁻¹) / (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))) := by
  let K := ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  have hK : 0 ≤ K := mul_nonneg (by positivity) (mul_nonneg (by linarith) hC)
  have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have H := power_tail_lintegral_le
    ((μH[1] : Measure ℂ).restrict (circleThroughZero a t))
    (2 * Real.pi) (by positivity) (circleThroughZero_measure_growth a ha t ht)
    (p.natDegree : ℝ)⁻¹ R hx hR
  calc
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖},
      ENNReal.ofReal |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
        ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t))) ≤
        ∫⁻ w in {w : ℂ | R ≤ ‖w‖},
          ENNReal.ofReal (2 * K) * ENNReal.ofReal (‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹))
            ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t)) := by
      apply setLIntegral_mono' (isClosed_le continuous_const continuous_norm).measurableSet
      intro w hw
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (inverseSpeed_pair_rpow_error p q hp hq hn hd hcp hcq C₀ hC hpc hqc w
          (hlarge.trans_le hw))
    _ ≤ ENNReal.ofReal (2 * K) *
        ENNReal.ofReal (2 * (2 * Real.pi) * R ^ (-(p.natDegree : ℝ)⁻¹) /
          (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left H zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [K]
      ring
end EHP
end
section
open MeasureTheory
open scoped ENNReal
namespace EHP
theorem abs_toReal_lintegral_sub_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ≥0∞)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf : (∫⁻ z, f z ∂μ) ≠ ⊤) (hg : (∫⁻ z, g z ∂μ) ≠ ⊤) :
    |(∫⁻ z, f z ∂μ).toReal - (∫⁻ z, g z ∂μ).toReal| ≤
      (∫⁻ z, ENNReal.ofReal |(f z).toReal - (g z).toReal| ∂μ).toReal := by
  rw [← integral_toReal hfm (ae_lt_top' hfm hf),
    ← integral_toReal hgm (ae_lt_top' hgm hg),
    ← integral_sub (integrable_toReal_of_lintegral_ne_top hfm hf)
      (integrable_toReal_of_lintegral_ne_top hgm hg)]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_lintegral_norm (μ := μ) (fun z => (f z).toReal - (g z).toReal))
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
theorem inverse_circleThroughZero_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) :
    μH[1] (p.eval ⁻¹' circleThroughZero a t) < ⊤ := by
  rw [inverse_circleThroughZero_eq_lemniscate p a ha t ht]
  apply length_lt_top
  simpa only [natDegree_sub_C, natDegree_C_mul (Complex.ofReal_ne_zero.mpr ht)] using hn
theorem clippedCircleInverse_eq_preimage (p : ℂ[X]) (a : ℂ) (t R : ℝ) :
    clippedCircleInverse p a t R = p.eval ⁻¹' (closedBall 0 R ∩ circleThroughZero a t) := by
  ext z
  simp only [clippedCircleInverse, mem_ofPred_eq, mem_preimage, mem_inter_iff,
    mem_closedBall, dist_zero_right, and_comm]
theorem inverse_circleThroughZero_length_split (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) (R : ℝ) :
    (μH[1] (p.eval ⁻¹' circleThroughZero a t)).toReal =
      (μH[1] (clippedCircleInverse p a t R)).toReal +
      (μH[1] (p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal := by
  let S := p.eval ⁻¹' circleThroughZero a t
  let A := p.eval ⁻¹' closedBall (0 : ℂ) R
  have hfinite : μH[1] S < ⊤ := inverse_circleThroughZero_length_lt_top p hn a ha t ht
  have hA : MeasurableSet A := p.continuous.measurable isClosed_closedBall.measurableSet
  have H := measure_inter_add_sdiff (μ := μH[1]) S hA
  have h₁ : μH[1] (S ∩ A) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hfinite).ne
  have h₂ : μH[1] (S \ A) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hfinite).ne
  have he₁ : S ∩ A = clippedCircleInverse p a t R := by
    rw [clippedCircleInverse_eq_preimage]
    ext z
    exact and_comm
  have he₂ : S \ A = p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t) := by
    ext z
    exact and_comm
  have Hr := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add h₁ h₂, he₁, he₂] at Hr
  exact Hr.symm
theorem circle_tail_length_difference_le (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0)
    (R : ℝ) (hR : 0 < R)
    (hlarge : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < R) :
    |(μH[1] (p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal -
      (μH[1] (q.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal| ≤
      8 * Real.pi * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        R ^ (-(p.natDegree : ℝ)⁻¹) / (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹)) := by
  have hnp : 0 < p.natDegree := by omega
  have hnq : 0 < q.natDegree := by rwa [hd]
  let S := (closedBall (0 : ℂ) R)ᶜ ∩ circleThroughZero a t
  let μ := (μH[1] : Measure ℂ).restrict S
  have hclosed : MeasurableSet (closedBall (0 : ℂ) R) := isClosed_closedBall.measurableSet
  have hpint : μH[1] (p.eval ⁻¹' S) = ∫⁻ w, inverseSpeed p w ∂μ :=
    inverse_length_compact_inter p hnp _ (isCompact_circleThroughZero a ha t ht)
      (circleThroughZero_length_lt_top a ha t ht) _ hclosed.compl
  have hqint : μH[1] (q.eval ⁻¹' S) = ∫⁻ w, inverseSpeed q w ∂μ :=
    inverse_length_compact_inter q hnq _ (isCompact_circleThroughZero a ha t ht)
      (circleThroughZero_length_lt_top a ha t ht) _ hclosed.compl
  have hpf : (∫⁻ w, inverseSpeed p w ∂μ) ≠ ⊤ := by
    rw [← hpint]
    exact ((measure_mono (preimage_mono inter_subset_right)).trans_lt
      (inverse_circleThroughZero_length_lt_top p hnp a ha t ht)).ne
  have hqf : (∫⁻ w, inverseSpeed q w ∂μ) ≠ ⊤ := by
    rw [← hqint]
    exact ((measure_mono (preimage_mono inter_subset_right)).trans_lt
      (inverse_circleThroughZero_length_lt_top q hnq a ha t ht)).ne
  have H := abs_toReal_lintegral_sub_le μ (inverseSpeed p) (inverseSpeed q)
    (inverseSpeed_measurable p hnp).aemeasurable (inverseSpeed_measurable q hnq).aemeasurable hpf hqf
  have Hinter : (∫⁻ w, ENNReal.ofReal
      |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ∂μ) ≤
      ∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal
        |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
          ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t)) := by
    change (∫⁻ w in S, _ ∂(μH[1] : Measure ℂ)) ≤ _
    rw [show S = (closedBall (0 : ℂ) R)ᶜ ∩ circleThroughZero a t from rfl,
      ← Measure.restrict_restrict hclosed.compl]
    apply lintegral_mono_set
    intro w hw
    exact (lt_of_not_ge (by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right] using hw)).le
  have Hbound := Hinter.trans
    (inverseSpeed_pair_circle_tail p q hp hq hn hd hcp hcq C₀ hC hpc hqc a ha t ht R hR hlarge)
  have Hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top Hbound
  rw [ENNReal.toReal_ofReal] at Hreal
  · simpa only [← hpint, ← hqint, S] using H.trans Hreal
  · have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
    have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hden : 0 < 1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hx))
    have hK : 0 ≤ (p.natDegree - 1 : ℝ) * C₀ := mul_nonneg (by linarith) hC
    positivity
end EHP
end
section
open Filter
open scoped Topology
namespace EHP
theorem tendsto_of_uniform_cutoff (F : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (g E : ℝ → ℝ) (L R₀ : ℝ)
    (hclip : ∀ R > R₀, Tendsto (f R) atTop (𝓝 (g R)))
    (herror : ∀ R > R₀, ∀ k, |F k - f R k| ≤ E R)
    (hE : Tendsto E atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto F atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have heps : 0 < ε / 3 := by positivity
  have he := (Metric.tendsto_nhds.mp hE) (ε / 3) heps
  have hg' := (Metric.tendsto_nhds.mp hg) (ε / 3) heps
  obtain ⟨R, hR, heR, hgR⟩ := ((eventually_gt_atTop R₀).and (he.and hg')).exists
  have hf := (Metric.tendsto_nhds.mp (hclip R hR)) (ε / 3) heps
  filter_upwards [hf] with k hk
  rw [Real.dist_eq] at heR hgR hk ⊢
  rw [sub_zero] at heR
  have H := abs_sub_le (F k) (f R k) L
  have H' := abs_sub_le (f R k) (g R) L
  have Herr := herror R hR k
  have HE : E R < ε / 3 := (le_abs_self (E R)).trans_lt heR
  linarith
end EHP
end
section
open Polynomial MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem exists_common_coefficient_bound (P : ℕ → ℂ[X]) (p q : ℂ[X])
    (hd : ∀ k, (P k).natDegree = p.natDegree) (hdq : q.natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ k j, j < (P k).natDegree → ‖(P k).coeff j‖ ≤ C₀) ∧
      ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀ := by
  let v : ℕ → Fin p.natDegree → ℂ := fun k j => (P k).coeff j
  have hv : Tendsto v atTop (𝓝 (fun j : Fin p.natDegree => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₁, hC₁, hbound⟩ := hv.cauchySeq.isBounded_range.exists_pos_norm_le
  let b : Fin p.natDegree → ℂ := fun j => q.coeff j
  refine ⟨C₁ + ‖b‖, by positivity, ?_, ?_⟩
  · intro k j hj
    have hjn : j < p.natDegree := by rwa [hd k] at hj
    exact ((norm_le_pi_norm (v k) ⟨j, hjn⟩).trans
      (hbound (v k) ⟨k, rfl⟩)).trans (by linarith [norm_nonneg b])
  · intro j hj
    have hjn : j < p.natDegree := by rwa [hdq] at hj
    exact (norm_le_pi_norm b ⟨j, hjn⟩).trans (by linarith)
theorem tendsto_circle_inverse_length_difference
    (P : ℕ → ℂ[X]) (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hdq : q.natDegree = p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hcenter : ∀ k, IsCentered (P k)) (hcenterq : IsCentered q)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun k =>
      (μH[1] (q.eval ⁻¹' circleThroughZero (A k) (T k))).toReal -
      (μH[1] ((P k).eval ⁻¹' circleThroughZero (A k) (T k))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a) - affineLineDeficit q 0 (conj a))) := by
  have hnp : 0 < p.natDegree := by omega
  have hnq : 0 < q.natDegree := by rwa [hdq]
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hnp
  obtain ⟨C₀, hC, hcP, hcq⟩ := exists_common_coefficient_bound P p q hd hdq hc
  let B := (p.natDegree + 1 : ℝ) * (C₀ + 1) *
    (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree
  let K := 8 * Real.pi * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀))
  let E : ℝ → ℝ := fun R => K * (R ^ p.natDegree) ^ (-(p.natDegree : ℝ)⁻¹) /
    (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))
  let f : ℝ → ℕ → ℝ := fun R k =>
    (μH[1] (clippedCircleInverse q (A k) (T k) (R ^ p.natDegree))).toReal -
    (μH[1] (clippedCircleInverse (P k) (A k) (T k) (R ^ p.natDegree))).toReal
  let g : ℝ → ℝ := fun R =>
    (μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree))).toReal -
    (μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree))).toReal
  apply tendsto_of_uniform_cutoff _ f g E _ (max 1 B)
  · intro R hR
    have hRpos : 0 < R := lt_trans (by norm_num : (0 : ℝ) < 1)
      ((le_max_left 1 B).trans_lt hR)
    have hpfin := clippedCircle_zero_length_lt_top p hp hnp a ha R
    have hqfin : μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree)) < ⊤ := by
      simpa only [hdq] using clippedCircle_zero_length_lt_top q hq hnq a ha R
    have HP := (ENNReal.tendsto_toReal hpfin.ne).comp
      (tendsto_clippedCircle_length P p hp hnp hP hd hc A a hA ha haT T hT hTlim
        (R ^ p.natDegree) (pow_nonneg hRpos.le _))
    have HQ := (ENNReal.tendsto_toReal hqfin.ne).comp
      (tendsto_clippedCircle_length (fun _ => q) q hq hnq (fun _ => hq) (fun _ => rfl)
        (fun _ => tendsto_const_nhds) A a hA ha haT T hT hTlim
          (R ^ p.natDegree) (pow_nonneg hRpos.le _))
    exact HQ.sub HP
  · intro R hR k
    have hR1 : 1 < R := (le_max_left 1 B).trans_lt hR
    have hRpos : 0 < R := lt_trans (by norm_num) hR1
    have hpow : R ≤ R ^ p.natDegree := by
      simpa only [pow_one] using pow_le_pow_right₀ hR1.le (show 1 ≤ p.natDegree by omega)
    have hlarge : B < R ^ p.natDegree := ((le_max_right 1 B).trans_lt hR).trans_le hpow
    have H := circle_tail_length_difference_le (P k) q (hP k) hq
      (by simpa only [hd k] using hn) (by rw [hdq, hd k])
      (hcenter k) hcenterq C₀ hC.le (hcP k) hcq (A k) (hA k) (T k) (hT k)
      (R ^ p.natDegree) (pow_pos hRpos _) (by simpa only [hd k] using hlarge)
    rw [hd k] at H
    dsimp only [f, E, K]
    rw [inverse_circleThroughZero_length_split q hnq (A k) (hA k) (T k) (hT k)
        (R ^ p.natDegree),
      inverse_circleThroughZero_length_split (P k) (hnP k) (A k) (hA k) (T k) (hT k)
        (R ^ p.natDegree)]
    convert H using 1
    rw [abs_sub_comm]
    congr 1
    ring
  · have hnR : (0 : ℝ) < p.natDegree := by exact_mod_cast hnp
    have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr hnR
    have H := (((tendsto_rpow_neg_atTop hx).comp
      (tendsto_pow_atTop hnp.ne')).const_mul K).div_const
        (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))
    simpa only [mul_zero, zero_div, Function.comp_def, E] using H
  · exact tendsto_clippedLine_length_difference p q hp hq hnp hdq a ha
end EHP
end
section
open Polynomial
open scoped Pointwise
namespace EHP
theorem criticalValues_add_C (p : ℂ[X]) (k : ℂ) :
    criticalValues (p + C k) = (fun v => v + k) '' criticalValues p := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨p.eval ζ, ⟨ζ, ?_, rfl⟩, ?_⟩
    · simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using hζ
    · simp only [eval_add, eval_C]
  · rintro ⟨v, ⟨ζ, hζ, rfl⟩, rfl⟩
    refine ⟨ζ, ?_, ?_⟩
    · simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using hζ
    · simp only [eval_add, eval_C]
theorem criticalValues_diam_add_C (p : ℂ[X]) (k : ℂ) :
    Metric.diam (criticalValues (p + C k)) = Metric.diam (criticalValues p) := by
  rw [criticalValues_add_C]
  exact (isometry_add_right k).diam_image _
theorem criticalValues_affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    criticalValues (affineNormalizedPolynomial p a b) =
      (fun v => (a ^ p.natDegree)⁻¹ * v) '' criticalValues p := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨p.eval (a * ζ + b), ⟨a * ζ + b, ?_, rfl⟩, ?_⟩
    · exact (affineNormalizedPolynomial_critical p a b ζ ha).mp hζ
    · exact (affineNormalizedPolynomial_eval p a b ζ).symm
  · rintro ⟨v, ⟨ζ, hζ, rfl⟩, rfl⟩
    have hc : a * ((ζ - b) / a) + b = ζ := by field_simp; ring
    refine ⟨(ζ - b) / a, ?_, ?_⟩
    · change IsCriticalPoint (affineNormalizedPolynomial p a b) ((ζ - b) / a)
      rw [affineNormalizedPolynomial_critical p a b _ ha, hc]
      exact hζ
    · change (affineNormalizedPolynomial p a b).eval ((ζ - b) / a) = (a ^ p.natDegree)⁻¹ * p.eval ζ
      rw [affineNormalizedPolynomial_eval, hc]
theorem criticalValues_diam_affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    Metric.diam (criticalValues (affineNormalizedPolynomial p a b)) =
      (‖a‖ ^ p.natDegree)⁻¹ * Metric.diam (criticalValues p) := by
  rw [criticalValues_affineNormalizedPolynomial p a b ha]
  change Metric.diam ((a ^ p.natDegree)⁻¹ • criticalValues p) = _
  rw [diam_smul₀, norm_inv, norm_pow]
end EHP
end
section
open Polynomial
namespace EHP
theorem binomial_real_root_negative (a b : ℝ) (j : ℕ) (hab : 0 < a * b)
    (x : ℝ) (hx : (C a * X ^ j + C b).eval x = 0) : x < 0 := by
  have hdiv : 0 < b / a := by
    rcases mul_pos_iff.mp hab with h | h
    · exact div_pos h.2 h.1
    · exact div_pos_of_neg_of_neg h.2 h.1
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have hxpow : x ^ j = -b / a := by
    apply (eq_div_iff ha).mpr
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    nlinarith [hx]
  by_contra hn
  have hpow := pow_nonneg (le_of_not_gt hn) j
  rw [hxpow, neg_div] at hpow
  linarith
theorem binomial_real_roots_card_le_one (a b : ℝ) (j : ℕ) (hj : 0 < j)
    (hab : 0 < a * b) : (C a * X ^ j + C b).roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
  have hy0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)
  have hxneg := binomial_real_root_negative a b j hab x hx0
  have hyneg := binomial_real_root_negative a b j hab y hy0
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have he : x ^ j = y ^ j := by
    apply mul_left_cancel₀ ha
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx0 hy0
    linarith
  have habs : |x| = |y| := (pow_left_inj₀ (abs_nonneg x) (abs_nonneg y) hj.ne').mp (by
    rw [← abs_pow, ← abs_pow, he])
  rw [abs_of_neg hxneg, abs_of_neg hyneg] at habs
  linarith
theorem binomial_real_roots_simple (a b : ℝ) (j : ℕ) (hj : 0 < j)
    (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ)
    (hx : (C a * X ^ j + C b).eval x = 0) :
    (C a * X ^ j + C b).derivative.eval x ≠ 0 := by
  have hxne : x ≠ 0 := by
    intro he
    simp only [he, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      zero_pow hj.ne', mul_zero, zero_add] at hx
    exact hb hx
  simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_C,
    add_zero, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero ha (mul_ne_zero (Nat.cast_ne_zero.mpr hj.ne') (pow_ne_zero _ hxne))
end EHP
end
section
open Polynomial Filter Set
open scoped Topology
namespace EHP
theorem exists_positive_unit_coefficient_scale (n : ℕ) (a : Fin n → ℂ) (ha : a ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hex : ∃ j, a j ≠ 0 := by
    by_contra h
    apply ha
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  have haj : 0 < ‖a j‖ := norm_pos_iff.mpr hj
  let S : ℝ := max 1 (1 / ‖a j‖)
  have hS1 : 1 ≤ S := le_max_left _ _
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hpow : S ≤ S ^ (n - j.val) := by
    simpa only [pow_one] using pow_le_pow_right₀ hS1 (by omega : 1 ≤ n - j.val)
  have hbase : 1 ≤ S * ‖a j‖ := (div_le_iff₀ haj).mp (le_max_right 1 (1 / ‖a j‖))
  have hlarge : 1 ≤ ‖scaledCoefficients n S a‖ := by
    apply le_trans _ (norm_le_pi_norm (scaledCoefficients n S a) j)
    simp only [scaledCoefficients, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hS0]
    exact hbase.trans (mul_le_mul_of_nonneg_right hpow haj.le)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hS0.le
    ((continuous_scaledCoefficients n a).norm.continuousOn)
    (show (1 : ℝ) ∈ Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n S a‖) by
      exact ⟨by simp, hlarge⟩)
  have hspos : 0 < s := by
    apply lt_of_le_of_ne hs.1
    intro hz
    simp only [← hz, scaledCoefficients_zero, norm_zero, zero_ne_one] at he
  exact ⟨s, hspos, he⟩
end EHP
end
section
open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem critical_circle_direction_norm (v : ℂ) (hv : ‖v‖ = 1) :
    ‖-I * conj v‖ = 1 := by simp only [norm_mul, norm_neg, norm_I, norm_conj, hv, one_mul]
theorem critical_circle_center (v : ℂ) : I * conj (-I * conj v) = -v := by
  simp only [map_mul, map_neg, conj_I, neg_neg, starRingEnd_self_apply,
    ← mul_assoc, I_mul_I, neg_one_mul]
theorem scaled_coefficients_eval (n : ℕ) (a : Fin n → ℂ) (s : ℝ) (hs : s ≠ 0) (z : ℂ) :
    (monicFromCoefficients n (scaledCoefficients n s a)).eval z =
      (s : ℂ) ^ n * (monicFromCoefficients n a).eval ((s : ℂ)⁻¹ * z) := by
  rw [monicFromCoefficients_scaled n s hs]
  simp only [eval_mul, eval_C, eval_comp, eval_X]
theorem scaled_coefficients_inverse_circle (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    (monicFromCoefficients n (scaledCoefficients n s a)).eval ⁻¹'
      circleThroughZero (-I * conj v) (s ^ n)⁻¹ =
        (s : ℂ) • lemniscate (monicFromCoefficients n a + C v) := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hsn : (s : ℂ) ^ n ≠ 0 := pow_ne_zero n hsc
  have ht : (s ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hs.ne')
  have hmem (z : ℂ) :
      (monicFromCoefficients n (scaledCoefficients n s a)).eval z ∈
        circleThroughZero (-I * conj v) (s ^ n)⁻¹ ↔
      (s : ℂ)⁻¹ * z ∈ lemniscate (monicFromCoefficients n a + C v) := by
    rw [circleThroughZero_norm_equivalence _ _ (critical_circle_direction_norm v hv) _ ht,
      scaled_coefficients_eval n a s hs.ne' z, critical_circle_center,
      ofReal_inv, ofReal_pow, ← mul_assoc, inv_mul_cancel₀ hsn, one_mul, sub_neg_eq_add]
    simp only [mem_lemniscate, eval_add, eval_C]
  change _ = (fun z : ℂ => (s : ℂ) * z) '' _
  ext z
  constructor
  · intro hz
    exact ⟨(s : ℂ)⁻¹ * z, (hmem z).mp hz,
      by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hsc, one_mul]⟩
  · rintro ⟨w, hw, rfl⟩
    apply (hmem _).mpr
    simpa only [← mul_assoc, inv_mul_cancel₀ hsc, one_mul] using hw
theorem scaled_coefficients_circle_length (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    μH[1] ((monicFromCoefficients n (scaledCoefficients n s a)).eval ⁻¹'
      circleThroughZero (-I * conj v) (s ^ n)⁻¹) =
        ENNReal.ofReal s * length (monicFromCoefficients n a + C v) := by
  rw [scaled_coefficients_inverse_circle n a s hs v hv,
    Measure.hausdorffMeasure_smul₀ zero_le_one (ofReal_ne_zero.mpr hs.ne')]
  simp only [NNReal.rpow_one]
  change (‖(s : ℂ)‖₊ : ℝ≥0∞) * length (monicFromCoefficients n a + C v) = _
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, norm_real, Real.norm_eq_abs, abs_of_pos hs]
theorem scaled_power_circle_length (n : ℕ) (hn : 0 < n)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero (-I * conj v) (s ^ n)⁻¹) =
      ENNReal.ofReal s * length (model n) := by
  have H := scaled_coefficients_circle_length n 0 s hs v hv
  have hz : scaledCoefficients n s (0 : Fin n → ℂ) = 0 := by
    ext j
    simp [scaledCoefficients]
  have hp : monicFromCoefficients n (0 : Fin n → ℂ) = X ^ n :=
    (monicFromCoefficients_eq_power_iff n 0).mpr rfl
  rw [hz, hp] at H
  have hl : length (X ^ n + C v) = length (model n) := by
    simpa only [extremalPolynomial, map_zero, sub_zero, map_neg, sub_neg_eq_add] using
      length_extremalPolynomial n hn 0 (-v) (by simpa only [norm_neg] using hv)
  simpa only [eval_pow, eval_X, hl] using H
end EHP
end
section
namespace EHP
theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_iterate_derivative_add (m : ℕ) (p q : ℂ[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem iterate_derivative_mul_eval_two (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p * q)).eval z =
      (Polynomial.derivative^[m] p).eval z * q.eval z +
        (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hs]
  · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [hp (m - j) (by omega)]
    simp
theorem iterate_derivative_sq_eval (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p ^ 2)).eval z =
      2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← Finset.sum_subset hs]
  · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
      Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
      Nat.choose_self, Nat.sub_self, eval_one]
    ring
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.1
    have hjne : j ≠ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp
theorem deformation_jet_algebra (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (deformationRemainder p)).eval z +
        (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
      (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
        (Polynomial.derivative^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
    (deformation_division p)
  rw [polynomial_iterate_derivative_add, eval_add,
    iterate_derivative_sq_eval p z m hm hp,
    iterate_derivative_mul_eval_two p.derivative (deformationQuotient p) z m hm] at H
  · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
    linear_combination -H
  · intro j hj
    have he : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he]
    exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_jet_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((Polynomial.derivative^[m] R).eval (φ β) +
        (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
  have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
    filter_upwards [hN] with t ht
    exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
  have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
    (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
      ((Polynomial.derivative^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => Polynomial.derivative^[m] (F t))
    (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [Function.iterate_succ_apply'] using H
theorem deformation_jet_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
        (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (deformationRemainder (F β)).natDegree < n + 1 := by
    have H := deformationRemainder_natDegree_lt (F β) (by omega)
    omega
  have H := polynomial_family_jet_hasDerivAt F (deformationRemainder (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [deformation_jet_algebra (F β) (φ β) m hm hlower] at H
theorem critical_jets_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, deformationQuotient]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply holomorphic_linear_ode_zero _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact deformation_jet_hasDerivAt n hn F φ β m hm
      (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem critical_multiplicity_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
    exact H
  have H := critical_jets_along_source_trajectory n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, Nat.zero_le]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
        change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
        rw [← Function.iterate_succ_apply]
        exact H (j + 1) (by omega) (by omega) β hβ)
    change M ≤ _
    omega
end EHP
end
section
open Polynomial Complex Set Metric
namespace EHP
theorem isCentered_sub_C (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) (v : ℂ) : IsCentered (p - C v) := by
  simp only [IsCentered, natDegree_sub_C, coeff_sub, coeff_C,
    if_neg (by omega : p.natDegree - 1 ≠ 0), sub_zero]
  exact hc
theorem scaled_coefficients_critical_iff (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : s ≠ 0) (ζ : ℂ) :
    IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ((s : ℂ) * ζ) ↔
      IsCriticalPoint (monicFromCoefficients n a) ζ := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  simp only [IsCriticalPoint, monicFromCoefficients_scaled n s hs, derivative_C_mul,
    derivative_comp, derivative_C_mul, derivative_X, mul_one, eval_mul, eval_C,
    eval_comp, eval_X, ← mul_assoc, inv_mul_cancel₀ hsc, one_mul, mul_eq_zero,
    pow_ne_zero n hsc, inv_ne_zero hsc, false_or, or_false]
theorem scaled_coefficients_preserves_critical_zero (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : s ≠ 0)
    (hz : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a)) :
    (0 : ℂ) ∈ criticalValues (monicFromCoefficients n (scaledCoefficients n s a)) := by
  obtain ⟨ζ, hζ, he⟩ := hz
  refine ⟨(s : ℂ) * ζ, (scaled_coefficients_critical_iff n a s hs ζ).mpr hζ, ?_⟩
  change (monicFromCoefficients n (scaledCoefficients n s a)).eval ((s : ℂ) * ζ) = 0
  change (monicFromCoefficients n a).eval ζ = 0 at he
  rw [scaled_coefficients_eval n a s hs, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr hs), one_mul, he, mul_zero]
theorem sub_critical_value_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : v ∈ criticalValues p) (ζ : ℂ)
    (hζ : IsCriticalPoint (p - C v) ζ) :
    ‖(p - C v).eval ζ‖ ≤ diam (criticalValues p) := by
  have hcrit : IsCriticalPoint p ζ := by
    simpa only [IsCriticalPoint, derivative_sub, derivative_C, sub_zero] using hζ
  have H := dist_le_diam_of_mem (criticalValues_finite p hn).isCompact.isBounded
    (show p.eval ζ ∈ criticalValues p from ⟨ζ, hcrit, rfl⟩) hv
  simpa only [dist_eq_norm, eval_sub, eval_C] using H
theorem sub_critical_value_has_zero (p : ℂ[X]) (v : ℂ) (hv : v ∈ criticalValues p) :
    (0 : ℂ) ∈ criticalValues (p - C v) := by
  obtain ⟨ζ, hζ, rfl⟩ := hv
  refine ⟨ζ, ?_, by simp only [eval_sub, eval_C, sub_self]⟩
  simpa only [IsCriticalPoint, derivative_sub, derivative_C, sub_zero] using hζ
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem real_root_bound_of_coefficient_bounds (p : ℝ[X]) (d : ℕ)
    (hd : p.natDegree ≤ d) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (htop : c ≤ |p.coeff d|) (hcoeff : ∀ j < d, |p.coeff j| ≤ C)
    (x : ℝ) (hx : p.eval x = 0) : |x| ≤ C / c + 1 := by
  have ht : p.coeff d ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc htop)
  have he : p.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hd ht
  have hp : p ≠ 0 := by intro hz; exact ht (by simp [hz])
  have hs : (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) ≤
      (⟨C, hC⟩ : ℝ≥0) := by
    apply Finset.sup_le
    intro j hj
    exact hcoeff j (by simpa [he] using hj)
  have hl : c ≤ ‖p.leadingCoeff‖ := by simpa [leadingCoeff, he, Real.norm_eq_abs] using htop
  have hb : (p.cauchyBound : ℝ) ≤ C / c + 1 := by
    simp only [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      coe_nnnorm]
    gcongr
    · exact_mod_cast hs
  exact (show |x| < (p.cauchyBound : ℝ) from
    Polynomial.IsRoot.norm_lt_cauchyBound hp hx).le.trans hb
theorem eventually_real_root_count_le_nhds {E : Type*} [TopologicalSpace E]
    (x₀ : E) [(𝓝 x₀).IsCountablyGenerated] (P : E → ℝ[X]) (d : ℕ)
    (hd : ∀ x, (P x).natDegree ≤ d)
    (hc : ∀ j, ContinuousAt (fun x => (P x).coeff j) x₀)
    (htop : (P x₀).coeff d ≠ 0)
    (hsimple : ∀ y, (P x₀).eval y = 0 → (P x₀).derivative.eval y ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (P x).roots.toFinset.card ≤ (P x₀).roots.toFinset.card := by
  classical
  let C : ℝ := (∑ j ∈ Finset.range (d + 1), |(P x₀).coeff j|) + 1
  let c : ℝ := |(P x₀).coeff d| / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcpos : 0 < c := half_pos (abs_pos.mpr htop)
  have htopbound : ∀ᶠ x in 𝓝 x₀, c ≤ |(P x).coeff d| := by
    have h := (hc d).abs.eventually (lt_mem_nhds (show c < |(P x₀).coeff d| by
      dsimp [c]; exact half_lt_self (abs_pos.mpr htop)))
    exact h.mono (fun x hx => hx.le)
  have hcoefficient : ∀ᶠ x in 𝓝 x₀, ∀ j < d, |(P x).coeff j| ≤ C := by
    have hsingle (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :
        ∀ᶠ x in 𝓝 x₀, |(P x).coeff j| ≤ C := by
      have hsum : |(P x₀).coeff j| ≤ ∑ i ∈ Finset.range (d + 1), |(P x₀).coeff i| :=
        Finset.single_le_sum (f := fun i => |(P x₀).coeff i|) (fun i _ => abs_nonneg _) hj
      have hless : |(P x₀).coeff j| < C := by dsimp [C]; linarith
      exact ((hc j).abs.eventually (gt_mem_nhds hless)).mono (fun x hx => hx.le)
    have hall := (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (d + 1)))).mpr hsingle
    filter_upwards [hall] with x hx j hj
    exact hx j (by simp; omega)
  by_contra hnot
  have hfreq : ∃ᶠ x in 𝓝 x₀, ¬ (P x).roots.toFinset.card ≤ (P x₀).roots.toFinset.card :=
    Filter.not_eventually.mp hnot
  have hgoodbad := hfreq.and_eventually (htopbound.and hcoefficient)
  obtain ⟨s, hs, hsb⟩ := exists_seq_forall_of_frequently hgoodbad
  have hzero : P x₀ ≠ 0 := by intro hz; exact htop (by simp [hz])
  have he := eventually_real_root_count_le (fun k => P (s k)) (P x₀) d
    (fun k => hd _) (hd _) hzero (fun j => (hc j).tendsto.comp hs)
    (C / c + 1) (by positivity)
    (fun k y hy => real_root_bound_of_coefficient_bounds (P (s k)) d (hd _) C c hC
      hcpos (hsb k).2.1 (hsb k).2.2 y hy) hsimple
  obtain ⟨k, hk⟩ := he.exists
  exact (hsb k).1 hk
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem realSlice_derivative_binomial (p : ℂ[X]) (hp : p.Monic) (m : ℕ)
    (hmn : m < p.natDegree)
    (hgap : ∀ j, m < j → j < p.natDegree → p.coeff j = 0) (u : ℂ) :
    derivative^[m] (realSlice p u 0) =
      C ((p.natDegree.descFactorial m : ℝ) * (u ^ p.natDegree).im) * X ^ (p.natDegree - m) +
      C ((m.factorial : ℝ) * (p.coeff m * u ^ m).im) := by
  ext j
  rw [coeff_iterate_derivative, realSlice_zero_coeff]
  simp only [nsmul_eq_mul, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  by_cases hj : j = 0
  · subst j
    simp [Nat.descFactorial_self, show 0 ≠ p.natDegree - m by omega]
  by_cases ht : j = p.natDegree - m
  · subst j
    simp [Nat.sub_add_cancel hmn.le, hp.coeff_natDegree,
      show p.natDegree - m ≠ 0 by omega]
  · have hz : p.coeff (j + m) = 0 := by
      by_cases hlt : j + m < p.natDegree
      · exact hgap (j + m) (by omega) hlt
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hj, ht, hz]
theorem exists_open_missing_intersections_of_coefficient (p : ℂ[X]) (hp : p.Monic)
    (m : ℕ) (hm : 0 < m) (hmn : m + 2 ≤ p.natDegree) (ha : p.coeff m ≠ 0)
    (hgap : ∀ j, m < j → j < p.natDegree → p.coeff j = 0) :
    ∃ θ ∈ Ioo 0 Real.pi, ∀ᶠ t : ℝ × ℝ in 𝓝 (θ, 0),
      realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1 := by
  obtain ⟨θ, hθ, hphase⟩ := exists_same_sign_slice_direction p.natDegree m
    (by omega) hm (by omega) (p.coeff m) ha
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let a : ℝ := (p.natDegree.descFactorial m : ℝ) * (u ^ p.natDegree).im
  let b : ℝ := (m.factorial : ℝ) * (p.coeff m * u ^ m).im
  let S : ℝ × ℝ → ℝ[X] := fun t =>
    realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2
  let P : ℝ × ℝ → ℝ[X] := fun t => derivative^[m] (S t)
  have hfac : 0 < (p.natDegree.descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : m ≤ p.natDegree)
  have hmfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hab : 0 < a * b := by
    have H := mul_pos (mul_pos hfac hmfac) hphase
    dsimp only [a, b, u]
    nlinarith [H]
  have hane : a ≠ 0 := (mul_ne_zero_iff.mp hab.ne').1
  have hbne : b ≠ 0 := (mul_ne_zero_iff.mp hab.ne').2
  have he : P (θ, 0) = C a * X ^ (p.natDegree - m) + C b :=
    realSlice_derivative_binomial p hp m (by omega) hgap u
  have hd (t : ℝ × ℝ) : (P t).natDegree ≤ p.natDegree - m :=
    (natDegree_iterate_derivative (S t) m).trans
      (Nat.sub_le_sub_right (realSlice_natDegree_le p _ _) m)
  have htop : (P (θ, 0)).coeff (p.natDegree - m) ≠ 0 := by
    rw [he]
    simpa only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C,
      ite_true, mul_one, if_neg (by omega : p.natDegree - m ≠ 0), add_zero] using! hane
  have hlocal := eventually_real_root_count_le_nhds (θ, (0 : ℝ)) P
    (p.natDegree - m) hd (fun j => (continuous_realSlice_derivative_coeff p m j).continuousAt)
    htop (by rw [he]; exact binomial_real_roots_simple a b _ (by omega) hane hbne)
  have hone : (P (θ, 0)).roots.toFinset.card ≤ 1 := by
    rw [he]
    exact binomial_real_roots_card_le_one a b _ (by omega) hab
  have hs0 : (S (θ, 0)).coeff p.natDegree ≠ 0 := by
    change (realSlice p u 0).coeff p.natDegree ≠ 0
    rw [realSlice_top_coeff p hp (Complex.exp_ne_zero _) 0]
    exact (mul_ne_zero_iff.mp hphase.ne').1
  have hnonzero : ∀ᶠ t in 𝓝 (θ, (0 : ℝ)), S t ≠ 0 := by
    have h := (continuous_realSlice_coeff p p.natDegree).continuousAt.eventually_ne hs0
    exact h.mono (fun t ht hz => ht (by change (S t).coeff p.natDegree = 0; rw [hz]; simp))
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hlocal, hnonzero] with t ht hst
  refine ⟨hst, ?_⟩
  have hr := real_root_count_le_iterated_derivative (S t) m
  change (S t).roots.toFinset.card ≤ (P t).roots.toFinset.card + m at hr
  change (S t).roots.toFinset.card ≤ p.natDegree - 1
  change (P t).roots.toFinset.card ≤ (P (θ, 0)).roots.toFinset.card at ht
  omega
end EHP
end
section
open MeasureTheory Polynomial
open scoped ENNReal NNReal
namespace EHP
def sliceRectangleIndicator (a b c d θ h : ℝ) : ℝ≥0∞ := by
  classical
  exact if θ ∈ Set.Ioo a b then if h ∈ Set.Ioo c d then 1 else 0 else 0
theorem lintegral_sliceRectangleIndicator_inner (a b c d θ : ℝ) :
    (∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      (Set.Ioo a b).indicator (fun _ => ENNReal.ofReal (d - c)) θ := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq, lintegral_indicator_const measurableSet_Ioo]
    simp [ht, Real.volume_Ioo]
  · simp [sliceRectangleIndicator, ht]
theorem lintegral_sliceRectangleIndicator (a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  simp_rw [lintegral_sliceRectangleIndicator_inner]
  rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  have hs : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Set.inter_eq_left.mpr hs, Real.volume_Ioo, mul_comm]
end EHP
end
section
open Polynomial Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_highest_nonconstant_lower_coefficient (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hnot : p ≠ X ^ p.natDegree + C (p.coeff 0)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ≤ p.natDegree ∧ p.coeff m ≠ 0 ∧
      ∀ j, m < j → j < p.natDegree → p.coeff j = 0 := by
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega)]
    exact hcenter
  have hd := natDegree_eraseLead_le_of_nextCoeff_eq_zero hnext
  have hm : 0 < p.eraseLead.natDegree := by
    by_contra h
    have hz : p.eraseLead.natDegree = 0 := by omega
    have he : p.eraseLead = C (p.coeff 0) := by
      rw [eq_C_of_natDegree_eq_zero hz, eraseLead_coeff_of_ne 0 (by omega)]
    have H := eraseLead_add_C_mul_X_pow p
    rw [he, hp.leadingCoeff, map_one, one_mul] at H
    exact hnot (by simpa only [add_comm] using H.symm)
  refine ⟨p.eraseLead.natDegree, hm, by omega, ?_, ?_⟩
  · have H := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hm)
    rwa [leadingCoeff, eraseLead_coeff_of_ne _ (by omega)] at H
  · intro j hj hjn
    rw [← eraseLead_coeff_of_ne j hjn.ne]
    exact coeff_eq_zero_of_natDegree_lt hj
theorem lineDeficit_pos_of_open_missing_intersections (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p)
    (θ₀ : ℝ) (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (hopen : ∀ᶠ t : ℝ × ℝ in 𝓝 (θ₀, 0),
      realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1) : 0 < lineDeficit p := by
  classical
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp
    (show {t : ℝ × ℝ | realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1} ∈ (𝓝 θ₀) ×ˢ (𝓝 (0 : ℝ)) by
      simpa only [← nhds_prod_eq, Filter.Eventually] using! hopen)
  obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨c, d, hcd, hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let a' := max a 0
  let b' := min b Real.pi
  have hab' : a' < b' := by
    dsimp [a', b']
    exact max_lt_iff.mpr ⟨lt_min (hab.1.trans hab.2) (hab.1.trans hθ₀.2),
      lt_min (hθ₀.1.trans hab.2) Real.pi_pos⟩
  have harea : 0 < ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hab'.le)]
    exact ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hab')
      (sub_pos.mpr (hcd.1.trans hcd.2)))
  have hbound := lineDeficit_ge_intersection_bound p hp hn hcenter
    (fun θ h => (1 / 2 : ℝ≥0∞) * sliceRectangleIndicator a' b' c d θ h) (by
      apply Filter.Eventually.of_forall
      intro θ h
      by_cases ht : θ ∈ Ioo a' b'
      · by_cases hh : h ∈ Ioo c d
        · have hu : θ ∈ U := hI ⟨lt_of_le_of_lt (le_max_left _ _) ht.1,
            lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
          have Hv := hUV (show (θ, h) ∈ U ×ˢ V from ⟨hu, hJ hh⟩)
          simp only [mem_setOf_eq] at Hv
          rw [polynomial_intersection_count_eq_root_card p θ h Hv.1]
          simp only [sliceRectangleIndicator, if_pos ht, if_pos hh, mul_one]
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
          apply ENNReal.le_sub_of_add_le_left (by simp)
          have Hc : ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞)
              + 1 ≤ (p.natDegree : ℝ≥0∞) := by
            exact_mod_cast (show (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card + 1
                ≤ p.natDegree by omega)
          exact Hc
        · simp [sliceRectangleIndicator, ht, hh]
      · simp [sliceRectangleIndicator, ht])
  have hi : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (1 / 2 : ℝ≥0∞) * sliceRectangleIndicator a' b' c d θ h) =
      (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c)) := by
    simp_rw [lintegral_const_mul' _ _ (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)]
    rw [lintegral_sliceRectangleIndicator a' b' c d (le_max_right _ _) (min_le_right _ _)]
  rw [hi] at hbound
  have hpositive : (0 : ℝ≥0∞) < (1 / 2) *
      (ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c)) := by
    apply pos_iff_ne_zero.mpr
    exact mul_ne_zero (by norm_num) harea.ne'
  exact ENNReal.ofReal_pos.mp (hpositive.trans_le hbound)
theorem lineDeficit_pos_of_not_power_plus_constant (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hnot : p ≠ X ^ p.natDegree + C (p.coeff 0)) : 0 < lineDeficit p := by
  obtain ⟨m, hm, hmn, ha, hgap⟩ :=
    exists_highest_nonconstant_lower_coefficient p hp hn hcenter hnot
  obtain ⟨θ, hθ, hopen⟩ :=
    exists_open_missing_intersections_of_coefficient p hp m hm hmn ha hgap
  exact lineDeficit_pos_of_open_missing_intersections p hp (by omega) hcenter θ hθ hopen
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def normalizedTargetDirection (n : ℕ) (a u : ℂ) : ℂ :=
  (a ^ n)⁻¹ * u * ((‖a‖ ^ n : ℝ) : ℂ)
theorem normalizedTargetDirection_norm (n : ℕ) (a u : ℂ) (ha : a ≠ 0) (hu : ‖u‖ = 1) :
    ‖normalizedTargetDirection n a u‖ = 1 := by
  simp [normalizedTargetDirection, norm_inv, norm_pow, hu, Complex.norm_real,
    pow_ne_zero _ (norm_ne_zero_iff.mpr ha)]
theorem affineNormalizedPolynomial_real_inverse (p : ℂ[X]) (a b w₀ u : ℂ) (ha : a ≠ 0) :
    affineRealInverse (affineNormalizedPolynomial p a b) ((a ^ p.natDegree)⁻¹ * w₀)
      (normalizedTargetDirection p.natDegree a u) =
      (fun z : ℂ => a * z + b) ⁻¹' affineRealInverse p w₀ u := by
  have hA : (a ^ p.natDegree)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
  have hr : ‖a‖ ^ p.natDegree ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  have hpoint (t : ℝ) : (a ^ p.natDegree)⁻¹ * w₀ +
      normalizedTargetDirection p.natDegree a u * (t : ℂ) =
      (a ^ p.natDegree)⁻¹ * (w₀ + u * ((‖a‖ ^ p.natDegree * t : ℝ) : ℂ)) := by
    simp only [normalizedTargetDirection, Complex.ofReal_mul]
    ring
  ext z
  change (∃ t : ℝ, (a ^ p.natDegree)⁻¹ * w₀ +
      normalizedTargetDirection p.natDegree a u * (t : ℂ) =
        (affineNormalizedPolynomial p a b).eval z) ↔
    ∃ t : ℝ, w₀ + u * (t : ℂ) = p.eval (a * z + b)
  constructor
  · rintro ⟨t, ht⟩
    rw [hpoint, affineNormalizedPolynomial_eval] at ht
    exact ⟨‖a‖ ^ p.natDegree * t, mul_left_cancel₀ hA ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨t / ‖a‖ ^ p.natDegree, ?_⟩
    rw [hpoint, affineNormalizedPolynomial_eval]
    have hcancel : ‖a‖ ^ p.natDegree * (t / ‖a‖ ^ p.natDegree) = t := by field_simp
    rw [hcancel, ht]
theorem affineLineDeficit_normalized (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (a b w₀ u : ℂ) (ha : a ≠ 0) (hu : ‖u‖ = 1) :
    affineLineDeficit (affineNormalizedPolynomial p a b) ((a ^ p.natDegree)⁻¹ * w₀)
      (normalizedTargetDirection p.natDegree a u) = ‖a‖⁻¹ * affineLineDeficit p w₀ u := by
  let q := affineNormalizedPolynomial p a b
  let w₁ := (a ^ p.natDegree)⁻¹ * w₀
  let u₁ := normalizedTargetDirection p.natDegree a u
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a b ha
  have hdeg : q.natDegree = p.natDegree := affineNormalizedPolynomial_natDegree p a b ha
  have hnq : 0 < q.natDegree := by simpa only [hdeg] using hn
  have hu₁ : ‖u₁‖ = 1 := normalizedTargetDirection_norm _ a u ha hu
  have hset : affineRealInverse q w₁ u₁ =
      (fun z : ℂ => a * z + b) ⁻¹' affineRealInverse p w₀ u :=
    affineNormalizedPolynomial_real_inverse p a b w₀ u ha
  have H := affineLineDeficit_crofton q hq hnq w₁ u₁ hu₁
  rw [hdeg, hset, missing_intersections_affine _ _ a b ha,
    ← affineLineDeficit_crofton p hp hn w₀ u hu] at H
  have hnonq := affineLineDeficit_nonneg q hq hnq w₁ u₁ hu₁
  have hnonp := affineLineDeficit_nonneg p hp hn w₀ u hu
  have Hreal := congrArg ENNReal.toReal H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖a‖⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * affineLineDeficit q w₁ u₁),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * affineLineDeficit p w₀ u)] at Hreal
  change affineLineDeficit q w₁ u₁ = ‖a‖⁻¹ * affineLineDeficit p w₀ u
  linarith
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal
namespace EHP
theorem affineLineTruncation_add_C (p : ℂ[X]) (c w₀ u : ℂ) (R : ℝ) :
    affineLineTruncation (p + C c) (w₀ + c) u R = affineLineTruncation p w₀ u R := by
  ext z
  simp only [affineLineTruncation, natDegree_add_C, Set.mem_preimage, Set.mem_image, eval_add, eval_C]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, by linear_combination he⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, by linear_combination he⟩
theorem affineLineDeficit_add_C (p : ℂ[X]) (c w₀ u : ℂ) :
    affineLineDeficit (p + C c) (w₀ + c) u = affineLineDeficit p w₀ u := by
  simp only [affineLineDeficit, natDegree_add_C, affineLineTruncation_add_C]
end EHP
end
section
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem critical_value_power_add_C (n : ℕ) (hn : 2 ≤ n) (v ζ : ℂ)
    (hζ : IsCriticalPoint (X ^ n + C v) ζ) :
    (X ^ n + C v).eval ζ = v := by
  have hnz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (n : ℂ) * ζ ^ (n - 1) = 0 := by
    simpa only [IsCriticalPoint, derivative_add, derivative_X_pow, derivative_C,
      add_zero, eval_mul, eval_C, eval_pow, eval_X] using hζ
  have hz : ζ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left hnz)
  simp [hz, show n ≠ 0 by omega]
theorem criticalValues_power_add_C_diam (n : ℕ) (hn : 2 ≤ n) (v : ℂ) :
    diam (criticalValues (X ^ n + C v)) = 0 := by
  apply diam_subsingleton
  rintro x ⟨ζ, hζ, rfl⟩ y ⟨η, hη, rfl⟩
  exact (critical_value_power_add_C n hn v ζ hζ).trans
    (critical_value_power_add_C n hn v η hη).symm
theorem lineDeficit_pos_of_critical_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hdiam : 0 < diam (criticalValues p)) : 0 < lineDeficit p := by
  apply lineDeficit_pos_of_not_power_plus_constant p hp hn hcenter
  intro he
  have hd := criticalValues_power_add_C_diam p.natDegree hn (p.coeff 0)
  have hz : diam (criticalValues p) = 0 := by rw [he]; exact hd
  linarith
theorem lineDeficit_eq_affine_zero_one (p : ℂ[X]) :
    lineDeficit p = affineLineDeficit p 0 1 := by
  have he (R : ℝ) : affineLineTruncation p 0 1 R = inverseLineTruncation p R := by
    simp only [affineLineTruncation, inverseLineTruncation, zero_add, one_mul]
  simp only [lineDeficit, affineLineDeficit, he]
theorem affineLineDeficit_pos_of_critical_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hdiam : 0 < diam (criticalValues p)) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    0 < affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0 < p.natDegree)
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) (by omega : p.natDegree ≠ 0)).mp
      (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hvnorm]; norm_num)
  let q := p - C w₀
  let Q := affineNormalizedPolynomial q v 0
  have hq : q.Monic := hp.sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hdq : q.natDegree = p.natDegree := natDegree_sub_C
  have hdQ : Q.natDegree = p.natDegree :=
    (affineNormalizedPolynomial_natDegree q v 0 hv0).trans hdq
  have hQ : Q.Monic := affineNormalizedPolynomial_monic q hq v 0 hv0
  have hcQ : IsCentered Q := by
    unfold IsCentered
    rw [hdQ]
    simp only [Q, affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul,
      comp_C_mul_X_coeff, q, coeff_sub, coeff_C,
      if_neg (by omega : p.natDegree - 1 ≠ 0)]
    change (v ^ (p - C w₀).natDegree)⁻¹ *
      ((p.coeff (p.natDegree - 1) - 0) * v ^ (p.natDegree - 1)) = 0
    rw [hcenter, sub_self, zero_mul, mul_zero]
  have hdia : diam (criticalValues Q) = diam (criticalValues p) := by
    rw [criticalValues_diam_affineNormalizedPolynomial q v 0 hv0, hvnorm, one_pow,
      inv_one, one_mul]
    simpa only [q, sub_eq_add_neg, ← map_neg] using criticalValues_diam_add_C p (-w₀)
  have hpositive := lineDeficit_pos_of_critical_diameter Q hQ (by omega) hcQ (by rwa [hdia])
  rw [lineDeficit_eq_affine_zero_one Q] at hpositive
  have hs := affineLineDeficit_normalized q hq (by omega) v 0 0 u hv0 hu
  have hdir : normalizedTargetDirection q.natDegree v u = 1 := by
    simp [normalizedTargetDirection, hdq, hv, hvnorm, hu0]
  rw [mul_zero, hdir, hvnorm, inv_one, one_mul] at hs
  change affineLineDeficit Q 0 1 = affineLineDeficit q 0 u at hs
  rw [hs] at hpositive
  have hadd : affineLineDeficit q 0 u = affineLineDeficit p w₀ u := by
    simpa only [q, sub_eq_add_neg, ← map_neg, add_neg_cancel] using
      affineLineDeficit_add_C p (-w₀) w₀ u
  rwa [hadd] at hpositive
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]
theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem roots_map_of_multiplicity_bounds (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : Set.InjOn f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      rw [Multiset.count_map_eq_count f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem finite_trajectories_eventually_injective (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H
theorem exists_local_mobius_critical_values (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := exists_local_mobius_lift n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := finite_trajectories_eventually_injective S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := critical_multiplicity_along_source_trajectory n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := roots_map_of_multiplicity_bounds p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
  rw [← hmap, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem analytic_multiset_product (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem mobius_flow_local_critical_values (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := exists_local_mobius_critical_values n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ
theorem mobius_flow_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, criticalResultant n (F β) w =
      ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => criticalResultant n (F β) w) U := by
    have H := (analytic_criticalResultant n w).comp ha (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change criticalResultant n (monicFromCoefficients n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
    apply analytic_multiset_product
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
      fun β hβ => (mobius_parameter_hasDerivAt (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := mobius_flow_local_critical_values n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
    ∃ z, IsCriticalPoint (F 0) z ∧ (F β).eval ζ = mobius β ((F 0).eval z) := by
  have H := mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [criticalResultant_eq_zero_of_critical n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem criticalResultant_eq_zero_iff (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w = 0 ↔ w ∈ criticalValues p := by
  rw [criticalResultant_eq_product n (by omega) p hp hd, Multiset.prod_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨ζ, hζ, he⟩ := Multiset.mem_map.mp h
    exact ⟨ζ, isRoot_of_mem_roots hζ, sub_eq_zero.mp he⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact Multiset.mem_map.mpr ⟨ζ,
      (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hζ, sub_self _⟩
theorem isClosed_prescribed_critical_value (n : ℕ) (hn : 2 ≤ n) (w : ℂ) :
    IsClosed {a : Fin n → ℂ | w ∈ criticalValues (monicFromCoefficients n a)} := by
  have he : {a : Fin n → ℂ | w ∈ criticalValues (monicFromCoefficients n a)} =
      {a : Fin n → ℂ | criticalResultant n (monicFromCoefficients n a) w = 0} := by
    ext a
    exact (criticalResultant_eq_zero_iff n hn _ (monicFromCoefficients_monic n a)
      (monicFromCoefficients_natDegree n a) w).symm
  rw [he]
  exact isClosed_eq (continuousOn_univ.mp (analytic_criticalResultant n w).continuousOn) continuous_const
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem power_affine_line_truncation_length (n : ℕ) (hn : 0 < n)
    (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (affineLineTruncation (X ^ n) 0 u R) = ENNReal.ofReal (2 * n * R) := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  let S := (fun z : ℂ => z ^ n) ⁻¹' (ofReal '' Icc (-(R ^ n)) (R ^ n))
  have he : affineLineTruncation (X ^ n) 0 u R = (fun z : ℂ => v * z) '' S := by
    ext z
    simp only [affineLineTruncation, natDegree_X_pow, mem_preimage, mem_image,
      zero_add, eval_pow, eval_X]
    constructor
    · rintro ⟨s, hs, he⟩
      refine ⟨v⁻¹ * z, ?_, by simp only [← mul_assoc, mul_inv_cancel₀ hv0, one_mul]⟩
      refine ⟨s, hs, ?_⟩
      dsimp only
      rw [mul_pow, inv_pow, hv, ← he]
      simp only [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨s, hs, he⟩
      dsimp only at he
      exact ⟨s, hs, by rw [mul_pow, hv, ← he]⟩
  have hi : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  rw [he, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  exact power_line_truncation_length n hn R hR
theorem affineLineDeficit_power (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) :
    affineLineDeficit (X ^ n) 0 u = 0 := by
  have H := tendsto_affineLineDeficit (X ^ n) (monic_X_pow n)
    (by simpa only [natDegree_X_pow] using hn) 0 u hu
  have he : (fun R : ℝ => 2 * (X ^ n : ℂ[X]).natDegree * R -
      (μH[1] (affineLineTruncation (X ^ n) 0 u R)).toReal) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [power_affine_line_truncation_length n hn u hu R hR,
      ENNReal.toReal_ofReal (by positivity), natDegree_X_pow, sub_self]
  exact tendsto_nhds_unique H (tendsto_congr' he |>.mpr tendsto_const_nhds)
theorem tendsto_circle_inverse_model_difference
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hcenter : ∀ k, IsCentered (P k))
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun k =>
      (μH[1] ((fun z : ℂ => z ^ p.natDegree) ⁻¹' circleThroughZero (A k) (T k))).toReal -
      (μH[1] ((P k).eval ⁻¹' circleThroughZero (A k) (T k))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a))) := by
  have hnp : 0 < p.natDegree := by omega
  have hqcenter : IsCentered (X ^ p.natDegree : ℂ[X]) := by
    simp only [IsCentered, natDegree_X_pow, coeff_X_pow,
      if_neg (show p.natDegree - 1 ≠ p.natDegree by omega)]
  have H := tendsto_circle_inverse_length_difference P p (X ^ p.natDegree) hp
    (monic_X_pow _) hn (natDegree_X_pow _) hP hd hcenter hqcenter hc A a hA ha haT T hT hTlim
  simpa only [eval_pow, eval_X, affineLineDeficit_power p.natDegree hnp (conj a)
    (by simpa using ha), sub_zero] using H
end EHP
end
section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem isClosed_centered_coefficients (n : ℕ) (hn : 0 < n) :
    IsClosed {a : Fin n → ℂ | IsCentered (monicFromCoefficients n a)} := by
  have heq : {a : Fin n → ℂ | IsCentered (monicFromCoefficients n a)} =
      {a | a ⟨n - 1, by omega⟩ = 0} := by
    ext a
    exact monicFromCoefficients_centered n hn a
  rw [heq]
  exact isClosed_eq (continuous_apply _) continuous_const
end EHP
end
section
open Polynomial Set Filter MeasureTheory Metric Complex
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem normalized_critical_zero_diameter_pos (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℂ) (hc : IsCentered (monicFromCoefficients n a))
    (ha : ‖a‖ = 1) (hz : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a)) :
    0 < diam (criticalValues (monicFromCoefficients n a)) := by
  obtain ⟨ε, hε, hg⟩ := exists_critical_value_lower_bound n hn
  obtain ⟨ζ, hζ, hval⟩ := hg a hc ha
  have H := dist_le_diam_of_mem
    (criticalValues_finite (monicFromCoefficients n a)
      (by rw [monicFromCoefficients_natDegree]; omega)).isCompact.isBounded
    (show (monicFromCoefficients n a).eval ζ ∈ criticalValues (monicFromCoefficients n a)
      from ⟨ζ, hζ, rfl⟩) hz
  rw [dist_zero_right] at H
  exact hε.trans (hval.trans_le H)
theorem exists_small_curvature_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) →
      ∀ A : ℂ, ‖A‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
      μH[1] ((monicFromCoefficients n a).eval ⁻¹' circleThroughZero A t) <
        μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero A t) := by
  classical
  by_contra! h
  have hex (k : ℕ) : ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) ∧
      ∃ A : ℂ, ‖A‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
        μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero A t) ≤
          μH[1] ((monicFromCoefficients n a).eval ⁻¹' circleThroughZero A t) :=
    h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han haz A hA t ht hts hbad using hex
  have hcompact := (isCompact_sphere (0 : Fin n → ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1)
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun k => show (a k, A k) ∈ sphere (0 : Fin n → ℂ) 1 ×ˢ sphere (0 : ℂ) 1 from
      ⟨by simpa only [mem_sphere, dist_zero_right] using han k,
       by simpa only [mem_sphere, dist_zero_right] using hA k⟩)
  have hlim₁ : Tendsto (fun k => a (φ k)) atTop (𝓝 b.1) := by
    simpa only using! (continuous_fst.tendsto b).comp hlim
  have hlim₂ : Tendsto (fun k => A (φ k)) atTop (𝓝 b.2) := by
    simpa only using! (continuous_snd.tendsto b).comp hlim
  have hcoeff (j : ℕ) : Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n b.1).coeff j)) :=
    (continuous_monicFromCoefficients_coeff n j).tendsto b.1 |>.comp hlim₁
  have hcenter : IsCentered (monicFromCoefficients n b.1) :=
    (isClosed_centered_coefficients n (by omega)).mem_of_tendsto hlim₁
      (Eventually.of_forall (fun k => hac (φ k)))
  have hnorm : ‖b.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hb.1
  have hzero : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n b.1) :=
    (isClosed_prescribed_critical_value n hn 0).mem_of_tendsto hlim₁
      (Eventually.of_forall (fun k => haz (φ k)))
  have hunit : ‖b.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hb.2
  have htlim : Tendsto (fun k => t (φ k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (ht (φ k)).le) (fun k => (hts (φ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hpositive := affineLineDeficit_pos_of_critical_diameter
    (monicFromCoefficients n b.1) (monicFromCoefficients_monic n b.1)
    (by rw [monicFromCoefficients_natDegree]; exact hn) hcenter
    (normalized_critical_zero_diameter_pos n hn b.1 hcenter hnorm hzero)
    0 (conj b.2) (by simpa only [norm_conj] using hunit)
  have H := tendsto_circle_inverse_model_difference
    (fun k => monicFromCoefficients n (a (φ k))) (monicFromCoefficients n b.1)
    (monicFromCoefficients_monic n b.1)
    (by rw [monicFromCoefficients_natDegree]; exact hn)
    (fun k => monicFromCoefficients_monic n (a (φ k)))
    (fun k => by simp only [monicFromCoefficients_natDegree])
    (fun k => hac (φ k)) hcoeff (fun k => A (φ k)) b.2
    (fun k => hA (φ k)) hunit hlim₂
    (fun k => t (φ k)) (fun k => (ht (φ k)).ne') htlim
  have hnonpos : affineLineDeficit (monicFromCoefficients n b.1) 0 (conj b.2) ≤ 0 := by
    apply le_of_tendsto H
    apply Eventually.of_forall
    intro k
    rw [monicFromCoefficients_natDegree]
    apply sub_nonpos.mpr
    apply ENNReal.toReal_mono
    · exact (inverse_circleThroughZero_length_lt_top
        (monicFromCoefficients n (a (φ k)))
        (by rw [monicFromCoefficients_natDegree]; omega)
        (A (φ k)) (hA (φ k)) (t (φ k)) (ht (φ k)).ne').ne
    · exact hbad (φ k)
  exact (not_le_of_gt hpositive) hnonpos
end EHP
end
section
open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
theorem exists_critical_cluster_strict_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      ∀ v : ℂ, v ∈ criticalValues p → ‖v‖ = 1 →
      diam (criticalValues p) < δ → p ≠ X ^ n + C v →
      length p < length (model n) := by
  obtain ⟨ε, hε, hg⟩ := exists_critical_value_lower_bound n hn
  obtain ⟨t₀, ht₀, hsmall⟩ := exists_small_curvature_comparison n hn
  refine ⟨ε * t₀, mul_pos hε ht₀, ?_⟩
  intro p hp hd hcenter v hcv hv hdiam hnot
  let q := p - C v
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp (by omega) v
  have hdq : q.natDegree = n := (natDegree_sub_C (p := p) (a := v)).trans hd
  let a := Polynomial.toFn n q
  have heqa : monicFromCoefficients n a = q := by
    have H := monicFromCoefficients_toFn q hq
    rw [hdq] at H
    exact H
  have headd : monicFromCoefficients n a + C v = p := by rw [heqa]; exact sub_add_cancel _ _
  have ha0 : a ≠ 0 := by
    intro hz
    have H := headd
    rw [hz, (monicFromCoefficients_eq_power_iff n 0).mpr rfl] at H
    exact hnot H.symm
  have hca : IsCentered (monicFromCoefficients n a) := by
    rw [heqa]
    exact isCentered_sub_C p (by omega) hcenter v
  have hza : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) := by
    rw [heqa]
    exact sub_critical_value_has_zero p v hcv
  obtain ⟨s, hs, hunit⟩ := exists_positive_unit_coefficient_scale n a ha0
  let b := scaledCoefficients n s a
  have hcb : IsCentered (monicFromCoefficients n b) :=
    scaledCoefficients_centered n (by omega) s a hca
  have hzb : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n b) :=
    scaled_coefficients_preserves_critical_zero n a s hs.ne' hza
  have hqbound : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ diam (criticalValues p) := by
    rw [heqa]
    exact sub_critical_value_bound p (by omega) v hcv
  obtain ⟨ζ, hζ, hval⟩ := hg b hcb hunit
  have hbval := scaledCoefficients_critical_bound n s hs a (diam (criticalValues p))
    hqbound ζ hζ
  have hgap : ε < s ^ n * diam (criticalValues p) := hval.trans_le hbval
  have hsn : 0 < s ^ n := pow_pos hs n
  have hcurv : (s ^ n)⁻¹ < t₀ := by
    rw [inv_eq_one_div, div_lt_iff₀ hsn]
    have H := mul_lt_mul_of_pos_left hdiam hsn
    have H' : ε * 1 < ε * (t₀ * s ^ n) := by nlinarith [H, hgap]
    nlinarith
  have H := hsmall b hcb hunit hzb (-I * conj v) (critical_circle_direction_norm v hv)
    (s ^ n)⁻¹ (inv_pos.mpr hsn) hcurv
  rw [scaled_coefficients_circle_length n a s hs v hv,
    scaled_power_circle_length n (by omega) s hs v hv, headd] at H
  by_contra h
  exact (not_le_of_gt H) (mul_le_mul_of_nonneg_left (le_of_not_gt h) (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s))
theorem exists_critical_cluster_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      ∀ v : ℂ, v ∈ criticalValues p → ‖v‖ = 1 → diam (criticalValues p) < δ →
      length p ≤ length (model n) ∧
        (length p = length (model n) ↔ p = X ^ n + C v) := by
  obtain ⟨δ, hδ, hstrict⟩ := exists_critical_cluster_strict_comparison n hn
  refine ⟨δ, hδ, ?_⟩
  intro p hp hd hc v hcv hv hdiam
  by_cases he : p = X ^ n + C v
  · have hl : length p = length (model n) := by
      rw [he]
      simpa only [extremalPolynomial, map_zero, sub_zero, map_neg, sub_neg_eq_add] using
        length_extremalPolynomial n (by omega) 0 (-v) (by simpa only [norm_neg] using hv)
    exact ⟨hl.le, ⟨fun _ => he, fun _ => hl⟩⟩
  · have hlt := hstrict p hp hd hc v hcv hv hdiam he
    exact ⟨hlt.le, ⟨fun h => (hlt.ne h).elim, fun h => (he h).elim⟩⟩
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem normalized_mobius_flow_spec (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) :
    let q := circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)
    q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧
      ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ = 1 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n (by omega) β hnorm
  dsimp only
  refine ⟨circleNormalizedPolynomial_monic (F β) (hF β hβ).1
      (by rw [(hF β hβ).2.1]; omega) β _ ha.ne',
    (circleNormalizedPolynomial_natDegree (F β) β _ ha.ne').trans (hF β hβ).2.1,
    circleNormalizedPolynomial_centered (F β) (hF β hβ).2.2
      (by rw [(hF β hβ).2.1]; exact hn) β _ ha.ne', ?_⟩
  rw [← (hF β hβ).2.1]
  apply circleNormalizedPolynomial_critical_on_unit_circle (F β)
    (by rw [(hF β hβ).2.1]; omega) β hnorm
  intro ζ hζ
  obtain ⟨w, hw, he⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht w hw => mobius_denominator_ne_zero (by simpa using ht)
      (hcv w ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega))).mp hw)).le)
    β hβ ζ hζ
  refine ⟨(F 0).eval w, ?_, he.symm⟩
  simpa only [mem_sphere, dist_zero_right] using hcv w hw
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
theorem criticalValues_nonempty_of_two_le (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (criticalValues p).Nonempty := by
  have hd : 0 < p.derivative.natDegree := by rw [natDegree_derivative]; omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root p.derivative
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨p.eval ζ, ζ, hζ, rfl⟩
theorem normalized_mobius_critical_value (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) (w : ℂ)
    (hw : w ∈ criticalValues
      (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β))) :
    ∃ v ∈ criticalValues (F 0),
      w + star β = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n (by omega) β hnorm
  obtain ⟨ζ, hζ, rfl⟩ := hw
  have hz := (circleNormalizedPolynomial_critical (F β) β ζ _ ha.ne').mp hζ
  obtain ⟨η, hη, he⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht z hz => mobius_denominator_ne_zero (by simpa using ht)
      (hcv z ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega))).mp hz)).le)
    β hβ _ hz
  refine ⟨(F 0).eval η, ⟨η, hη, rfl⟩, ?_⟩
  have hpowc : (circleNormalizationScale n β : ℂ) ^ n =
      ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hpow
  dsimp only
  rw [circleNormalizedPolynomial_eval, (hF β hβ).2.1, hpowc, he, sub_add_cancel]
theorem normalized_critical_values_in_ball (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) (R : ℝ) (hR : 0 < R)
    (hden : ∀ v ∈ criticalValues (F 0), (1 - ‖β‖ ^ 2) / R ≤ ‖1 - β * v‖) :
    criticalValues (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)) ⊆
      closedBall (-star β) R := by
  intro w hw
  obtain ⟨v, hv, he⟩ := normalized_mobius_critical_value n hn F hF hder hcv β hβ w hw
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcv ζ hζ
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have hdz : 0 < ‖1 - β * v‖ := norm_pos_iff.mpr (mobius_denominator_ne_zero hnorm hvnorm.le)
  have hb := (div_le_iff₀ hR).mp (hden v hv)
  simp only [mem_closedBall, dist_eq_norm, sub_neg_eq_add, he, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos ht, mobius, norm_div, hvnorm, mul_one_div]
  exact (div_le_iff₀ hdz).mpr (by nlinarith)
theorem exists_normalized_comparison_outside_poles (n : ℕ) (hn : 2 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ F : ℂ → ℂ[X],
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) →
      ∀ β ∈ ball (0 : ℂ) 1,
      (∀ v ∈ criticalValues (F 0), K * (1 - ‖β‖ ^ 2) ≤ ‖1 - β * v‖) →
      length (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)) ≤
        length (model n) := by
  obtain ⟨δ, hδ, hcomp⟩ := exists_critical_cluster_comparison n hn
  refine ⟨4 / δ, by positivity, ?_⟩
  intro F hF hd hcv β hβ hden
  obtain ⟨hp, hdeg, hc, hcrit⟩ := normalized_mobius_flow_spec n hn F hF hd hcv β hβ
  let q := circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)
  have hball : criticalValues q ⊆ closedBall (-star β) (δ / 4) := by
    apply normalized_critical_values_in_ball n hn F hF hd hcv β hβ (δ / 4) (by positivity)
    intro v hv
    convert hden v hv using 1 <;> field_simp <;> ring
  have hdiam : diam (criticalValues q) < δ :=
    (diam_le_of_subset_closedBall (by positivity : 0 ≤ δ / 4) hball).trans_lt (by linarith)
  obtain ⟨v, hv⟩ := criticalValues_nonempty_of_two_le q (by change 2 ≤ q.natDegree; rw [show q.natDegree = n from hdeg]; exact hn)
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcrit ζ hζ
  exact (hcomp q hp hdeg hc v hv hvnorm hdiam).1
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal ComplexConjugate BigOperators
namespace EHP
theorem unit_direction_pole_distance (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ξ v : ℂ) (hξ : ‖ξ‖ = 1) (hv : ‖v‖ = 1) :
    dist ξ (conj v) ≤ ‖1 - (r : ℂ) * ξ * v‖ + (1 - r ^ 2) := by
  have hvc : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv]; norm_num
  have hcv : conj v * v = 1 := by simpa only [mul_comm] using hvc
  have he : (ξ - conj v) * v = ξ * v - 1 := by rw [sub_mul, hcv]
  have hdist : dist ξ (conj v) = ‖1 - ξ * v‖ := by
    rw [dist_eq_norm, ← mul_one ‖ξ - conj v‖, ← hv, ← norm_mul, he, norm_sub_rev]
  have hsplit : 1 - ξ * v = (1 - (r : ℂ) * ξ * v) + ((r : ℂ) - 1) * ξ * v := by ring
  rw [hdist, hsplit]
  have hh := norm_add_le (1 - (r : ℂ) * ξ * v) (((r : ℂ) - 1) * ξ * v)
  have habs : |r - 1| = 1 - r := by rw [abs_of_nonpos (by linarith)]; ring
  have hn : ‖((r : ℂ) - 1) * ξ * v‖ = 1 - r := by
    rw [norm_mul, norm_mul, hξ, hv, mul_one, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, habs]
  rw [hn] at hh
  nlinarith [sq_nonneg r]
theorem exists_exceptional_direction_support (n : ℕ) (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ ∀ F : ℂ → ℂ[X],
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) →
      ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 →
      length (model n) < length
        (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
          (circleNormalizationScale n ((r : ℂ) * ξ))) →
      ∃ v ∈ criticalValues (F 0), dist ξ (conj v) ≤ R * (1 - r ^ 2) := by
  obtain ⟨K, hK, hcomp⟩ := exists_normalized_comparison_outside_poles n hn
  refine ⟨K + 1, by linarith, ?_⟩
  intro F hF hd hcv r hr hr1 ξ hξ hbad
  have hnorm : ‖(r : ℂ) * ξ‖ = r := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hξ, mul_one]
  have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, hnorm] using hr1
  have hfail : ¬ ∀ v ∈ criticalValues (F 0),
      K * (1 - ‖(r : ℂ) * ξ‖ ^ 2) ≤ ‖1 - ((r : ℂ) * ξ) * v‖ := by
    intro hden
    exact (not_le_of_gt hbad) (hcomp F hF hd hcv _ hβ hden)
  push_neg at hfail
  obtain ⟨v, hv, hsmall⟩ := hfail
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcv ζ hζ
  have H := unit_direction_pole_distance r hr hr1.le ξ v hξ hvnorm
  rw [hnorm] at hsmall
  refine ⟨v, hv, ?_⟩
  nlinarith
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate
namespace EHP
def normalizedLengthDeficit (n : ℕ) (F : ℂ → ℂ[X]) (r : ℝ) (ξ : ℂ) : ℝ :=
  (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
    ((length (model n)).toReal -
      (length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ)))).toReal)
end EHP
end

end

open Polynomial Metric Set Filter MeasureTheory in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hn F hF hder hu N hN
  have hF' : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ EHP.IsCentered (F β) :=
    fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1, by
      simpa only [EHP.IsCentered, (hF β hβ).2.1] using (hF β hβ).2.2⟩
  have hNe : N = EHP.normalizedLengthDeficit n F := by
    funext r ξ
    rw [hN]
    rfl
  subst hNe
  obtain ⟨R, hR, hsupp⟩ := EHP.exists_exceptional_direction_support n hn
  refine ⟨R, hR, fun r hr hr1 ξ hξ hneg => ?_⟩
  have hLm := EHP.length_model_lt_top n (by omega)
  have hs : 0 < (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) := Real.rpow_pos_of_pos (by nlinarith) _
  unfold EHP.normalizedLengthDeficit at hneg
  have hd : (EHP.length (EHP.model n)).toReal - (EHP.length (EHP.circleNormalizedPolynomial
      (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ) (EHP.circleNormalizationScale n ((r : ℂ) * ξ)))).toReal < 0 := by
    by_contra h
    exact absurd hneg (not_lt.mpr (mul_nonneg hs.le (le_of_not_gt h)))
  have hLq : EHP.length (EHP.circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
      (EHP.circleNormalizationScale n ((r : ℂ) * ξ))) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hd
    linarith [ENNReal.toReal_nonneg (a := EHP.length (EHP.model n))]
  have hgt := (ENNReal.toReal_lt_toReal hLm.ne hLq).mp (by linarith)
  obtain ⟨v, ⟨x, hx, rfl⟩, hdist⟩ := hsupp F hF' (fun j β hβ => hder j β hβ)
    (fun ζ h => hu ζ h) r hr hr1 ξ hξ hgt
  exact ⟨x, hx, hdist⟩
