import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1.H3 (stationary exterior coefficient: the first exterior
coefficient on a disk, with the improved energy bound for a polynomial with zero first mean).

This ports Zhang's `stationary_exterior_coefficient_energy` and `unit_circle_diameter_disk_of_le_eight_fifths`
together with `disk_exterior_coefficient_lower` and `first_exterior_coefficient_energy`
(arXiv:2611.12830, Lean development `EHP`, written for Lean 4.35.0) to Lean 4.33.1 and the pinned
Mathlib; only the declarations in their dependency closure are kept, in the import order of `EHP`.
The one change: `exterior_coefficient_square_sum_bound` used `length_le_mobiusUniversalBound`;
here `exterior_coefficient_square_sum_bound_of_length` and
`disk_exterior_coefficient_lower_of_length` take the length bound B as a premise instead.
On the unit disk, the exterior multiplier g solves the homogenized equation and H is the
normalized square root of its Jacobian. For the weight `B' = (1/2) (q^2/q')'` of zero mean, the
weighted Parseval identity with the constant shifts `B' + c` and the optimal shift
`c = -k/E` gives `2π (1 + 1/E) |k|^2 ≤ ‖B'‖² - 2π |lead B'|^2`
(`stationary_exterior_coefficient_energy`). A unit-circle set of diameter at most `8/5` lies in a
disk of radius `diam/2` whose center `c` has `|c|^2 + (diam/2)^2 = 1`
(`unit_circle_diameter_disk_of_le_eight_fifths`), which turns the disk bound into a bound in terms
of `A` with `A^2 + δ^2 ≤ 1`.
`hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le` (not in the pinned Mathlib) is
backported from Mathlib. The final theorem `OMA.solution` restates the result with Mathlib
notions only.
-/

noncomputable section

-- ===== EHP.Definitions =====
section
/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

/-- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/-- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

end EHP

end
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
-- ===== EHP.Symmetries =====
section
open Polynomial
open scoped MeasureTheory

namespace EHP

theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]

/-- Rotations and translations of the source preserve geometric length. -/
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

theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]

/-- A rotation of the target does not change the lemniscate as a set. -/
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]

/-- Each member of the proposed equality family has exactly the model length.
This is the sufficiency direction, and uses no maximality assertion. -/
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
-- ===== EHP.BasicGeometry =====
section
open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]

theorem isClosed_lemniscate (p : ℂ[X]) : IsClosed (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact Metric.isClosed_sphere.preimage p.continuous

theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)

/-- A direct Hausdorff measure upper bound on the unit circle. This proof
uses the Lipschitz circle parameterization, and does not assume an arclength identity. -/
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

/-- A polynomial is a local homeomorphism above every regular value. -/
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩

/-- The full inverse image, with every sheet included, is a finite covering
away from the critical values. -/
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p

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

theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num

/-- The two radial directions solving the unit-circle equation after taking
the modulus. Only the values on the real interval [0,1] are used. -/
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

/-- Every point of the power-model curve in the unit disk belongs to one
of the radial arms, up to multiplication by an m-th root of unity. -/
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
-- ===== EHP.LengthFiniteness =====
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- Every nonconstant polynomial lemniscate has finite geometric length,
including levels through multiple critical points. -/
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

/-- The exact change in geometric length under an injective conformal map
on a compact finite-length set. It includes singular source curves. -/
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
-- ===== EHP.InverseLength =====
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- The sum over distinct preimages in the inverse-image length formula.
At a critical preimage the reciprocal modulus is interpreted in ENNReal. -/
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

/-- Borel pieces of a compact set remain Borel under an injective
continuous parameterization. -/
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

/-- A local inverse-image formula on Borel pieces, so that different
covering neighborhoods may subsequently be joined without overlap. -/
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
-- ===== EHP.InverseLengthGlobal =====
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Length of the inverse image, viewed as a measure on the target. -/
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))

theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]

/-- Local equality of restrictions determines a measure on a Lindelof set. -/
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

/-- Equality of the inverse-image length measure and the inverse-speed
density on the whole set of regular values. -/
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

/-- The inverse-image arclength formula holds at critical levels as well.
The finitely many critical values and all their finite fibers have zero
one-dimensional Hausdorff measure. -/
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

theorem inverse_length_compact (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ Set.univ)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K Set.univ MeasurableSet.univ,
    Set.univ_inter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h

/-- The manuscript's inverse-branch integral for the lemniscate itself,
including all critical-level cases. -/
theorem length_eq_inverseSpeed_circle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ w in sphere (0 : ℂ) 1, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  unfold length
  rw [lemniscate_eq_preimage_sphere]
  exact inverse_length_compact p hn _ (isCompact_sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)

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
-- ===== EHP.CircleLength =====
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Geometric Hausdorff length of a circular arc, with no repeated endpoint. -/
theorem hausdorffMeasure_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi) :
    μH[1] ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hmeasureS : μH[1] S = ENNReal.ofReal (b - a) := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have h := hausdorffMeasure_image_eq_lintegral_deriv f df S hS
    (hmeasureS.trans_lt ENNReal.ofReal_lt_top) hinj (fun z _ => hderiv z)
    (fun z hz => by simp [df])
  rw [setLIntegral_congr_fun hS.measurableSet hnorm] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmeasureS] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h

/-- This checks the geometric normalization of the length measure exactly. -/
theorem hausdorffMeasure_unitCircle :
    μH[1] (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  apply le_antisymm hausdorffMeasure_unitCircle_le
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[<] Real.pi)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0 < r :=
    (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0 < r from Ioi_mem_nhds Real.pi_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpositive] with r hr hpos
  change r < Real.pi at hr
  have h := hausdorffMeasure_circleArc (-r) r (by linarith)
  rw [sub_neg_eq_add, ← two_mul] at h
  rw [← h]
  apply measure_mono
  rintro z ⟨t, ht, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I]

end EHP

end
-- ===== EHP.WeightedConformalLength =====
section
open MeasureTheory
open scoped ENNReal NNReal

namespace EHP

/-- Pushing the pulled-back image length forward recovers exactly the
geometric length measure on the image. -/
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩

/-- Weighted arclength substitution for an injective conformal map on a
compact set. No regularity of the set itself is imposed. -/
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : Set.InjOn f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)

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

/-- Arclength substitution on a circular arc shorter than one full turn. -/
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      Complex.continuous_ofReal.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h

/-- The common endpoints of the two semicircles are negligible for length. -/
theorem semicircles_inter_subset :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- Integration against geometric arclength on the entire unit circle.
The double occurrence of the endpoints in the real interval has measure zero. -/
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← Complex.image_exp_Ioc_eq_sphere]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
      Real.pi_pos.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg,
    lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]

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

/-- Disjoint Borel chart pieces can be summed without counting an arc
more than once. Measurability is required in both integrations. -/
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

/-- Countably many analytic charts suffice; intersections of chart images
are removed before their contributions are added. -/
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

end EHP

end
-- ===== EHP.Deformation.Algebra =====
section
/-!
# Polynomial division underlying the deformation

This module proves only the algebraic assertions. Existence and continuation
of the parameter-dependent polynomial and source flows are separate obligations.
-/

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
-- ===== EHP.BivariatePolynomial =====
section
open MvPolynomial
open scoped BigOperators

namespace EHP

theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)

def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P

theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H

theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption

theorem bivariateEval_continuous (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : ℂ × ℂ => bivariateEval P x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (bivariateEval_analyticAt P Prod.fst Prod.snd x
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)).continuousAt

end EHP

end
-- ===== EHP.LemniscateUniformBound =====
section
open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))

theorem norm_le_of_monic_eval_le_one (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
    ‖z‖ ≤ C₀ + 2 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + 1, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + 1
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
  have HR : ‖z‖ ≤ (B : ℝ) + 1 := by exact_mod_cast H
  change ‖z‖ ≤ (C₀ + 1) + 1 at HR
  linarith

/-- A coefficient-convergent sequence of monic polynomials of one fixed
positive degree has all unit lemniscates in one fixed source disk. -/
theorem exists_uniform_lemniscate_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ B : ℝ, 0 < B ∧ ∀ k z, z ∈ lemniscate (P k) → ‖z‖ ≤ B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro k z hz
  apply norm_le_of_monic_eval_le_one (P k) (hP k) (by rw [hd k]; exact hn) C₀ hC.le
  · intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · exact le_of_eq hz

end EHP

end
-- ===== EHP.PolynomialSublevelBound =====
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

end EHP

end
-- ===== EHP.HomogenizedPolynomial =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

/-- In reciprocal exterior coordinates the equation p(f(w))=w^n is
the nonsingular polynomial equation H(t,y)=1, with t=1/w and y=t*f(w). -/
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j

theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]

theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]

theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)

theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]

theorem scaleRoots_derivative_eval_mul (p : ℂ[X]) (t y : ℂ) :
    (p.scaleRoots t).derivative.eval (t * y) * t =
      t ^ p.natDegree * p.derivative.eval y := by
  have H₁ := ((p.scaleRoots t).hasDerivAt (t * y)).comp y ((hasDerivAt_id y).const_mul t)
  have H₂ := (p.hasDerivAt y).const_mul (t ^ p.natDegree)
  simp only [mul_one, Function.comp_def] at H₁
  have he : (fun y => (p.scaleRoots t).eval (t * y)) =
      (fun y => t ^ p.natDegree * p.eval y) := funext (fun y => scaleRoots_eval_mul p y t)
  rw [he] at H₁
  exact H₁.unique H₂

theorem homogenizedPolynomial_partial_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (t y : ℂ) (ht : ‖t‖ < 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y ≠ 0 := by
  rw [homogenizedPolynomial_partial_y]
  by_cases ht0 : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp] at hy
    have hy0 : y ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at hy; exact zero_ne_one hy
    rw [scaleRoots_zero, hp.leadingCoeff, one_smul, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy0)
  · intro hzero
    have he : t * (y / t) = y := by field_simp
    have H := scaleRoots_derivative_eval_mul p t (y / t)
    rw [he, hzero, zero_mul] at H
    have hd : p.derivative.eval (y / t) = 0 :=
      (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht0)
    have hv := hcv (y / t) hd
    rw [homogenizedPolynomial_eval_nonzero p t y ht0] at hy
    have hnorm := congrArg norm hy
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow : ‖t‖ ^ p.natDegree < 1 := pow_lt_one₀ (norm_nonneg t) ht hn.ne'
    have Hle := mul_le_mul_of_nonneg_left hv (pow_nonneg (norm_nonneg t) p.natDegree)
    rw [mul_one, hnorm] at Hle
    exact (not_lt_of_ge Hle) hpow

end EHP

end
-- ===== EHP.HomogenizedRootBounds =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

theorem homogenized_root_norm_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
  have H := norm_le_of_monic_eval_le (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
    (fun j hj => ?_) y (by rw [← homogenizedPolynomial_eval, hy, norm_one])
  · linarith
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
    exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
      ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩

/-- The inverse partial derivative is uniformly bounded on each compact
parameter subdisk. Nonvanishing is derived from the critical-value bound. -/
theorem homogenized_implicit_bounds (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y : ℂ, ‖t‖ ≤ R →
      bivariateEval (homogenizedPolynomial p) t y = 1 →
      ‖y‖ ≤ B ∧
      ‖(bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y)⁻¹‖ ≤ B := by
  let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R ∧ bivariateEval (homogenizedPolynomial p) x.1 x.2 = 1}
  let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (bivariateEval_continuous (homogenizedPolynomial p)) continuous_const)
  have hS : IsCompact S :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
      hSclosed (by
        intro x hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
          by simpa only [mem_closedBall, dist_zero_right, C₀] using
            homogenized_root_norm_le p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
  have hne (x : ℂ × ℂ) (hx : x ∈ S) :
      bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2 ≠ 0 :=
    homogenizedPolynomial_partial_ne_zero p hp hn hcv x.1 x.2 (hx.1.trans_lt hR1) hx.2
  have hc : ContinuousOn (fun x : ℂ × ℂ =>
      (bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2)⁻¹) S :=
    (bivariateEval_continuous _).continuousOn.inv₀ hne
  obtain ⟨B, hB, hbound⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
  intro t y ht hy
  refine ⟨(homogenized_root_norm_le p hp hn t y (ht.trans hR1.le) hy).trans
    (le_max_left _ _), ?_⟩
  exact (hbound _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)

end EHP

end
-- ===== EHP.Deformation.Picard =====
section
open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Entire Picard iterates are obtained by integrating at each step.
Convergence is a separate assertion below. -/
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
-- ===== EHP.Deformation.HolomorphicODE =====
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

/-- Complex local existence is obtained from entire Picard iterates and
locally uniform convergence of both the functions and their derivatives. -/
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
-- ===== EHP.Deformation.ODEUniqueness =====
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
-- ===== EHP.Deformation.UniformExistence =====
section
open Metric

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- On a bounded set of initial states an entire vector field has a
uniform positive complex existence radius. -/
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H

theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩

end EHP

end
-- ===== EHP.Deformation.Continuation =====
section
open Metric Filter Set
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'

theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H

/-- Uniform local existence extends a bounded solution on a disk by a
fixed positive amount. Agreement on overlaps follows from uniqueness. -/
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩

end EHP

end
-- ===== EHP.Deformation.GlobalExistence =====
section
open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- An a priori bound on all smaller disks gives complex existence on
the prescribed disk; no continuation theorem is assumed. -/
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k

/-- Boundedness on each compact parameter subdisk yields a solution on
the open unit disk. -/
theorem exists_holomorphic_ode_on_unitDisk_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact exists_holomorphic_ode_on_ball_of_bound V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := holomorphic_ode_unique V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := glue_holomorphic_ode V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)

end EHP

end
-- ===== EHP.Deformation.LinearODE =====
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
-- ===== EHP.PolynomialImplicitFlow =====
section
open MvPolynomial Metric Set
open scoped Topology

namespace EHP

/-- Introducing the reciprocal of the partial derivative makes the
implicit-function differential equation an entire polynomial system. -/
def implicitPolynomialVectorField (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let A := bivariateEval (pderiv 0 P) (x 0) (x 1)
  let B₀ := bivariateEval (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
  let B₁ := bivariateEval (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
  ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]

theorem implicitPolynomialVectorField_analytic (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (implicitPolynomialVectorField P) univ := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hA := bivariateEval_analyticAt (pderiv 0 P) (fun x : Fin 3 → ℂ => x 0)
    (fun x => x 1) x ht hy
  have hB₀ := bivariateEval_analyticAt (pderiv 0 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  have hB₁ := bivariateEval_analyticAt (pderiv 1 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  fin_cases i
  · exact analyticAt_const
  · exact hA.neg.mul hq
  · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))

theorem implicitPolynomialFlow_invariants (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (f : ℂ → Fin 3 → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf0 : f 0 = ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹])
    (hf : ∀ z ∈ U, HasDerivAt f (implicitPolynomialVectorField P (f z)) z) :
    ∀ z ∈ U, f z 0 = z ∧ bivariateEval P z (f z 1) = bivariateEval P 0 a ∧
      f z 2 * bivariateEval (pderiv 1 P) z (f z 1) = 1 := by
  have hcoord (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun t => f t i) (implicitPolynomialVectorField P (f z) i) z :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
  have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
    have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
      simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, sub_self] using!
        (hcoord 0 w hw).sub (hasDerivAt_id w)
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
  let Q := pderiv 1 P
  let W : ℂ → ℂ := fun z => bivariateEval (pderiv 0 Q) (f z 0) (f z 1) +
    bivariateEval (pderiv 1 Q) (f z 0) (f z 1) *
      (-bivariateEval (pderiv 0 P) (f z 0) (f z 1) * f z 2)
  have hQ (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval Q (f z 0) (f z 1)) (W z) z := by
    simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, W, Q] using
      bivariateEval_hasDerivAt Q (fun z => f z 0) (fun z => f z 1) _ _ z
        (hcoord 0 z hz) (hcoord 1 z hz)
  have hprod (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
        ((-f z 2 * W z) * (f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)) z := by
    convert! ((hcoord 2 z hz).mul (hQ z hz)).sub_const 1 using 1
    simp [implicitPolynomialVectorField, W, Q]
    ring
  have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
    ((show DifferentiableOn ℂ (fun z => f z i) U from
      fun z hz => (hcoord i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
  have hWa : AnalyticAt ℂ W 0 :=
    (bivariateEval_analyticAt (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
      ((bivariateEval_analyticAt (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
        ((bivariateEval_analyticAt (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
  have hzero := holomorphic_linear_ode_zero (fun z => -f z 2 * W z)
    (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
    U hU hUc h0 ((ha 2).neg.mul hWa) hprod
    (by simp [hf0, Q, hpartial])
  have hmul (z : ℂ) (hz : z ∈ U) :
      f z 2 * bivariateEval Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (hzero z hz)
  have hPder (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval P (f z 0) (f z 1)) 0 z := by
    convert bivariateEval_hasDerivAt P (fun z => f z 0) (fun z => f z 1) _ _ z
      (hcoord 0 z hz) (hcoord 1 z hz) using 1
    simp only [implicitPolynomialVectorField, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have H := hmul z hz
    dsimp only [Q] at H
    linear_combination bivariateEval (pderiv 0 P) (f z 0) (f z 1) * H
  intro z hz
  refine ⟨ht z hz, ?_, ?_⟩
  · have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hPder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hPder w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
  · simpa only [Q, ht z hz] using hmul z hz

/-- A bounded implicit root and reciprocal partial derivative extend
holomorphically throughout the disk. The bounds are hypotheses to be
verified from the particular polynomial, not added axioms. -/
theorem exists_polynomial_implicit_function_on_disk (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t y : ℂ, ‖t‖ ≤ R → bivariateEval P t y = bivariateEval P 0 a →
        ‖y‖ ≤ B ∧ ‖(bivariateEval (pderiv 1 P) t y)⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = a ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval P t (g t) = bivariateEval P 0 a ∧
        bivariateEval (pderiv 1 P) t (g t) ≠ 0 := by
  let init : Fin 3 → ℂ := ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹]
  obtain ⟨f, hf0, hf⟩ := exists_holomorphic_ode_on_unitDisk_of_bound
    (implicitPolynomialVectorField P) (implicitPolynomialVectorField_analytic P) init (by
      intro R hR hR1
      obtain ⟨B, hB, hBbound⟩ := hbound R hR hR1
      refine ⟨max 1 B, ?_⟩
      intro r hr hrR f hf0 hf z hz
      have hinv := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) r)
        isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
      have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
      obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR hinv.2.1
      have hqeq : f z 2 = (bivariateEval (pderiv 1 P) z (f z 1))⁻¹ := by
        have hne : bivariateEval (pderiv 1 P) z (f z 1) ≠ 0 := by
          intro he; rw [he, mul_zero] at hinv; exact zero_ne_one hinv.2.2
        apply (mul_eq_one_iff_eq_inv₀ hne).mp
        exact hinv.2.2
      apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
      intro i
      fin_cases i
      · change ‖f z 0‖ ≤ max 1 B
        rw [hinv.1]
        exact (hzR.trans hR1.le).trans (le_max_left _ _)
      · exact hy.trans (le_max_right _ _)
      · change ‖f z 2‖ ≤ max 1 B
        rw [hqeq]
        exact hq.trans (le_max_right _ _))
  have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
  · simp [hf0, init]
  · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  · intro t ht
    have H := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
    refine ⟨H.2.1, ?_⟩
    intro he
    have heq := H.2.2
    rw [he, mul_zero] at heq
    exact zero_ne_one heq

end EHP

end
-- ===== EHP.PolynomialImplicitUniqueness =====
section
open MvPolynomial Metric Set Filter
open scoped Topology

namespace EHP

def implicitRootState (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![z, g z, (bivariateEval (pderiv 1 P) z (g z))⁻¹]

theorem implicit_root_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt g (-bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹) z := by
  have hd := bivariateEval_hasDerivAt P (fun t => t) g 1 (deriv g z) z
    (hasDerivAt_id z) hg.differentiableAt.hasDerivAt
  have hz := (hasDerivAt_const z b).congr_of_eventuallyEq heq
  have H := hd.unique hz
  simp only [mul_one] at H
  have hder : deriv g z = -bivariateEval (pderiv 0 P) z (g z) *
      (bivariateEval (pderiv 1 P) z (g z))⁻¹ := by
    apply (mul_right_cancel₀ hne)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    linear_combination H
  rw [← hder]
  exact hg.differentiableAt.hasDerivAt

theorem implicitRootState_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt (implicitRootState P g)
      (implicitPolynomialVectorField P (implicitRootState P g z)) z := by
  have hd := implicit_root_hasDerivAt P g b z hg heq hne
  have hQ := bivariateEval_hasDerivAt (pderiv 1 P) (fun t => t) g 1 _ z
    (hasDerivAt_id z) hd
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [implicitRootState, implicitPolynomialVectorField] using! hasDerivAt_id z
  · simpa [implicitRootState, implicitPolynomialVectorField] using hd
  · convert! hQ.inv hne using 1
    simp [implicitRootState, implicitPolynomialVectorField, mul_one, inv_pow, div_eq_mul_inv]
    ring

/-- Analytic branches over a connected parameter domain cannot collide
where the partial derivative in the root variable is nonzero. -/
theorem polynomial_implicit_root_unique (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (b : ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
    (hgP : ∀ z ∈ U, bivariateEval P z (g z) = b)
    (hhP : ∀ z ∈ U, bivariateEval P z (h z) = b)
    (hgQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (g z) ≠ 0)
    (hhQ : ∀ z ∈ U, bivariateEval (pderiv 1 P) z (h z) ≠ 0)
    (c : ℂ) (hc : c ∈ U) (hgh : g c = h c) : EqOn g h U := by
  have H := holomorphic_ode_unique_at (implicitPolynomialVectorField P)
    (implicitPolynomialVectorField_analytic P) (implicitRootState P g) (implicitRootState P h)
    U hU hUc c hc
    (fun z hz => implicitRootState_hasDerivAt P g b z (hg z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hgP) (hgQ z hz))
    (fun z hz => implicitRootState_hasDerivAt P h b z (hh z hz)
      (Filter.mem_of_superset (hU.mem_nhds hz) hhP) (hhQ z hz))
    (by simp only [implicitRootState, hgh])
  intro z hz
  exact congrArg (fun x : Fin 3 → ℂ => x 1) (H hz)

end EHP

end
-- ===== EHP.ExteriorDiskMultiplier =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

theorem exists_exterior_multiplier_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial p) t (g t) = 1 ∧
        bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t (g t) ≠ 0 := by
  have hinit : bivariateEval (homogenizedPolynomial p) 0 1 = 1 := by
    rw [homogenizedPolynomial_eval_zero p hp, one_pow]
  have hpartial := homogenizedPolynomial_partial_ne_zero p hp hn hcv 0 1
    (by norm_num) hinit
  obtain ⟨g, hg0, hga, hg⟩ := exists_polynomial_implicit_function_on_disk
    (homogenizedPolynomial p) 1 hpartial (by
      intro R hR hR1
      simpa only [hinit] using homogenized_implicit_bounds p hp hn hcv R hR hR1)
  exact ⟨g, hg0, hga, by simpa only [hinit] using hg⟩

theorem homogenizedPolynomial_homogeneous (p : ℂ[X]) (s t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) (s * t) (s * y) =
      s ^ p.natDegree * bivariateEval (homogenizedPolynomial p) t y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
  calc
    p.coeff j * (s * t) ^ (p.natDegree - j) * (s * y) ^ j =
        s ^ (p.natDegree - j + j) * (p.coeff j * t ^ (p.natDegree - j) * y ^ j) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ = _ := by rw [Nat.sub_add_cancel hjn]

/-- The n branches determined at infinity stay distinct throughout the
exterior disk; this rules out a hidden sheet-multiplicity assumption. -/
theorem exterior_multiplier_rotated_branch_eq (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (ω : ℂ) (hω : ω ^ p.natDegree = 1) (t : ℂ) (ht : ‖t‖ < 1)
    (he : g t = ω * g (t / ω)) : ω = 1 := by
  have hωnorm : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hω hn.ne'
  have hω0 : ω ≠ 0 := by intro h; rw [h, zero_pow hn.ne'] at hω; exact zero_ne_one hω
  have hdiv (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : z / ω ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hωnorm, div_one] using hz
  let h : ℂ → ℂ := fun z => ω * g (z / ω)
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := by
    intro z hz
    have hd : AnalyticAt ℂ (fun z : ℂ => z / ω) z :=
      analyticAt_id.div analyticAt_const hω0
    exact analyticAt_const.mul ((hga _ (hdiv z hz)).comp
      (f := fun z : ℂ => z / ω) (x := z) hd)
  have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      bivariateEval (homogenizedPolynomial p) z (h z) = 1 := by
    have H := homogenizedPolynomial_homogeneous p ω (z / ω) (g (z / ω))
    have hez : ω * (z / ω) = z := by field_simp
    rw [hez, hω, hg _ (hdiv z hz), one_mul] at H
    exact H
  have H := polynomial_implicit_root_unique (homogenizedPolynomial p) g h 1
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hga hha hg hh
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (g z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hg z hz))
    (fun z hz => homogenizedPolynomial_partial_ne_zero p hp hn hcv z (h z)
      (by simpa only [mem_ball, dist_zero_right] using hz) (hh z hz))
    t (by simpa only [mem_ball, dist_zero_right] using ht) he
  have H0 := H (mem_ball_self zero_lt_one : (0 : ℂ) ∈ ball 0 1)
  simpa only [h, hg0, zero_div, mul_one] using H0.symm

end EHP

end
-- ===== EHP.ExteriorUnitDisk =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

def inverseFromMultiplier (g : ℂ → ℂ) (w : ℂ) : ℂ := w * g w⁻¹

theorem inverseFromMultiplier_analyticAt (g : ℂ → ℂ) (w : ℂ) (hw : 1 < ‖w‖)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticAt ℂ (inverseFromMultiplier g) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw0
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  exact analyticAt_id.mul ((hg _ ht).comp hi)

theorem inverseFromMultiplier_power (p : ℂ[X]) (g : ℂ → ℂ)
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (w : ℂ) (hw : 1 < ‖w‖) : p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have H := hg w⁻¹ ht
  rw [homogenizedPolynomial_eval_nonzero p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
  simp only [div_inv_eq_mul, inv_pow] at H
  have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
  simpa only [inverseFromMultiplier, mul_comm] using H'

theorem inverseFromMultiplier_injOn (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    InjOn (inverseFromMultiplier g) {w : ℂ | 1 < ‖w‖} := by
  intro w hw v hv heq
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hpw := inverseFromMultiplier_power p g hg w hw
  have hpv := inverseFromMultiplier_power p g hg v hv
  have hpowers : v ^ p.natDegree = w ^ p.natDegree := by rw [← hpv, ← hpw, heq]
  have hω : (v / w) ^ p.natDegree = 1 := by
    rw [div_pow, hpowers, div_self (pow_ne_zero _ hw0)]
  have ht : ‖w⁻¹‖ < 1 := by
    rw [norm_inv]
    exact (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have he : g w⁻¹ = (v / w) * g (w⁻¹ / (v / w)) := by
    have hi : w⁻¹ / (v / w) = v⁻¹ := by field_simp
    rw [hi]
    apply mul_left_cancel₀ hw0
    calc
      w * g w⁻¹ = v * g v⁻¹ := heq
      _ = w * (v / w * g v⁻¹) := by field_simp
  have H := exterior_multiplier_rotated_branch_eq p hp hn hcv g hg0 hga hg
    (v / w) hω w⁻¹ ht he
  exact ((div_eq_one_iff_eq hw0).mp H).symm

end EHP

end
-- ===== EHP.ExteriorMultiplierNormalization =====
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology BigOperators

namespace EHP

theorem homogenizedPolynomial_partial_y_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) 0 1 = p.natDegree := by
  rw [homogenizedPolynomial_partial_y, scaleRoots_zero, hp.leadingCoeff, one_smul,
    derivative_X_pow]
  simp

end EHP

end
-- ===== EHP.ExteriorUnitCover =====
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology

namespace EHP

/-- Every point of a regular exterior level is accounted for by the
single normalized exterior parameterization. -/
theorem exterior_inverse_level_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (r : ℝ) (hr : 1 < r) :
    {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} = f '' sphere (0 : ℂ) r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hi : InjOn f {w : ℂ | r ≤ ‖w‖} := hinj.mono (fun _ hw => hr.trans_le hw)
  have hpw : ∀ w, r ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hpower w (hr.trans_le hw)
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = r ^ p.natDegree := by
      rw [← norm_pow, hw]
      exact hz
    have hwr : ‖w‖ = r := le_antisymm
      (le_of_pow_le_pow_left₀ hn.ne' hr0.le hnorm.le)
      (le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg w) hnorm.ge)
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f r hr0 hi hpw w hwr.ge] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    refine ⟨u * w, ?_, hzu⟩
    simp only [mem_sphere, dist_zero_right, norm_mul, hunorm, one_mul, hwr]
  · rintro ⟨w, hw, rfl⟩
    have hwr : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    change ‖p.eval (f w)‖ = r ^ p.natDegree
    rw [hpower w (by simpa only [hwr] using hr), norm_pow, hwr]

end EHP

end
-- ===== EHP.Deformation.SquareRoot =====
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt

/-- A nonvanishing holomorphic function on a disk with value one at
the center has a holomorphic square root normalized to one there. -/
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]

end EHP

end
-- ===== EHP.ExteriorJacobian =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/-- The derivative of the inverse map, expressed in the reciprocal
coordinate, extends holomorphically across the origin. -/
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t

theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)

theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring

theorem exteriorJacobian_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : exteriorJacobian g t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, exteriorJacobian, hg0]
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [Function.comp_def, inv_inv, mul_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm

theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp

/-- The square root entering the exterior coefficient formula is an
actual analytic function on the disk. Its constant and linear terms
are fixed by normalization, and no branch is selected pointwise. -/
theorem exists_exterior_jacobian_square_root (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        H t ^ 2 = exteriorJacobian g t ∧ H t ≠ 0 ∧ ‖H t‖ ^ 2 = ‖exteriorJacobian g t‖ := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_normalized_analytic_square_root (exteriorJacobian g) 1
    zero_lt_one (exteriorJacobian_analytic g hga)
    (exteriorJacobian_ne_zero p hn g hg0 hga hg) (by simp [exteriorJacobian, hg0])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] exteriorJacobian g := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hH t ht).1
  have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
    ((exteriorJacobian_hasDerivAt_zero g (hga 0 h0)).congr_of_eventuallyEq he)
  have hH1 : deriv H 0 = 0 := by
    simp only [hH0, Nat.cast_ofNat, pow_one, mul_one] at hd
    linear_combination (1 / 2 : ℂ) * hd
  exact ⟨H, hH0, hH1, hHa, hH⟩

end EHP

end
-- ===== EHP.CircleMeanLength =====
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal

namespace EHP

/-- Angular means use precisely the same normalization as geometric
Hausdorff arclength. Only continuity on the circle is required. -/
theorem lintegral_unitCircle_norm_eq_average (f : ℂ → ℂ)
    (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun w => ‖f w‖) 0 1) := by
  classical
  let F := (sphere (0 : ℂ) 1).piecewise f (fun _ => 0)
  have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn
    isClosed_sphere.measurableSet
  have hF (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : F w = f w := piecewise_eq_of_mem _ _ _ hw
  have hangle (θ : ℝ) : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by simp
  have hc : Continuous (fun θ : ℝ => f (Complex.exp (θ * Complex.I))) :=
    hf.comp_continuous (by fun_prop) hangle
  have hchange := lintegral_unitCircle (fun w => ENNReal.ofReal ‖F w‖)
    hFm.norm.ennreal_ofReal
  have hleft : (∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖F w‖ ∂(μH[1] : Measure ℂ)) =
      ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun isClosed_sphere.measurableSet
    intro w hw
    dsimp only
    rw [hF w hw]
  rw [hleft] at hchange
  have hright : (∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖F (Complex.exp (θ * Complex.I))‖) =
      ∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖f (Complex.exp (θ * Complex.I))‖ := by
    apply lintegral_congr
    intro θ
    rw [hF _ (hangle θ)]
  rw [hright] at hchange
  have havg : Real.circleAverage (fun w => ‖f w‖) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖f (Complex.exp (θ * Complex.I))‖ := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi)]
    rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ => ‖f (circleMap 0 1 θ)‖)]
    simp only [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
      smul_eq_mul, circleMap, Complex.ofReal_one, one_mul]
  rw [hchange, havg, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hc.norm.integrableOn_Icc) (Filter.Eventually.of_forall fun θ => norm_nonneg _)).symm

end EHP

end
-- ===== EHP.CircleParseval =====
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators

namespace EHP

/-- Fourier coefficients on a geometric circle, with normalized angular
measure. The index is initially integral; holomorphy removes the negative
indices in the later coefficient formula. -/
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k

theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp

theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring

theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]

theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring

theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp

theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]

theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring

theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]

/-- Parseval for an analytic function, with the actual Taylor
coefficients at zero and the correct powers of the circle radius. -/
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring

end EHP

end
-- ===== EHP.Deformation.ParameterParseval =====
section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators

namespace EHP

theorem square_root_circle_parseval (J H : ℂ → ℂ) (R r : ℝ) (hr : 0 < r)
    (hrR : r < R) (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun β => ‖J β‖) 0 r) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have he : Real.circleAverage (fun β => ‖H β‖ ^ 2) 0 r =
      Real.circleAverage (fun β => ‖J β‖) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro β hβ
    have hb : β ∈ ball (0 : ℂ) R :=
      hsub (sphere_subset_closedBall (by simpa only [abs_of_pos hr] using hβ))
    dsimp only
    rw [← norm_pow, hpow β hb]
  rw [← he]
  exact analytic_circle_parseval H r hr (hH.mono hsub)

end EHP

end
-- ===== EHP.ExteriorLevelLength =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real

namespace EHP

theorem mul_unitCircle_image (r : ℝ) (hr : 0 < r) :
    (fun z : ℂ => (r : ℂ) * z) '' sphere (0 : ℂ) 1 = sphere 0 r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, hz1, mul_one]
  · intro hw
    have hw1 : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    refine ⟨w / (r : ℂ), ?_, ?_⟩
    · simp only [mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, hw1, div_self hr.ne']
    · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp

theorem exterior_level_length_eq_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (r : ℝ) (hr : 1 < r) :
    μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} =
      ENNReal.ofReal (2 * Real.pi * r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹) := by
  let f : ℂ → ℂ := fun z => inverseFromMultiplier g ((r : ℂ) * z)
  let df : ℂ → ℂ := fun z => exteriorJacobian g (((r : ℂ) * z)⁻¹) * (r : ℂ)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖(r : ℂ) * z‖ = r := by
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz1, mul_one]
  have hinv (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ((r : ℂ) * z)⁻¹ ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_inv, hnorm z hz]
    exact (inv_lt_one₀ hr0).mpr hr
  have hder (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : HasStrictDerivAt f (df z) z := by
    have hd := (inverseFromMultiplier_hasDerivAt g hga ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr)).comp z ((hasDerivAt_id z).const_mul (r : ℂ))
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have ha : AnalyticAt ℂ f z := (inverseFromMultiplier_analyticAt g ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr) hga).comp (f := fun z : ℂ => (r : ℂ) * z) hm
    have hd' : HasDerivAt f (df z) z := by simpa only [f, df, mul_one] using! hd
    rw [← hd'.deriv]
    exact ha.hasStrictDerivAt
  have hdf (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : df z ≠ 0 :=
    mul_ne_zero (exteriorJacobian_ne_zero p hn g hg0 hga hg _ (hinv z hz)) hrc
  have hi := inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg
  have hinj : InjOn f (sphere (0 : ℂ) 1) := by
    intro z hz w hw he
    exact mul_left_cancel₀ hrc (hi (by change 1 < ‖(r : ℂ) * z‖; rw [hnorm z hz]; exact hr)
      (by change 1 < ‖(r : ℂ) * w‖; rw [hnorm w hw]; exact hr) he)
  have him : f '' sphere (0 : ℂ) 1 = {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
    rw [exterior_inverse_level_image p hn _ hi (inverseFromMultiplier_power p g hg) r hr]
    dsimp only [f]
    rw [← image_image, mul_unitCircle_image r hr0]
  have hmeasure := hausdorffMeasure_image_eq_lintegral_deriv f df (sphere (0 : ℂ) 1)
    (isCompact_sphere 0 1) (by rw [hausdorffMeasure_unitCircle]; exact ENNReal.ofReal_lt_top)
    hinj hder hdf
  rw [him] at hmeasure
  have hdfc : ContinuousOn df (sphere (0 : ℂ) 1) := by
    intro z hz
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have hm0 : (r : ℂ) * z ≠ 0 := norm_pos_iff.mp (by rw [hnorm z hz]; exact hr0)
    have hdi : AnalyticAt ℂ (fun z : ℂ => ((r : ℂ) * z)⁻¹) z := hm.inv hm0
    exact (((exteriorJacobian_analytic g hga _ (hinv z hz)).comp
      (f := fun z : ℂ => ((r : ℂ) * z)⁻¹) hdi).mul analyticAt_const).continuousAt.continuousWithinAt
  have hmean : Real.circleAverage (fun z => ‖df z‖) 0 1 =
      r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹ := by
    calc
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z⁻¹)‖) 0 1 := by
        rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
        apply Real.circleAverage_congr_sphere
        intro z _
        simp only [df, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          mul_inv_rev, smul_eq_mul, mul_comm]
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖) 0 1 := by
        rw [Real.circleAverage_zero_one_congr_inv
          (f := fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖)]
      _ = _ := by
        conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
        simp only [Complex.ofReal_inv, add_zero]
  rw [hmeasure]
  have hm : (∫⁻ z in sphere (0 : ℂ) 1, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖) 0 1) := by
    simpa only [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using
      lintegral_unitCircle_norm_eq_average df hdfc
  rw [hm, hmean]
  congr 1
  ring

end EHP

end
-- ===== EHP.RealRootCollision =====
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

/-- Two distinct real roots can merge only at a zero of the limiting
derivative. Rolle's theorem supplies the intermediate critical points. -/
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
-- ===== EHP.RealRootPersistence =====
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

/-- A simple real zero persists under bounded-degree coefficient
convergence, in every prescribed neighborhood, with no complex-root
labeling and no separation assumption on the other roots. -/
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
-- ===== EHP.AnalyticRealCharts =====
section
open Metric Set Filter
open scoped Topology

namespace EHP

/-- A regular point of a holomorphic inverse real line is locally covered
by one compact injective analytic arc. Only local analyticity is required. -/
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
-- ===== EHP.PolynomialCircleCharts =====
section
open Polynomial Metric Set Filter Complex
open scoped Topology

namespace EHP

/-- The local logarithm straightens a regular polynomial lemniscate.
The logarithm is only required to be analytic near the base point. -/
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
-- ===== EHP.CircleTangentCharts =====
section
open Polynomial Metric Set Filter Complex
open scoped Topology

namespace EHP

/-- The logarithmic chart also identifies the tangent direction. The
identity on the interior interval suffices; its two endpoints are harmless
for the later one-dimensional Sard argument. -/
theorem exists_regular_circle_tangent_arc (p : ℂ[X]) (z : ℂ)
    (hz : z ∈ lemniscate p) (hd : p.derivative.eval z ≠ 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      U ∩ lemniscate p ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right,
        (I * (p.derivative.eval (A.map t) / p.eval (A.map t))) * deriv A.map t = 1 := by
  have hpz : p.eval z ≠ 0 := by
    intro he
    have H : ‖p.eval z‖ = 1 := hz
    simp only [he, norm_zero, zero_ne_one] at H
  let f : ℂ → ℂ := fun w => I * log (p.eval w / p.eval z)
  let V := (fun w => p.eval w / p.eval z) ⁻¹' slitPlane
  have hV : IsOpen V := isOpen_slitPlane.preimage (p.continuous.div_const _)
  have hzV : z ∈ V := by simp [V, hpz, slitPlane]
  have hdf (w : ℂ) (hw : w ∈ V) :
      HasDerivAt f (I * (p.derivative.eval w / p.eval w)) w := by
    have hpw : p.eval w ≠ 0 := by
      have H := slitPlane_ne_zero hw
      exact fun he => H (by simp [he])
    have H := (((p.hasDerivAt w).div_const (p.eval z)).clog hw).const_mul I
    convert H using 1
    all_goals try with_reducible_and_instances rfl
    field_simp [hpw, hpz]
  have hfa : AnalyticAt ℂ f z := analyticAt_const.mul
    (((AnalyticOnNhd.eval_polynomial p) z (mem_univ _)).div_const.clog hzV)
  have hfd : deriv f z ≠ 0 := by
    rw [(hdf z hzV).deriv]
    exact mul_ne_zero I_ne_zero (div_ne_zero hd hpz)
  have hreal (w : ℂ) (hw : w ∈ lemniscate p) : (f w).im = 0 := by
    have hw1 : ‖p.eval w‖ = 1 := hw
    have hz1 : ‖p.eval z‖ = 1 := hz
    simp only [f, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      log_re, norm_div, hw1, hz1, div_one, Real.log_one]
  obtain ⟨A, U, hU, hzU, hcover, hAV, hidentity⟩ :=
    exists_regular_analytic_real_arc_in f z hfa hfd (hreal z hz) V hV hzV
  refine ⟨A, U, hU, hzU, fun w hw => hcover ⟨hw.1, hreal w hw.2⟩, ?_⟩
  intro t ht
  have htcc : t ∈ Icc A.left A.right := ⟨ht.1.le, ht.2.le⟩
  have hAt : A.map (t : ℂ) ∈ V := hAV ⟨t, htcc, rfl⟩
  have H := ((hdf _ hAt).comp (t : ℂ)
    (A.analytic (t : ℂ) ⟨t, htcc, rfl⟩).hasStrictDerivAt.hasDerivAt).comp_ofReal
  have heq : (fun s : ℝ => f (A.map (s : ℂ))) =ᶠ[𝓝 t] (fun s : ℝ => (s : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hidentity s ⟨hs.1.le, hs.2.le⟩
  have H' := H.congr_of_eventuallyEq heq.symm
  exact H'.unique Complex.ofRealCLM.hasDerivAt

end EHP

end
-- ===== EHP.CircleSlices =====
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

/-- The real polynomial whose zeros are the intersections with a
polynomial lemniscate. Its top degree is twice the original degree. -/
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

theorem circleSlice_roots_bound (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}.Finite ∧
    {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}.ncard ≤
      2 * p.natDegree := by
  classical
  obtain ⟨hdeg, htop⟩ := circleSlice_degree_and_top_coeff p hp hn u hu h
  have hne : circleSlice p u h ≠ 0 := by
    intro he
    simp only [he, coeff_zero, zero_ne_one] at htop
  have hset : {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} =
      ((circleSlice p u h).roots.toFinset : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne,
      IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)))
    constructor <;> intro he <;> nlinarith
  rw [hset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg)

/-- Every source line has at most twice the degree many intersections
with a polynomial lemniscate. There are no exceptional directions. -/
theorem lemniscate_intersection_count_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (θ h : ℝ) :
    curveIntersectionCount (lemniscate p) θ h ≤ 2 * p.natDegree := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * Complex.I)
  let T := {x : ℝ | ‖p.eval (g x)‖ = 1}
  have hgi : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z | z ∈ lemniscate p ∧ normalProjection θ z = h} = g '' T := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [T, g, u, Set.mem_ofPred_eq, hx, lemniscate] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  obtain ⟨hfinite, hcard⟩ := circleSlice_roots_bound p hp hn u
    (Complex.norm_exp_ofReal_mul_I θ) h
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard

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

end EHP

end
-- ===== EHP.CircleTangencyAlgebra =====
section
open Polynomial Complex

namespace EHP

theorem derivative_realPart (p : ℂ[X]) :
    (realPart p).derivative = realPart p.derivative := by
  ext j
  simp [coeff_derivative, mul_re]

theorem derivative_imaginaryPart (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, mul_im]

theorem circleSlice_derivative_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (circleSlice p u h).derivative.eval x =
      2 * ((p.eval (u * ((x : ℂ) + (h : ℂ) * I))).re *
          (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).re +
        (p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im *
          (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).im) := by
  let q := p.comp (C u * X + C (u * (h : ℂ) * I))
  have he : q.eval (x : ℂ) = p.eval (u * ((x : ℂ) + (h : ℂ) * I)) := by
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  have hd : q.derivative.eval (x : ℂ) =
      p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u := by
    simp only [q, derivative_comp, derivative_add, derivative_mul, derivative_C,
      derivative_X, zero_mul, mul_one, add_zero, eval_mul, eval_comp, eval_add, eval_C, eval_X,
      zero_add]
    rw [show u * (x : ℂ) + u * (h : ℂ) * I = u * ((x : ℂ) + (h : ℂ) * I) by ring]
    exact mul_comm _ _
  change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).derivative.eval x = _
  simp only [derivative_sub, derivative_add, derivative_pow, derivative_one,
    derivative_realPart, derivative_imaginaryPart, eval_sub, eval_add, eval_mul,
    eval_C, eval_pow, eval_zero, realPart_eval, imaginaryPart_eval, he, hd]
  norm_num
  ring

theorem circleSlice_tangency_log (p : ℂ[X]) (u : ℂ) (h x : ℝ)
    (hz : ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ = 1)
    (hd : (circleSlice p u h).derivative.eval x = 0) :
    (I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) /
      p.eval (u * ((x : ℂ) + (h : ℂ) * I))) * u).im = 0 := by
  let v := p.eval (u * ((x : ℂ) + (h : ℂ) * I))
  let k := p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u
  have hn : normSq v = 1 := by rw [normSq_eq_norm_sq]; simp only [v, hz, one_pow]
  have he : I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) / v) * u =
      I * (k / v) := by dsimp [k]; ring
  change (I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) / v) * u).im = 0
  rw [he]
  simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re, hn, div_one]
  rw [circleSlice_derivative_eval] at hd
  change 2 * (v.re * k.re + v.im * k.im) = 0 at hd
  nlinarith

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
-- ===== EHP.CircleTransversality =====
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

/-- For each direction, the offsets giving a nontransverse intersection
form a null set. Critical fibers and the chart endpoints are included. -/
theorem circle_tangent_offsets_null (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    volume (normalProjection θ '' {z | z ∈ lemniscate p ∧
      (I * (p.derivative.eval z / p.eval z) * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := lemniscate p \ C
  let a : ℂ → ℂ := fun z => I * (p.derivative.eval z / p.eval z)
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
      U ∩ lemniscate p ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right, a (A.map t) * deriv A.map t = 1 := by
    apply exists_regular_circle_tangent_arc p z.1 z.2.1
    intro hz
    exact z.2.2 ⟨z.1, hz, rfl⟩
  choose A U hU hzU hcover htan using hloc
  have hGcover : G ⊆ ⋃ z : G, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
    U hU hGcover
  let S : ℕ → Set ℝ := fun j => normalProjection θ ''
    {z | z ∈ (A (v j)).trace ∧ (a z * exp ((θ : ℂ) * I)).im = 0}
  have hSj (j : ℕ) : volume (S j) = 0 :=
    (A (v j)).projection_tangent_values_null θ a (htan (v j))
  have hnull : volume (⋃ j, S j) = 0 := measure_iUnion_null hSj
  apply measure_mono_null (t := normalProjection θ '' C ∪ ⋃ j, S j) ?_
    (measure_union_null hnullC hnull)
  rintro h ⟨z, hz, rfl⟩
  by_cases hzC : z ∈ C
  · exact Or.inl ⟨z, hzC, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hv (show z ∈ G from ⟨hz.1, hzC⟩))
  exact Or.inr (mem_iUnion.mpr ⟨j, ⟨z, ⟨hcover (v j) ⟨hj, hz.1⟩, hz.2⟩, rfl⟩⟩)

theorem ae_circleSlice_simple_real_roots (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (circleSlice p (exp ((θ : ℂ) * I)) h).eval x = 0 →
      (circleSlice p (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (circle_tangent_offsets_null p hn θ)] with h hh
  intro x hx hd
  let z := exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I)
  have hz : z ∈ lemniscate p := by
    rw [circleSlice_eval] at hx
    change ‖p.eval z‖ = 1
    have H := norm_nonneg (p.eval z)
    change ‖p.eval z‖ ^ 2 - 1 = 0 at hx
    nlinarith
  exact hh ⟨z, ⟨hz, circleSlice_tangency_log p _ h x hz hd⟩,
    normalProjection_rotated_line θ h x⟩

end EHP

end
-- ===== EHP.RealRootCountStability =====
section
open Polynomial Filter Set Metric
open scoped Topology

namespace EHP

/-- Under bounded-degree coefficient convergence, uniformly bounded real
zeros cannot outnumber the simple real zeros of the limit. No assertion is
made about nonreal or repeated nonreal roots. -/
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
-- ===== EHP.CircleSliceContinuity =====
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
-- ===== EHP.CircleCountContinuity =====
section
open Polynomial MeasureTheory Set Filter Complex
open scoped Topology ENNReal

namespace EHP

theorem circleSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) : circleSlice p u h ≠ 0 := by
  have H := (circleSlice_degree_and_top_coeff p hp hn u hu h).2
  intro he
  simp only [he, coeff_zero, zero_ne_one] at H

theorem circle_intersection_count_eq_card (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (θ h : ℝ) :
    curveIntersectionCount (lemniscate p) θ h =
      ((circleSlice p (exp ((θ : ℂ) * I)) h).roots.toFinset.card : ℝ≥0∞) := by
  classical
  let u := exp ((θ : ℂ) * I)
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let T := ((circleSlice p u h).roots.toFinset : Set ℝ)
  have hq0 := circleSlice_ne_zero p hp hn u (norm_exp_ofReal_mul_I θ) h
  have hmem (x : ℝ) : x ∈ T ↔ ‖p.eval (g x)‖ = 1 := by
    simp only [T, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0, IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (g x))
    change ‖p.eval (g x)‖ ^ 2 - 1 = 0 ↔ ‖p.eval (g x)‖ = 1
    constructor <;> intro he <;> nlinarith
  have hgi : Function.Injective g := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have heq : {z | z ∈ lemniscate p ∧ normalProjection θ z = h} = g '' T := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (hmem x).mpr ?_, hx⟩
      change ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ = 1
      simpa only [u, hx, lemniscate, Set.mem_ofPred_eq] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hmem x).mp hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image]
  rw [← (Finset.finite_toSet _).cast_ncard_eq]
  simp [Set.ncard_coe_finset, u]

theorem ae_eventually_circle_intersection_count_le
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (lemniscate (P k)) θ h ≤
        curveIntersectionCount (lemniscate p) θ h := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  filter_upwards [ae_circleSlice_simple_real_roots p hn θ] with h hsimple
  have hdeg (k : ℕ) : (circleSlice (P k) u h).natDegree ≤ 2 * p.natDegree := by
    simpa only [hd k] using (circleSlice_degree_and_top_coeff (P k) (hP k) (hnP k) u hu h).1
  have hrootbound (k : ℕ) (x : ℝ) (hx : (circleSlice (P k) u h).eval x = 0) : |x| ≤ B := by
    let z := u * ((x : ℂ) + (h : ℂ) * I)
    have hz : z ∈ lemniscate (P k) := by
      rw [circleSlice_eval] at hx
      change ‖(P k).eval z‖ = 1
      have H := norm_nonneg ((P k).eval z)
      change ‖(P k).eval z‖ ^ 2 - 1 = 0 at hx
      nlinarith
    have hnorm : ‖z‖ = ‖(x : ℂ) + (h : ℂ) * I‖ := by simp only [z, norm_mul, hu, one_mul]
    have H := abs_re_le_norm ((x : ℂ) + (h : ℂ) * I)
    have H' : |x| ≤ ‖z‖ := by simpa [hnorm] using H
    exact H'.trans (hbound k z hz)
  have H := eventually_real_root_count_le (fun k => circleSlice (P k) u h)
    (circleSlice p u h) (2 * p.natDegree) hdeg
    (circleSlice_degree_and_top_coeff p hp hn u hu h).1 (circleSlice_ne_zero p hp hn u hu h)
    (fun j => tendsto_circleSlice_coeff P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
    B hB.le hrootbound hsimple
  filter_upwards [H] with k hk
  rw [circle_intersection_count_eq_card (P k) (hP k) (hnP k),
    circle_intersection_count_eq_card p hp hn]
  exact_mod_cast hk

end EHP

end
-- ===== EHP.CircleCrofton =====
section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- Crofton with the exact unoriented-line normalization for every Borel
part of a polynomial lemniscate, including critical levels. -/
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

theorem crofton_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (lemniscate p) θ h) = 2 * length p := by
  exact crofton_polynomial_circle_subset p hn (lemniscate p)
    (isClosed_lemniscate p).measurableSet (Subset.refl _)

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

end EHP

end
-- ===== EHP.CircleProjectionMeasurability =====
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
-- ===== EHP.CircleLocalLength =====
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
-- ===== EHP.LIntegralUpperSemicontinuity =====
section
open MeasureTheory Filter
open scoped ENNReal

namespace EHP

theorem limsup_lintegral_le_of_ae_limsup_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ≥0∞) (f g : α → ℝ≥0∞)
    (hF : ∀ k, AEMeasurable (F k) μ) (hbound : ∀ k, F k ≤ᵐ[μ] g)
    (hfin : (∫⁻ x, g x ∂μ) ≠ ⊤)
    (hlim : ∀ᵐ x ∂μ, limsup (fun k => F k x) atTop ≤ f x) :
    limsup (fun k => ∫⁻ x, F k x ∂μ) atTop ≤ ∫⁻ x, f x ∂μ := by
  let G : ℕ → α → ℝ≥0∞ := fun k => (hF k).mk (F k)
  have heq (k : ℕ) : F k =ᵐ[μ] G k := (hF k).ae_eq_mk
  have hall : ∀ᵐ x ∂μ, ∀ k, F k x = G k x := ae_all_iff.mpr heq
  have hbound' (k : ℕ) : G k ≤ᵐ[μ] g := by
    filter_upwards [heq k, hbound k] with x hx hb
    rwa [← hx]
  have hint (k : ℕ) : (∫⁻ x, F k x ∂μ) = ∫⁻ x, G k x ∂μ := lintegral_congr_ae (heq k)
  simp_rw [hint]
  apply (limsup_lintegral_le g (fun k => (hF k).measurable_mk) hbound' hfin).trans
  apply lintegral_mono_ae
  filter_upwards [hall, hlim] with x hx hl
  simpa only [hx] using hl

end EHP

end
-- ===== EHP.LengthUpperSemicontinuity =====
section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace EHP

theorem circle_projection_integral_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (B θ : ℝ)
    (hb : ∀ z ∈ lemniscate p, ‖z‖ ≤ B) :
    (∫⁻ h : ℝ, curveIntersectionCount (lemniscate p) θ h) ≤
      (2 * p.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * B) := by
  have hs : lemniscate p ⊆ closedBall 0 B := by
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using hb z hz
  have hsupport := projection_count_support_closedBall (lemniscate p) 0 B θ hs
  rw [← setLIntegral_eq_of_support_subset hsupport]
  calc
    _ ≤ ∫⁻ _h in Icc (normalProjection θ 0 - B) (normalProjection θ 0 + B),
        (2 * p.natDegree : ℝ≥0∞) :=
      lintegral_mono (fun h => lemniscate_intersection_count_le p hp hn θ h)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc]
      congr 2
      ring

/-- Upper semicontinuity of the actual Hausdorff length in fixed-degree
monic coefficient space. Critical points and critical values may collide. -/
theorem limsup_length_le_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    limsup (fun k => length (P k)) atTop ≤ length p := by
  obtain ⟨B, hB, hb⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  let C₀ : ℝ≥0∞ := 2 * p.natDegree
  have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (by simp)
  let T := Icc (-B) B
  let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount (lemniscate q) θ h
  have hsupport (k : ℕ) (θ : ℝ) :
      Function.support (curveIntersectionCount (lemniscate (P k)) θ) ⊆ T := by
    have hs : lemniscate (P k) ⊆ closedBall 0 B := by
      intro z hz
      simpa only [mem_closedBall, dist_zero_right] using hb k z hz
    simpa only [normalProjection, mul_zero, Complex.zero_im, zero_sub, zero_add] using
      projection_count_support_closedBall (lemniscate (P k)) 0 B θ hs
  have hJ (k : ℕ) : Measurable (J (P k)) :=
    (circle_projection_measurability (P k) (hnP k) _
      (isClosed_lemniscate _).measurableSet (Subset.refl _)).2
  have hinner (θ : ℝ) : limsup (fun k => J (P k) θ) atTop ≤ J p θ := by
    have heq (k : ℕ) : J (P k) θ =
        ∫⁻ h in T, curveIntersectionCount (lemniscate (P k)) θ h :=
      (setLIntegral_eq_of_support_subset (hsupport k θ)).symm
    simp_rw [heq]
    apply (limsup_lintegral_le_of_ae_limsup_le (volume.restrict T)
      (fun k h => curveIntersectionCount (lemniscate (P k)) θ h)
      (curveIntersectionCount (lemniscate p) θ) (fun _ => C₀) ?_ ?_ ?_ ?_).trans
    · exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    · intro k
      exact ((circle_projection_measurability (P k) (hnP k) _
        (isClosed_lemniscate _).measurableSet (Subset.refl _)).1 θ).restrict
    · intro k
      exact Eventually.of_forall (fun h => by
        simpa only [hd k] using lemniscate_intersection_count_le (P k) (hP k) (hnP k) θ h)
    · simp only [lintegral_const, Measure.restrict_apply_univ, T, Real.volume_Icc]
      exact ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top
    · have H := ae_mono (Measure.restrict_le_self (μ := volume) (s := T))
        (ae_eventually_circle_intersection_count_le P p hp hn hP hd hc θ)
      filter_upwards [H] with h hh
      exact limsup_le_of_le (by isBoundedDefault) hh
  have hbound (k : ℕ) (θ : ℝ) : J (P k) θ ≤ C₀ * ENNReal.ofReal (2 * B) := by
    simpa only [hd k] using circle_projection_integral_le (P k) (hP k) (hnP k) B θ (hb k)
  have H := limsup_lintegral_le_of_ae_limsup_le
    (volume.restrict (Icc (0 : ℝ) Real.pi)) (fun k θ => J (P k) θ) (J p)
    (fun _ => C₀ * ENNReal.ofReal (2 * B))
    (fun k => (hJ k).aemeasurable)
    (fun k => Eventually.of_forall (hbound k))
    (by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
    (Eventually.of_forall hinner)
  have heqP (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) = 2 * length (P k) :=
    crofton_lemniscate (P k) (hnP k)
  have heqp : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) = 2 * length p :=
    crofton_lemniscate p hn
  simp_rw [heqP, heqp] at H
  rw [ENNReal.limsup_const_mul_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
  have H' := mul_le_mul_of_nonneg_left H
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'

end EHP

end
-- ===== EHP.LengthContinuity =====
section
open Polynomial Filter Set MeasureTheory
open scoped Topology ENNReal Classical

namespace EHP

theorem ae_eventually_circle_intersection_count_ge
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (lemniscate p) θ h ≤
        curveIntersectionCount (lemniscate (P k)) θ h := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  filter_upwards [ae_circleSlice_simple_real_roots p hn θ] with h hsimple
  have hdeg (k : ℕ) : (circleSlice (P k) u h).natDegree ≤ 2 * p.natDegree := by
    simpa only [hd k] using (circleSlice_degree_and_top_coeff (P k) (hP k) (hnP k) u hu h).1
  have H := eventually_real_root_count_in_open_le (fun k => circleSlice (P k) u h)
    (circleSlice p u h) (2 * p.natDegree) hdeg
    (circleSlice_degree_and_top_coeff p hp hn u hu h).1
    (fun j => tendsto_circleSlice_coeff P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
    (circleSlice p u h).roots.toFinset (fun x hx => by
      have he := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
      exact ⟨he, hsimple x he⟩) univ isOpen_univ (subset_univ _)
  filter_upwards [H] with k hk
  rw [circle_intersection_count_eq_card p hp hn,
    circle_intersection_count_eq_card (P k) (hP k) (hnP k)]
  have hk' : (circleSlice p u h).roots.toFinset.card ≤
      (circleSlice (P k) u h).roots.toFinset.card := by
    simpa only [mem_univ, Finset.filter_true] using hk
  exact_mod_cast hk'

theorem length_le_liminf_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    length p ≤ liminf (fun k => length (P k)) atTop := by
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount (lemniscate q) θ h
  have hJ (k : ℕ) : Measurable (J (P k)) :=
    (circle_projection_measurability (P k) (hnP k) _
      (isClosed_lemniscate _).measurableSet (Subset.refl _)).2
  have hinner (θ : ℝ) : J p θ ≤ liminf (fun k => J (P k) θ) atTop := by
    apply le_trans ?_ (lintegral_liminf_le' (fun k =>
      (circle_projection_measurability (P k) (hnP k) _
        (isClosed_lemniscate _).measurableSet (Subset.refl _)).1 θ))
    apply lintegral_mono_ae
    filter_upwards [ae_eventually_circle_intersection_count_ge P p hp hn hP hd hc θ] with h hh
    exact le_liminf_of_le (by isBoundedDefault) hh
  have H := (lintegral_mono (μ := volume.restrict (Icc (0 : ℝ) Real.pi)) hinner).trans
    (lintegral_liminf_le hJ)
  have heqP (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) = 2 * length (P k) :=
    crofton_lemniscate (P k) (hnP k)
  have heqp : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) = 2 * length p :=
    crofton_lemniscate p hn
  simp_rw [heqP, heqp] at H
  rw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
  have H' := mul_le_mul_of_nonneg_left H
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'

theorem tendsto_length_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    Tendsto (fun k => length (P k)) atTop (𝓝 (length p)) :=
  tendsto_of_le_liminf_of_limsup_le
    (length_le_liminf_of_coeff_tendsto P p hp hn hP hd hc)
    (limsup_length_le_of_coeff_tendsto P p hp hn hP hd hc)

end EHP

end
-- ===== EHP.AffinePolynomial =====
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
-- ===== EHP.PolynomialScaleLength =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Pointwise

namespace EHP

theorem scaleRoots_lemniscate_level (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
    lemniscate (p.scaleRoots ((r : ℂ)⁻¹)) =
      (fun z : ℂ => (r : ℂ)⁻¹ * z) '' {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heval (w : ℂ) :
      ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ =
        (r ^ p.natDegree)⁻¹ * ‖p.eval w‖ := by
    rw [scaleRoots_eval_mul, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_pow]
  ext z
  constructor
  · intro hz
    refine ⟨(r : ℂ) * z, ?_, ?_⟩
    · have H := heval ((r : ℂ) * z)
      rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul, hz] at H
      exact ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hr.ne')).mp H.symm).symm
    · simp only [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
  · rintro ⟨w, hw, rfl⟩
    change ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ = 1
    rw [heval, hw, inv_mul_cancel₀ (pow_ne_zero p.natDegree hr.ne')]

theorem length_scaleRoots_level (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
    length (p.scaleRoots ((r : ℂ)⁻¹)) =
      ENNReal.ofReal r⁻¹ * μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
  rw [length, scaleRoots_lemniscate_level p r hr]
  change μH[1] ((r : ℂ)⁻¹ • {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree}) = _
  rw [Measure.hausdorffMeasure_smul₀ zero_le_one
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))]
  simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
  congr 1
  apply NNReal.eq
  simp only [coe_nnnorm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)]

/-- In particular this continuity includes the critical boundary level;
it is not a regular-level limiting assumption. -/
theorem continuous_length_scaleRoots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Continuous (fun t : ℂ => length (p.scaleRoots t)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a t ht
  apply tendsto_length_of_coeff_tendsto (fun k => p.scaleRoots (a k)) (p.scaleRoots t)
    ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    (fun k => (monic_scaleRoots_iff (a k)).mpr hp)
    (fun k => by simp only [natDegree_scaleRoots])
  intro j
  simp only [coeff_scaleRoots]
  exact tendsto_const_nhds.mul (ht.pow _)

end EHP

end
-- ===== EHP.ExteriorScaledCircle =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace EHP

def scaledExteriorInverse (g : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (t : ℂ) * inverseFromMultiplier g (z / (t : ℂ))

theorem scaledExteriorInverse_eq (g : ℂ → ℂ) (t : ℝ) (ht : t ≠ 0) (z : ℂ) :
    scaledExteriorInverse g t z = z * g ((t : ℂ) / z) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp only [scaledExteriorInverse, inverseFromMultiplier, div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

theorem scaledExteriorInverse_geometry (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    scaledExteriorInverse g t '' sphere (0 : ℂ) 1 = lemniscate (p.scaleRoots (t : ℂ)) ∧
    InjOn (scaledExteriorInverse g t) (sphere (0 : ℂ) 1) ∧
    ContinuousOn (fun z => exteriorJacobian g ((t : ℂ) / z)) (sphere (0 : ℂ) 1) ∧
    (∀ z ∈ sphere (0 : ℂ) 1,
      HasStrictDerivAt (scaledExteriorInverse g t) (exteriorJacobian g ((t : ℂ) / z)) z) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, exteriorJacobian g ((t : ℂ) / z) ≠ 0) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖z‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hz
  have hout (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : 1 < ‖z / (t : ℂ)‖ := by
    simp only [norm_div, hnorm z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, one_div]
    exact (one_lt_inv₀ ht).mpr ht1
  have hin (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : (t : ℂ) / z ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hnorm z hz, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht1
  have hi := inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg
  have hd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
      HasDerivAt (scaledExteriorInverse g t) (exteriorJacobian g ((t : ℂ) / z)) z := by
    have H := ((inverseFromMultiplier_hasDerivAt g hga (z / (t : ℂ)) (hout z hz)).comp z
      ((hasDerivAt_id z).div_const (t : ℂ))).const_mul (t : ℂ)
    convert! H using 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp
  have ha (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : AnalyticAt ℂ (scaledExteriorInverse g t) z := by
    exact analyticAt_const.mul ((inverseFromMultiplier_analyticAt g _ (hout z hz) hga).comp
      (f := fun z : ℂ => z / (t : ℂ)) analyticAt_id.div_const)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hscale := scaleRoots_lemniscate_level p t⁻¹ (inv_pos.mpr ht)
    simp only [Complex.ofReal_inv, inv_inv] at hscale
    rw [hscale, exterior_inverse_level_image p hn _ hi (inverseFromMultiplier_power p g hg)
      t⁻¹ ((one_lt_inv₀ ht).mpr ht1)]
    have hs : (fun z : ℂ => z / (t : ℂ)) '' sphere (0 : ℂ) 1 = sphere 0 t⁻¹ := by
      simpa only [Complex.ofReal_inv, div_eq_mul_inv, mul_comm] using
        mul_unitCircle_image t⁻¹ (inv_pos.mpr ht)
    rw [← hs, image_image, image_image]
    rfl
  · intro z hz w hw he
    have H := hi (hout z hz) (hout w hw) (mul_left_cancel₀ htc he)
    exact (div_left_inj' htc).mp H
  · intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hnorm z hz]; norm_num)
    exact ((exteriorJacobian_analytic g hga _ (hin z hz)).comp
      (f := fun z : ℂ => (t : ℂ) / z) (analyticAt_const.div analyticAt_id hz0)).continuousAt.continuousWithinAt
  · intro z hz
    rw [← (hd z hz).deriv]
    exact (ha z hz).hasStrictDerivAt
  · intro z hz
    exact exteriorJacobian_ne_zero p hn g hg0 hga hg _ (hin z hz)

end EHP

end
-- ===== EHP.WeightedExteriorFunction =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/-- Multiplication by the power t^degree(B) removes the pole of B(f(1/t)). -/
def weightedExteriorFunction (B : ℂ[X]) (g H : ℂ → ℂ) (t : ℂ) : ℂ :=
  bivariateEval (homogenizedPolynomial B) t (g t) * H t

theorem weightedExteriorFunction_analytic (B : ℂ[X]) (g H : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (weightedExteriorFunction B g H) (ball (0 : ℂ) 1) := by
  intro z hz
  exact (bivariateEval_analyticAt (homogenizedPolynomial B) id g z analyticAt_id
    (hg z hz)).mul (hH z hz)

theorem weightedExteriorFunction_zero (B : ℂ[X]) (g H : ℂ → ℂ)
    (hg : g 0 = 1) (hH : H 0 = 1) :
    weightedExteriorFunction B g H 0 = B.leadingCoeff := by
  simp [weightedExteriorFunction, homogenizedPolynomial_eval, scaleRoots_zero, hg, hH]

theorem weightedExteriorFunction_circle_norm (B : ℂ[X]) (g H : ℂ → ℂ)
    (hH : ∀ s ∈ ball (0 : ℂ) 1, H s ^ 2 = exteriorJacobian g s)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖weightedExteriorFunction B g H ((t : ℂ) / z)‖ ^ 2 =
      ‖exteriorJacobian g ((t : ℂ) / z)‖ * ‖(B.scaleRoots (t : ℂ)).eval (scaledExteriorInverse g t z)‖ ^ 2 := by
  have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz1]; norm_num)
  have hin : (t : ℂ) / z ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hz1, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht1
  have he : (B.scaleRoots (t : ℂ)).eval (scaledExteriorInverse g t z) =
      z ^ B.natDegree * bivariateEval (homogenizedPolynomial B) ((t : ℂ) / z) (g ((t : ℂ) / z)) := by
    rw [scaledExteriorInverse_eq g t ht.ne', ← homogenizedPolynomial_eval]
    have hm : z * ((t : ℂ) / z) = t := by field_simp
    conv_lhs => arg 2; rw [← hm]
    exact homogenizedPolynomial_homogeneous B z ((t : ℂ) / z) (g ((t : ℂ) / z))
  have hs : ‖H ((t : ℂ) / z)‖ ^ 2 = ‖exteriorJacobian g ((t : ℂ) / z)‖ := by
    rw [← norm_pow, hH _ hin]
  rw [he]
  simp only [weightedExteriorFunction, norm_mul, norm_pow, hz1, one_pow, one_mul, mul_pow, hs]
  ring

end EHP

end
-- ===== EHP.WeightedConformalLengthLocal =====
section
open Set MeasureTheory
open scoped ENNReal NNReal Classical

namespace EHP

/-- Only local regularity of the source map is needed for weighted
arclength substitution. Its arbitrary values away from the source set
do not enter the formula. -/
theorem weighted_hausdorff_image_local (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : InjOn f S)
    (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  let F := S.piecewise f (fun _ => 0)
  have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn hS.measurableSet
  have hF (z : ℂ) (hz : z ∈ S) : F z = f z := piecewise_eq_of_mem _ _ _ hz
  have hFc : ContinuousOn F S := hf.congr hF
  have hFi : InjOn F S := by
    intro z hz w hw he
    exact hinj hz hw (by simpa only [hF z hz, hF w hw] using he)
  have him : F '' S = f '' S := image_congr hF
  have hμ : imageLengthMeasure F S = imageLengthMeasure f S := by
    unfold imageLengthMeasure
    congr 2
    funext z
    exact hF z z.property
  rw [← him, ← map_imageLengthMeasure F S hS hFc hFi hFm, lintegral_map hg hFm,
    hμ, imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  refine (lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hFm).aemeasurable)).trans ?_
  apply setLIntegral_congr_fun hS.measurableSet
  intro z hz
  dsimp only [Pi.mul_apply, Function.comp_def]
  rw [hF z hz]

end EHP

end
-- ===== EHP.WeightedCircleMean =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace EHP

theorem weighted_unitCircle_image_eq_average (f df : ℂ → ℂ) (B : ℂ[X])
    (hinj : InjOn f (sphere (0 : ℂ) 1))
    (hdfc : ContinuousOn df (sphere (0 : ℂ) 1))
    (hderiv : ∀ z ∈ sphere (0 : ℂ) 1, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ sphere (0 : ℂ) 1, df z ≠ 0) :
    (∫⁻ w in f '' sphere (0 : ℂ) 1, ENNReal.ofReal (‖B.eval w‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖ * ‖B.eval (f z)‖ ^ 2) 0 1) := by
  have hf : ContinuousOn f (sphere (0 : ℂ) 1) := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun z => df z * (B.eval (f z)) ^ 2) (sphere (0 : ℂ) 1) :=
    hdfc.mul ((B.continuous.comp_continuousOn hf).pow 2)
  rw [weighted_hausdorff_image_local f df (sphere (0 : ℂ) 1) (isCompact_sphere 0 1)
    (by rw [hausdorffMeasure_unitCircle]; exact ENNReal.ofReal_lt_top)
    hinj hdfc hderiv hdf _ (by fun_prop)]
  have he : (∫⁻ z in sphere (0 : ℂ) 1,
      (‖df z‖₊ : ℝ≥0∞) * ENNReal.ofReal (‖B.eval (f z)‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∫⁻ z in sphere (0 : ℂ) 1, ENNReal.ofReal ‖df z * (B.eval (f z)) ^ 2‖ ∂(μH[1] : Measure ℂ) := by
    apply lintegral_congr
    intro z
    rw [norm_mul, norm_pow, ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [he, lintegral_unitCircle_norm_eq_average _ hw]
  congr 2
  apply Real.circleAverage_congr_sphere
  intro z _
  simp only [norm_mul, norm_pow]

end EHP

end
-- ===== EHP.CircleMeasureLowerSemicontinuity =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal Classical

namespace EHP

theorem circle_intersection_count_inter_eq_card (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (U : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount (U ∩ lemniscate p) θ h =
      (((circleSlice p (exp ((θ : ℂ) * I)) h).roots.toFinset.filter
        (fun x : ℝ => exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I) ∈ U)).card : ℝ≥0∞) := by
  let u := exp ((θ : ℂ) * I)
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let T := (circleSlice p u h).roots.toFinset.filter (fun x => g x ∈ U)
  have hq0 := circleSlice_ne_zero p hp hn u (norm_exp_ofReal_mul_I θ) h
  have hroot (x : ℝ) : x ∈ (circleSlice p u h).roots.toFinset ↔ ‖p.eval (g x)‖ = 1 := by
    simp only [Multiset.mem_toFinset, mem_roots hq0, IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (g x))
    change ‖p.eval (g x)‖ ^ 2 - 1 = 0 ↔ ‖p.eval (g x)‖ = 1
    constructor <;> intro he <;> nlinarith
  have hmem (x : ℝ) : x ∈ T ↔ g x ∈ U ∩ lemniscate p := by
    simp only [T, Finset.mem_filter, hroot, mem_inter_iff, mem_lemniscate, and_comm]
  have hgi : Function.Injective g := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have heq : {z | z ∈ U ∩ lemniscate p ∧ normalProjection θ z = h} = g '' (T : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (hmem x).mpr ?_, hx⟩
      simpa only [g, u, hx] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hmem x).mp hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image, ← (Finset.finite_toSet T).cast_ncard_eq]
  simp only [ncard_coe_finset]
  norm_cast

theorem ae_eventually_circle_open_intersection_count_ge
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (U : Set ℂ) (hU : IsOpen U) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (U ∩ lemniscate p) θ h ≤
        curveIntersectionCount (U ∩ lemniscate (P k)) θ h := by
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  filter_upwards [ae_circleSlice_simple_real_roots p hn θ] with h hsimple
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let V := g ⁻¹' U
  let S := (circleSlice p u h).roots.toFinset.filter (fun x => x ∈ V)
  have hV : IsOpen V := hU.preimage (by dsimp [g]; fun_prop)
  have hdeg (k : ℕ) : (circleSlice (P k) u h).natDegree ≤ 2 * p.natDegree := by
    simpa only [hd k] using (circleSlice_degree_and_top_coeff (P k) (hP k) (hnP k) u hu h).1
  have H := eventually_real_root_count_in_open_le (fun k => circleSlice (P k) u h)
    (circleSlice p u h) (2 * p.natDegree) hdeg
    (circleSlice_degree_and_top_coeff p hp hn u hu h).1
    (fun j => tendsto_circleSlice_coeff P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
    S (fun x hx => by
      have he := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      exact ⟨he, hsimple x he⟩) V hV (fun x hx => (Finset.mem_filter.mp hx).2)
  filter_upwards [H] with k hk
  rw [circle_intersection_count_inter_eq_card p hp hn U,
    circle_intersection_count_inter_eq_card (P k) (hP k) (hnP k) U]
  exact_mod_cast hk

/-- Arclength cannot disappear in an open source region under fixed-degree
coefficient convergence. Together with total-length continuity this gives
the measure convergence needed for weighted boundary formulas. -/
theorem circle_measure_open_le_liminf
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (U : Set ℂ) (hU : IsOpen U) :
    μH[1] (U ∩ lemniscate p) ≤ liminf (fun k => μH[1] (U ∩ lemniscate (P k))) atTop := by
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount (U ∩ lemniscate q) θ h
  have hS (q : ℂ[X]) : MeasurableSet (U ∩ lemniscate q) :=
    hU.measurableSet.inter (isClosed_lemniscate q).measurableSet
  have hJ (k : ℕ) : Measurable (J (P k)) :=
    (circle_projection_measurability (P k) (hnP k) _ (hS (P k)) inter_subset_right).2
  have hinner (θ : ℝ) : J p θ ≤ liminf (fun k => J (P k) θ) atTop := by
    apply le_trans ?_ (lintegral_liminf_le' (fun k =>
      (circle_projection_measurability (P k) (hnP k) _ (hS (P k)) inter_subset_right).1 θ))
    apply lintegral_mono_ae
    filter_upwards [ae_eventually_circle_open_intersection_count_ge P p hp hn hP hd hc U hU θ]
      with h hh
    exact le_liminf_of_le (by isBoundedDefault) hh
  have H := (lintegral_mono (μ := volume.restrict (Icc (0 : ℝ) Real.pi)) hinner).trans
    (lintegral_liminf_le hJ)
  have heqP (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) =
      2 * μH[1] (U ∩ lemniscate (P k)) :=
    crofton_polynomial_circle_subset (P k) (hnP k) _ (hS (P k)) inter_subset_right
  have heqp : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) =
      2 * μH[1] (U ∩ lemniscate p) :=
    crofton_polynomial_circle_subset p hn _ (hS p) inter_subset_right
  simp_rw [heqP, heqp] at H
  rw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
  have H' := mul_le_mul_of_nonneg_left H
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'

end EHP

end
-- ===== EHP.RationalVelocityEnergy =====
section
open Polynomial MeasureTheory Set
open scoped ENNReal NNReal

namespace EHP

theorem inverseSpeed_pos (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    0 < inverseSpeed p w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
  let ζ : p.eval ⁻¹' {w} := ⟨z, hz⟩
  have H : 0 < (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ := by
    exact ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  change 0 < ∑' q : p.eval ⁻¹' {w}, (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹
  exact H.trans_le (ENNReal.le_tsum (f := fun q : p.eval ⁻¹' {w} =>
    (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹) ζ)

theorem length_pos (p : ℂ[X]) (hn : 0 < p.natDegree) : 0 < length p := by
  rw [length_eq_inverseSpeed_circle p hn,
    lintegral_pos_iff_support (inverseSpeed_measurable p hn)]
  have H : Function.support (inverseSpeed p) = univ := by
    ext w
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (inverseSpeed_pos p hn w).ne'
  rw [H, Measure.restrict_apply_univ, hausdorffMeasure_unitCircle]
  exact ENNReal.ofReal_pos.mpr (by positivity)

end EHP

end
-- ===== EHP.CircleMeasureContinuity =====
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace EHP

/-- The actual arclength measure, with its finite-measure topology. -/
def circleArclengthMeasure (p : ℂ[X]) (hn : 0 < p.natDegree) : FiniteMeasure ℂ :=
  ⟨(μH[1] : Measure ℂ).restrict (lemniscate p), ⟨by
    simpa only [Measure.restrict_apply_univ, length] using length_lt_top p hn⟩⟩

theorem circleArclengthMeasure_mass (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ((circleArclengthMeasure p hn).mass : ℝ≥0∞) = length p := by
  rw [FiniteMeasure.ennreal_mass]
  exact Measure.restrict_apply_univ (lemniscate p)

theorem circleArclengthMeasure_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) :
    circleArclengthMeasure p hn ≠ 0 := by
  intro he
  have h := circleArclengthMeasure_mass p hn
  rw [he] at h
  simpa using (length_pos p hn).ne' h.symm

theorem finiteMeasure_normalize_apply (μ : FiniteMeasure ℂ) (hμ : μ ≠ 0) (U : Set ℂ) :
    (μ.normalize : Measure ℂ) U = ((μ : Measure ℂ) univ)⁻¹ * (μ : Measure ℂ) U := by
  rw [μ.toMeasure_normalize_eq_of_nonzero hμ]
  change (↑(μ.mass⁻¹) : ℝ≥0∞) * (μ : Measure ℂ) U = _
  rw [ENNReal.coe_inv (μ.mass_nonzero_iff.mpr hμ), FiniteMeasure.ennreal_mass]

/-- Weak convergence includes singular levels and coincident critical points. -/
theorem tendsto_circleArclengthMeasure_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    Tendsto (fun k => circleArclengthMeasure (P k) (by rw [hd k]; exact hn)) atTop
      (𝓝 (circleArclengthMeasure p hn)) := by
  let μ := circleArclengthMeasure p hn
  let ν : ℕ → FiniteMeasure ℂ := fun k => circleArclengthMeasure (P k) (by rw [hd k]; exact hn)
  have hmass : Tendsto (fun k => ((ν k).mass : ℝ≥0∞)) atTop (𝓝 (μ.mass : ℝ≥0∞)) := by
    simp only [ν, μ, circleArclengthMeasure_mass]
    exact tendsto_length_of_coeff_tendsto P p hp hn hP hd hc
  have hmassNN : Tendsto (fun k => (ν k).mass) atTop (𝓝 μ.mass) :=
    ENNReal.tendsto_coe.mp hmass
  have hnorm : Tendsto (fun k => (ν k).normalize) atTop (𝓝 μ.normalize) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro U hU
    have hbase : (μ : Measure ℂ) U ≤ liminf (fun k => (ν k : Measure ℂ) U) atTop := by
      simpa only [μ, ν, circleArclengthMeasure, FiniteMeasure.toMeasure,
        Measure.restrict_apply hU.measurableSet] using
        circle_measure_open_le_liminf P p hp hn hP hd hc U hU
    have hinv : Tendsto (fun k => ((ν k : Measure ℂ) univ)⁻¹) atTop
        (𝓝 ((μ : Measure ℂ) univ)⁻¹) := by
      simp only [← FiniteMeasure.ennreal_mass]
      exact tendsto_inv_iff.mpr hmass
    rw [finiteMeasure_normalize_apply μ (circleArclengthMeasure_ne_zero p hn)]
    simp_rw [finiteMeasure_normalize_apply (ν _) (circleArclengthMeasure_ne_zero _ _)]
    calc
      ((μ : Measure ℂ) univ)⁻¹ * (μ : Measure ℂ) U
          ≤ ((μ : Measure ℂ) univ)⁻¹ * liminf (fun k => (ν k : Measure ℂ) U) atTop :=
            mul_le_mul_of_nonneg_left hbase zero_le
      _ = liminf (fun k => ((ν k : Measure ℂ) univ)⁻¹) atTop *
          liminf (fun k => (ν k : Measure ℂ) U) atTop := by rw [hinv.liminf_eq]
      _ ≤ liminf (fun k => ((ν k : Measure ℂ) univ)⁻¹ * (ν k : Measure ℂ) U) atTop :=
        ENNReal.le_liminf_mul
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hnorm hmassNN

end EHP

end
-- ===== EHP.WeightedCircleContinuity =====
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction

namespace EHP

theorem tendsto_weighted_circle_length_nn
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (f : ℂ → ℝ≥0) (hf : Continuous f) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ))) := by
  obtain ⟨R, hR, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let K := closedBall (0 : ℂ) R ∪ lemniscate p
  have hK : IsCompact K := (isCompact_closedBall 0 R).union (isCompact_lemniscate p hn)
  obtain ⟨C, hC⟩ := (hK.image hf).bddAbove
  let g : ℂ →ᵇ ℝ≥0 := ⟨⟨fun z => min (f z) C, hf.min continuous_const⟩,
    isBounded_range_iff.mp ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) C)).isBounded.subset (by
      rintro y ⟨z, rfl⟩
      exact ⟨zero_le, min_le_right _ _⟩))⟩
  have hg (z : ℂ) (hz : z ∈ K) : g z = f z :=
    min_eq_left (hC ⟨z, hz, rfl⟩)
  have heqp : (∫⁻ z, (g z : ℝ≥0∞) ∂(circleArclengthMeasure p hn : Measure ℂ)) =
      ∫⁻ z in lemniscate p, (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun (isClosed_lemniscate p).measurableSet
    intro z hz
    dsimp only
    rw [hg z (Or.inr hz)]
  have heqP (k : ℕ) : (∫⁻ z, (g z : ℝ≥0∞)
      ∂(circleArclengthMeasure (P k) (by rw [hd k]; exact hn) : Measure ℂ)) =
      ∫⁻ z in lemniscate (P k), (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun (isClosed_lemniscate (P k)).measurableSet
    intro z hz
    dsimp only
    rw [hg z (Or.inl (by simpa only [mem_closedBall, dist_zero_right] using hbound k z hz))]
  have H := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp
    (tendsto_circleArclengthMeasure_of_coeff_tendsto P p hp hn hP hd hc) g
  simpa only [heqp, heqP] using H

theorem tendsto_weighted_circle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (f : ℂ → ℝ) (hf : Continuous f) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ))) := by
  exact tendsto_weighted_circle_length_nn P p hp hn hP hd hc
    (fun z => (f z).toNNReal) (continuous_real_toNNReal.comp hf)

end EHP

end
-- ===== EHP.WeightedIntegralStability =====
section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace EHP

theorem ennreal_tendsto_of_add_error (a b e : ℕ → ℝ≥0∞) (L : ℝ≥0∞)
    (hb : Tendsto b atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
    (hab : ∀ k, a k ≤ b k + e k) (hba : ∀ k, b k ≤ a k + e k) :
    Tendsto a atTop (𝓝 L) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have h := liminf_le_liminf (f := atTop) (Filter.Eventually.of_forall hba)
    rw [hb.liminf_eq] at h
    exact h.trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he a)
  · have h := limsup_le_limsup (f := atTop) (Filter.Eventually.of_forall hab)
    exact h.trans_eq ((ENNReal.limsup_add_of_right_tendsto_zero he b).trans hb.limsup_eq)

theorem tendsto_lintegral_of_uniform_add_error {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) (f : ℕ → α → ℝ≥0∞) (g : α → ℝ≥0∞)
    (L M : ℝ≥0∞) (e : ℕ → ℝ≥0∞) (hM : M ≠ ⊤)
    (hmass : Tendsto (fun k => μ k Set.univ) atTop (𝓝 M))
    (hg : Tendsto (fun k => ∫⁻ z, g z ∂μ k) atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0))
    (hfg : ∀ k, ∀ᵐ z ∂μ k, f k z ≤ g z + e k)
    (hgf : ∀ k, ∀ᵐ z ∂μ k, g z ≤ f k z + e k) :
    Tendsto (fun k => ∫⁻ z, f k z ∂μ k) atTop (𝓝 L) := by
  have herr : Tendsto (fun k => e k * μ k Set.univ) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul he (Or.inr hM) hmass (Or.inr (by simp))
  apply ennreal_tendsto_of_add_error _ _ _ L hg herr
  · intro k
    calc
      _ ≤ ∫⁻ z, g z + e k ∂μ k := lintegral_mono_ae (hfg k)
      _ = (∫⁻ z, g z ∂μ k) + e k * μ k Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
  · intro k
    calc
      _ ≤ ∫⁻ z, f k z + e k ∂μ k := lintegral_mono_ae (hgf k)
      _ = (∫⁻ z, f k z ∂μ k) + e k * μ k Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]

end EHP

end
-- ===== EHP.PolynomialWeightBounds =====
section
open Polynomial Filter Finset
open scoped Topology BigOperators

namespace EHP

def polynomialDiskBound (B : ℂ[X]) (d : ℕ) (R : ℝ) : ℝ :=
  ∑ j ∈ range (d + 1), ‖B.coeff j‖ * R ^ j

theorem polynomialDiskBound_nonneg (B : ℂ[X]) (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ polynomialDiskBound B d R := by
  apply sum_nonneg
  intro j _
  positivity

theorem norm_eval_le_polynomialDiskBound (B : ℂ[X]) (d : ℕ) (hB : B.natDegree ≤ d)
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖B.eval z‖ ≤ polynomialDiskBound B d R := by
  rw [eval_eq_sum_range' (by omega : B.natDegree < d + 1) z]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _)

theorem norm_eval_sub_le_polynomialDiskBound (A B : ℂ[X]) (d : ℕ)
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖A.eval z - B.eval z‖ ≤ polynomialDiskBound (A - B) d R := by
  rw [← eval_sub]
  exact norm_eval_le_polynomialDiskBound (A - B) d
    ((natDegree_sub_le A B).trans (max_le hA hB)) R hR z hz

theorem norm_sq_difference_le (a b : ℂ) (C e : ℝ)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hb : ‖b‖ ≤ C) (hab : ‖a - b‖ ≤ e) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ e * (2 * C + e) := by
  have hdiff : |‖a‖ - ‖b‖| ≤ e := (abs_norm_sub_norm_le a b).trans hab
  have ha : ‖a‖ ≤ C + e := by
    have H := (abs_le.mp hdiff).2
    linarith
  calc
    _ = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), ← abs_mul]
      congr 1
      ring
    _ ≤ e * (2 * C + e) := mul_le_mul hdiff (by linarith) (by positivity) he

theorem tendsto_polynomialDiskBound_sub
    (B : ℕ → ℂ[X]) (b : ℂ[X]) (d : ℕ) (R : ℝ)
    (hc : ∀ j, Tendsto (fun k => (B k).coeff j) atTop (𝓝 (b.coeff j))) :
    Tendsto (fun k => polynomialDiskBound (B k - b) d R) atTop (𝓝 0) := by
  have H := tendsto_finsetSum (range (d + 1)) (fun j _ =>
    ((hc j).sub (tendsto_const_nhds (x := b.coeff j))).norm.mul_const (R ^ j))
  simpa only [polynomialDiskBound, coeff_sub, sub_self, norm_zero, zero_mul,
    sum_const_zero] using H

end EHP

end
-- ===== EHP.WeightedPolynomialContinuity =====
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace EHP

theorem tendsto_polynomial_weighted_circle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (B : ℕ → ℂ[X]) (b : ℂ[X]) (d : ℕ)
    (hB : ∀ k, (B k).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hBc : ∀ j, Tendsto (fun k => (B k).coeff j) atTop (𝓝 (b.coeff j))) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (‖(B k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, ENNReal.ofReal (‖b.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ))) := by
  obtain ⟨R, hR, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let C := polynomialDiskBound b d R
  let δ : ℕ → ℝ := fun k => polynomialDiskBound (B k - b) d R
  let e : ℕ → ℝ := fun k => δ k * (2 * C + δ k)
  have hC : 0 ≤ C := polynomialDiskBound_nonneg b d R hR.le
  have hδ (k : ℕ) : 0 ≤ δ k := polynomialDiskBound_nonneg _ d R hR.le
  have he (k : ℕ) : 0 ≤ e k :=
    mul_nonneg (hδ k) (add_nonneg (mul_nonneg (by norm_num) hC) (hδ k))
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_polynomialDiskBound_sub B b d R hBc
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_mul] using hδlim.mul (tendsto_const_nhds.add hδlim)
  have herr (k : ℕ) (z : ℂ) (hz : z ∈ lemniscate (P k)) :
      |‖(B k).eval z‖ ^ 2 - ‖b.eval z‖ ^ 2| ≤ e k :=
    norm_sq_difference_le _ _ C (δ k) hC (hδ k)
      (norm_eval_le_polynomialDiskBound b d hb R hR.le z (hbound k z hz))
      (norm_eval_sub_le_polynomialDiskBound (B k) b d (hB k) hb R hR.le z (hbound k z hz))
  apply tendsto_lintegral_of_uniform_add_error
    (fun k => (μH[1] : Measure ℂ).restrict (lemniscate (P k)))
    (fun k z => ENNReal.ofReal (‖(B k).eval z‖ ^ 2))
    (fun z => ENNReal.ofReal (‖b.eval z‖ ^ 2)) _ (length p)
    (fun k => ENNReal.ofReal (e k)) (length_lt_top p hn).ne
  · simpa only [Measure.restrict_apply_univ, length] using
      tendsto_length_of_coeff_tendsto P p hp hn hP hd hc
  · exact tendsto_weighted_circle_length P p hp hn hP hd hc _ (by fun_prop)
  · simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.tendsto 0 |>.comp helim
  · intro k
    filter_upwards [ae_restrict_mem (isClosed_lemniscate (P k)).measurableSet] with z hz
    rw [← ENNReal.ofReal_add (sq_nonneg _) (he k)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (herr k z hz)).2])
  · intro k
    filter_upwards [ae_restrict_mem (isClosed_lemniscate (P k)).measurableSet] with z hz
    rw [← ENNReal.ofReal_add (sq_nonneg _) (he k)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (herr k z hz)).1])

theorem continuous_polynomial_weighted_circle_scaleRoots
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Continuous (fun t : ℂ => ∫⁻ z in lemniscate (p.scaleRoots t),
      ENNReal.ofReal (‖(B.scaleRoots t).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a t ht
  apply tendsto_polynomial_weighted_circle_length
    (fun k => p.scaleRoots (a k)) (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    (fun k => (monic_scaleRoots_iff (a k)).mpr hp)
    (fun k => by simp only [natDegree_scaleRoots])
    (fun j => by simp only [coeff_scaleRoots]; exact tendsto_const_nhds.mul (ht.pow _))
    (fun k => B.scaleRoots (a k)) (B.scaleRoots t) B.natDegree
    (fun k => by simp only [natDegree_scaleRoots, le_refl]) (by simp only [natDegree_scaleRoots, le_refl])
  intro j
  simp only [coeff_scaleRoots]
  exact tendsto_const_nhds.mul (ht.pow _)

end EHP

end
-- ===== EHP.NonnegativeSeriesBoundary =====
section
open Filter Set
open scoped Topology BigOperators ENNReal

namespace EHP

/-- Nonnegative coefficient series reach their boundary value whenever
the function they represent has a limit there. No boundary summability
is assumed: it follows from the proved equality. -/
theorem ennreal_nonnegative_series_boundary (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (L : ℝ → ℝ≥0∞) (b : ℝ≥0∞) (hlim : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 b))
    (heq : ∀ t : ℝ, 0 < t → t < 1 →
      L t = ∑' k : ℕ, ENNReal.ofReal (a k * t ^ (2 * k))) :
    b = ∑' k : ℕ, ENNReal.ofReal (a k) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  apply le_antisymm
  · apply le_of_tendsto hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    apply ENNReal.tsum_le_tsum
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (ha k) (pow_le_one₀ ht.le (show t ≤ 1 from ht1.le))
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    have hs : Tendsto (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k)))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ S, ENNReal.ofReal (a k))) := by
      have hc : Continuous (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k))) :=
        continuous_finset_sum S (fun k _ =>
          ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow (2 * k))))
      simpa only [one_pow, mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hs hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    exact ENNReal.sum_le_tsum S

end EHP

end
-- ===== EHP.WeightedExteriorParseval =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators

namespace EHP

theorem weighted_scaleRoots_eq_exterior_mean
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi *
        Real.circleAverage (fun z => ‖weightedExteriorFunction B g H z‖ ^ 2) 0 t) := by
  obtain ⟨him, hi, hdc, hd, hne⟩ := scaledExteriorInverse_geometry p hp hn hcv g hg0 hga hg t ht ht1
  rw [← him, weighted_unitCircle_image_eq_average _ _ _ hi hdc hd hne]
  congr 1
  congr 1
  calc
    _ = Real.circleAverage (fun z => ‖weightedExteriorFunction B g H ((t : ℂ) / z)‖ ^ 2) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      exact (weightedExteriorFunction_circle_norm B g H hH t ht ht1 z
        (by simpa only [abs_one] using hz)).symm
    _ = Real.circleAverage (fun z => ‖weightedExteriorFunction B g H ((t : ℂ) * z)‖ ^ 2) 0 1 := by
      simp only [div_eq_mul_inv]
      exact Real.circleAverage_zero_one_congr_inv
        (f := fun z => ‖weightedExteriorFunction B g H ((t : ℂ) * z)‖ ^ 2)
    _ = _ := by
      conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
      simp only [add_zero]

theorem weighted_scaleRoots_eq_exterior_series
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∑' k : ℕ, ENNReal.ofReal
        ((2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
          (k.factorial : ℂ)‖ ^ 2) * t ^ (2 * k)) := by
  rw [weighted_scaleRoots_eq_exterior_mean p B hp hn hcv g hg0 hga hg H hH t ht ht1]
  have hs := (analytic_circle_parseval (weightedExteriorFunction B g H) t ht
    ((weightedExteriorFunction_analytic B g H hga hHa).mono (closedBall_subset_ball ht1))).mul_left
      (2 * Real.pi)
  have he : (∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * (‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
        (k.factorial : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
      ENNReal.ofReal (2 * Real.pi *
        Real.circleAverage (fun z => ‖weightedExteriorFunction B g H z‖ ^ 2) 0 t) := by
    rw [← hs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
  simpa only [mul_assoc] using he.symm

/-- The exact weighted coefficient formula at the critical level. The
coefficients are Taylor coefficients of t^degree(B) B(f(1/t)) sqrt(f'(1/t)),
so this is the usual Laurent-coefficient formula with its indices shifted. -/
theorem weighted_exterior_parseval
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∑' k : ℕ, ENNReal.ofReal
        (2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
          (k.factorial : ℂ)‖ ^ 2) := by
  apply ennreal_nonnegative_series_boundary
    (fun k => 2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
      (k.factorial : ℂ)‖ ^ 2) (fun k => by positivity)
    (fun t : ℝ => ∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) _
  · have hc := (continuous_polynomial_weighted_circle_scaleRoots p B hp hn).comp
      Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofReal_one, scaleRoots_one] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · exact weighted_scaleRoots_eq_exterior_series p B hp hn hcv g hg0 hga hg H hHa hH

end EHP

end
-- ===== EHP.Deformation.FirstCoefficientEnergy =====
section
open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

theorem deformationQuotient_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (deformationQuotient p).natDegree = p.natDegree + 1 := by
  have hpd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  have hl : p.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpd
  rw [deformationQuotient, div_def, natDegree_C_mul (inv_ne_zero hl),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hpd),
    natDegree_mul_C (inv_ne_zero hl), natDegree_pow, natDegree_derivative]
  omega

theorem deformationQuotient_leadingCoeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    (deformationQuotient p).leadingCoeff = (p.natDegree : ℂ)⁻¹ := by
  have hd : p.derivative.degree ≤ (p ^ 2).degree := by
    apply (degree_lt_degree ?_).le
    rw [natDegree_derivative, natDegree_pow]
    omega
  rw [deformationQuotient, leadingCoeff_div hd, leadingCoeff_pow, hp.leadingCoeff,
    leadingCoeff_derivative, hp.leadingCoeff, one_pow, one_mul, one_div]

theorem deformation_first_coefficient_leadingCoeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    (C (1 / 2 : ℂ) * (deformationQuotient p).derivative).leadingCoeff =
      ((p.natDegree : ℂ) + 1) / (2 * p.natDegree) := by
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_derivative,
    deformationQuotient_leadingCoeff p hp hn, deformationQuotient_natDegree p hn]
  push_cast
  ring

end EHP

end
-- ===== EHP.AnalyticCoefficientTools =====
section
open Complex Filter
open scoped Topology BigOperators

namespace EHP

theorem continuousAt_eventuallyEq_of_punctured (f g : ℂ → ℂ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  have h0 : f 0 = g 0 := tendsto_nhds_unique
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  change ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = g t at he
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with t ht
  by_cases ht0 : t = 0
  · simpa only [ht0] using h0
  · exact ht (by simpa using ht0)

theorem iteratedDeriv_power_mul_zero (n m : ℕ) (hnm : n < m)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t ^ m * f t) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  simp only [iteratedDeriv_fun_pow_zero, if_neg him, Nat.cast_zero, mul_zero, zero_mul]

theorem iteratedDeriv_id_mul_deriv_zero (n : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t * deriv f t) 0 =
      (n : ℂ) * iteratedDeriv n f 0 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.deriv.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_fun_id_zero, ite_true, mul_one, Nat.choose_one_right]
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · intro i hi hi1
    simp only [iteratedDeriv_fun_id_zero, if_neg hi1, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

theorem coefficient_of_analytic_power_remainder
    (n m : ℕ) (hnm : n < m) (f g R : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) (hR : AnalyticAt ℂ R 0)
    (he : f =ᶠ[𝓝 (0 : ℂ)] (fun t => g t + t ^ m * R t)) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  have hRa : AnalyticAt ℂ (fun t : ℂ => t ^ m * R t) 0 :=
    (analyticAt_id.pow m).mul hR
  rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_add hg.contDiffAt hRa.contDiffAt,
    iteratedDeriv_power_mul_zero n m hnm R hR, add_zero]

end EHP

end
-- ===== EHP.ExteriorQuotientIdentity =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem exterior_polynomial_derivative_identity
    (p : ℂ[X]) (g : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) :
    t ^ (p.natDegree - 1) * p.derivative.eval (g t / t) * exteriorJacobian g t =
      (p.natDegree : ℂ) := by
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [Function.comp_def, inv_inv, mul_one, id_eq] at hd
  have heval : inverseFromMultiplier g t⁻¹ = g t / t := by
    simp only [inverseFromMultiplier, inv_inv, div_eq_mul_inv]
    ring
  rw [heval] at hd
  calc
    t ^ (p.natDegree - 1) * p.derivative.eval (g t / t) * exteriorJacobian g t =
        t ^ (p.natDegree - 1) * (p.derivative.eval (g t / t) * exteriorJacobian g t) := by ring
    _ = t ^ (p.natDegree - 1) * ((p.natDegree : ℂ) * t⁻¹ ^ (p.natDegree - 1)) := by rw [hd]
    _ = (p.natDegree : ℂ) * (t * t⁻¹) ^ (p.natDegree - 1) := by rw [mul_pow]; ring
    _ = (p.natDegree : ℂ) := by rw [mul_inv_cancel₀ ht0, one_pow, mul_one]

/-- The polynomial quotient in reciprocal exterior coordinates differs
from the exterior Jacobian divided by the degree only in orders above n+1. -/
theorem exterior_quotient_remainder
    (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (g : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧
      (fun t => bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t))
        =ᶠ[𝓝 (0 : ℂ)]
      (fun t => exteriorJacobian g t / (p.natDegree : ℂ) - t ^ (p.natDegree + 2) * V t) := by
  let n := p.natDegree
  let R := deformationRemainder p
  let r := R.natDegree
  have hr : r ≤ n - 2 := by
    have H := deformationRemainder_natDegree_lt p hn
    dsimp only [r, R, n]
    omega
  let V : ℂ → ℂ := fun t => t ^ (n - 2 - r) *
    bivariateEval (homogenizedPolynomial R) t (g t) * exteriorJacobian g t / (n : ℂ)
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hVa : AnalyticOnNhd ℂ V (ball (0 : ℂ) 1) := by
    intro t ht
    exact (((analyticAt_id.pow _).mul
      (bivariateEval_analyticAt (homogenizedPolynomial R) id g t analyticAt_id (hga t ht))).mul
        (exteriorJacobian_analytic g hga t ht)).div_const
  refine ⟨V, hVa 0 h0, ?_⟩
  have hna : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  have hA : AnalyticOnNhd ℂ
      (fun t => bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t))
      (ball (0 : ℂ) 1) := by
    intro t ht
    exact bivariateEval_analyticAt _ id g t analyticAt_id (hga t ht)
  have hid (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) :
      bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t) =
      exteriorJacobian g t / (n : ℂ) - t ^ (n + 2) * V t := by
    have hpval := hg t ht
    rw [homogenizedPolynomial_eval_nonzero p t (g t) ht0] at hpval
    have hpder := exterior_polynomial_derivative_identity p g hga hg t ht ht0
    have hdiv := congrArg (fun q : ℂ[X] => q.eval (g t / t)) (deformation_division p)
    simp only [eval_pow, eval_add, eval_mul] at hdiv
    have he : n + 2 + (n - 2 - r) + r = 2 * n := by omega
    have he' : n - 1 + (n + 1) = 2 * n := by omega
    have H : (n : ℂ) * (t ^ (n + 1) * (deformationQuotient p).eval (g t / t)) +
        t ^ (2 * n) * R.eval (g t / t) * exteriorJacobian g t = exteriorJacobian g t := by
      calc
        _ = (t ^ (n - 1) * p.derivative.eval (g t / t) * exteriorJacobian g t) *
              (t ^ (n + 1) * (deformationQuotient p).eval (g t / t)) +
              t ^ (2 * n) * R.eval (g t / t) * exteriorJacobian g t := by rw [hpder]
        _ = t ^ (2 * n) *
            (p.derivative.eval (g t / t) * (deformationQuotient p).eval (g t / t) +
              R.eval (g t / t)) * exteriorJacobian g t := by
          rw [← he', pow_add]
          ring
        _ = (t ^ n * p.eval (g t / t)) ^ 2 * exteriorJacobian g t := by
          rw [← hdiv]
          rw [show 2 * n = n * 2 by omega, pow_mul]
          ring
        _ = exteriorJacobian g t := by rw [hpval]; ring
    rw [homogenizedPolynomial_eval_nonzero _ t (g t) ht0,
      deformationQuotient_natDegree p (by omega)]
    dsimp only [V]
    rw [homogenizedPolynomial_eval_nonzero R t (g t) ht0]
    change t ^ (n + 1) * _ = _
    have htprod : t ^ (n + 2) * t ^ (n - 2 - r) * t ^ r = t ^ (2 * n) := by
      rw [← pow_add, ← pow_add, he]
    rw [← mul_div_assoc, ← sub_div]
    apply (eq_div_iff hna).mpr
    linear_combination H + R.eval (g t / t) * exteriorJacobian g t * htprod
  have hpunc : (fun t => bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t))
      =ᶠ[𝓝[≠] (0 : ℂ)] (fun t => exteriorJacobian g t / (n : ℂ) - t ^ (n + 2) * V t) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0)] with t ht0 ht
    exact hid t ht (by simpa using ht0)
  have hright : AnalyticAt ℂ (fun t => exteriorJacobian g t / (n : ℂ) - t ^ (n + 2) * V t) 0 :=
    ((exteriorJacobian_analytic g hga 0 h0).div_const).sub
      ((analyticAt_id.pow _).mul (hVa 0 h0))
  have he0 := tendsto_nhds_unique
    ((hA 0 h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hright.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hpunc.symm)
  filter_upwards [isOpen_ball.mem_nhds h0] with t ht
  by_cases ht0 : t = 0
  · simpa only [ht0] using he0
  · exact hid t ht ht0

end EHP

end
-- ===== EHP.ExteriorParseval =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators

namespace EHP

theorem length_scaleRoots_eq_exterior_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    length (p.scaleRoots (t : ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖exteriorJacobian g z‖) 0 t) := by
  have hscale := length_scaleRoots_level p t⁻¹ (inv_pos.mpr ht)
  simp only [Complex.ofReal_inv, inv_inv] at hscale
  rw [hscale, exterior_level_length_eq_mean p hp hn hcv g hg0 hga hg t⁻¹
    ((one_lt_inv₀ ht).mpr ht1), inv_inv, ← ENNReal.ofReal_mul ht.le]
  congr 1
  field_simp

theorem length_scaleRoots_eq_exterior_series (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    length (p.scaleRoots (t : ℂ)) = ∑' k : ℕ, ENNReal.ofReal
      ((2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) * t ^ (2 * k)) := by
  rw [length_scaleRoots_eq_exterior_mean p hp hn hcv g hg0 hga hg t ht ht1]
  have hs := (square_root_circle_parseval (exteriorJacobian g) H 1 t ht ht1 hHa hH).mul_left
    (2 * Real.pi)
  have he : (∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * (‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖exteriorJacobian g z‖) 0 t) := by
    rw [← hs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
  simpa only [mul_assoc] using he.symm

/-- The exterior coefficient formula holds at the critical boundary
level as well. The passage to that level uses Hausdorff-length
continuity and positivity of the coefficients, not a Jordan-boundary
assumption or unproved interchange of limits. -/
theorem exterior_length_parseval (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    length p = ∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) := by
  apply ennreal_nonnegative_series_boundary
    (fun k => 2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2)
    (fun k => by positivity) (fun t : ℝ => length (p.scaleRoots (t : ℂ))) (length p)
  · have hc := (continuous_length_scaleRoots p hp hn).comp Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofReal_one, scaleRoots_one] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · exact length_scaleRoots_eq_exterior_series p hp hn hcv g hg0 hga hg H hHa hH

end EHP

end
-- ===== EHP.PolynomialFamilyDerivative =====
section
open Polynomial Set Filter
open scoped Topology

namespace EHP

/-- Differentiate the coefficients of a polynomial family of bounded degree. -/
def polynomialFamilyDeriv (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial j (deriv (fun u => (P u).coeff j) t)

end EHP

end
-- ===== EHP.Deformation.SqrtJetAlgebra =====
section
open Polynomial Set

namespace EHP

def sourceSqrtTransport (Q P : ℂ[X]) : ℂ[X] :=
  Q * P.derivative + C (1 / 2 : ℂ) * Q.derivative * P

/-- Unnormalized parameter derivatives of the square root of the source Jacobian. -/
def sourceSqrtJet (n : ℕ) (Q : ℂ → ℂ[X]) : ℕ → ℂ → ℂ[X]
  | 0, _ => 1
  | k + 1, t => polynomialFamilyDeriv (n * k) (sourceSqrtJet n Q k) t +
      sourceSqrtTransport (Q t) (sourceSqrtJet n Q k t)

end EHP

end
-- ===== EHP.Deformation.SqrtJetEvaluation =====
section
open Polynomial Set Filter
open scoped Topology

namespace EHP

def sourceSqrtCoefficient (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℂ[X] :=
  C ((k.factorial : ℂ)⁻¹) * sourceSqrtJet n Q k 0

def modelSourceCoefficient (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) / (k.factorial : ℝ)

end EHP

end
-- ===== EHP.PolynomialWeightFiniteness =====
section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace EHP

theorem polynomial_weighted_length_lt_top (p B : ℂ[X]) (hn : 0 < p.natDegree) :
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) < ∞ := by
  obtain ⟨C, hC⟩ := ((isCompact_lemniscate p hn).image (B.continuous.norm.pow 2)).bddAbove
  have hle : (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) ≤
      ∫⁻ _ in lemniscate p, ENNReal.ofReal C ∂(μH[1] : Measure ℂ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (isClosed_lemniscate p).measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hC ⟨z, hz, rfl⟩)
  apply hle.trans_lt
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (length_lt_top p hn)

end EHP

end
-- ===== EHP.Deformation.CoefficientEnergy =====
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal

namespace EHP

def sourceCoefficientExcess (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℝ :=
  (∫⁻ z in lemniscate p, ENNReal.ofReal
    (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)).toReal -
      2 * Real.pi * modelSourceCoefficient n k ^ 2

end EHP

end
-- ===== EHP.BivariateDividedDifference =====
section
open MvPolynomial Complex
namespace EHP

/-- Polynomial divided difference in the second variable, evaluated along
two analytic germs. This representation also covers points where they agree. -/
theorem bivariate_analytic_divided_difference (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0) (h0 : g 0=h 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=bivariateEval (pderiv 1 P) 0 (g 0) ∧
      ∀ t, bivariateEval P t (g t)-bivariateEval P t (h t)=(g t-h t)*D t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _=>0,analyticAt_const,by simp [bivariateEval],fun t=>by simp [bivariateEval]⟩
  | add P Q hP hQ =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    obtain ⟨E,hEa,hE0,hE⟩ := hQ
    refine ⟨fun t => D t+E t,hDa.add hEa,by simp [hD0,hE0,bivariateEval],?_⟩
    intro t
    have a := hD t
    have b := hE t
    simp only [bivariateEval,map_add] at *
    linear_combination a+b
  | mul_X P i hP =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    fin_cases i
    · refine ⟨fun t => D t*t,hDa.mul analyticAt_id,?_,?_⟩
      · simp [bivariateEval,pderiv_mul]
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,eval_X]
        change bivariateEval P t (g t)*t - bivariateEval P t (h t)*t=(g t-h t)*(D t*t)
        linear_combination t*e
    · refine ⟨fun t => D t*g t + bivariateEval P t (h t),
        (hDa.mul hg).add (bivariateEval_analyticAt P id h 0 analyticAt_id hh),?_,?_⟩
      · simp [bivariateEval,hD0,pderiv_mul,h0]; ring
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,eval_X]
        change bivariateEval P t (g t)*g t-bivariateEval P t (h t)*h t =
          (g t-h t)*(D t*g t+bivariateEval P t (h t))
        linear_combination (g t)*e

end EHP

end
-- ===== EHP.AnalyticTaylorSeries =====
section
open Complex Filter
open scoped Topology BigOperators

namespace EHP

/-- Formal coefficients obtained from the actual analytic derivatives
at zero. Algebraic operations below require analyticity where needed. -/
def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem analyticTaylorSeries_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (analyticTaylorSeries f) = f 0 := by simp

theorem analyticTaylorSeries_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorSeries f = analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, he.iteratedDeriv_eq n]

@[simp] theorem analyticTaylorSeries_const (c : ℂ) :
    analyticTaylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [analyticTaylorSeries_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]

@[simp] theorem analyticTaylorSeries_id :
    analyticTaylorSeries (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]

theorem analyticTaylorSeries_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t + g t) = analyticTaylorSeries f + analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_add,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem analyticTaylorSeries_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t * g t) = analyticTaylorSeries f * analyticTaylorSeries g := by
  ext n
  rw [analyticTaylorSeries_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [analyticTaylorSeries_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]

end EHP

end
-- ===== EHP.ExteriorGermVariation =====
section
open Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem unit_disk_mul_mem {a t : ℂ} (ha : ‖a‖≤1) (ht : t∈ball (0:ℂ) 1) :
    a*t∈ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at ht ⊢
  rw [norm_mul]
  simpa only [one_mul] using mul_lt_mul' ha ht (norm_nonneg _) (by norm_num : (0:ℝ)<1)

theorem iteratedDeriv_unit_disk_dilation (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1)) (a : ℂ) (ha : ‖a‖≤1) (j : ℕ) :
    iteratedDeriv j (fun t => f (a*t)) 0 = a^j * iteratedDeriv j f 0 := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hdiff : ContDiffOn ℂ j f (ball (0:ℂ) 1) :=
    fun t ht => (hf t ht).contDiffAt.contDiffWithinAt
  have hh := iteratedDerivWithin_comp_const_smul h0 isOpen_ball.uniqueDiffOn hdiff a
    (fun _ ht => unit_disk_mul_mem ha ht)
  rw [mul_zero, iteratedDerivWithin_of_isOpen isOpen_ball h0,
    iteratedDerivWithin_of_isOpen isOpen_ball h0] at hh
  exact hh

/-- If two normalized inverse multipliers first differ by t^n K(t), this
determines the nth coefficient of their derivative square roots. -/
theorem exterior_sqrt_coefficient_of_contact (n : ℕ) (hn : 0<n)
    (g k H J K : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hk : AnalyticAt ℂ k 0)
    (hH : AnalyticAt ℂ H 0) (hJ : AnalyticAt ℂ J 0) (hK : AnalyticAt ℂ K 0)
    (hH0 : H 0=1) (hJ0 : J 0=1)
    (hsH : (fun t => H t^2) =ᶠ[𝓝 0] exteriorJacobian g)
    (hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k)
    (he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t)) :
    iteratedDeriv n H 0/(n.factorial:ℂ) - iteratedDeriv n J 0/(n.factorial:ℂ) =
      (1-(n:ℂ))*K 0/2 := by
  let L : ℂ → ℂ := fun t => ((1-(n:ℂ))*K t-t*deriv K t)/(H t+J t)
  have hden : H 0+J 0≠0 := by rw [hH0,hJ0]; norm_num
  have hL : AnalyticAt ℂ L 0 :=
    ((analyticAt_const.mul hK).sub (analyticAt_id.mul hK.deriv)).div (hH.add hJ) hden
  have hnear : ∀ᶠ t in 𝓝 0, H t+J t≠0 := (hH.add hJ).continuousAt.eventually_ne hden
  have hLid : (fun t => H t-J t) =ᶠ[𝓝 0] (fun t => t^n*L t) := by
    filter_upwards [he, he.deriv, hsH, hsJ, hnear, hg.eventually_analyticAt,
      hk.eventually_analyticAt, hK.eventually_analyticAt] with t hval hd hsq₁ hsq₂ hd₀ hgt hkt hKt
    have hd₁ := (hgt.differentiableAt.hasDerivAt.sub hkt.differentiableAt.hasDerivAt).deriv
    have hd₂ := (((hasDerivAt_id t).pow n).mul hKt.differentiableAt.hasDerivAt).deriv
    change deriv (fun w => g w-k w) t = deriv (fun w => w^n*K w) t at hd
    change deriv (fun w => g w-k w) t = deriv g t-deriv k t at hd₁
    rw [hd₁] at hd
    change deriv (fun w : ℂ => w^n*K w) t = _ at hd₂
    rw [hd₂] at hd
    simp only [Pi.pow_apply,id_eq, mul_one] at hd
    have hpower : t*t^(n-1)=t^n := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [pow_succ,mul_comm]
    dsimp only [exteriorJacobian] at hsq₁ hsq₂
    dsimp only [L]
    rw [← mul_div_assoc, eq_div_iff hd₀]
    calc
      (H t-J t)*(H t+J t) = H t^2-J t^2 := by ring
      _ = (g t-k t)-t*(deriv g t-deriv k t) := by rw [hsq₁,hsq₂]; ring
      _ = t^n*((1-(n:ℂ))*K t-t*deriv K t) := by
        rw [hval,hd]
        linear_combination -(n:ℂ)*K t*hpower
  have hc := congrArg (PowerSeries.coeff n) (analyticTaylorSeries_congr _ _ hLid)
  rw [analyticTaylorSeries_sub H J hH hJ, map_sub,
    analyticTaylorSeries_mul (fun t : ℂ => t^n) L (analyticAt_id.pow n) hL,
    analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id n, analyticTaylorSeries_id] at hc
  have hx := PowerSeries.coeff_X_pow_mul (analyticTaylorSeries L) n 0
  simp only [zero_add, analyticTaylorSeries_coeff_zero] at hx
  rw [hx] at hc
  simpa only [analyticTaylorSeries_coeff, L, zero_mul, sub_zero, hH0,hJ0,
    show (1:ℂ)+1=2 by norm_num] using hc

end EHP

end
-- ===== EHP.AffineExteriorCoefficient =====
section
open Complex Polynomial Filter Metric Set
open scoped Topology

namespace EHP

/-- The change in the nth inverse coefficient under target translation
and scaling. The square roots are normalized by their value at zero. -/
theorem affine_exterior_nth_coefficient (n : ℕ) (hn : 0<n)
    (p q : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=n) (hdq : q.natDegree=n)
    (a c : ℂ) (ha : a≠0) (has : ‖a‖≤1)
    (hq : ∀ z, q.eval z=(a^n)⁻¹*(p.eval (a*z)-c))
    (g H gq Hq : ℂ → ℂ)
    (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hgq0 : gq 0=1) (hgqa : AnalyticOnNhd ℂ gq (ball (0:ℂ) 1))
    (hgq : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (gq t)=1)
    (hHq0 : Hq 0=1) (hHqa : AnalyticOnNhd ℂ Hq (ball (0:ℂ) 1))
    (hHq : ∀ t∈ball (0:ℂ) 1, Hq t^2=exteriorJacobian gq t) :
    iteratedDeriv n H 0/(n.factorial:ℂ) =
      ((1-(n:ℂ)⁻¹)/2)*c+a^n*(iteratedDeriv n Hq 0/(n.factorial:ℂ)) := by
  let k : ℂ → ℂ := fun t => gq (a*t)
  let J : ℂ → ℂ := fun t => Hq (a*t)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hk0 : k 0=1 := by simp [k,hgq0]
  have hJ0 : J 0=1 := by simp [J,hHq0]
  have hka : AnalyticAt ℂ k 0 :=
    (hgqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hJa : AnalyticAt ℂ J 0 :=
    (hHqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hkp (t : ℂ) (ht : t∈ball 0 1) :
      bivariateEval (homogenizedPolynomial p) t (k t)=1+c*t^n := by
    by_cases ht₀ : t=0
    · simp [ht₀,hk0,homogenizedPolynomial_eval_zero p hp,hn.ne']
    have e := hgq (a*t) (unit_disk_mul_mem has ht)
    rw [homogenizedPolynomial_eval_nonzero _ _ _ (mul_ne_zero ha ht₀),hdq,hq,mul_pow] at e
    have e' : a*(gq (a*t)/(a*t))=k t/t := by dsimp only [k]; field_simp
    rw [e'] at e
    have he : t^n*(p.eval (k t/t)-c)=1 := by
      calc
        _ = (a^n*t^n)*((a^n)⁻¹*(p.eval (k t/t)-c)) := by field_simp
        _ = 1 := e
    rw [homogenizedPolynomial_eval_nonzero _ _ _ ht₀,hdp]
    linear_combination he
  have hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    have hqt := hHq (a*t) (unit_disk_mul_mem has ht)
    have hder : deriv k t=deriv gq (a*t)*a := by
      simpa only [k,Function.comp_def,id_eq,mul_one] using
        ((hgqa _ (unit_disk_mul_mem has ht)).differentiableAt.hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul a)).deriv
    change Hq (a*t)^2=k t-t*deriv k t
    rw [hqt,exteriorJacobian,hder]
    dsimp only [k]
    ring
  obtain ⟨D,hDa,hD0,hD⟩ := bivariate_analytic_divided_difference (homogenizedPolynomial p)
    g k (hga 0 h0) hka (hg0.trans hk0.symm)
  rw [hg0,homogenizedPolynomial_partial_y_origin p hp,hdp] at hD0
  have hn₀ : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hD₀ : D 0≠0 := hD0 ▸ hn₀
  let K : ℂ → ℂ := fun t => -c/D t
  have hKa : AnalyticAt ℂ K 0 := analyticAt_const.div hDa hD₀
  have he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t) := by
    filter_upwards [isOpen_ball.mem_nhds h0,hDa.continuousAt.eventually_ne hD₀] with t ht hdt
    have hsub := hD t
    rw [hg t ht,hkp t ht] at hsub
    dsimp only [K]
    rw [←mul_div_assoc,eq_div_iff hdt]
    linear_combination -hsub
  have hc := exterior_sqrt_coefficient_of_contact n hn g k H J K
    (hga 0 h0) hka (hHa 0 h0) hJa hKa hH0 hJ0
    (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hH) hsJ he
  dsimp only [J,K] at hc
  rw [iteratedDeriv_unit_disk_dilation Hq hHqa a has n,hD0] at hc
  have hfac : (1-(n:ℂ))*(-c/(n:ℂ))/2=((1-(n:ℂ)⁻¹)/2)*c := by field_simp; ring
  rw [hfac] at hc
  linear_combination hc

end EHP

end
-- ===== EHP.ExteriorEnergyBound =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace EHP

/-- A finite nonnegative ENNReal Parseval sum gives an ordinary real
summable coefficient sequence; no convention for an infinite real sum
can enter the estimates below. -/
theorem square_coefficients_summable_of_parseval (u : ℕ → ℂ) (L : ℝ≥0∞)
    (hL : L ≠ ⊤)
    (he : L = ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) :
    Summable (fun k => ‖u k‖ ^ 2) ∧
      2 * Real.pi * (∑' k : ℕ, ‖u k‖ ^ 2) = L.toReal := by
  have hsum : (∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) ≠ ⊤ := by
    rw [← he]
    exact hL
  have hreal (k : ℕ) : (ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)).toReal =
      2 * Real.pi * ‖u k‖ ^ 2 := ENNReal.toReal_ofReal (by positivity)
  have hs : Summable (fun k : ℕ => 2 * Real.pi * ‖u k‖ ^ 2) := by
    have H := ENNReal.summable_toReal hsum
    simpa only [hreal] using H
  have hs' : Summable (fun k : ℕ => ‖u k‖ ^ 2) := by
    have H := hs.div_const (2 * Real.pi)
    convert! H using 1
    ext k
    field_simp
  have hr := ENNReal.tsum_toReal_eq (f := fun k : ℕ => ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2))
    (fun _ => ENNReal.ofReal_ne_top)
  rw [← he] at hr
  simp only [hreal] at hr
  rw [tsum_mul_left] at hr
  exact ⟨hs', hr.symm⟩

end EHP

end
-- ===== EHP.HomogenizedDerivative =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem homogenizedAlong_derivative
    (Q : ℂ[X]) (hQ : 0 < Q.natDegree) (g : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) :
    t * deriv (fun s => bivariateEval (homogenizedPolynomial Q) s (g s)) t =
      (Q.natDegree : ℂ) * bivariateEval (homogenizedPolynomial Q) t (g t) -
        bivariateEval (homogenizedPolynomial Q.derivative) t (g t) * exteriorJacobian g t := by
  have he : (fun s => bivariateEval (homogenizedPolynomial Q) s (g s)) =ᶠ[𝓝 t]
      (fun s => s ^ Q.natDegree * Q.eval (g s / s)) := by
    filter_upwards [eventually_ne_nhds ht0] with s hs
    exact homogenizedPolynomial_eval_nonzero Q s (g s) hs
  have hf : HasDerivAt (fun s : ℂ => g s / s) ((deriv g t * t - g t) / t ^ 2) t := by
    simpa only [Pi.div_apply, id_eq, mul_one] using!
      ((hga t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id t) ht0)
  have hd := ((hasDerivAt_id t).pow Q.natDegree).mul
    ((Q.hasDerivAt (g t / t)).comp (h := fun s : ℂ => g s / s) t hf)
  have hder := (hd.congr_of_eventuallyEq he).deriv
  rw [hder, homogenizedPolynomial_eval_nonzero Q t (g t) ht0,
    homogenizedPolynomial_eval_nonzero Q.derivative t (g t) ht0, natDegree_derivative]
  simp only [Function.comp_def, Pi.pow_apply, id_eq, mul_one, exteriorJacobian]
  have htp : t ^ Q.natDegree = t ^ (Q.natDegree - 1) * t := by
    conv_lhs => rw [← Nat.sub_add_cancel hQ, pow_succ]
  rw [htp]
  field_simp [ht0]
  ring

theorem homogenized_C_mul (Q : ℂ[X]) (c t y : ℂ) :
    bivariateEval (homogenizedPolynomial (C c * Q)) t y =
      c * bivariateEval (homogenizedPolynomial Q) t y := by
  simp only [homogenizedPolynomial_eval, mul_scaleRoots_of_noZeroDivisors,
    scaleRoots_C, eval_mul, eval_C]

theorem weighted_first_coefficient_eq (p : ℂ[X]) (g H : ℂ → ℂ) (t : ℂ) :
    weightedExteriorFunction (C (1 / 2 : ℂ) * (deformationQuotient p).derivative) g H t =
      bivariateEval (homogenizedPolynomial (deformationQuotient p).derivative) t (g t) * H t / 2 := by
  rw [weightedExteriorFunction, homogenized_C_mul]
  ring

end EHP

end
-- ===== EHP.ExteriorFirstCoefficient =====
section
open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/-- The first polynomial weight has a two-term expression modulo
analytic terms of order strictly greater than the polynomial degree. -/
theorem exterior_first_weight_remainder
    (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (g H : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧
      weightedExteriorFunction (C (1 / 2 : ℂ) * (deformationQuotient p).derivative) g H
        =ᶠ[𝓝 (0 : ℂ)]
      (fun t => (((p.natDegree : ℂ) + 1) / (2 * p.natDegree)) * H t -
        t * deriv H t / (p.natDegree : ℂ) + t ^ (p.natDegree + 2) * K t) := by
  let n := p.natDegree
  let Q := deformationQuotient p
  let A : ℂ → ℂ := fun t => bivariateEval (homogenizedPolynomial Q) t (g t)
  let W := weightedExteriorFunction (C (1 / 2 : ℂ) * Q.derivative) g H
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  obtain ⟨V, hVa, hAV⟩ := exterior_quotient_remainder p hn g hga hg
  let K : ℂ → ℂ := fun t => (V t + t * deriv V t) / (2 * H t)
  have hKa : AnalyticAt ℂ K 0 := by
    exact (hVa.add (analyticAt_id.mul hVa.deriv)).div
      (analyticAt_const.mul (hHa 0 h0)) (by simp [hH0])
  refine ⟨K, hKa, ?_⟩
  have he : A =ᶠ[𝓝 (0 : ℂ)] (fun t => H t ^ 2 / (n : ℂ) - t ^ (n + 2) * V t) := by
    filter_upwards [hAV, isOpen_ball.mem_nhds h0] with t hAt ht
    simpa only [A, Q, n, hH t ht] using hAt
  have hWcont : ContinuousAt W 0 :=
    (weightedExteriorFunction_analytic _ g H hga hHa 0 h0).continuousAt
  have hright : AnalyticAt ℂ (fun t => (((n : ℂ) + 1) / (2 * n)) * H t -
      t * deriv H t / (n : ℂ) + t ^ (n + 2) * K t) 0 :=
    ((analyticAt_const.mul (hHa 0 h0)).sub
      (analyticAt_id.mul (hHa 0 h0).deriv).div_const).add
      ((analyticAt_id.pow _).mul hKa)
  apply continuousAt_eventuallyEq_of_punctured W _ hWcont hright.continuousAt
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0),
    he.filter_mono nhdsWithin_le_nhds, he.deriv.filter_mono nhdsWithin_le_nhds,
    hVa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    ((hHa 0 h0).continuousAt.eventually_ne (by simp [hH0] : H 0 ≠ 0)).filter_mono nhdsWithin_le_nhds]
      with t ht0 ht hAt hAd hVat hHt
  have htne : t ≠ 0 := by simpa using ht0
  have hQd : Q.natDegree = n + 1 := deformationQuotient_natDegree p (by omega)
  have Hrel := homogenizedAlong_derivative Q (by rw [hQd]; omega) g hga t ht htne
  change t * deriv A t = _ at Hrel
  rw [hQd] at Hrel
  have hdiff := (((hHa t ht).differentiableAt.hasDerivAt.pow 2).div_const (n : ℂ)).sub
    (((hasDerivAt_id t).pow (n + 2)).mul hVat.differentiableAt.hasDerivAt)
  have hdeval : deriv (fun s => H s ^ 2 / (n : ℂ) - s ^ (n + 2) * V s) t =
      2 * H t * deriv H t / (n : ℂ) -
        (((n : ℂ) + 2) * t ^ (n + 1) * V t + t ^ (n + 2) * deriv V t) := by
    simpa only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, id_eq, Nat.cast_add, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one, show n + 2 - 1 = n + 1 by omega] using! hdiff.deriv
  rw [hdeval] at hAd
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_one, id_eq, mul_one,
    Nat.add_sub_cancel] at hAd Hrel
  have hmul : 2 * W t * H t =
      bivariateEval (homogenizedPolynomial Q.derivative) t (g t) * exteriorJacobian g t := by
    dsimp only [W]
    rw [weighted_first_coefficient_eq, ← hH t ht]
    ring
  rw [← hmul] at Hrel
  change t * deriv A t = ((n : ℂ) + 1) * A t - 2 * W t * H t at Hrel
  rw [hAt, hAd] at Hrel
  change W t = _
  dsimp only [K]
  field_simp [hnc, hHt] at Hrel ⊢
  push_cast at Hrel
  rw [pow_succ (t : ℂ) (n + 1), pow_succ (t : ℂ) n] at Hrel ⊢
  linear_combination Hrel

/-- The retained Laurent coefficient is -b times the n-th exterior
square-root coefficient, where b=(1-1/n)/2. -/
theorem exterior_first_weight_coefficient
    (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (g H : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    iteratedDeriv p.natDegree
      (weightedExteriorFunction (C (1 / 2 : ℂ) * (deformationQuotient p).derivative) g H) 0 /
        (p.natDegree.factorial : ℂ) =
      -((1 - (p.natDegree : ℂ)⁻¹) / 2) *
        (iteratedDeriv p.natDegree H 0 / (p.natDegree.factorial : ℂ)) := by
  obtain ⟨K, hKa, he⟩ := exterior_first_weight_remainder p hn g H hga hg hH0 hHa hH
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hHanalytic := hHa 0 h0
  have hmain : AnalyticAt ℂ (fun t => (((p.natDegree : ℂ) + 1) / (2 * p.natDegree)) * H t -
      t * deriv H t / (p.natDegree : ℂ)) 0 :=
    (analyticAt_const.mul hHanalytic).sub (analyticAt_id.mul hHanalytic.deriv).div_const
  have hid := coefficient_of_analytic_power_remainder p.natDegree (p.natDegree + 2)
    (by omega) _ _ K hmain hKa he
  rw [hid]
  have ha : AnalyticAt ℂ (fun t => (((p.natDegree : ℂ) + 1) / (2 * p.natDegree)) * H t) 0 :=
    analyticAt_const.mul hHanalytic
  rw [iteratedDeriv_fun_sub ha.contDiffAt
    (show AnalyticAt ℂ (fun t => t * deriv H t / (p.natDegree : ℂ)) 0 from
      (analyticAt_id.mul hHanalytic.deriv).div_const).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_div_const,
    iteratedDeriv_id_mul_deriv_zero _ H hHanalytic]
  have hn0 : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  ring

end EHP

end
-- ===== EHP.Deformation.FirstExcess =====
section
open Polynomial Metric Set MeasureTheory
open scoped Topology ENNReal

namespace EHP

theorem sourceSqrtCoefficient_one (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceSqrtCoefficient n Q 1 = C (1 / 2 : ℂ) * (Q 0).derivative := by
  simp [sourceSqrtCoefficient, sourceSqrtJet, polynomialFamilyDeriv, sourceSqrtTransport]

theorem modelSourceCoefficient_one (n : ℕ) :
    modelSourceCoefficient n 1 = ((n : ℝ) + 1) / (2 * n) := by
  simp [modelSourceCoefficient, ascPochhammer_succ_eval]

theorem sourceCoefficientExcess_one_eq (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceCoefficientExcess p n Q 1 =
      (∫⁻ z in lemniscate p, ENNReal.ofReal
        (‖(C (1 / 2 : ℂ) * (Q 0).derivative).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)).toReal -
        2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2 := by
  rw [sourceCoefficientExcess, sourceSqrtCoefficient_one, modelSourceCoefficient_one]

end EHP

end
-- ===== EHP.FirstExteriorEnergy =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace EHP

/-- Keeping the leading and the degree-n Taylor terms in the weighted
Parseval identity gives the first exterior coefficient improvement. -/
theorem first_exterior_coefficient_energy
    (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    2 * Real.pi * ((1 - (p.natDegree : ℝ)⁻¹) / 2) ^ 2 *
        ‖iteratedDeriv p.natDegree H 0 / (p.natDegree.factorial : ℂ)‖ ^ 2 ≤
      sourceCoefficientExcess p p.natDegree (fun _ => deformationQuotient p) 1 := by
  let B : ℂ[X] := C (1 / 2 : ℂ) * (deformationQuotient p).derivative
  let W := weightedExteriorFunction B g H
  let a : ℝ := ((p.natDegree : ℝ) + 1) / (2 * p.natDegree)
  let b : ℝ := (1 - (p.natDegree : ℝ)⁻¹) / 2
  have hnp : 0 < p.natDegree := by omega
  have hsum := weighted_exterior_parseval p B hp hnp hcv g hg0 hga hg H hHa hH
  have hzero : ‖iteratedDeriv 0 W 0 / ((0 : ℕ).factorial : ℂ)‖ ^ 2 = a ^ 2 := by
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    dsimp only [W, B]
    rw [weightedExteriorFunction_zero _ g H hg0 hH0,
      deformation_first_coefficient_leadingCoeff p hp hnp]
    have he : ((p.natDegree : ℂ) + 1) / (2 * p.natDegree) = (a : ℂ) := by
      dsimp only [a]; push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hncoef : ‖iteratedDeriv p.natDegree W 0 / (p.natDegree.factorial : ℂ)‖ ^ 2 =
      b ^ 2 * ‖iteratedDeriv p.natDegree H 0 / (p.natDegree.factorial : ℂ)‖ ^ 2 := by
    dsimp only [W, B]
    rw [exterior_first_weight_coefficient p hn g H hga hg hH0 hHa hH]
    have he : (1 - (p.natDegree : ℂ)⁻¹) / 2 = (b : ℂ) := by
      dsimp only [b]; push_cast; rfl
    rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have Hsum := ENNReal.sum_le_tsum (f := fun k : ℕ => ENNReal.ofReal
    (2 * Real.pi * ‖iteratedDeriv k W 0 / (k.factorial : ℂ)‖ ^ 2)) ({0, p.natDegree} : Finset ℕ)
  simp only [Finset.sum_insert (show (0 : ℕ) ∉ ({p.natDegree} : Finset ℕ) by simp; omega),
    Finset.sum_singleton, hzero, hncoef] at Hsum
  rw [← hsum] at Hsum
  have Hreal := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p B hnp).ne Hsum
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at Hreal
  rw [sourceCoefficientExcess_one_eq]
  change 2 * Real.pi * b ^ 2 * _ ≤ _ - 2 * Real.pi * a ^ 2
  dsimp only [B] at Hreal
  nlinarith

end EHP

end
-- ===== EHP.HOneParam =====
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace EHP

theorem exterior_coefficient_square_sum_bound_of_length (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (B : ℝ) (hB : length p ≤ ENNReal.ofReal B)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    Summable (fun j : ℕ => ‖iteratedDeriv j H 0 / (j.factorial : ℂ)‖ ^ 2) ∧
      (∑' j : ℕ, ‖iteratedDeriv (j + 2) H 0 / ((j + 2).factorial : ℂ)‖ ^ 2) ≤
        B / (2 * Real.pi) - 1 := by
  let u : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  have hparseval := exterior_length_parseval p hp (by omega) hcv g hg0 hga hg H hHa hH
  have hfin : length p ≠ ⊤ := (hB.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hs, he⟩ := square_coefficients_summable_of_parseval u (length p) hfin hparseval
  have hu0 : u 0 = 1 := by simp [u, hH0]
  have hu1 : u 1 = 0 := by simp [u, iteratedDeriv_one, hH1]
  have hsplit := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hu0, hu1, norm_one, norm_zero,
    one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, add_zero] at hsplit
  have htail0 : 0 ≤ ∑' j : ℕ, ‖u (j + 2)‖ ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hpos : 0 < (length p).toReal := by
    rw [← he]
    nlinarith [Real.pi_pos]
  have hB0 : 0 ≤ B := by
    by_contra h
    push_neg at h
    rw [ENNReal.ofReal_of_nonpos h.le, nonpos_iff_eq_zero] at hB
    rw [hB, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hLB := ENNReal.toReal_le_of_le_ofReal hB0 hB
  refine ⟨hs, ?_⟩
  change (∑' j : ℕ, ‖u (j + 2)‖ ^ 2) ≤ _
  rw [le_sub_iff_add_le, le_div_iff₀ Real.two_pi_pos]
  nlinarith [Real.pi_pos]

theorem disk_exterior_coefficient_lower_of_length (n : ℕ) (hn : 2≤n) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (c : ℂ) (δ : ℝ) (hδ : 0<δ) (hs : δ≤1)
    (hball : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ-c‖≤δ)
    (B : ℝ) (hU : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ ENNReal.ofReal B)
    (K : ℝ) (hK : 0≤K) (hupper : B/(2*Real.pi)-1≤K^2)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    (1-(n:ℝ)⁻¹)/2*‖c‖-K*δ≤‖iteratedDeriv n H 0/(n.factorial:ℂ)‖ := by
  have hn₀ : 0<n := by omega
  have hnp : 0<p.natDegree := by omega
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (δ:ℂ) hn₀
  have han : ‖a‖^n=δ := by rw [←norm_pow,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have ha₀ : a≠0 := by
    intro h
    rw [h,norm_zero,zero_pow hn₀.ne'] at han
    exact hδ.ne' han.symm
  have has := (pow_le_one_iff_of_nonneg (norm_nonneg a) hn₀.ne').mp (han.le.trans hs)
  let q := affineNormalizedPolynomial (p-C c) a 0
  have hsub : (p-C c).Monic := hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hnp))
  have hdsub : (p-C c).natDegree=p.natDegree := natDegree_sub_C
  have hdq : q.natDegree=n := (affineNormalizedPolynomial_natDegree _ a 0 ha₀).trans (hdsub.trans hd)
  have hq : q.Monic := affineNormalizedPolynomial_monic _ hsub a 0 ha₀
  have heval (z : ℂ) : q.eval z=(a^n)⁻¹*(p.eval (a*z)-c) := by
    simp only [q,affineNormalizedPolynomial_eval,hdsub,hd,eval_sub,eval_C,add_zero]
  have hcvq (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖≤1 := by
    have hζ' := (affineNormalizedPolynomial_critical (p-C c) a 0 ζ ha₀).mp hζ
    have hcr : IsCriticalPoint p (a*ζ) := by
      simpa only [IsCriticalPoint,add_zero,derivative_sub,derivative_C,sub_zero] using hζ'
    rw [heval,norm_mul,norm_inv,norm_pow,han,←div_eq_inv_mul]
    exact (div_le_one hδ).mpr (hball _ hcr)
  obtain ⟨gq,hgq0,hgqa,hgqp⟩ := exists_exterior_multiplier_on_unitDisk q hq (by omega) hcvq
  have hgq (t : ℂ) (ht : t∈ball 0 1) := (hgqp t ht).1
  obtain ⟨Hq,hHq0,hHq1,hHqa,hHqp⟩ := exists_exterior_jacobian_square_root q (by omega) gq hgq0 hgqa hgq
  have hHq (t : ℂ) (ht : t∈ball 0 1) := (hHqp t ht).1
  let v (j : ℕ) (f : ℂ → ℂ) := iteratedDeriv j f 0/(j.factorial:ℂ)
  let b : ℝ := (1-(n:ℝ)⁻¹)/2
  have hb : 0≤b := by
    have h1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    dsimp [b]
    have hi := (inv_le_one₀ (lt_of_lt_of_le zero_lt_one h1)).mpr h1
    linarith
  have hshift := affine_exterior_nth_coefficient n hn₀ p q hp hd hdq a c ha₀ has heval g H gq Hq
    hg0 hga hg hH0 hHa hH hgq0 hgqa hgq hHq0 hHqa hHq
  have hbC : (b:ℂ)=(1-(n:ℂ)⁻¹)/2 := by dsimp [b]; push_cast; rfl
  change v n H=((1-(n:ℂ)⁻¹)/2)*c+a^n*v n Hq at hshift
  rw [←hbC] at hshift
  obtain ⟨hall,henergy⟩ := exterior_coefficient_square_sum_bound_of_length q hq (by omega)
    hcvq B (hU q hq hdq) gq Hq hgq0 hgqa hgq hHq0 hHq1 hHqa hHq
  have htail : Summable (fun j => ‖v (j+2) Hq‖^2) := (summable_nat_add_iff 2).mpr hall
  have he := (htail.le_tsum (n-2) (fun j _ => sq_nonneg ‖v (j+2) Hq‖)).trans henergy
  rw [Nat.sub_add_cancel hn] at he
  have hv : ‖v n Hq‖≤K :=
    (sq_le_sq₀ (norm_nonneg _) hK).mp (he.trans hupper)
  have hnorm := norm_sub_le (v n H) (a^n*v n Hq)
  rw [show v n H-a^n*v n Hq=(b:ℂ)*c by rw [hshift]; ring,
    norm_mul (b:ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,norm_mul,norm_pow,han] at hnorm
  change b*‖c‖-K*δ≤‖v n H‖
  linarith only [hnorm,mul_le_mul_of_nonneg_left hv hδ.le]

theorem disk_first_exterior_energy_of_length (n : ℕ) (hn : 2≤n) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (c : ℂ) (δ : ℝ) (hδ : 0<δ) (hs : δ≤1)
    (hball : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ-c‖≤δ) :
    ∀ (B : ℝ), (∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ ENNReal.ofReal B) →
    ∀ (K : ℝ), 0≤K → B/(2*Real.pi)-1≤K^2 →
    ∃ y : ℝ, 0≤y ∧ (1-(n:ℝ)⁻¹)/2*‖c‖-K*δ≤y ∧
      2*Real.pi*((1-(n:ℝ)⁻¹)/2)^2*y^2 ≤
        sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1 := by
  intro B hU K hK hupper
  have hnp : 0<p.natDegree := by omega
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp hnp hunit
  have hg (t : ℂ) (ht : t∈ball 0 1) := (hgp t ht).1
  obtain ⟨H,hH0,_,hHa,hHp⟩ := exists_exterior_jacobian_square_root p hnp g hg0 hga hg
  have hH (t : ℂ) (ht : t∈ball 0 1) := (hHp t ht).1
  refine ⟨_,norm_nonneg _,disk_exterior_coefficient_lower_of_length n hn p hp hd c δ hδ hs hball
    B hU K hK hupper g H hg0 hga hg hH0 hHa hH,?_⟩
  simpa only [hd] using first_exterior_coefficient_energy p hp (by omega) hunit
    g H hg0 hga hg hH0 hHa hH

end EHP
end
section
open Complex MeasureTheory
open scoped ENNReal
namespace EHP
theorem complex_norm_add_square (z c:ℂ) :
    ‖z+c‖^2=‖z‖^2+‖c‖^2+2*(z*star c).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,
    mul_re,Complex.star_def,conj_re,conj_im]
  ring
theorem mean_zero_energy_add_constant {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsFiniteMeasure μ] (f:X→ℂ)
    (hf:Integrable f μ) (hfsq:Integrable (fun x=>‖f x‖^2) μ)
    (hmean:(∫ x,f x ∂μ)=0) (c:ℂ) :
    (∫ x,‖f x+c‖^2 ∂μ)=(∫ x,‖f x‖^2 ∂μ)+‖c‖^2*μ.real Set.univ := by
  have hcross : (∫ x,2*(f x*star c).re ∂μ)=0 := by
    rw [integral_const_mul]
    have he : (∫ x,(f x*star c).re ∂μ)=(∫ x,f x*star c ∂μ).re :=
      Complex.reCLM.integral_comp_comm (hf.mul_const (star c))
    rw [he,integral_mul_const,hmean,zero_mul,zero_re,mul_zero]
  simp_rw [complex_norm_add_square]
  have hsum : Integrable (fun x=>‖f x‖^2+‖c‖^2) μ :=
    hfsq.add (integrable_const _)
  have hci : Integrable (fun x=>2*(f x*star c).re) μ :=
    (Complex.reCLM.integrable_comp (hf.mul_const (star c))).const_mul 2
  rw [integral_add hsum hci,integral_add hfsq (integrable_const (‖c‖^2)),
    hcross,integral_const,add_zero]
  simp only [smul_eq_mul,mul_comm]
theorem constant_shift_energy_bound (A E W m:ℝ) (k:ℂ)
    (hA:0<A) (hE:0<E) (hm:m≤A*(1+E))
    (hbound:∀ c:ℂ, A*‖k+c‖^2≤W+‖c‖^2*m) :
    A*(1+1/E)*‖k‖^2≤W := by
  have h := hbound (k/(E:ℂ))
  have hupper : ‖k/(E:ℂ)‖^2*m≤‖k/(E:ℂ)‖^2*(A*(1+E)) :=
    mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have hkn : ‖k/(E:ℂ)‖^2=‖k‖^2/E^2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hE,div_pow]
  have hadd : ‖k+k/(E:ℂ)‖^2=(1+1/E)^2*‖k‖^2 := by
    have he : k+k/(E:ℂ)=((1+1/E:ℝ):ℂ)*k := by push_cast; ring
    rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hkn,hadd] at h
  rw [hkn] at hupper
  have hh : A*(1+1/E)^2*‖k‖^2≤W+(‖k‖^2/E^2)*(A*(1+E)) := by nlinarith
  have hid : A*(1+1/E)^2*‖k‖^2-(‖k‖^2/E^2)*(A*(1+E))=
      A*(1+1/E)*‖k‖^2 := by field_simp; ring
  linarith
end EHP
end
section
open Polynomial Complex Metric Set Filter
open scoped Topology
namespace EHP
theorem weightedExteriorFunction_add_constant (B:ℂ[X]) (hd:0<B.natDegree)
    (c:ℂ) (g H:ℂ→ℂ) :
    weightedExteriorFunction (B+C c) g H =
      fun t=>weightedExteriorFunction B g H t+c*t^B.natDegree*H t := by
  have hl : (B+C c).leadingCoeff=B.leadingCoeff :=
    leadingCoeff_add_of_degree_lt' (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))
  funext t
  by_cases ht : t=0
  · subst t
    simp only [weightedExteriorFunction,homogenizedPolynomial_eval,scaleRoots_zero,
      natDegree_add_C,hl,eval_smul,eval_pow,eval_X,smul_eq_mul,zero_pow hd.ne',
      mul_zero,zero_mul,add_zero]
  · simp only [weightedExteriorFunction,homogenizedPolynomial_eval_nonzero _ _ _ ht,
      natDegree_add_C,eval_add,eval_C]
    ring
theorem weightedExteriorFunction_add_constant_coefficient (B:ℂ[X])
    (hd:0<B.natDegree) (c:ℂ) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1)) (hH0:H 0=1) :
    iteratedDeriv B.natDegree (weightedExteriorFunction (B+C c) g H) 0 /
      (B.natDegree.factorial:ℂ)=
    iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
      (B.natDegree.factorial:ℂ)+c := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hWa := weightedExteriorFunction_analytic B g H hga hHa 0 h0
  have hTa : AnalyticAt ℂ (fun t:ℂ=>c*t^B.natDegree) 0 :=
    analyticAt_const.mul (analyticAt_id.pow _)
  have hTHa : AnalyticAt ℂ (fun t:ℂ=>c*t^B.natDegree*H t) 0 := by
    simpa only [Pi.mul_apply] using! hTa.mul (hHa 0 h0)
  have he := congrArg (fun f:ℂ→ℂ=>analyticTaylorSeries f)
    (weightedExteriorFunction_add_constant B hd c g H)
  rw [analyticTaylorSeries_add (weightedExteriorFunction B g H)
      (fun t=>c*t^B.natDegree*H t) hWa hTHa,
    analyticTaylorSeries_mul (fun t=>c*t^B.natDegree) H hTa (hHa 0 h0),
    analyticTaylorSeries_mul (fun _=>c) (fun t:ℂ=>t^B.natDegree)
      analyticAt_const (analyticAt_id.pow B.natDegree),
    analyticTaylorSeries_const,analyticTaylorSeries_pow (fun t:ℂ=>t) analyticAt_id B.natDegree,
    analyticTaylorSeries_id] at he
  have hc := congrArg (PowerSeries.coeff B.natDegree) he
  rw [map_add,mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul'] at hc
  simpa only [le_refl,ite_true,Nat.sub_self,analyticTaylorSeries_coeff_zero,hH0,
    mul_one,analyticTaylorSeries_coeff,iteratedDeriv_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,hH0,mul_one] using hc
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem weighted_exterior_two_coefficients
    (p B:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree) (hd:0<B.natDegree)
    (hcv:∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t) :
    2*Real.pi*(‖B.leadingCoeff‖^2+
      ‖iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
        (B.natDegree.factorial:ℂ)‖^2) ≤
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal := by
  have hsum := weighted_exterior_parseval p B hp hn hcv g hg0 hga hg H hHa hH
  have hh := ENNReal.sum_le_tsum (f:=fun k:ℕ=>ENNReal.ofReal
    (2*Real.pi*‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
      (k.factorial:ℂ)‖^2)) ({0,B.natDegree}:Finset ℕ)
  simp only [Finset.sum_insert (show (0:ℕ)∉({B.natDegree}:Finset ℕ) by simp; omega),
    Finset.sum_singleton,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] at hh
  rw [←hsum] at hh
  have hr := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p B hn).ne hh
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hr
  nlinarith
theorem stationary_exterior_coefficient_energy
    (p B:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree) (hd:0<B.natDegree)
    (hcv:∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (hmean:(∫ z in lemniscate p, B.eval z ∂(μH[1]:Measure ℂ))=0)
    (E:ℝ) (hE:0<E) (hupper:(length p).toReal≤2*Real.pi*(1+E)) :
    2*Real.pi*(1+1/E)*
      ‖iteratedDeriv B.natDegree (weightedExteriorFunction B g H) 0 /
        (B.natDegree.factorial:ℂ)‖^2 ≤
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal -
      2*Real.pi*‖B.leadingCoeff‖^2 := by
  let μ := (μH[1]:Measure ℂ).restrict (lemniscate p)
  have hfinite : (μH[1]:Measure ℂ) (lemniscate p)≠∞ := (length_lt_top p hn).ne
  letI : IsFiniteMeasure μ := ⟨by simpa [μ,length] using length_lt_top p hn⟩
  have hK := isCompact_lemniscate p hn
  have hi : Integrable B.eval μ :=
    B.continuous.continuousOn.integrableOn_of_subset_isCompact hK hK.measurableSet
      (Subset.refl _) hfinite
  have hisq : Integrable (fun z=>‖B.eval z‖^2) μ :=
    (B.continuous.norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      hK hK.measurableSet (Subset.refl _) hfinite
  have hreal (A:ℂ[X]) : (∫ z,‖A.eval z‖^2 ∂μ)=
      (∫⁻ z in lemniscate p,ENNReal.ofReal (‖A.eval z‖^2) ∂(μH[1]:Measure ℂ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun z=>sq_nonneg _))
      (A.continuous.norm.pow 2).measurable.aestronglyMeasurable
  apply constant_shift_energy_bound (2*Real.pi) E _ (length p).toReal _
    (by positivity) hE hupper
  intro c
  have hb := weighted_exterior_two_coefficients p (B+C c) hp hn
    (by simpa only [natDegree_add_C] using hd) hcv g H hg0 hga hg hH0 hHa hH
  have hl : (B+C c).leadingCoeff=B.leadingCoeff :=
    leadingCoeff_add_of_degree_lt' (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))
  rw [natDegree_add_C,hl,weightedExteriorFunction_add_constant_coefficient B hd c g H
    hga hHa hH0,←hreal (B+C c)] at hb
  have he := mean_zero_energy_add_constant μ B.eval hi hisq hmean c
  have hmass : μ.real univ=(length p).toReal := by simp [μ,Measure.real,length]
  simp only [eval_add,eval_C] at hb
  rw [he,hreal B,hmass] at hb
  nlinarith
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem compact_diameter_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    simpa only [Set.mem_setOf_eq, dist_eq_norm] using! hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)
end EHP
end
section
open Complex Metric Set
open scoped ComplexConjugate
namespace EHP
private theorem three_unit_chords (w a b : ℂ)
    (hw : ‖w‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    |‖w-a‖^2+‖w-b‖^2-‖a-b‖^2| = ‖w-a‖*‖w-b‖*‖a+b‖ := by
  let X : ℝ := ‖w-a‖^2+‖w-b‖^2-‖a-b‖^2
  have hX : (X:ℂ)=(w-a)*conj (w-b)+(w-b)*conj (w-a) := by
    dsimp only [X]
    push_cast
    simp only [←Complex.mul_conj',map_sub]
    ring
  have hs (z : ℂ) (hz : ‖z‖=1) : w*z*conj (w-z)=z-w := by
    calc
      _ = z*(w*conj w)-w*(z*conj z) := by rw [map_sub]; ring
      _ = z-w := by simp [Complex.mul_conj',hw,hz]
  have h : (w*a*b)*(X:ℂ)=-(w-a)*(w-b)*(a+b) := by
    rw [hX]
    linear_combination a*(w-a)*(hs b hb)+b*(w-b)*(hs a ha)
  have hn := congrArg norm h
  simpa only [norm_mul,norm_neg,hw,ha,hb,one_mul,Complex.norm_real,Real.norm_eq_abs] using hn
private theorem complex_parallelogram (u v : ℂ) :
    ‖u+v‖^2+‖u-v‖^2=2*‖u‖^2+2*‖v‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring
theorem unit_circle_diameter_disk_of_sq_lt_three (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hu : ∀ w∈S, ‖w‖=1) (hsmall : (diam S)^2<3) :
    ∃ c : ℂ, ‖c‖^2+(diam S/2)^2=1 ∧ ∀ w∈S, ‖w-c‖≤diam S/2 := by
  obtain ⟨a,ha,b,hb,hab⟩ := compact_diameter_pair S hS hne
  have ha' := hu a ha
  have hb' := hu b hb
  have hP := complex_parallelogram a b
  rw [ha',hb',hab] at hP
  have hs : 1<‖a+b‖^2 := by linarith only [hP,hsmall]
  let c : ℂ := (a+b)/2
  have hc : ‖c‖=‖a+b‖/2 := by simp [c,norm_div]
  refine ⟨c,by rw [hc]; linarith only [hP],?_⟩
  intro w hw
  have hA := pow_le_pow_left₀ (norm_nonneg _) (show ‖w-a‖ ≤ diam S by
    simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hw ha) 2
  have hB := pow_le_pow_left₀ (norm_nonneg _) (show ‖w-b‖ ≤ diam S by
    simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hw hb) 2
  let x : ℝ := ‖w-a‖^2+‖w-b‖^2-(diam S)^2
  have hx : x≤0 := by
    by_contra! h
    have hxA : x≤‖w-a‖^2 := by dsimp only [x]; linarith only [hB]
    have hxB : x≤‖w-b‖^2 := by dsimp only [x]; linarith only [hA]
    have hxprod := mul_le_mul hxA hxB h.le (sq_nonneg _)
    have hp := mul_pos (h.trans_le hxA) (h.trans_le hxB)
    have he := three_unit_chords w a b (hu _ hw) ha' hb'
    rw [hab] at he
    change |x|=_ at he
    rw [abs_of_pos h] at he
    have hsq : x^2=(‖w-a‖^2*‖w-b‖^2)*‖a+b‖^2 := by rw [he]; ring
    nlinarith only [hxprod,hsq,mul_pos hp (sub_pos.mpr hs)]
  have hm : w-c=((w-a)+(w-b))/2 := by dsimp only [c]; ring
  have hdiff : (w-a)-(w-b)=b-a := by ring
  have hpara := complex_parallelogram (w-a) (w-b)
  rw [hdiff,norm_sub_rev b a,hab] at hpara
  rw [hm,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (sq_le_sq₀ (by positivity) (div_nonneg (diam_nonneg : 0≤diam S) (by norm_num : (0:ℝ)≤2))).mp
  dsimp only [x] at hx
  nlinarith only [hx,hpara]
theorem unit_circle_diameter_disk_of_le_eight_fifths (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hu : ∀ w∈S, ‖w‖=1) (hD : diam S≤8/5) :
    ∃ c : ℂ, ‖c‖^2+(diam S/2)^2=1 ∧ ∀ w∈S, ‖w-c‖≤diam S/2 := by
  apply unit_circle_diameter_disk_of_sq_lt_three S hS hne hu
  exact (pow_le_pow_left₀ diam_nonneg hD 2).trans_lt (by norm_num)
end EHP
end


section
open Polynomial Complex Metric Set
open scoped ENNReal Topology InnerProductSpace
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
theorem isCentered_sub_C (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) (v : ℂ) : IsCentered (p - C v) := by
  simp only [IsCentered, natDegree_sub_C, coeff_sub, coeff_C,
    if_neg (by omega : p.natDegree - 1 ≠ 0), sub_zero]
  exact hc

theorem affineNormalizedPolynomial_centered_zero (p : ℂ[X]) (hc : IsCentered p)
    (a : ℂ) (ha : a≠0) : IsCentered (affineNormalizedPolynomial p a 0) := by
  unfold IsCentered at hc ⊢
  rw [affineNormalizedPolynomial_natDegree p a 0 ha]
  simp only [affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul,
    comp_C_mul_X_coeff, hc, zero_mul, mul_zero]

theorem shifted_chord_disk_geometry (u v : ℂ) (C δ : ℝ) (hu : ‖u‖=1)
    (hv : ‖v‖=1) (hC : 0<C) (hδ : 0<δ) (hsq : C^2+δ^2=1)
    (hball : ‖v-C • u‖≤δ) :
    C ≤ ⟪v,u⟫_ℝ ∧ ‖v-(C+(2/5)*δ) • u‖ ≤ (27/25)*δ := by
  have hs := (sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hball
  rw [norm_sub_sq_real,hv,norm_smul,Real.norm_eq_abs,abs_of_pos hC,hu,
    real_inner_smul_right] at hs
  have hproj : C ≤ ⟪v,u⟫_ℝ := by
    by_contra! h
    nlinarith only [hs,hsq,mul_pos hC (sub_pos.mpr h)]
  refine ⟨hproj,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,hv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hu,
    real_inner_smul_right]
  nlinarith only [hs, mul_nonneg hδ.le (sub_nonneg.mpr hproj),sq_nonneg δ]

def NormalizedExteriorProjection (n : ℕ) (K : ℝ) : Prop :=
  ∀ (p : ℂ[X]), p.Monic → p.natDegree=n → IsCentered p →
    ∀ (u : ℂ), ‖u‖=1 → (∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1) →
    (∀ ζ, IsCriticalPoint p ζ → 0≤⟪p.eval ζ,u⟫_ℝ) →
    ∀ (g H : ℂ → ℂ), g 0=1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1) →
    H 0=1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) →
    -K ≤ ⟪iteratedDeriv n H 0/(n.factorial:ℂ),u⟫_ℝ

def ChordExteriorCoefficientBound (n : ℕ) (K : ℝ) : Prop :=
  ∀ (q : ℂ[X]), q.Monic → q.natDegree=n → IsCentered q →
    (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
    ∀ (c : ℂ) (δ : ℝ), 0<δ → δ≤4/5 → ‖c‖^2+δ^2=1 →
    (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ-c‖≤δ) →
    ∀ (g H : ℂ → ℂ), g 0=1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (g t)=1) →
    H 0=1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) →
    (1-(n:ℝ)⁻¹)/2*‖c‖-K*δ ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖

theorem chordExteriorCoefficientBound_of_projection (n : ℕ) (hn : 2≤n) (K : ℝ)
    (hprojection : NormalizedExteriorProjection n K) : ChordExteriorCoefficientBound n K := by
  intro p hp hd hc hunit c δ hδ hs hsq hball g H hg0 hga hg hH0 hHa hH
  have hδle : δ≤1 := by linarith only [hs]
  have hC : 0<‖c‖ := by
    by_contra! hf
    have hz := le_antisymm hf (norm_nonneg c)
    rw [hz] at hsq
    nlinarith only [hsq,pow_le_pow_left₀ hδ.le hs 2]
  let u : ℂ := ‖c‖⁻¹ • c
  have hu : ‖u‖=1 := by
    rw [show ‖u‖=‖(‖c‖⁻¹:ℝ)‖*‖c‖ by exact norm_smul _ _,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hC),inv_mul_cancel₀ hC.ne']
  have hcdir : ‖c‖ • u=c := by simp [u,smul_smul,hC.ne']
  have hw : ⟪c,u⟫_ℝ=‖c‖ := by
    calc
      _ = ⟪‖c‖ • u,u⟫_ℝ := by rw [hcdir]
      _ = _ := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  have hgeom (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖c‖≤⟪p.eval ζ,u⟫_ℝ :=
    (shifted_chord_disk_geometry u (p.eval ζ) _ δ hu (hunit _ hζ) hC hδ hsq
      (by rw [hcdir]; exact hball _ hζ)).1
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (δ:ℂ) (by omega : 0<n)
  have ha₀ : a≠0 := by
    intro h
    rw [h,zero_pow (by omega : n≠0)] at ha
    exact hδ.ne' (Complex.ofReal_eq_zero.mp ha.symm)
  have han : ‖a‖^n=δ := by rw [←norm_pow,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have has := (pow_le_one_iff_of_nonneg (norm_nonneg a) (by omega : n≠0)).mp (han.le.trans hδle)
  let q := affineNormalizedPolynomial (p-C c) a 0
  have hsub : (p-C c).Monic := hp.sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hdsub : (p-C c).natDegree=p.natDegree := natDegree_sub_C
  have hdq : q.natDegree=n := (affineNormalizedPolynomial_natDegree _ a 0 ha₀).trans (hdsub.trans hd)
  have hq : q.Monic := affineNormalizedPolynomial_monic _ hsub a 0 ha₀
  have hcq : IsCentered q :=
    affineNormalizedPolynomial_centered_zero _ (isCentered_sub_C p (by omega) hc c) a ha₀
  have heval (z : ℂ) : q.eval z=(a^n)⁻¹*(p.eval (a*z)-c) := by
    simp only [q,affineNormalizedPolynomial_eval,hdsub,hd,eval_sub,eval_C,add_zero]
  have hev (z : ℂ) : q.eval z=δ⁻¹ • (p.eval (a*z)-c) := by
    rw [heval,ha,Complex.real_smul,Complex.ofReal_inv]
  have hcrit (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : IsCriticalPoint p (a*ζ) := by
    have h := (affineNormalizedPolynomial_critical (p-C c) a 0 ζ ha₀).mp hζ
    simpa only [IsCriticalPoint,add_zero,derivative_sub,derivative_C,sub_zero] using h
  have hcv (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖≤1 := by
    rw [hev,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),←div_eq_inv_mul]
    exact (div_le_one hδ).mpr (hball _ (hcrit _ hζ))
  have hproj (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : 0≤⟪q.eval ζ,u⟫_ℝ := by
    rw [hev,real_inner_smul_left,inner_sub_left,hw]
    exact mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr (hgeom _ (hcrit _ hζ)))
  obtain ⟨gq,hgq0,hgqa,hgqp⟩ := exists_exterior_multiplier_on_unitDisk q hq (by omega) hcv
  have hgq (t : ℂ) (ht : t∈ball 0 1) := (hgqp t ht).1
  obtain ⟨Hq,hHq0,hHq1,hHqa,hHqp⟩ := exists_exterior_jacobian_square_root q (by omega) gq hgq0 hgqa hgq
  have hHq (t : ℂ) (ht : t∈ball 0 1) := (hHqp t ht).1
  let coeff (J : ℂ → ℂ) := iteratedDeriv n J 0 / (n.factorial:ℂ)
  have hlow := hprojection q hq hdq hcq u hu hcv hproj gq Hq hgq0 hgqa hgq hHq0 hHqa hHq
  have he := affine_exterior_nth_coefficient n (by omega) p q hp hd hdq a c ha₀ has heval
    g H gq Hq hg0 hga hg hH0 hHa hH hgq0 hgqa hgq hHq0 hHqa hHq
  let B : ℝ := (1-(n:ℝ)⁻¹)/2
  have he' : coeff H=B • c+δ • coeff Hq := by
    dsimp only [coeff,B]
    rw [he,ha,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  have hnorm := real_inner_le_norm (coeff H) u
  rw [hu,mul_one,he',inner_add_left,real_inner_smul_left,real_inner_smul_left,hw] at hnorm
  change -K≤⟪coeff Hq,u⟫_ℝ at hlow
  change B*‖c‖-K*δ ≤ ‖coeff H‖
  rw [he']
  linarith only [hnorm,mul_le_mul_of_nonneg_left hlow hδ.le]


end EHP
end
open Polynomial Metric Set Filter MeasureTheory in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro hproj
  have hproj' : EHP.NormalizedExteriorProjection 8 (53/100) := by
    intro p hp hd hc u hu hcv hpr g H hg0 hga hg hH0 hHa hH
    have hg' (t : ℂ) (ht : t ∈ ball 0 1) : (p.scaleRoots t).eval (g t) = 1 := by
      rw [← EHP.homogenizedPolynomial_eval]
      exact hg t ht
    exact hproj p hp hd (by simpa [EHP.IsCentered, hd] using hc) u hu hcv hpr g H hg0 hga hg' hH0 hHa hH
  intro q hq hd hc hu c δ hδ hs hsq hball g H hg0 hga hg hH0 hHa hH
  have hg' (t : ℂ) (ht : t ∈ ball 0 1) : EHP.bivariateEval (EHP.homogenizedPolynomial q) t (g t) = 1 := by
    rw [EHP.homogenizedPolynomial_eval]
    exact hg t ht
  exact EHP.chordExteriorCoefficientBound_of_projection 8 (by decide) _ hproj'
    q hq hd (by simpa [EHP.IsCentered, hd] using hc) hu c δ hδ hs hsq hball g H hg0 hga hg' hH0 hHa hH
