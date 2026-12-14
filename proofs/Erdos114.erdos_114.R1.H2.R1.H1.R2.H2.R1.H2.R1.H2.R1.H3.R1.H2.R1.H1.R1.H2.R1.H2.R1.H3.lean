import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 (a length maximizer with
critical values on the unit circle).

This ports Zhang's `exists_length_maximizer_on_unit_circle` (arXiv:2611.12830, Lean development
`EHP`, written for Lean 4.35.0) to Lean 4.33.1 and the pinned Mathlib; only the declarations in
its dependency closure are kept, in the import order of `EHP`. The length is bounded on centered
monic polynomials of degree n and is upper semicontinuous on a compact set of normalized
coefficients, so a maximizer exists; a maximizer has all critical values on the unit circle,
because a critical value inside the disk can be moved to increase the length.
`hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le` (not in the pinned Mathlib) is
backported from Mathlib. The final theorem `OMA.solution` restates the result with Mathlib
notions only.
-/

noncomputable section

section CircleIntegralBackport
/- Backport of `hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le`
(Mathlib.Analysis.Calculus.ParametricCircleIntegral, J. Loreaux, 2026), absent from the pinned Mathlib. -/
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  {c : ℂ} {R : ℝ} {bound : ℂ → ℝ}

private theorem aestronglyMeasurable_deriv_circleMap_smul {f : ℂ → E}
    (hf : AEStronglyMeasurable (f <| circleMap c R ·) (volume.restrict (Ι 0 (2 * π)))) :
    AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))) := by
  have : Continuous (deriv (circleMap c R) ·) := by simp only [deriv_circleMap]; fun_prop
  exact this.aestronglyMeasurable.smul hf

private theorem norm_deriv_circleMap_smul_le {v : E} {θ b : ℝ} (h : ‖v‖ ≤ b) :
    ‖deriv (circleMap c R) θ • v‖ ≤ |R| * b := by
  grw [norm_smul_le, h]; simp

theorem hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    {F : 𝕜 → ℂ → E} {F' : 𝕜 → ℂ → E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (hF_int : CircleIntegrable (F x₀) c R)
    (hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' x₀ (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (h_bound : ∀ z ∈ sphere c |R|, ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : CircleIntegrable bound c R)
    (h_diff : ∀ z ∈ sphere c |R|, ∀ x ∈ s, HasDerivAt (fun x ↦ F x z) (F' x z) x) :
    CircleIntegrable (F' x₀) c R ∧
      HasDerivAt (fun x ↦ ∮ z in C(c, R), F x z) (∮ z in C(c, R), F' x₀ z) x₀ := by
  rw [circleIntegrable_iff]
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun θ ↦ |R| * bound (circleMap c R θ)) hs
    (hF_meas.mono fun _ hx ↦ aestronglyMeasurable_deriv_circleMap_smul hx)
    ((circleIntegrable_iff R).mp hF_int) (aestronglyMeasurable_deriv_circleMap_smul hF'_meas)
    (.of_forall fun θ _ x hx ↦
      norm_deriv_circleMap_smul_le (h_bound _ (circleMap_mem_sphere' c R θ) x hx))
    (bound_integrable.const_mul _)
    (.of_forall fun θ _ x hx ↦ (h_diff _ (circleMap_mem_sphere' c R θ) x hx).const_smul _)

end CircleIntegralBackport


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

theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a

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

theorem lemniscate_image_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f df : ℂ → ℂ) (hinj : Set.InjOn f (lemniscate p))
    (hderiv : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
    μH[1] (f '' lemniscate p) =
      ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
  hausdorffMeasure_image_eq_lintegral_deriv f df (lemniscate p)
    (isCompact_lemniscate p hn) (length_lt_top p hn) hinj hderiv hdf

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

theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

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

/-- The translation used to center a monic polynomial. -/
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree

def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))

/-- Centering is a translation, preserves the degree and monicity, and
preserves the geometric length exactly. -/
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

theorem curveIntersectionCount_mono {S T : Set ℂ} (hST : S ⊆ T) (θ h : ℝ) :
    curveIntersectionCount S θ h ≤ curveIntersectionCount T θ h := by
  apply ENat.toENNReal_mono
  exact Set.encard_mono (fun z hz => ⟨hST hz.1, hz.2⟩)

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
-- ===== EHP.ParameterCoefficientMeasurability =====
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators

namespace EHP

/-- Measurability of analytic Taylor coefficients follows from Cauchy's
formula; no joint continuity of the family is assumed. -/
theorem measurable_analytic_taylor_coeff {X : Type*} [MeasurableSpace X]
    (J : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
    Measurable (fun x => iteratedDeriv k (J x) 0 / (k.factorial : ℂ)) := by
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hnz (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
    have H : ‖circleMap 0 r θ‖ = r := by
      simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using
        (circleMap_mem_sphere' (0 : ℂ) r θ)
    intro he
    rw [he, norm_zero] at H
    linarith
  let g : ℝ → X → ℂ := fun θ x => J x (circleMap 0 r θ) / circleMap 0 r θ ^ k
  have hg : Measurable (Function.uncurry g) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      exact ((ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle).div
        ((continuous_circleMap 0 r).pow k) (fun θ => pow_ne_zero k (hnz θ))
    · intro θ
      exact (hm _ (hcircle θ)).div_const _
  have havg : Measurable (fun x => Real.circleAverage (fun β => J x β / β ^ k) 0 r) := by
    simp only [Real.circleAverage, intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
    have hswap : StronglyMeasurable (Function.uncurry (fun x θ => g θ x)) := by
      exact (hg.comp measurable_swap).stronglyMeasurable
    exact hswap.integral_prod_right.measurable.const_smul _
  have he (x : X) := circle_cauchy_coefficient (J x) r hr
    ((ha x).mono (closedBall_subset_ball hrR)) k
  convert havg using 1
  funext x
  exact (he x).symm

theorem measurable_analytic_iterated_deriv {X : Type*} [MeasurableSpace X]
    (J : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
    Measurable (fun x => iteratedDeriv k (J x) 0) := by
  have H := (measurable_analytic_taylor_coeff J R hR ha hm k).mul_const (k.factorial : ℂ)
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simpa only [div_mul_cancel₀ _ hfac] using H

/-- The normalized analytic square root has measurable coefficients even
when it has been chosen separately for each member of the family. -/
theorem measurable_normalized_sqrt_deriv {X : Type*} [MeasurableSpace X]
    (J H : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) (m : ℕ) :
    Measurable (fun x => iteratedDeriv m (H x) 0) := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa only [iteratedDeriv_zero, hH0] using (measurable_const : Measurable (fun _ : X => (1 : ℂ)))
    | succ k =>
      have he (x : X) :
          iteratedDeriv (k + 1) (H x) 0 =
          (iteratedDeriv (k + 1) (J x) 0 -
            ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2 := by
        have heq : (H x * H x) =ᶠ[𝓝 (0 : ℂ)] J x := by
          filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
          simpa only [Pi.mul_apply, ← pow_two] using hpow x β hβ
        have hmul := iteratedDeriv_mul (n := k + 1)
          ((hH x 0 h0).contDiffAt) ((hH x 0 h0).contDiffAt)
        rw [heq.iteratedDeriv_eq (k + 1), Finset.sum_range_succ, Finset.sum_range_succ'] at hmul
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero,
          hH0, mul_one, one_mul, Nat.choose_zero_right, Nat.sub_zero] at hmul
        apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
        linear_combination -hmul
      have hm' : Measurable (fun x =>
          (iteratedDeriv (k + 1) (J x) 0 -
            ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2) := by
        apply Measurable.div_const
        apply (measurable_analytic_iterated_deriv J R hR ha hm (k + 1)).sub
        apply Finset.measurable_sum
        intro i hi
        have hi' : i < k := Finset.mem_range.mp hi
        exact ((ih (i + 1) (by omega)).const_mul _).mul (ih (k + 1 - (i + 1)) (by omega))
      convert hm' using 1
      funext x
      exact he x

end EHP

end
-- ===== EHP.Deformation.MixedDerivatives =====
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real

namespace EHP

/-- Cauchy's formula permits differentiation of a spatial derivative
with respect to a complex parameter. The locally uniform bound is an
explicit hypothesis here, and is proved for the source flow separately. -/
theorem parameter_derivative_of_spatial_derivative
    (f g : ℂ → ℂ → ℂ) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ β ∈ U, AnalyticOnNhd ℂ (f β) V)
    (hg : ∀ β ∈ U, AnalyticOnNhd ℂ (g β) V)
    (hder : ∀ β ∈ U, ∀ z ∈ V, HasDerivAt (fun t => f t z) (g β z) β)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ B : ℝ, ∀ t ∈ s, ∀ z ∈ V, ‖g t z‖ ≤ B)
    (β z : ℂ) (hβ : β ∈ U) (hz : z ∈ V) :
    HasDerivAt (fun t => deriv (f t) z) (deriv (g β) z) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hz)
  obtain ⟨s, hs, B, hB⟩ := hbound β hβ
  let k : ℂ → ℂ := fun w => 1 / (w - z) ^ 2
  have hks : ContinuousOn k (sphere z |ρ|) := by
    apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
    intro w hw
    apply pow_ne_zero _
    apply sub_ne_zero.mpr
    intro he
    change w = z at he
    subst w
    have hh : (0 : ℝ) = ρ := by
      simpa only [mem_sphere, dist_self, abs_of_pos hρ] using hw
    linarith
  have hsV : sphere z |ρ| ⊆ V := by
    rw [abs_of_pos hρ]
    exact sphere_subset_closedBall.trans hρV
  have hcf (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * f t w) (sphere z |ρ|) :=
    hks.mul ((hf t ht).continuousOn.mono hsV)
  have hcg (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * g t w) (sphere z |ρ|) :=
    hks.mul ((hg t ht).continuousOn.mono hsV)
  have hI := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := fun t w => k w * f t w) (F' := fun t w => k w * g t w)
    (c := z) (R := ρ) (bound := fun _ => (1 / ρ ^ 2) * B)
    (s := s ∩ U) (inter_mem hs (hU.mem_nhds hβ)) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hcf t ht).comp_continuous (continuous_circleMap z ρ)
        (circleMap_mem_sphere' z ρ)).aestronglyMeasurable)
    (hcf β hβ).circleIntegrable'
    (((hcg β hβ).comp_continuous (continuous_circleMap z ρ)
      (circleMap_mem_sphere' z ρ)).aestronglyMeasurable) (by
      intro w hw t ht
      have hdist : ‖w - z‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
      simp only [norm_mul, k, norm_div, norm_one, norm_pow, hdist]
      exact mul_le_mul_of_nonneg_left (hB t ht.1 w (hsV hw)) (by positivity))
    (circleIntegrable_const _ z ρ) (by
      intro w hw t ht
      exact (hder t ht.2 w (hsV hw)).const_mul (k w))
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) :
      (∮ w in C(z, ρ), k w * f t w) = C * deriv (f t) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hf t ht).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(z, ρ), k w * g β w) = C * deriv (g β) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hg β hβ).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have H := hI.2.const_mul C⁻¹
  rw [hIg, ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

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

end EHP

end
-- ===== EHP.CoefficientSpace =====
section
open Polynomial Filter
open scoped Topology

namespace EHP

/-- Coordinates for all monic degree-`n` polynomials; centering is the
vanishing of the final entry. -/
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

end EHP

end
-- ===== EHP.Deformation.Coefficients =====
section
open Polynomial

namespace EHP

/-- A single polynomial over the coefficient ring represents the whole
space of monic degree-n polynomials. -/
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

/-- Division by the derivative is represented over a polynomial
coefficient ring; no division by a moving coefficient is needed. -/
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
-- ===== EHP.Deformation.PolynomialFlow =====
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

/-- Local existence of the polynomial half of the target deformation.
The source flow and global continuation are distinct obligations. -/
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
-- ===== EHP.Deformation.Quotient =====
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
-- ===== EHP.Deformation.SourceFlow =====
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

end EHP

end
-- ===== EHP.Deformation.Evaluation =====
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
-- ===== EHP.Deformation.Dependence =====
section
open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Complex trajectories satisfy the usual stability estimate along radial
segments. Only a Lipschitz bound along the two trajectories is required. -/
theorem holomorphic_ode_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f β - g β‖ ≤ ‖f 0 - g 0‖ * Real.exp (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg β) ht.2).trans_lt hβ
  let u : ℝ → E := fun t => f ((t : ℂ) * β) - g ((t : ℂ) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u (β • (V (f ((t : ℂ) * β)) - V (g ((t : ℂ) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
        using Complex.ofRealCLM.hasDerivAt.mul_const β
    simpa only [Function.comp_def, u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f 0 - g 0‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, Complex.ofReal_one, one_mul, sub_zero, mul_one, gronwallBound_ε0] using H

/-- The same stability estimate in reverse time controls the inverse
source map without assuming differentiability in its initial value. -/
theorem holomorphic_ode_reverse_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f 0 - g 0‖ ≤ ‖f β - g β‖ * Real.exp (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - (t : ℂ)) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
    exact (mul_le_of_le_one_left (norm_nonneg β) (by linarith [ht.1] : 1 - t ≤ 1)).trans_lt hβ
  let u : ℝ → E := fun t => f ((1 - (t : ℂ)) * β) - g ((1 - (t : ℂ)) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u ((-β) •
        (V (f ((1 - (t : ℂ)) * β)) - V (g ((1 - (t : ℂ)) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * β) (-β) t := by
      simpa only [Pi.sub_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
        zero_sub, neg_mul, one_mul]
        using! ((hasDerivAt_const t (1 : ℂ)).sub Complex.ofRealCLM.hasDerivAt).mul_const β
    simpa only [Function.comp_def, u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f β - g β‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul, norm_neg]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, Complex.ofReal_one, sub_self, zero_mul, sub_zero, mul_one,
    gronwallBound_ε0] using H

variable [CompleteSpace E] [ProperSpace E]

theorem exists_lipschitz_bound_on_bounded_states (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (B : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ x y : E, ‖x‖ ≤ B → ‖y‖ ≤ B →
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (subset_univ _))
  refine ⟨max L₀ 0, le_max_right _ _, ?_⟩
  intro x y hx hy
  exact (convex_closedBall (0 : E) B).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hV z (mem_univ _)).differentiableAt)
    (fun z hz => (hL₀ z hz).trans (le_max_left _ _))
    (by simpa using hy) (by simpa using hx)

end EHP

end
-- ===== EHP.Deformation.AnalyticLift =====
section
open Polynomial Metric Set Filter
open scoped Topology NNReal

namespace EHP

theorem analyticOnNhd_of_continuous_differentiable_off_countable
    (f : ℂ → ℂ) (U S : Set ℂ) (hU : IsOpen U) (hS : S.Countable)
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U \ S, DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f U := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R := ⟨r, hr.le⟩) hS (hc.mono hsub)
    (fun w hw => hd w ⟨hsub (ball_subset_closedBall hw.1), hw.2⟩) hr).analyticAt

/-- A continuous injective lift through a nonconstant polynomial is
holomorphic when its composition with that polynomial is holomorphic.
The finitely many critical preimages are removed by Cauchy's theorem. -/
theorem analytic_polynomial_lift (P : ℂ[X]) (hn : 0 < P.natDegree)
    (f g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hg : AnalyticOnNhd ℂ g U)
    (hcomp : ∀ z ∈ U, P.eval (f z) = g z) : AnalyticOnNhd ℂ f U := by
  let S : Set ℂ := {z | z ∈ U ∧ P.derivative.eval (f z) = 0}
  have hcrit : {w : ℂ | P.derivative.eval w = 0}.Finite := by
    simpa only [IsRoot] using
      finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : P.derivative ≠ 0)
  have hS : S.Finite := hcrit.of_injOn (fun z hz => hz.2)
    (hinj.mono (fun z hz => hz.1))
  apply analyticOnNhd_of_continuous_differentiable_off_countable f U S hU hS.countable hf
  intro z hz
  have hne : P.derivative.eval (f z) ≠ 0 := fun H => hz.2 ⟨hz.1, H⟩
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) hne
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz.1]
    exact (hp.to_localInverse hne).hasDerivAt.differentiableAt
  have hce : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz.1)).tendsto.eventually
      (hp.eventually_left_inverse hne)
    filter_upwards [H, hU.mem_nhds hz.1] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact (hinv.comp z (hg z hz.1).differentiableAt).congr_of_eventuallyEq hce

end EHP

end
-- ===== EHP.Deformation.SourceDerivative =====
section
open Polynomial Metric Set Filter
open scoped Topology NNReal

namespace EHP

theorem derivative_ne_zero_of_lower_lipschitz (f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (K : ℝ) (z d : ℂ) (hz : z ∈ U) (hd : HasDerivAt f d z)
    (hlower : ∀ w ∈ U, ‖w - z‖ ≤ K * ‖f w - f z‖) : d ≠ 0 := by
  have H : 1 ≤ K * ‖d‖ := by
    apply ge_of_tendsto (hd.tendsto_slope.norm.const_mul K)
    filter_upwards [show U ∈ 𝓝[≠] z from nhdsWithin_le_nhds (hU.mem_nhds hz),
      self_mem_nhdsWithin] with w hw hwz
    have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    rw [slope_def_field, norm_div, ← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using hlower w hw
  intro hd0
  simp only [hd0, norm_zero, mul_zero] at H
  linarith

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
-- ===== EHP.IntegratedParameterParseval =====
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal

namespace EHP

theorem ofReal_circleAverage_norm (f : ℂ → ℂ) (r : ℝ)
    (hc : Continuous (fun θ => f (circleMap 0 r θ))) :
    ENNReal.ofReal (Real.circleAverage (fun β => ‖f β‖) 0 r) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖f (circleMap 0 r θ)‖ := by
  rw [Real.circleAverage, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal (hc.norm.intervalIntegrable 0 (2 * Real.pi)).1]
  exact Filter.Eventually.of_forall (fun θ => norm_nonneg _)

/-- Tonelli and analytic Parseval identify the angular average of the
integrated Jacobian norm with the sum of integrated coefficient squares.
The square roots may be chosen separately at the source points. -/
theorem integrated_normalized_sqrt_parseval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ =
    ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
      ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
  have hR : 0 < R := hr.trans hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => J x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (Function.uncurry (fun θ x => J x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  have hmcoeff (k : ℕ) : Measurable
      (fun x => ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2)) :=
    (((measurable_normalized_sqrt_deriv J H R hR ha hm hH hH0 hpow k).div_const _).norm.pow_const 2).ennreal_ofReal
  have hsum (x : X) :
      ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) =
        ∑' k : ℕ, ENNReal.ofReal
          (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k)) := by
    have hs := square_root_circle_parseval (J x) (H x) R r hr hrR (hH x) (hpow x)
    rw [← hs.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable
  rw [lintegral_lintegral_swap hjoint.norm.ennreal_ofReal.aemeasurable]
  rw [← lintegral_const_mul' _ _ (by
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)))]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) ∂μ := by
      apply lintegral_congr
      intro x
      exact (ofReal_circleAverage_norm (J x) r (hcont x)).symm
    _ = ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      apply lintegral_congr
      intro x
      rw [hsum x]
      apply tsum_congr
      intro k
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    _ = ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      rw [lintegral_tsum (fun k => ((hmcoeff k).const_mul _).aemeasurable)]
      apply tsum_congr
      intro k
      exact lintegral_const_mul _ (hmcoeff k)

end EHP

end
-- ===== EHP.AnalyticLengthVariation =====
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal

namespace EHP

theorem normalized_square_root_derivative_at_zero (J H : ℂ → ℂ) (R : ℝ)
    (hR : 0 < R) (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R)) (hH0 : H 0 = 1)
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    deriv H 0 = deriv J 0 / 2 := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hd := (hH 0 h0).differentiableAt.hasDerivAt.pow 2
  have he : (fun β => H β ^ 2) =ᶠ[𝓝 (0 : ℂ)] J := by
    filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
    exact hpow β hβ
  have heq := (hd.congr_of_eventuallyEq he.symm).unique
    (hJ 0 h0).differentiableAt.hasDerivAt
  simp only [hH0, Nat.cast_ofNat, one_pow, mul_one] at heq
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_comm] using heq

/-- The first two nonnegative Parseval terms give a quantitative mean
inequality. This proves the strict-variation implication without taking
second derivatives of an integral. -/
theorem analytic_jacobian_average_lower_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hinit : ∀ x, J x 0 = 1)
    (hne : ∀ x β, β ∈ ball (0 : ℂ) R → J x β ≠ 0) :
    μ univ + ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) ≤
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ := by
  have hR : 0 < R := hr.trans hrR
  choose H hH0 hHa hH using
    (fun x => exists_normalized_analytic_square_root (J x) R hR (ha x) (hne x) (hinit x))
  have hpow (x : X) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : H x β ^ 2 = J x β :=
    (hH x β hβ).1
  rw [integrated_normalized_sqrt_parseval μ J H R r hr hrR ha hm hHa hH0 hpow]
  let a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (r ^ (2 * k)) *
    ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ
  have ha0 : a 0 = μ univ := by
    simp [a, hH0]
  have ha1 : a 1 = ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) := by
    have hfirst (x : X) : deriv (H x) 0 = deriv (J x) 0 / 2 :=
      normalized_square_root_derivative_at_zero (J x) (H x) R hR (ha x) (hHa x)
        (hH0 x) (hpow x)
    have hnorm (x : X) : ‖deriv (J x) 0 / (2 : ℂ)‖ ^ 2 = ‖deriv (J x) 0‖ ^ 2 / 4 := by
      rw [norm_div, Complex.norm_ofNat, div_pow]
      norm_num
    simp only [a, Nat.mul_one, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one,
      div_one, hfirst, hnorm]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    ac_rfl
  have Hle := ENNReal.sum_le_tsum (f := a) ({0, 1} : Finset ℕ)
  simpa only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), ha0, ha1] using Hle

theorem analytic_jacobian_average_strict {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (J : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hinit : ∀ x, J x 0 = 1)
    (hne : ∀ x β, β ∈ ball (0 : ℂ) R → J x β ≠ 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) :
    μ univ < (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ := by
  have hp : 0 < ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hpos⟩
  have H := analytic_jacobian_average_lower_bound μ J R r hr hrR ha hm hinit hne
  exact (ENNReal.lt_add_right (measure_ne_top μ univ) hp.ne').trans_le H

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
-- ===== EHP.Deformation.ODEFamily =====
section
open Metric Set Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [ProperSpace E]

theorem exists_uniform_holomorphic_ode_family (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hα : ∀ z ∈ U, ‖α z‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ γ : ℂ → ℂ → E,
      ∀ z ∈ U, γ z 0 = α z ∧
        (∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t) ∧
        (∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B + 1) ∧
        (∀ t ∈ ball (0 : ℂ) R, ‖γ z t - α z‖ ≤ M * ‖t‖) := by
  classical
  obtain ⟨R, hR, M, hM, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  choose f hf0 hfd hfB hfdiff using (fun z : U => H (α z) (hα z z.property))
  let γ : ℂ → ℂ → E := fun z t => if hz : z ∈ U then f ⟨z, hz⟩ t else α z
  refine ⟨R, hR, M, hM, γ, fun z hz => ?_⟩
  simp only [γ, dif_pos hz]
  refine ⟨hf0 ⟨z, hz⟩, hfd ⟨z, hz⟩, ?_, hfdiff ⟨z, hz⟩⟩
  intro t ht
  calc
    ‖f ⟨z, hz⟩ t‖ ≤ ‖f ⟨z, hz⟩ t - α z‖ + ‖α z‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + B := add_le_add (hfB ⟨z, hz⟩ t (ball_subset_closedBall ht)) (hα z hz)
    _ = B + 1 := by ring

theorem bounded_ode_family_continuousOn (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (hα : ContinuousOn α U) (γ : ℂ → ℂ → E) (R B : ℝ)
    (h0 : ∀ z ∈ U, γ z 0 = α z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t)
    (hbound : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : ContinuousOn (fun z => γ z β) U := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV B
  intro z hz
  have H (w : ℂ) (hw : w ∈ U) :
      ‖γ w β - γ z β‖ ≤ ‖α w - α z‖ * Real.exp (‖β‖ * L) := by
    simpa only [h0 w hw, h0 z hz] using
      holomorphic_ode_stability V (γ w) (γ z) R L (hflow w hw) (hflow z hz)
        (fun t ht => hLip _ _ (hbound w hw t ht) (hbound z hz t ht)) β hβ
  have hlim : Tendsto (fun w => ‖α w - α z‖ * Real.exp (‖β‖ * L))
      (𝓝[U] z) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      ((hα z hz).tendsto.sub_const (α z)).norm.mul_const (Real.exp (‖β‖ * L))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact H w hw

theorem bounded_ode_family_injOn (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (hα : InjOn α U) (γ : ℂ → ℂ → E) (R B : ℝ)
    (h0 : ∀ z ∈ U, γ z 0 = α z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t)
    (hbound : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : InjOn (fun z => γ z β) U := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV B
  intro z hz w hw heq
  change γ z β = γ w β at heq
  apply hα hz hw
  have H := holomorphic_ode_reverse_stability V (γ z) (γ w) R L (hflow z hz) (hflow w hw)
    (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β hβ
  rw [h0 z hz, h0 w hw, heq, sub_self, norm_zero, zero_mul] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))

end EHP

end
-- ===== EHP.Deformation.GeneralSourceFamily =====
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- Uniform local source trajectories for an arbitrary polynomial target
vector field. The coefficient flow is fixed in advance; uniqueness ensures
that every source trajectory uses exactly that same polynomial family. -/
theorem exists_uniform_polynomial_source_flow (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (s : ℝ) (hs : 0 < s)
    (hF : ∀ t ∈ ball (0 : ℂ) s, (F t).Monic ∧ (F t).natDegree = n)
    (hdF : ∀ j t, t ∈ ball (0 : ℂ) s → HasDerivAt (fun u => (F u).coeff j)
      ((targetRemainder G (F t)).coeff j) t)
    (U : Set ℂ) (B : ℝ) (hB : 0 ≤ B) (hUbound : ∀ z ∈ U, ‖z‖ ≤ B) :
    ∃ R > (0 : ℝ), R ≤ s ∧ ∃ M ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ D : ℝ,
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ z ∈ U, Φ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, ContinuousOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ∀ w ∈ U,
        ‖z - w‖ ≤ C * ‖Φ t z - Φ t w‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z - z‖ ≤ M * ‖t‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z‖ ≤ D) := by
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have haeq (t : ℂ) (ht : t ∈ ball (0 : ℂ) s) : monicFromCoefficients n (a t) = F t :=
    monicFromCoefficients_toFn_of_degree (F t) n (hF t ht).1 (hF t ht).2
  have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) s) :
      HasDerivAt a (targetVectorField n G (a t)) t := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq t ht] using! hdF j t ht
  let α : ℂ → (Fin n → ℂ) × ℂ := fun z => (a 0, z)
  let B₀ := max ‖a 0‖ B
  let V := coupledTargetVectorField n G
  have hV := analytic_coupledTargetVectorField n (by omega) G
  obtain ⟨r, hr, M, hM, γ, H⟩ := exists_uniform_holomorphic_ode_family V hV α U B₀
    ((norm_nonneg (a 0)).trans (le_max_left _ _)) (by
      intro z hz
      exact norm_prod_le_iff.mpr ⟨le_max_left _ _, (hUbound z hz).trans (le_max_right _ _)⟩)
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  have hRr : R ≤ r := min_le_left _ _
  have hRs : R ≤ s := min_le_right _ _
  have h0 : ∀ z ∈ U, γ z 0 = α z := fun z hz => (H z hz).1
  have hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (γ z) (V (γ z t)) t := fun z hz t ht => (H z hz).2.1 t (ball_subset_ball hRr ht)
  have hγB : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B₀ + 1 :=
    fun z hz t ht => (H z hz).2.2.1 t (ball_subset_ball hRr ht)
  have hfirst (z : ℂ) (hz : z ∈ U) (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      (γ z t).1 = a t := by
    have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (mem_univ _))
      a (fun u => (γ z u).1) (ball (0 : ℂ) R) isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
      (fun u hu => ha u (ball_subset_ball hRs hu)) (fun u hu => by
        simpa only [V, coupledTargetVectorField] using!
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt u (hflow z hz u hu))
      rfl (by simp only [h0 z hz, α])
    exact (heq ht).symm
  let Φ : ℂ → ℂ → ℂ := fun t z => (γ z t).2
  have hΦ0 : ∀ z ∈ U, Φ 0 z = z := by intro z hz; simp only [Φ, h0 z hz, α]
  have hnorm (z w t : ℂ) (hz : z ∈ U) (hw : w ∈ U) (ht : t ∈ ball (0 : ℂ) R) :
      ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, hfirst z hz t ht, hfirst w hw t ht,
      sub_self, norm_zero, max_eq_right (norm_nonneg _), Φ]
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV (B₀ + 1)
  let C := Real.exp (R * L)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  refine ⟨R, hR, hRs, M, hM, C, hC, B₀ + 1, Φ, hΦ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz t ht
    have Hder := (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt t
      (hflow z hz t ht)
    simpa only [V, coupledTargetVectorField, hfirst z hz t ht,
      haeq t (ball_subset_ball hRs ht), Φ] using! Hder
  · intro t ht
    exact (bounded_ode_family_continuousOn V hV α U
      (continuous_const.prodMk continuous_id).continuousOn γ R (B₀ + 1) h0 hflow hγB t ht).snd
  · intro t ht z hz w hw hzw
    apply (bounded_ode_family_injOn V hV α U (fun z _ w _ h => congrArg Prod.snd h)
      γ R (B₀ + 1) h0 hflow hγB t ht) hz hw
    apply Prod.ext
    · rw [hfirst z hz t ht, hfirst w hw t ht]
    · exact hzw
  · intro t ht z hz w hw
    have Hrev := holomorphic_ode_reverse_stability V (γ z) (γ w) R L (hflow z hz) (hflow w hw)
      (fun u hu => hLip _ _ (hγB z hz u hu) (hγB w hw u hu)) t ht
    rw [hnorm z w 0 hz hw (mem_ball_self hR), hnorm z w t hz hw ht, hΦ0 z hz, hΦ0 w hw] at Hrev
    calc
      ‖z - w‖ ≤ ‖Φ t z - Φ t w‖ * Real.exp (‖t‖ * L) := Hrev
      _ ≤ ‖Φ t z - Φ t w‖ * C := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simpa using (mem_ball.mp ht).le) hL)
      _ = C * ‖Φ t z - Φ t w‖ := mul_comm _ _
  · intro z hz t ht
    exact (norm_snd_le (γ z t - α z)).trans ((H z hz).2.2.2 t (ball_subset_ball hRr ht))
  · intro z hz t ht
    exact (norm_prod_le_iff.mp (hγB z hz t ht)).2

/-- If the target flow is holomorphic in its initial value, the polynomial
source lift is holomorphic too. Uniqueness supplies the composition identity. -/
theorem polynomial_source_analytic_of_target_flow (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (Φ g : ℂ → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (U W : Set ℂ) (hU : IsOpen U)
    (hF : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n)
    (hdF : ∀ j t, t ∈ ball (0 : ℂ) R → HasDerivAt (fun u => (F u).coeff j)
      ((targetRemainder G (F t)).coeff j) t)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t)
    (hcont : ∀ t ∈ ball (0 : ℂ) R, ContinuousOn (Φ t) U)
    (hinj : ∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U)
    (hpW : MapsTo (F 0).eval U W)
    (hg0 : ∀ v ∈ W, g 0 v = v)
    (hg : ∀ v ∈ W, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => g u v) (G.eval (g t v)) t)
    (hgan : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) W) :
    (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, (F t).eval (Φ t z) = g t ((F 0).eval z)) ∧
    (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U) := by
  have hcomp (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ U) :
      (F t).eval (Φ t z) = g t ((F 0).eval z) := by
    apply holomorphic_ode_unique G.eval ((F 0).eval z)
      ((AnalyticOnNhd.eval_polynomial G) _ (mem_univ _))
      (fun u => (F u).eval (Φ u z)) (fun u => g u ((F 0).eval z))
      (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
      _ (hg _ (hpW hz)) (by rw [hΦ0 z hz]) (hg0 _ (hpW hz)) ht
    intro u hu
    apply polynomial_source_flow_eval F (fun t => Φ t z) G u n hn _ (fun j => hdF j u hu) (hΦ z hz u hu)
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds hu) (fun v hv => (hF v hv).2)
  refine ⟨hcomp, fun t ht => ?_⟩
  apply analytic_polynomial_lift (F t) (by rw [(hF t ht).2]; omega)
    (Φ t) (fun z => g t ((F 0).eval z)) U hU (hcont t ht) (hinj t ht) _ (hcomp t ht)
  exact (hgan t ht).comp ((AnalyticOnNhd.eval_polynomial (F 0)).mono (subset_univ U)) hpW

end EHP

end
-- ===== EHP.Deformation.RationalFlow =====
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- An entire two-dimensional vector field realizes a rational scalar
field on the invariant hypersurface `D(z) * y = 1`. -/
def rationalLiftVectorField (N D : ℂ[X]) (x : ℂ × ℂ) : ℂ × ℂ :=
  (N.eval x.1 * x.2, -D.derivative.eval x.1 * N.eval x.1 * x.2 ^ 3)

theorem analytic_rationalLiftVectorField (N D : ℂ[X]) :
    AnalyticOnNhd ℂ (rationalLiftVectorField N D) univ := by
  intro x _
  have hz := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x
  have hy := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x
  have hN := hz.aeval_polynomial N
  have hD := hz.aeval_polynomial D.derivative
  exact (hN.mul hy).prod (((hD.neg).mul hN).mul (hy.pow 3))

theorem rationalLift_invariant (N D : ℂ[X]) (f : ℂ → ℂ × ℂ)
    (R : ℝ) (hR : 0 < R)
    (hf : ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt f (rationalLiftVectorField N D (f t)) t)
    (h0 : D.eval (f 0).1 * (f 0).2 = 1) :
    ∀ t ∈ ball (0 : ℂ) R, D.eval (f t).1 * (f t).2 = 1 := by
  let A : ℂ → ℂ := fun t =>
    -D.derivative.eval (f t).1 * N.eval (f t).1 * (f t).2 ^ 2
  let u : ℂ → ℂ := fun t => D.eval (f t).1 * (f t).2 - 1
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ f (ball (0 : ℂ) R) from
      fun t ht => (hf t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hf0 := hfa 0 (mem_ball_self hR)
  have hz : AnalyticAt ℂ (fun t => (f t).1) 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (f 0)).comp hf0
  have hy : AnalyticAt ℂ (fun t => (f t).2) 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (f 0)).comp hf0
  have hA : AnalyticAt ℂ A 0 :=
    (((hz.aeval_polynomial D.derivative).neg).mul (hz.aeval_polynomial N)).mul (hy.pow 2)
  have hu (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : HasDerivAt u (A t * u t) t := by
    have hz' := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hy' := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hd := ((D.hasDerivAt (f t).1).comp t hz').mul hy'
    convert hd.sub_const 1 using 1
    all_goals try with_reducible_and_instances rfl
    all_goals try dsimp [u, A, rationalLiftVectorField]
    all_goals ring
  have H := holomorphic_linear_ode_zero A u (ball (0 : ℂ) R) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) hA hu
    (by simp only [u, h0, sub_self])
  intro t ht
  exact sub_eq_zero.mp (H t ht)

theorem rationalLift_scalar_equation (N D : ℂ[X]) (f : ℂ → ℂ × ℂ)
    (R : ℝ) (hR : 0 < R)
    (hf : ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt f (rationalLiftVectorField N D (f t)) t)
    (h0 : D.eval (f 0).1 * (f 0).2 = 1) :
    ∀ t ∈ ball (0 : ℂ) R,
      D.eval (f t).1 ≠ 0 ∧ (f t).2 = (D.eval (f t).1)⁻¹ ∧
      HasDerivAt (fun s => (f s).1) (N.eval (f t).1 / D.eval (f t).1) t := by
  intro t ht
  have H := rationalLift_invariant N D f R hR hf h0 t ht
  have hD : D.eval (f t).1 ≠ 0 := by
    intro h
    simp only [h, zero_mul, zero_ne_one] at H
  have hy : (f t).2 = (D.eval (f t).1)⁻¹ := by
    apply (mul_left_cancel₀ hD)
    rw [H, mul_inv_cancel₀ hD]
  refine ⟨hD, hy, ?_⟩
  simpa only [rationalLiftVectorField, hy, div_eq_mul_inv]
    using! (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)

end EHP

end
-- ===== EHP.Deformation.AutonomousScalarFlow =====
section
open Metric Set Filter
open scoped Topology

namespace EHP

/-- At a nonstationary point, time along its trajectory is a local
holomorphic coordinate. Uniqueness then gives differentiability of the
flow in its initial point, without assuming it in the ODE existence theorem. -/
theorem scalar_flow_differentiableAt_regular (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (hV : AnalyticOnNhd ℂ V U)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => Φ s z) (V (Φ t z)) t)
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : z ∈ U) (hne : V z ≠ 0) :
    DifferentiableAt ℂ (Φ β) z := by
  let f : ℂ → ℂ := fun t => Φ t z
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ f (ball (0 : ℂ) R) from
      fun t ht => (hflow z hz t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hf0 : f 0 = z := h0 z hz
  have hd0 : deriv f 0 = V z := by
    simpa only [f, h0 z hz] using (hflow z hz 0 (mem_ball_self hR)).deriv
  have hs : HasStrictDerivAt f (V z) 0 := by
    simpa only [hd0] using (hfa 0 (mem_ball_self hR)).hasStrictDerivAt
  let g : ℂ → ℂ := hs.localInverse f (V z) 0 hne
  have hg : HasStrictDerivAt g (V z)⁻¹ z := by
    simpa only [hf0] using hs.to_localInverse hne
  have hg0 : g z = 0 := by
    simpa only [hf0] using hs.eventually_left_inverse hne |>.self_of_nhds
  have hright : ∀ᶠ w in 𝓝 z, f (g w) = w := by
    simpa only [hf0] using hs.eventually_right_inverse hne
  have hgsmall : ∀ᶠ w in 𝓝 z, g w ∈ ball (0 : ℂ) R := by
    apply hg.hasDerivAt.continuousAt.tendsto.eventually
    change ball (0 : ℂ) R ∈ 𝓝 (g z)
    rw [hg0]
    exact isOpen_ball.mem_nhds (mem_ball_self hR)
  have hβgsmall : ∀ᶠ w in 𝓝 z, β + g w ∈ ball (0 : ℂ) R := by
    apply (continuousAt_const.add hg.hasDerivAt.continuousAt).tendsto.eventually
    change ball (0 : ℂ) R ∈ 𝓝 (β + g z)
    simpa only [hg0, add_zero] using isOpen_ball.mem_nhds hβ
  have heq : Φ β =ᶠ[𝓝 z] fun w => f (β + g w) := by
    filter_upwards [hU.mem_nhds hz, hright, hgsmall, hβgsmall] with w hw hr hgs hβgs
    let α := g w
    let T : Set ℂ := ball (0 : ℂ) R ∩ ball (-α) R
    have hT : IsOpen T := isOpen_ball.inter isOpen_ball
    have hTc : IsPreconnected T :=
      ((convex_ball (0 : ℂ) R).inter (convex_ball (-α) R)).isPreconnected
    have hT0 : (0 : ℂ) ∈ T := by
      refine ⟨mem_ball_self hR, ?_⟩
      simpa only [mem_ball, dist_eq_norm, zero_sub, neg_neg, α, sub_zero] using hgs
    have hTβ : β ∈ T := by
      refine ⟨hβ, ?_⟩
      simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, α, sub_zero] using hβgs
    have hshift (t : ℂ) (ht : t ∈ T) : t + α ∈ ball (0 : ℂ) R := by
      simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using ht.2
    have H := holomorphic_ode_unique V w (hV w hw)
      (fun t => Φ t w) (fun t => f (t + α)) T hT hTc hT0
      (fun t ht => hflow w hw t ht.1) (fun t ht => by
        simpa only [mul_one] using!
          (hflow z hz (t + α) (hshift t ht)).comp t ((hasDerivAt_id t).add_const α))
      (h0 w hw) (by simpa only [zero_add, α] using hr)
    simpa only [α, add_comm] using H hTβ
  have H : DifferentiableAt ℂ (fun w => f (β + g w)) z := by
    have hf : DifferentiableAt ℂ f (β + g z) := by
      simpa only [hg0, add_zero] using (hfa β hβ).differentiableAt
    exact hf.comp z (hg.hasDerivAt.const_add β).differentiableAt
  exact H.congr_of_eventuallyEq heq

/-- The finitely or countably many stationary initial points are removable
once the flow is continuous in its initial point. -/
theorem scalar_flow_analyticOnNhd (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (hV : AnalyticOnNhd ℂ V U)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => Φ s z) (V (Φ t z)) t)
    (hzeros : {z ∈ U | V z = 0}.Countable)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hc : ContinuousOn (Φ β) U) :
    AnalyticOnNhd ℂ (Φ β) U := by
  apply analyticOnNhd_of_continuous_differentiable_off_countable (Φ β) U
    {z ∈ U | V z = 0} hU hzeros hc
  intro z hz
  exact scalar_flow_differentiableAt_regular V Φ U hU R hR hV h0 hflow β z hβ hz.1
    (fun H => hz.2 ⟨hz.1, H⟩)

end EHP

end
-- ===== EHP.Deformation.RationalFlowRegularity =====
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem rational_graph_norm_sub_le (D : ℂ[X]) (x y : ℂ × ℂ) (B C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hDx : D.eval x.1 * x.2 = 1) (hDy : D.eval y.1 * y.2 = 1)
    (hLip : ‖D.eval y.1 - D.eval x.1‖ ≤ C * ‖y.1 - x.1‖) :
    ‖x - y‖ ≤ (1 + B ^ 2 * C) * ‖x.1 - y.1‖ := by
  have hx2 := (norm_prod_le_iff.mp hx).2
  have hy2 := (norm_prod_le_iff.mp hy).2
  have hid : x.2 - y.2 = x.2 * y.2 * (D.eval y.1 - D.eval x.1) := by
    calc
      x.2 - y.2 = x.2 * (D.eval y.1 * y.2) - y.2 * (D.eval x.1 * x.2) := by
        rw [hDy, hDx, mul_one, mul_one]
      _ = _ := by ring
  have h2 : ‖x.2 - y.2‖ ≤ B ^ 2 * C * ‖x.1 - y.1‖ := by
    rw [hid, norm_mul, norm_mul]
    calc
      ‖x.2‖ * ‖y.2‖ * ‖D.eval y.1 - D.eval x.1‖ ≤
          B * B * (C * ‖y.1 - x.1‖) := by gcongr
      _ = B ^ 2 * C * ‖x.1 - y.1‖ := by rw [norm_sub_rev y.1 x.1]; ring
  rw [Prod.norm_def]
  apply max_le
  · change ‖x.1 - y.1‖ ≤ _
    nlinarith [norm_nonneg (x.1 - y.1), mul_nonneg (sq_nonneg B) hC]
  · change ‖x.2 - y.2‖ ≤ _
    nlinarith [norm_nonneg (x.1 - y.1)]

/-- A rational vector field admits a uniform holomorphic and univalent local
flow on every open set with bounded lifted initial states. All statements
include zeros of the numerator; these are removed by analyticity. -/
theorem exists_regular_rational_flow (N D : ℂ[X]) (hN : N ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hD : ∀ z ∈ U, D.eval z ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ z ∈ U, ‖(z, (D.eval z)⁻¹)‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ χ : ℂ → ℂ → ℂ,
      (∀ z ∈ U, χ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun s => χ s z) (N.eval (χ t z) / D.eval (χ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (χ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (χ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (χ t) z ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, D.eval (χ t z) ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖χ t z - z‖ ≤ M * ‖t‖) := by
  let α : ℂ → ℂ × ℂ := fun z => (z, (D.eval z)⁻¹)
  let V := rationalLiftVectorField N D
  have hV := analytic_rationalLiftVectorField N D
  obtain ⟨R, hR, M, hM, γ, H⟩ := exists_uniform_holomorphic_ode_family V hV α U B hB hbound
  let χ : ℂ → ℂ → ℂ := fun t z => (γ z t).1
  have h0 : ∀ z ∈ U, γ z 0 = α z := fun z hz => (H z hz).1
  have hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (γ z) (V (γ z t)) t := fun z hz => (H z hz).2.1
  have hγB : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B + 1 :=
    fun z hz => (H z hz).2.2.1
  have hi (z : ℂ) (hz : z ∈ U) : D.eval (γ z 0).1 * (γ z 0).2 = 1 := by
    rw [h0 z hz]
    exact mul_inv_cancel₀ (hD z hz)
  have heq (z : ℂ) (hz : z ∈ U) := rationalLift_scalar_equation N D (γ z) R hR
    (hflow z hz) (hi z hz)
  have hinv (z : ℂ) (hz : z ∈ U) := rationalLift_invariant N D (γ z) R hR
    (hflow z hz) (hi z hz)
  have hχ0 : ∀ z ∈ U, χ 0 z = z := by
    intro z hz
    simp only [χ, h0 z hz, α]
  have hχflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => χ s z) (N.eval (χ t z) / D.eval (χ t z)) t :=
    fun z hz t ht => (heq z hz t ht).2.2
  have hα : ContinuousOn α U := by
    exact continuousOn_id.prodMk (D.continuous.continuousOn.inv₀ hD)
  have hcontinuous (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : ContinuousOn (χ t) U := by
    exact (bounded_ode_family_continuousOn V hV α U hα γ R (B + 1)
      h0 hflow hγB t ht).fst
  have han (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : AnalyticOnNhd ℂ (χ t) U := by
    apply scalar_flow_analyticOnNhd (fun z => N.eval z / D.eval z) χ U hU R hR
      (fun z hz => ((AnalyticOnNhd.eval_polynomial N) z (mem_univ _)).div
        ((AnalyticOnNhd.eval_polynomial D) z (mem_univ _)) (hD z hz))
      hχ0 hχflow _ t ht (hcontinuous t ht)
    apply (finite_setOfPred_isRoot hN).countable.mono
    intro z hz
    exact (div_eq_zero_iff.mp hz.2).resolve_right (hD z hz.1)
  have hαinj : InjOn α U := fun z _ w _ h => congrArg Prod.fst h
  have hinj (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : InjOn (χ t) U := by
    intro z hz w hw hzw
    apply bounded_ode_family_injOn V hV α U hαinj γ R (B + 1) h0 hflow hγB t ht hz hw
    apply Prod.ext
    · exact hzw
    · rw [(heq z hz t ht).2.1, (heq w hw t ht).2.1]
      change (D.eval (χ t z))⁻¹ = (D.eval (χ t w))⁻¹
      rw [hzw]
  have hder (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ U) :
      deriv (χ t) z ≠ 0 := by
    obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV (B + 1)
    obtain ⟨C, hC, hDC⟩ := exists_lipschitz_bound_on_bounded_states D.eval
      (AnalyticOnNhd.eval_polynomial D) (B + 1)
    apply derivative_ne_zero_of_lower_lipschitz (χ t) U hU
      ((1 + (B + 1) ^ 2 * C) * Real.exp (‖t‖ * L)) z (deriv (χ t) z) hz
      (han t ht z hz).differentiableAt.hasDerivAt
    intro w hw
    have Hrev := holomorphic_ode_reverse_stability V (γ w) (γ z) R L
      (hflow w hw) (hflow z hz)
      (fun s hs => hLip _ _ (hγB w hw s hs) (hγB z hz s hs)) t ht
    have Hnorm := rational_graph_norm_sub_le D (γ w t) (γ z t) (B + 1) C
      (by linarith) hC (hγB w hw t ht) (hγB z hz t ht)
      (hinv w hw t ht) (hinv z hz t ht)
      (hDC _ _ (norm_prod_le_iff.mp (hγB z hz t ht)).1
        (norm_prod_le_iff.mp (hγB w hw t ht)).1)
    have Hinit : ‖w - z‖ ≤ ‖γ w 0 - γ z 0‖ := by
      rw [h0 w hw, h0 z hz]
      exact norm_fst_le (α w - α z)
    calc
      ‖w - z‖ ≤ ‖γ w 0 - γ z 0‖ := Hinit
      _ ≤ ‖γ w t - γ z t‖ * Real.exp (‖t‖ * L) := Hrev
      _ ≤ ((1 + (B + 1) ^ 2 * C) * ‖χ t w - χ t z‖) * Real.exp (‖t‖ * L) :=
        mul_le_mul_of_nonneg_right Hnorm (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨R, hR, M, hM, χ, hχ0, hχflow, han, hinj, hder,
    (fun z hz t ht => (heq z hz t ht).1), ?_⟩
  intro z hz t ht
  exact (norm_fst_le (γ z t - α z)).trans ((H z hz).2.2.2 t ht)

end EHP

end
-- ===== EHP.Deformation.PolynomialTargetFlow =====
section
open Polynomial Metric Set

namespace EHP

theorem exists_polynomial_target_flow (G : ℂ[X]) (hG : G ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ z ∈ U, ‖z‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ g : ℂ → ℂ → ℂ,
      (∀ z ∈ U, g 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun s => g s z) (G.eval (g t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (g t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (g t) z ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖g t z - z‖ ≤ M * ‖t‖) := by
  obtain ⟨R, hR, M, hM, g, hg0, hg, hga, hgi, hgd, _, hclose⟩ :=
    exists_regular_rational_flow G 1 hG U hU (by intro z _; simp)
      (max B 1) (hB.trans (le_max_left _ _)) (by
        intro z hz
        simp only [eval_one, inv_one]
        exact norm_prod_le_iff.mpr ⟨(hbounded z hz).trans (le_max_left _ _),
          by simpa only [norm_one] using le_max_right B 1⟩)
  refine ⟨R, hR, M, hM, g, hg0, ?_, hga, hgi, hgd, hclose⟩
  intro z hz t ht
  simpa only [eval_one, div_one] using hg z hz t ht

end EHP

end
-- ===== EHP.Deformation.LocalTargetDeformation =====
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- The local simultaneous deformation for an arbitrary nonzero polynomial
target vector field. It holds on a prescribed bounded open source set.
No restriction on the critical values of the initial polynomial is made. -/
theorem exists_general_target_deformation (n : ℕ) (hn : 2 ≤ n) (p G : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) (hG : G ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hUb : ∀ z ∈ U, ‖z‖ ≤ B) (hpU : ∀ z ∈ U, ‖p.eval z‖ ≤ A) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ D : ℝ,
    ∃ F : ℂ → ℂ[X], ∃ Φ g : ℂ → ℂ → ℂ,
      F 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n ∧ IsCentered (F t)) ∧
      (∀ j t, t ∈ ball (0 : ℂ) R → HasDerivAt (fun u => (F u).coeff j)
        ((targetRemainder G (F t)).coeff j) t) ∧
      (∀ z ∈ U, Φ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (Φ t) z ≠ 0) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, (F t).eval (Φ t z) = g t (p.eval z)) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z - z‖ ≤ M * ‖t‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z‖ ≤ D) ∧
      (∀ v ∈ ball (0 : ℂ) (A + 1), g 0 v = v) ∧
      (∀ v ∈ ball (0 : ℂ) (A + 1), ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => g u v) (G.eval (g t v)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) (ball (0 : ℂ) (A + 1))) := by
  obtain ⟨r₁, hr₁, F, hF0, hF, hdF⟩ := exists_local_polynomial_flow n hn G p hp hd hc
  obtain ⟨r₂, hr₂, _, _, g, hg0, hg, hga, _, _, _⟩ := exists_polynomial_target_flow G hG
    (ball (0 : ℂ) (A + 1)) isOpen_ball (A + 1) (by linarith)
    (fun v hv => by simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hv).le)
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hr1 : r ≤ r₁ := min_le_left _ _
  have hr2 : r ≤ r₂ := min_le_right _ _
  have hFr : ∀ t ∈ ball (0 : ℂ) r, (F t).Monic ∧ (F t).natDegree = n :=
    fun t ht => ⟨(hF t (ball_subset_ball hr1 ht)).1, (hF t (ball_subset_ball hr1 ht)).2.1⟩
  obtain ⟨R, hR, hRr, M, hM, C, _, D, Φ, hΦ0, hΦ, hΦc, hΦi, hΦlower, hΦclose, hΦb⟩ :=
    exists_uniform_polynomial_source_flow n hn G F r hr hFr
      (fun j t ht => hdF j t (ball_subset_ball hr1 ht)) U B hB hUb
  have hR1 : R ≤ r₁ := hRr.trans hr1
  have hR2 : R ≤ r₂ := hRr.trans hr2
  have hFR : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n :=
    fun t ht => hFr t (ball_subset_ball hRr ht)
  have hdFR := fun j t ht => hdF j t (ball_subset_ball hR1 ht)
  have hpW : MapsTo (F 0).eval U (ball (0 : ℂ) (A + 1)) := by
    intro z hz
    rw [hF0]
    simpa only [mem_ball, dist_zero_right] using (hpU z hz).trans_lt (lt_add_one A)
  obtain ⟨hcomp, hΦa⟩ := polynomial_source_analytic_of_target_flow n hn G F Φ g R hR
    U (ball (0 : ℂ) (A + 1)) hU hFR hdFR hΦ0 hΦ hΦc hΦi hpW hg0
    (fun v hv t ht => hg v hv t (ball_subset_ball hR2 ht))
    (fun t ht => hga t (ball_subset_ball hR2 ht))
  refine ⟨R, hR, M, hM, D, F, Φ, g, hF0,
    (fun t ht => hF t (ball_subset_ball hR1 ht)), hdFR, hΦ0, hΦ, hΦa, hΦi, ?_,
    (by simpa only [hF0] using hcomp), hΦclose, hΦb, hg0,
    (fun v hv t ht => hg v hv t (ball_subset_ball hR2 ht)),
    (fun t ht => hga t (ball_subset_ball hR2 ht))⟩
  intro t ht z hz
  exact derivative_ne_zero_of_lower_lipschitz (Φ t) U hU C z (deriv (Φ t) z) hz
    (hΦa t ht z hz).differentiableAt.hasDerivAt (fun w hw => hΦlower t ht w hw z hz)

end EHP

end
-- ===== EHP.Deformation.EqualityRationalField =====
section
open Polynomial

namespace EHP

/-- Cancelling the polynomial gcd gives an actual reduced fraction. -/
theorem exists_reduced_polynomial_fraction (A B : ℂ[X]) (hB : B ≠ 0) :
    ∃ N D d : ℂ[X], N * d = A ∧ D * d = B ∧ IsCoprime N D ∧
      D ≠ 0 ∧ d ≠ 0 := by
  let d := GCDMonoid.gcd A B
  have hd : d ≠ 0 := gcd_ne_zero_of_right hB
  refine ⟨A / d, B / d, d, ?_, ?_, isCoprime_div_gcd_div_gcd hB,
    right_div_gcd_ne_zero hB, hd⟩
  · simpa only [mul_comm] using EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left A B)
  · simpa only [mul_comm] using EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right A B)

/-- A reduced denominator cannot vanish where the numerator of the
original fraction has at least the denominator's vanishing order. -/
theorem reduced_denominator_ne_zero (A B N D d : ℂ[X])
    (hA : A ≠ 0) (hB : B ≠ 0) (hN : N * d = A) (hD : D * d = B)
    (hc : IsCoprime N D) (ζ : ℂ)
    (hm : B.rootMultiplicity ζ ≤ A.rootMultiplicity ζ) : D.eval ζ ≠ 0 := by
  intro hz
  have hNz : N.eval ζ ≠ 0 := by
    intro hNz
    obtain ⟨a, b, hab⟩ := hc
    have H := congrArg (fun F : ℂ[X] => F.eval ζ) hab
    simp only [eval_add, eval_mul, hNz, hz, mul_zero, zero_add, eval_one,
      zero_ne_one] at H
  have hDN : D ≠ 0 := left_ne_zero_of_mul (hD ▸ hB)
  have hpos := (rootMultiplicity_pos hDN).mpr (show D.IsRoot ζ from hz)
  have hmN := rootMultiplicity_mul (x := ζ) (show N * d ≠ 0 from hN ▸ hA)
  have hmD := rootMultiplicity_mul (x := ζ) (show D * d ≠ 0 from hD ▸ hB)
  rw [hN, rootMultiplicity_eq_zero hNz, zero_add] at hmN
  rw [hD] at hmD
  omega

/-- The target velocity vanishes exactly at the specified boundary values. -/
def equalityTarget (S : Finset ℂ) : ℂ[X] := ∏ v ∈ S, (X - C v)

theorem equalityTarget_eval_zero_iff (S : Finset ℂ) (w : ℂ) :
    (equalityTarget S).eval w = 0 ↔ w ∈ S := by
  classical
  simp [equalityTarget, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem equalityTarget_comp_ne_zero (S : Finset ℂ) (p : ℂ[X])
    (hn : 0 < p.natDegree) : (equalityTarget S).comp p ≠ 0 := by
  classical
  simp only [equalityTarget, prod_comp, sub_comp, X_comp, C_comp]
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => fiber_polynomial_ne_zero p hn v)

theorem fiber_dvd_equalityTarget_comp (S : Finset ℂ) (p : ℂ[X]) (v : ℂ)
    (hv : v ∈ S) : p - C v ∣ (equalityTarget S).comp p := by
  classical
  simp only [equalityTarget, prod_comp, sub_comp, X_comp, C_comp]
  exact Finset.dvd_prod_of_mem (fun w => p - C w) hv

/-- Cancelling the boundary critical fibers removes every pole on the
lemniscate, without a simplicity assumption on the critical points. -/
theorem equality_reduced_denominator_on_lemniscate
    (p : ℂ[X]) (hn : 0 < p.natDegree) (S : Finset ℂ)
    (hS : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1 → p.eval ζ ∈ S)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (hc : IsCoprime N D)
    (ζ : ℂ) (hζ : ζ ∈ lemniscate p) : D.eval ζ ≠ 0 := by
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply reduced_denominator_ne_zero ((equalityTarget S).comp p) p.derivative N D d
    (equalityTarget_comp_ne_zero S p hn) hp' hN hD hc ζ
  by_cases hz : p.derivative.eval ζ = 0
  · have hmem := hS ζ hz hζ
    have hf : (p - C (p.eval ζ)).IsRoot ζ := by simp [IsRoot]
    have hm := derivative_rootMultiplicity_of_root hf
    simp only [derivative_sub, derivative_C, sub_zero] at hm
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd
      (equalityTarget_comp_ne_zero S p hn)
      (fiber_dvd_equalityTarget_comp S p (p.eval ζ) hmem) ζ
    omega
  · simp only [rootMultiplicity_eq_zero hz, Nat.zero_le]

theorem equality_reduced_field_identity (p : ℂ[X]) (S : Finset ℂ)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (z : ℂ) (hDz : D.eval z ≠ 0) :
    p.derivative.eval z * (N.eval z / D.eval z) =
      (equalityTarget S).eval (p.eval z) := by
  have hNe := congrArg (fun F : ℂ[X] => F.eval z) hN
  have hDe := congrArg (fun F : ℂ[X] => F.eval z) hD
  simp only [eval_mul, eval_comp] at hNe hDe
  rw [← hDe, ← hNe]
  field_simp

theorem exists_equality_target (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∃ S : Finset ℂ, ∀ v : ℂ, v ∈ S ↔ v ∈ criticalValues p ∧ ‖v‖ = 1 := by
  classical
  let T := criticalValues p ∩ {v : ℂ | ‖v‖ = 1}
  have hT : T.Finite := (criticalValues_finite p hn).inter_of_left _
  exact ⟨hT.toFinset, fun v => hT.mem_toFinset⟩

end EHP

end
-- ===== EHP.Deformation.RationalFlowNeighborhood =====
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem exists_bounded_rational_neighborhood (D : ℂ[X]) (K : Set ℂ)
    (hK : IsCompact K) (hD : ∀ z ∈ K, D.eval z ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
      (∀ z ∈ U, D.eval z ≠ 0) ∧
      ∃ B > (0 : ℝ), ∀ z ∈ U, ‖(z, (D.eval z)⁻¹)‖ ≤ B := by
  let α : ℂ → ℂ × ℂ := fun z => (z, (D.eval z)⁻¹)
  obtain ⟨T, hKT, hT, hbounded⟩ :=
    exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hK
      (fun z hz => continuousAt_id.prodMk (D.continuous.continuousAt.inv₀ (hD z hz)))
  obtain ⟨B, hB, hBbound⟩ := hbounded.exists_pos_norm_le
  let U := T ∩ {z | D.eval z ≠ 0}
  have hopen : IsOpen {z : ℂ | D.eval z ≠ 0} :=
    (isClosed_singleton.preimage D.continuous).isOpen_compl
  refine ⟨U, hT.inter hopen, (fun z hz => ⟨hKT hz, hD z hz⟩),
    (fun z hz => hz.2), B, hB, ?_⟩
  intro z hz
  exact hBbound _ (mem_image_of_mem _ hz.1)

/-- The rational source flow projects to the prescribed scalar target flow.
The identity is valid at the cancelled critical points as well. -/
theorem rational_flow_polynomial_projection (p G N D : ℂ[X]) (χ g : ℂ → ℂ)
    (R : ℝ) (hR : 0 < R)
    (hidentity : ∀ z, D.eval z ≠ 0 →
      p.derivative.eval z * (N.eval z / D.eval z) = G.eval (p.eval z))
    (hD : ∀ t ∈ ball (0 : ℂ) R, D.eval (χ t) ≠ 0)
    (hχ : ∀ t ∈ ball (0 : ℂ) R, HasDerivAt χ (N.eval (χ t) / D.eval (χ t)) t)
    (hg : ∀ t ∈ ball (0 : ℂ) R, HasDerivAt g (G.eval (g t)) t)
    (h0 : p.eval (χ 0) = g 0) :
    ∀ t ∈ ball (0 : ℂ) R, p.eval (χ t) = g t := by
  have heq := holomorphic_ode_unique G.eval (g 0)
    ((AnalyticOnNhd.eval_polynomial G) _ (mem_univ _))
    (fun t => p.eval (χ t)) g (ball (0 : ℂ) R) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) (fun t ht => by
      simpa only [hidentity (χ t) (hD t ht)] using! (p.hasDerivAt (χ t)).comp t (hχ t ht))
    hg h0 rfl
  exact fun t ht => heq ht

end EHP

end
-- ===== EHP.Deformation.MovingEvaluation =====
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real

namespace EHP

/-- A chain rule for a holomorphic family evaluated on a moving point.
Cauchy's formula and a uniform bound justify the joint operation, so joint
analyticity is not assumed as an unproved ODE dependency. -/
theorem moving_evaluation_hasDerivAt
    (f g : ℂ → ℂ → ℂ) (y y' : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (β : ℂ) (hβ : β ∈ U) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) (closedBall (y β) ρ))
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) (closedBall (y β) ρ))
    (hft : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, HasDerivAt (fun u => f u w) (g t w) t)
    (hy : ∀ t ∈ U, HasDerivAt y (y' t) t)
    (hysmall : ∀ t ∈ U, ‖y t - y β‖ ≤ ρ / 2)
    (Bf Bg By : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hBy : 0 ≤ By)
    (hfb : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, ‖f t w‖ ≤ Bf)
    (hgb : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, ‖g t w‖ ≤ Bg)
    (hyb : ∀ t ∈ U, ‖y' t‖ ≤ By) :
    HasDerivAt (fun t => f t (y t)) (g β (y β) + deriv (f β) (y β) * y' β) β := by
  let c := y β
  let A : ℂ → ℂ → ℂ := fun t w => (w - y t)⁻¹ * f t w
  let A' : ℂ → ℂ → ℂ := fun t w =>
    y' t / (w - y t) ^ 2 * f t w + (w - y t)⁻¹ * g t w
  have hhalf : 0 < ρ / 2 := by positivity
  have hsphere : sphere c |ρ| ⊆ closedBall c ρ := by rw [abs_of_pos hρ]; exact sphere_subset_closedBall
  have hden (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      ρ / 2 ≤ ‖w - y t‖ := by
    have hn : ‖w - c‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
    have H := norm_add_le (w - y t) (y t - c)
    rw [sub_add_sub_cancel] at H
    have Hsmall := hysmall t ht
    change ‖y t - c‖ ≤ ρ / 2 at Hsmall
    linarith
  have hne (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) : w - y t ≠ 0 :=
    norm_pos_iff.mp (hhalf.trans_le (hden t ht w hw))
  have hAc (t : ℂ) (ht : t ∈ U) : ContinuousOn (A t) (sphere c |ρ|) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (hne t ht)).mul
      ((hf t ht).continuousOn.mono hsphere)
  have hA'c (t : ℂ) (ht : t ∈ U) : ContinuousOn (A' t) (sphere c |ρ|) :=
    ((continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (hne t ht w hw))).mul
        ((hf t ht).continuousOn.mono hsphere)).add
      (((continuousOn_id.sub continuousOn_const).inv₀ (hne t ht)).mul
        ((hg t ht).continuousOn.mono hsphere))
  have hAd (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      HasDerivAt (fun u => A u w) (A' t w) t := by
    simpa only [A, A', Pi.inv_apply, neg_neg] using!
      (((hy t ht).const_sub w).inv (hne t ht w hw)).mul (hft t ht w (hsphere hw))
  have hAb (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      ‖A' t w‖ ≤ By / (ρ / 2) ^ 2 * Bf + (ρ / 2)⁻¹ * Bg := by
    have hdenw := hden t ht w hw
    have hfw := hfb t ht w (hsphere hw)
    have hgw := hgb t ht w (hsphere hw)
    have hyw := hyb t ht
    calc
      ‖A' t w‖ ≤ ‖y' t / (w - y t) ^ 2 * f t w‖ + ‖(w - y t)⁻¹ * g t w‖ := norm_add_le _ _
      _ = ‖y' t‖ / ‖w - y t‖ ^ 2 * ‖f t w‖ + ‖w - y t‖⁻¹ * ‖g t w‖ := by
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_inv]
      _ ≤ _ := by gcongr
  have H := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := A) (F' := A') (c := c) (R := ρ)
    (bound := fun _ => By / (ρ / 2) ^ 2 * Bf + (ρ / 2)⁻¹ * Bg)
    (s := U) (hU.mem_nhds hβ) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hAc t ht).comp_continuous (continuous_circleMap c ρ)
        (circleMap_mem_sphere' c ρ)).aestronglyMeasurable)
    (hAc β hβ).circleIntegrable'
    (((hA'c β hβ).comp_continuous (continuous_circleMap c ρ)
      (circleMap_mem_sphere' c ρ)).aestronglyMeasurable)
    (fun w hw t ht => hAb t ht w hw) (circleIntegrable_const _ c ρ)
    (fun w hw t ht => hAd t ht w hw)
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) : (∮ w in C(c, ρ), A t w) = C * f t (y t) := by
    have hyinside : y t ∈ ball c ρ := by
      simp only [mem_ball, dist_eq_norm]
      exact (hysmall t ht).trans_lt (by linarith)
    simpa only [A, C, smul_eq_mul] using (hf t ht).differentiableOn.circleIntegral_sub_inv_smul hyinside
  have hkernel : ContinuousOn (fun w : ℂ => 1 / (w - c) ^ 2) (sphere c |ρ|) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (hne β hβ w hw))
  have hI2 : (∮ w in C(c, ρ), (1 / (w - c) ^ 2) * f β w) = C * deriv (f β) c := by
    simpa only [C, smul_eq_mul] using (hf β hβ).differentiableOn.deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(c, ρ), (w - c)⁻¹ * g β w) = C * g β c := by
    simpa only [C, smul_eq_mul] using (hg β hβ).differentiableOn.circleIntegral_sub_inv_smul (mem_ball_self hρ)
  have hI' : (∮ w in C(c, ρ), A' β w) = C * (g β c + deriv (f β) c * y' β) := by
    have he : A' β = fun w => y' β * ((1 / (w - c) ^ 2) * f β w) + (w - c)⁻¹ * g β w := by
      funext w
      dsimp only [A', c]
      ring
    rw [he, circleIntegral.integral_add]
    · rw [circleIntegral.integral_const_mul, hI2, hIg]
      ring
    · exact (continuousOn_const.mul (hkernel.mul ((hf β hβ).continuousOn.mono hsphere))).circleIntegrable'
    · exact (((continuousOn_id.sub continuousOn_const).inv₀ (hne β hβ)).mul
        ((hg β hβ).continuousOn.mono hsphere)).circleIntegrable'
  have Hd := H.2.const_mul C⁻¹
  rw [hI', ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at Hd
  apply Hd.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

end EHP

end
-- ===== EHP.Deformation.ParameterChainRule =====
section
open Metric Set Filter
open scoped Topology

namespace EHP

theorem parameter_chain_rule (f g : ℂ → ℂ → ℂ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) V)
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) V)
    (hft : ∀ t ∈ U, ∀ z ∈ V, HasDerivAt (fun u => f u z) (g t z) t)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ V, ‖f t z‖ ≤ Bf ∧ ‖g t z‖ ≤ Bg)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y U) (hyV : MapsTo y U V)
    (β : ℂ) (hβ : β ∈ U) :
    HasDerivAt (fun t => f t (y t)) (g β (y β) + deriv (f β) (y β) * deriv y β) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (hyV hβ))
  obtain ⟨s, hs, Bf, Bg, hB⟩ := hbound β hβ
  have hclose : ∀ᶠ t in 𝓝 β, y t ∈ ball (y β) (ρ / 2) :=
    (hy β hβ).continuousAt.tendsto.eventually (ball_mem_nhds _ (by positivity))
  have hdclose : ∀ᶠ t in 𝓝 β, deriv y t ∈ ball (deriv y β) 1 :=
    (hy.deriv β hβ).continuousAt.tendsto.eventually (ball_mem_nhds _ (by norm_num))
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem hs (inter_mem (hU.mem_nhds hβ) (inter_mem hclose hdclose)))
  have hsubU : ball β r ⊆ U := fun t ht => (hrsub ht).2.1
  apply moving_evaluation_hasDerivAt f g y (deriv y) (ball β r) isOpen_ball β
    (mem_ball_self hr) ρ hρ
    (fun t ht => (hf t (hsubU ht)).mono hρV)
    (fun t ht => (hg t (hsubU ht)).mono hρV)
    (fun t ht w hw => hft t (hsubU ht) w (hρV hw))
    (fun t ht => (hy t (hsubU ht)).differentiableAt.hasDerivAt)
    (fun t ht => by
      have H : y t ∈ ball (y β) (ρ / 2) := (hrsub ht).2.2.1
      exact (show ‖y t - y β‖ < ρ / 2 from by simpa only [mem_ball, dist_eq_norm] using H).le)
    (max Bf 0) (max Bg 0) (‖deriv y β‖ + 1)
    (le_max_right _ _) (le_max_right _ _) (by positivity)
    (fun t ht w hw => ((hB t (hrsub ht).1 w (hρV hw)).1).trans (le_max_left _ _))
    (fun t ht w hw => ((hB t (hrsub ht).1 w (hρV hw)).2).trans (le_max_left _ _))
  intro t ht
  have H : ‖deriv y t - deriv y β‖ < 1 := by
    have H : deriv y t ∈ ball (deriv y β) 1 := (hrsub ht).2.2.2
    simpa only [mem_ball, dist_eq_norm] using H
  exact (norm_le_norm_sub_add (deriv y t) (deriv y β)).trans (by linarith)

end EHP

end
-- ===== EHP.Deformation.GeneralSourceBounds =====
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem general_source_velocity_bound (n : ℕ) (hn : 0 < n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (Φ : ℂ → ℂ → ℂ) (U : Set ℂ) (R D : ℝ)
    (hF : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n)
    (hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R))
    (hbound : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ‖Φ t z‖ ≤ D) :
    ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧
        ‖(G.comp (F t) / (F t).derivative).eval (Φ t z)‖ ≤ Bg := by
  intro β hβ
  obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa only [mem_ball, dist_zero_right] using hβ)
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (hcoeff.mono hsub)
  have ha := analytic_targetQuotient_eval n hn G
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × ℂ) (max B D)).exists_bound_of_continuousOn
    (ha.continuousOn.mono (subset_univ _))
  refine ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hβr),
    D, C, ?_⟩
  intro t ht z hz
  have htR := hsub (ball_subset_closedBall ht)
  refine ⟨hbound t htR z hz, ?_⟩
  have hstate : ‖(Polynomial.toFn n (F t), Φ t z)‖ ≤ max B D :=
    norm_prod_le_iff.mpr ⟨(hB t (ball_subset_closedBall ht)).trans (le_max_left _ _),
      (hbound t htR z hz).trans (le_max_right _ _)⟩
  have H := hC (Polynomial.toFn n (F t), Φ t z) (by simpa only [mem_closedBall, dist_zero_right] using hstate)
  simpa only [monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2] using H

end EHP

end
-- ===== EHP.Deformation.AutonomousGroupLaw =====
section
open Metric Set

namespace EHP

/-- The local group law is obtained by uniqueness on the intersection of
two time disks. All initial-point and time-domain restrictions are explicit. -/
theorem autonomous_flow_add (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hV : AnalyticOnNhd ℂ V U) (R : ℝ)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (V (Φ t z)) t)
    (s t z : ℂ) (hs : s ∈ ball (0 : ℂ) R) (ht : t ∈ ball (0 : ℂ) R)
    (hst : t + s ∈ ball (0 : ℂ) R) (hz : z ∈ U) (hsz : Φ s z ∈ U) :
    Φ t (Φ s z) = Φ (t + s) z := by
  let T : Set ℂ := ball (0 : ℂ) R ∩ ball (-s) R
  have hR : 0 < R := lt_of_le_of_lt (dist_nonneg : 0 ≤ dist s 0) hs
  have hT0 : (0 : ℂ) ∈ T := by
    refine ⟨mem_ball_self hR, ?_⟩
    simpa only [mem_ball, dist_eq_norm, zero_sub, neg_neg, sub_zero] using hs
  have hTt : t ∈ T := by
    refine ⟨ht, ?_⟩
    simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using hst
  have hshift (u : ℂ) (hu : u ∈ T) : u + s ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using hu.2
  apply holomorphic_ode_unique V (Φ s z) (hV _ hsz)
    (fun u => Φ u (Φ s z)) (fun u => Φ (u + s) z) T
    (isOpen_ball.inter isOpen_ball)
    ((convex_ball (0 : ℂ) R).inter (convex_ball (-s) R)).isPreconnected
    hT0 (fun u hu => hflow _ hsz u hu.1) _ (h0 _ hsz) (by rw [zero_add]) hTt
  intro u hu
  simpa only [mul_one] using!
    (hflow z hz (u + s) (hshift u hu)).comp u ((hasDerivAt_id u).add_const s)

theorem autonomous_flow_inverse (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hV : AnalyticOnNhd ℂ V U) (R : ℝ)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (V (Φ t z)) t)
    (t z : ℂ) (ht : t ∈ ball (0 : ℂ) R) (hz : z ∈ U) (htz : Φ (-t) z ∈ U) :
    Φ t (Φ (-t) z) = z := by
  have hR : 0 < R := lt_of_le_of_lt (dist_nonneg : 0 ≤ dist t 0) ht
  have hneg : -t ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have H := autonomous_flow_add V Φ U hV R h0 hflow (-t) t z hneg ht
    (by simpa only [add_neg_cancel] using mem_ball_self hR) hz htz
  simpa only [add_neg_cancel, h0 z hz] using H

end EHP

end
-- ===== EHP.Deformation.CompactFlowDomain =====
section
open Metric Set

namespace EHP

/-- A compact set has an open neighborhood with a uniform spatial buffer
inside any prescribed open neighborhood. -/
theorem exists_buffered_neighborhood (K U : Set ℂ) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V L : Set ℂ, ∃ ρ > (0 : ℝ), IsOpen V ∧ K ⊆ V ∧
      IsCompact L ∧ L ⊆ U ∧ ∀ z ∈ V, closedBall z (2 * ρ) ⊆ L := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨thickening (δ / 4) K, cthickening δ K, δ / 4, by positivity,
    isOpen_thickening, self_subset_thickening (by positivity) K, hK.cthickening,
    hsub, ?_⟩
  intro z hz w hw
  obtain ⟨a, ha, hza⟩ := mem_thickening_iff.mp hz
  apply thickening_subset_cthickening δ K
  apply mem_thickening_iff.mpr
  refine ⟨a, ha, ?_⟩
  have hwz : dist w z ≤ 2 * (δ / 4) := mem_closedBall.mp hw
  exact (dist_triangle w z a).trans_lt (by linarith)

theorem buffered_ball_subset (U V L : Set ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hLU : L ⊆ U) (hbuffer : ∀ z ∈ V, closedBall z (2 * ρ) ⊆ L)
    (z x : ℂ) (hz : z ∈ V) (hx : dist x z ≤ ρ) :
    x ∈ L ∧ closedBall x ρ ⊆ U := by
  refine ⟨hbuffer z hz (mem_closedBall.mpr (by linarith)), ?_⟩
  intro w hw
  apply hLU
  apply hbuffer z hz
  apply mem_closedBall.mpr
  exact (dist_triangle w x z).trans (by have H := mem_closedBall.mp hw; linarith)

theorem analytic_derivative_bound_on_buffer (f : ℂ → ℂ) (U : Set ℂ)
    (hf : AnalyticOnNhd ℂ f U) (B ρ : ℝ) (hρ : 0 < ρ)
    (hb : ∀ z ∈ U, ‖f z‖ ≤ B) (x : ℂ) (hball : closedBall x ρ ⊆ U) :
    ‖deriv f x‖ ≤ B / ρ := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
  · refine ⟨(hf.differentiableOn.mono (ball_subset_closedBall.trans hball)), ?_⟩
    exact hf.continuousOn.mono (by simpa only [closure_ball x hρ.ne'] using hball)
  · exact fun z hz => hb z (hball (sphere_subset_closedBall hz))

end EHP

end
-- ===== EHP.Deformation.CompositionJacobian =====
section
open Metric Set Filter
open scoped Topology

namespace EHP

def compensatedSource (Φ χ : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ := Φ t (χ (-t) z)

def compensatedVelocity (Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (Φ χ : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ :=
  Q t (compensatedSource Φ χ t z) - deriv (Φ t) (χ (-t) z) * W (χ (-t) z)

theorem compensatedSource_hasDerivAt (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (R : ℝ)
    (hΦa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U)
    (hQa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Q t) univ)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (Q t (Φ t z)) t)
    (hb : ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧ ‖Q t (Φ t z)‖ ≤ Bg)
    (hχ : ∀ z ∈ V, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => χ u z) (W (χ t z)) t)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (χ t) V U)
    (z β : ℂ) (hz : z ∈ V) (hβ : β ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun t => compensatedSource Φ χ t z)
      (compensatedVelocity Q W Φ χ β z) β := by
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hy (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      HasDerivAt (fun u => χ (-u) z) (-W (χ (-t) z)) t := by
    simpa only [mul_neg_one] using!
      (hχ z hz (-t) (hneg t ht)).comp t ((hasDerivAt_id t).neg)
  have hya : AnalyticOnNhd ℂ (fun t => χ (-t) z) (ball (0 : ℂ) R) :=
    DifferentiableOn.analyticOnNhd
      (fun t ht => (hy t ht).differentiableAt.differentiableWithinAt) isOpen_ball
  have H := parameter_chain_rule Φ (fun t w => Q t (Φ t w))
    (ball (0 : ℂ) R) U isOpen_ball hU hΦa
    (fun t ht => (hQa t ht).comp (hΦa t ht) (mapsTo_univ _ _))
    (fun t ht w hw => hΦ w hw t ht) hb
    (fun t => χ (-t) z) hya (fun t ht => hmap (-t) (hneg t ht) hz) β hβ
  simpa only [compensatedSource, compensatedVelocity, (hy β hβ).deriv,
    mul_neg, ← sub_eq_add_neg] using H

/-- Differentiation in the parameter commutes with the spatial derivative
for the compensated flow. The uniform buffer supplies the required Cauchy
bound; no joint analyticity is assumed. -/
theorem compensatedSource_jacobian (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V) (R ρ B C : ℝ) (hρ : 0 < ρ)
    (hΦa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U)
    (hQa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Q t) univ)
    (hWa : AnalyticOnNhd ℂ W U)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (Q t (Φ t z)) t)
    (hb : ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧ ‖Q t (Φ t z)‖ ≤ Bg)
    (hχ : ∀ z ∈ V, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => χ u z) (W (χ t z)) t)
    (hχa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (χ t) V)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (χ t) V U)
    (hbuffer : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, closedBall (χ t z) ρ ⊆ U)
    (hB : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ‖Φ t z‖ ≤ B)
    (hC : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, ‖W (χ t z)‖ ≤ C)
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : z ∈ V) :
    HasDerivAt (fun t => deriv (compensatedSource Φ χ t) z)
      (deriv (compensatedVelocity Q W Φ χ β) z) β := by
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hf (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      AnalyticOnNhd ℂ (compensatedSource Φ χ t) V :=
    (hΦa t ht).comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))
  have hg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      AnalyticOnNhd ℂ (compensatedVelocity Q W Φ χ t) V := by
    exact ((hQa t ht).comp (hf t ht) (mapsTo_univ _ _)).sub
      (((hΦa t ht).deriv.comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))).mul
        (hWa.comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))))
  apply parameter_derivative_of_spatial_derivative
    (compensatedSource Φ χ) (compensatedVelocity Q W Φ χ)
    (ball (0 : ℂ) R) V isOpen_ball hV hf hg
    (fun t ht w hw => compensatedSource_hasDerivAt Φ χ Q W U V hU R hΦa hQa hΦ hb
      hχ hmap w t hw ht) _ β z hβ hz
  intro t ht
  obtain ⟨s, hs, _, Bg, hBg⟩ := hb t ht
  refine ⟨s ∩ ball (0 : ℂ) R, inter_mem hs (isOpen_ball.mem_nhds ht),
    Bg + (max B 0 / ρ) * max C 0, ?_⟩
  intro u hu w hw
  have hnu := hneg u hu.2
  have hJ := analytic_derivative_bound_on_buffer (Φ u) U (hΦa u hu.2) (max B 0) ρ hρ
    (fun x hx => (hB u hu.2 x hx).trans (le_max_left _ _)) (χ (-u) w)
    (hbuffer (-u) hnu w hw)
  have hW := (hC (-u) hnu w hw).trans (le_max_left C 0)
  calc
    ‖compensatedVelocity Q W Φ χ u w‖ ≤
        ‖Q u (Φ u (χ (-u) w))‖ + ‖deriv (Φ u) (χ (-u) w) * W (χ (-u) w)‖ :=
      norm_sub_le _ _
    _ ≤ Bg + (max B 0 / ρ) * max C 0 := by
      rw [norm_mul]
      exact add_le_add (hBg u hu.1 _ (hmap (-u) hnu hw)).2
        (mul_le_mul hJ hW (norm_nonneg _) (by positivity))

theorem compensatedSource_initial_jacobian (Φ χ : ℂ → ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z) (hχ0 : ∀ z ∈ V, χ 0 z = z)
    (z : ℂ) (hz : z ∈ V) : deriv (compensatedSource Φ χ 0) z = 1 := by
  have he : compensatedSource Φ χ 0 =ᶠ[𝓝 z] id := by
    filter_upwards [hV.mem_nhds hz] with w hw
    simp only [compensatedSource, neg_zero, hχ0 w hw, hΦ0 w (hVU hw), id_eq]
  exact he.deriv_eq.trans (hasDerivAt_id z).deriv

theorem compensatedVelocity_initial (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hVU : V ⊆ U)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z) (hχ0 : ∀ z ∈ V, χ 0 z = z)
    (z : ℂ) (hz : z ∈ V) :
    compensatedVelocity Q W Φ χ 0 z = Q 0 z - W z := by
  have he : Φ 0 =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds (hVU hz)] with w hw
    exact hΦ0 w hw
  have hJ : deriv (Φ 0) z = 1 := he.deriv_eq.trans (hasDerivAt_id z).deriv
  simp only [compensatedVelocity, compensatedSource, neg_zero, hχ0 z hz,
    hΦ0 z (hVU hz), hJ, one_mul]

end EHP

end
-- ===== EHP.Deformation.FixedLevelDeformation =====
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- A polynomial target flow, compensated by its reduced rational source
flow, produces a holomorphic deformation of the original level curve.
The coefficient of the first Jacobian variation is identified explicitly.
All domain, injectivity, and mixed-derivative assertions are proved here. -/
theorem exists_fixed_level_deformation (n : ℕ) (hn : 2 ≤ n)
    (p G N D : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hG : G ≠ 0) (hN : N ≠ 0)
    (hD : ∀ z ∈ lemniscate p, D.eval z ≠ 0)
    (hidentity : ∀ z, D.eval z ≠ 0 →
      p.derivative.eval z * (N.eval z / D.eval z) = G.eval (p.eval z)) :
    ∃ R > (0 : ℝ), ∃ V : Set ℂ, ∃ F : ℂ → ℂ[X], ∃ Ψ : ℂ → ℂ → ℂ,
      IsOpen V ∧ lemniscate p ⊆ V ∧ F 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n ∧ IsCentered (F t)) ∧
      (∀ z ∈ V, Ψ 0 z = z) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Ψ t) V) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Ψ t) V) ∧
      (∀ z ∈ V, AnalyticOnNhd ℂ (fun t => deriv (Ψ t) z) (ball (0 : ℂ) R)) ∧
      (∀ z ∈ V, deriv (Ψ 0) z = 1) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, deriv (Ψ t) z ≠ 0) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, (F t).eval (Ψ t z) = p.eval z) ∧
      (∀ z ∈ V, deriv (fun t => deriv (Ψ t) z) 0 =
        deriv (fun w => (((G.comp p / p.derivative) * D - N).eval w) / D.eval w) z) ∧
      ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R) := by
  have hn0 : 0 < p.natDegree := by omega
  obtain ⟨U, hU, hKU, hDU, B, hB, hUb⟩ :=
    exists_bounded_rational_neighborhood D (lemniscate p) (isCompact_lemniscate p hn0) hD
  have hzB (z : ℂ) (hz : z ∈ U) : ‖z‖ ≤ B :=
    (norm_fst_le (z, (D.eval z)⁻¹)).trans (hUb z hz)
  obtain ⟨A₀, hA₀⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    p.continuous.continuousOn
  let A := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hpU (z : ℂ) (hz : z ∈ U) : ‖p.eval z‖ ≤ A :=
    (hA₀ z (by simpa only [mem_closedBall, dist_zero_right] using hzB z hz)).trans (le_max_left _ _)
  obtain ⟨r₁, hr₁, _, _, BΦ, F, Φ, g, hF0, hF, hdF, hΦ0, hΦ, hΦa,
    hΦi, hΦd, hcomp, _, hΦB, hg0, hg, _⟩ :=
    exists_general_target_deformation n hn p G hp hd hc hG U hU B A hB.le hA hzB hpU
  obtain ⟨r₂, hr₂, M, hM, χ, hχ0, hχ, hχa, hχi, hχd, hχD, hχclose⟩ :=
    exists_regular_rational_flow N D hN U hU hDU B hB.le hUb
  obtain ⟨V, L, ρ, hρ, hV, hKV, hL, hLU, hbuffer⟩ :=
    exists_buffered_neighborhood (lemniscate p) U (isCompact_lemniscate p hn0) hU hKU
  have hVU : V ⊆ U := by
    intro z hz
    exact hLU (hbuffer z hz (mem_closedBall_self (by positivity)))
  let W : ℂ → ℂ := fun z => N.eval z / D.eval z
  have hWa : AnalyticOnNhd ℂ W U := by
    intro z hz
    exact ((AnalyticOnNhd.eval_polynomial N) z (mem_univ _)).div
      ((AnalyticOnNhd.eval_polynomial D) z (mem_univ _)) (hDU z hz)
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (hWa.continuousOn.mono hLU)
  let R := min r₁ (min r₂ (ρ / (M + 1)))
  have hR : 0 < R := lt_min hr₁ (lt_min hr₂ (div_pos hρ (by linarith)))
  have hR1 : R ≤ r₁ := min_le_left _ _
  have hR2 : R ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hRM : R ≤ ρ / (M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hχnear (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ V) :
      dist (χ t z) z ≤ ρ := by
    have htM : ‖t‖ ≤ ρ / (M + 1) :=
      (show ‖t‖ < R from by simpa only [mem_ball, dist_zero_right] using ht).le.trans hRM
    have htρ := (le_div_iff₀ (show 0 < M + 1 by linarith)).mp htM
    rw [dist_eq_norm]
    exact (hχclose z (hVU hz) t (ball_subset_ball hR2 ht)).trans (by nlinarith [norm_nonneg t])
  have hχbuffer (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ V) :
      χ t z ∈ L ∧ closedBall (χ t z) ρ ⊆ U :=
    buffered_ball_subset U V L ρ hρ.le hLU hbuffer z (χ t z) hz (hχnear t ht z hz)
  have hχmap (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : MapsTo (χ t) V U :=
    fun z hz => hLU (hχbuffer t ht z hz).1
  let Q : ℂ → ℂ → ℂ := fun t => (G.comp (F t) / (F t).derivative).eval
  have hFR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) := hF t (ball_subset_ball hR1 ht)
  have hΦaR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) := hΦa t (ball_subset_ball hR1 ht)
  have hχaR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :=
    (hχa t (ball_subset_ball hR2 ht)).mono hVU
  have hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hdF j t (ball_subset_ball hR1 ht)).continuousAt
  have hb := general_source_velocity_bound n (by omega) G F Φ U R BΦ
    (fun t ht => ⟨(hFR t ht).1, (hFR t ht).2.1⟩) hcoeff
    (fun t ht z hz => hΦB z hz t (ball_subset_ball hR1 ht))
  have hJ (t z : ℂ) (ht : t ∈ ball (0 : ℂ) R) (hz : z ∈ V) :=
    compensatedSource_jacobian Φ χ Q W U V hU hV R ρ BΦ C hρ hΦaR
      (fun t _ => AnalyticOnNhd.eval_polynomial _) hWa
      (fun w hw u hu => hΦ w hw u (ball_subset_ball hR1 hu)) hb
      (fun w hw u hu => hχ w (hVU hw) u (ball_subset_ball hR2 hu)) hχaR hχmap
      (fun u hu w hw => (hχbuffer u hu w hw).2)
      (fun u hu w hw => hΦB w hw u (ball_subset_ball hR1 hu))
      (fun u hu w hw => hC _ (hχbuffer u hu w hw).1) t z ht hz
  let Ψ := compensatedSource Φ χ
  have hΨa (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : AnalyticOnNhd ℂ (Ψ t) V :=
    (hΦaR t ht).comp (hχaR (-t) (hneg t ht)) (hχmap (-t) (hneg t ht))
  have hpW (z : ℂ) (hz : z ∈ U) : p.eval z ∈ ball (0 : ℂ) (A + 1) := by
    simpa only [mem_ball, dist_zero_right] using (hpU z hz).trans_lt (lt_add_one A)
  have hproj (z : ℂ) (hz : z ∈ U) (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      p.eval (χ t z) = g t (p.eval z) := by
    apply rational_flow_polynomial_projection p G N D (fun u => χ u z)
      (fun u => g u (p.eval z)) R hR hidentity
      (fun u hu => hχD z hz u (ball_subset_ball hR2 hu))
      (fun u hu => hχ z hz u (ball_subset_ball hR2 hu))
      (fun u hu => hg (p.eval z) (hpW z hz) u (ball_subset_ball hR1 hu))
      (by rw [hχ0 z hz, hg0 _ (hpW z hz)]) t ht
  refine ⟨R, hR, V, F, Ψ, hV, hKV, hF0, hFR, ?_, hΨa, ?_, ?_, ?_, ?_, ?_, ?_, hcoeff⟩
  · intro z hz
    simp only [Ψ, compensatedSource, neg_zero, hχ0 z (hVU hz), hΦ0 z (hVU hz)]
  · intro t ht z hz w hw he
    apply hχi (-t) (ball_subset_ball hR2 (hneg t ht)) (hVU hz) (hVU hw)
    exact hΦi t (ball_subset_ball hR1 ht) (hχmap (-t) (hneg t ht) hz)
      (hχmap (-t) (hneg t ht) hw) he
  · intro z hz
    exact DifferentiableOn.analyticOnNhd
      (fun t ht => (hJ t z ht hz).differentiableAt.differentiableWithinAt) isOpen_ball
  · intro z hz
    exact compensatedSource_initial_jacobian Φ χ U V hU hV hVU hΦ0
      (fun w hw => hχ0 w (hVU hw)) z hz
  · intro t ht z hz
    have hnt := hneg t ht
    have H := ((hΦaR t ht (χ (-t) z) (hχmap (-t) hnt hz)).differentiableAt.hasDerivAt).comp z
      (hχaR (-t) hnt z hz).differentiableAt.hasDerivAt
    change deriv (Φ t ∘ χ (-t)) z ≠ 0
    rw [H.deriv]
    exact mul_ne_zero (hΦd t (ball_subset_ball hR1 ht) _ (hχmap (-t) hnt hz))
      (hχd (-t) (ball_subset_ball hR2 hnt) z (hVU hz))
  · intro t ht z hz
    have hnt := hneg t ht
    change (F t).eval (Φ t (χ (-t) z)) = p.eval z
    rw [hcomp t (ball_subset_ball hR1 ht) _ (hχmap (-t) hnt hz), hproj z (hVU hz) (-t) hnt]
    apply autonomous_flow_inverse G.eval g (ball (0 : ℂ) (A + 1))
      ((AnalyticOnNhd.eval_polynomial G).mono (subset_univ _)) R hg0
      (fun w hw u hu => hg w hw u (ball_subset_ball hR1 hu)) t (p.eval z) ht (hpW z (hVU hz))
    rw [← hproj z (hVU hz) (-t) hnt]
    exact hpW _ (hχmap (-t) hnt hz)
  · intro z hz
    rw [(hJ 0 z (mem_ball_self hR) hz).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hV.mem_nhds hz] with w hw
    rw [compensatedVelocity_initial Φ χ Q W U V hU hVU hΦ0
      (fun a ha => hχ0 a (hVU ha)) w hw]
    dsimp only [Q, W]
    rw [hF0, eval_sub, eval_mul]
    field_simp [hDU w (hVU hw)]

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

/-- A rational function with nonzero Wronskian has strictly positive
derivative energy on every nonconstant polynomial lemniscate. No regularity
of the level is assumed; the finitely many poles and derivative zeros are null. -/
theorem rational_derivative_energy_pos (p A D : ℂ[X])
    (hn : 0 < p.natDegree) (hD : D ≠ 0) (hW : wronskian A D ≠ 0) :
    0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun w => A.eval w / D.eval w) z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  let S : Set ℂ := {z | (wronskian A D).eval z = 0} ∪ {z | D.eval z = 0}
  have hS : S.Finite :=
    (show Set.Finite {z | (wronskian A D).eval z = 0} from
      finite_setOfPred_isRoot hW).union
    (show Set.Finite {z | D.eval z = 0} from finite_setOfPred_isRoot hD)
  letI : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hnull : μH[1] S = 0 := hS.measure_zero _
  let f : ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖deriv (fun w => A.eval w / D.eval w) z‖ ^ 2)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((measurable_deriv _).norm.pow_const 2)
  have hpos (z : ℂ) (hz : z ∉ S) : 0 < f z := by
    have hzD : D.eval z ≠ 0 := fun h => hz (Or.inr h)
    have hzW : (wronskian A D).eval z ≠ 0 := fun h => hz (Or.inl h)
    have hd := ((A.hasDerivAt z).div (D.hasDerivAt z) hzD).deriv
    change deriv (fun w => A.eval w / D.eval w) z =
      (A.derivative.eval z * D.eval z - A.eval z * D.derivative.eval z) / D.eval z ^ 2 at hd
    have hnum : A.derivative.eval z * D.eval z - A.eval z * D.derivative.eval z ≠ 0 := by
      intro H
      apply hzW
      simp only [wronskian, eval_sub, eval_mul]
      rw [sub_eq_zero] at H ⊢
      exact H.symm
    have hdz : deriv (fun w => A.eval w / D.eval w) z ≠ 0 := by
      rw [hd]
      exact div_ne_zero hnum (pow_ne_zero _ hzD)
    exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hdz))
  have hmeasure : 0 < μH[1] (lemniscate p \ S) := by
    rw [measure_sdiff_null hnull]
    exact length_pos p hn
  apply (setLIntegral_pos_iff hf).mpr
  exact hmeasure.trans_le (measure_mono (fun z hz => ⟨(hpos z hz.2).ne', hz.1⟩))

theorem wronskian_ne_zero_of_coprime_denominator_root (A D : ℂ[X])
    (hc : IsCoprime A D) (hD : D ≠ 0) (ζ : ℂ) (hζ : D.eval ζ = 0) :
    wronskian A D ≠ 0 := by
  intro h
  have hd : D.derivative = 0 := (hc.wronskian_eq_zero_iff.mp h).2
  have hconst := eq_C_of_derivative_eq_zero hd
  rw [hconst, eval_C] at hζ
  apply hD
  rw [hconst, hζ, C_0]

end EHP

end
-- ===== EHP.Deformation.EqualityVelocity =====
section
open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

theorem coprime_quotient_velocity_numerator (N D Q : ℂ[X]) (h : IsCoprime N D) :
    IsCoprime (Q * D - N) D := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨-a, a * Q + b, ?_⟩
  calc
    -a * (Q * D - N) + (a * Q + b) * D = a * N + b * D := by ring
    _ = 1 := hab

theorem equality_denominator_at_off_circle_critical (p : ℂ[X]) (S : Finset ℂ)
    (hS : ∀ v ∈ S, ‖v‖ = 1) (N D d : ℂ[X])
    (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (ζ : ℂ) (hζ : IsCriticalPoint p ζ)
    (hoff : ‖p.eval ζ‖ ≠ 1) : D.eval ζ = 0 := by
  have hG : (equalityTarget S).eval (p.eval ζ) ≠ 0 := by
    rw [ne_eq, equalityTarget_eval_zero_iff]
    exact fun h => hoff (hS _ h)
  have hNe := congrArg (fun F : ℂ[X] => F.eval ζ) hN
  simp only [eval_mul, eval_comp] at hNe
  have hd : d.eval ζ ≠ 0 := (mul_ne_zero_iff.mp (hNe ▸ hG)).2
  have hDe := congrArg (fun F : ℂ[X] => F.eval ζ) hD
  change p.derivative.eval ζ = 0 at hζ
  rw [eval_mul, hζ] at hDe
  exact (mul_eq_zero.mp hDe).resolve_right hd

theorem equality_velocity_energy_pos (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Finset ℂ) (hS : ∀ v ∈ S, ‖v‖ = 1) (N D d Q : ℂ[X])
    (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (hc : IsCoprime N D)
    (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun w => (Q * D - N).eval w / D.eval w) z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  have hD0 : D ≠ 0 := left_ne_zero_of_mul
    (hD ▸ (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0))
  apply rational_derivative_energy_pos p (Q * D - N) D hn hD0
  exact wronskian_ne_zero_of_coprime_denominator_root _ D
    (coprime_quotient_velocity_numerator N D Q hc) hD0 ζ
    (equality_denominator_at_off_circle_critical p S hS N D d hN hD ζ hζ hoff)

end EHP

end
-- ===== EHP.Deformation.LengthIncrease =====
section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal

namespace EHP

/-- A positive first Jacobian coefficient forces an actual increase in
polynomial lemniscate length. Only containment of the transported curve
is needed, so no unproved full-fiber assertion enters this implication. -/
theorem exists_length_increase_of_analytic_variation
    (p : ℂ[X]) (hn : 0 < p.natDegree) (F : ℂ → ℂ[X]) (Ψ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hcurve : lemniscate p ⊆ U) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hspatial : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Ψ t) U)
    (hinj : ∀ t ∈ ball (0 : ℂ) R, InjOn (Ψ t) U)
    (hparam : ∀ z ∈ lemniscate p, AnalyticOnNhd ℂ (fun t => deriv (Ψ t) z) (ball (0 : ℂ) R))
    (hinit : ∀ z ∈ lemniscate p, deriv (Ψ 0) z = 1)
    (hne : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ lemniscate p, deriv (Ψ t) z ≠ 0)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (Ψ t) (lemniscate p) (lemniscate (F t)))
    (hpos : 0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ)) :
    ∃ t ∈ sphere (0 : ℂ) r, length p < length (F t) := by
  classical
  let J : lemniscate p → ℂ → ℂ := fun z t => deriv (Ψ t) z
  let μ : Measure (lemniscate p) := (μH[1] : Measure ℂ).comap Subtype.val
  have hs : MeasurableSet (lemniscate p) := (isCompact_lemniscate p hn).measurableSet
  have hmass : μ univ = length p := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (lemniscate p))) from
      comap_subtype_coe_apply hs _ univ]
    simp only [image_univ, Subtype.range_coe, length]
  letI : IsFiniteMeasure μ := ⟨by rw [hmass]; exact length_lt_top p hn⟩
  have henergy : 0 < ∫⁻ z, ENNReal.ofReal (‖deriv (J z) 0‖ ^ 2) ∂μ := by
    rw [show (∫⁻ z, ENNReal.ofReal (‖deriv (J z) 0‖ ^ 2) ∂μ) =
      ∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ) from
      by simpa only [J, μ] using!
        lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
          (fun z : ℂ => ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2))]
    exact hpos
  have H := analytic_jacobian_average_strict μ J R r hr hrR
    (fun z => hparam z z.property)
    (fun t _ => (measurable_deriv (Ψ t)).comp measurable_subtype_coe)
    (fun z => hinit z z.property) (fun z t ht => hne t ht z z.property) henergy
  rw [hmass] at H
  by_contra hno
  push Not at hno
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ sphere (0 : ℂ) r := by
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have htime (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R :=
    closedBall_subset_ball hrR (sphere_subset_closedBall (hcircle θ))
  have hupper (θ : ℝ) : (∫⁻ z, ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ) ≤ length p := by
    let t := circleMap 0 r θ
    have hlength := lemniscate_image_length p hn (Ψ t) (deriv (Ψ t))
      ((hinj t (htime θ)).mono hcurve)
      (fun z hz => (hspatial t (htime θ) z (hcurve hz)).hasStrictDerivAt)
      (hne t (htime θ))
    have hi : (∫⁻ z, ENNReal.ofReal ‖J z t‖ ∂μ) = μH[1] (Ψ t '' lemniscate p) := by
      rw [hlength]
      simpa only [J, μ, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using!
        lintegral_subtype_comap hs (fun z : ℂ => ENNReal.ofReal ‖deriv (Ψ t) z‖)
    rw [hi]
    exact (measure_mono (hmap t (htime θ)).image_subset).trans (hno t (hcircle θ))
  have hle : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ z, ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ) ≤
        length p := by
    calc
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ _θ in Ioc 0 (2 * Real.pi), length p) :=
        by gcongr; exact hupper _
      _ = length p := by
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Ioc, sub_zero]
        rw [mul_left_comm, ENNReal.inv_mul_cancel
          (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top, mul_one]
  exact (not_lt_of_ge hle) H

end EHP

end
-- ===== EHP.Deformation.MaximizerCriticalValues =====
section
open Polynomial Metric Set MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- An off-circle critical value gives a strict increase in the actual
Hausdorff length, among centered monic polynomials of the same degree. -/
theorem exists_longer_centered_near_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p) (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1)
    (s : Set (Fin n → ℂ)) (hs : s ∈ 𝓝 (Polynomial.toFn n p)) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧
      Polynomial.toFn n q ∈ s ∧ length p < length q := by
  have hn0 : 0 < p.natDegree := by omega
  obtain ⟨S, hS⟩ := exists_equality_target p hn0
  have hSunit : ∀ v ∈ S, ‖v‖ = 1 := fun v hv => ((hS v).mp hv).2
  have hScover : ∀ a, IsCriticalPoint p a → ‖p.eval a‖ = 1 → p.eval a ∈ S := by
    intro a ha ha1
    exact (hS _).mpr ⟨⟨a, ha, rfl⟩, ha1⟩
  let G := equalityTarget S
  have hGp : G.comp p ≠ 0 := equalityTarget_comp_ne_zero S p hn0
  have hG : G ≠ 0 := by
    intro he
    exact hGp (by rw [he, zero_comp])
  obtain ⟨N, D, d, hN, hD, hcop, _, _⟩ :=
    exists_reduced_polynomial_fraction (G.comp p) p.derivative (derivative_ne_zero.mpr hn0.ne')
  have hN0 : N ≠ 0 := left_ne_zero_of_mul (hN ▸ hGp)
  obtain ⟨R, hR, V, F, Ψ, hV, hcurve, hF0, hF, hΨ0, hΨa, hΨi, hJ, hJ0, hJne, hcomp, hJ1, hcoeff⟩ :=
    exists_fixed_level_deformation n hn p G N D hp hd hc hG hN0
      (equality_reduced_denominator_on_lemniscate p hn0 S hScover N D d hN hD hcop)
      (equality_reduced_field_identity p S N D d hN hD)
  have hpos : 0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
    have he : (∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
        ∫⁻ z in lemniscate p, ENNReal.ofReal
          (‖deriv (fun w => (((G.comp p / p.derivative) * D - N).eval w) / D.eval w) z‖ ^ 2)
            ∂(μH[1] : Measure ℂ) := by
      apply setLIntegral_congr_fun (isClosed_lemniscate p).measurableSet
      intro z hz
      dsimp only
      rw [hJ1 z (hcurve hz)]
    rw [he]
    exact equality_velocity_energy_pos p hn0 S hSunit N D d (G.comp p / p.derivative)
      hN hD hcop ζ hζ hoff
  have hFs : s ∈ 𝓝 (Polynomial.toFn n (F 0)) := by simpa only [hF0] using hs
  have hnear := (hcoeff.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).eventually hFs
  obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_ball.mem_iff.mp hnear
  let r := min (R / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hδ)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨t, ht, hlong⟩ := exists_length_increase_of_analytic_variation p hn0 F Ψ V hcurve
    R r hr hrR hΨa hΨi
    (fun z hz => hJ z (hcurve hz)) (fun z hz => hJ0 z (hcurve hz))
    (fun t ht z hz => hJne t ht z (hcurve hz)) (by
      intro t ht z hz
      change ‖(F t).eval (Ψ t z)‖ = 1
      rw [hcomp t ht z (hcurve hz)]
      exact hz) hpos
  have htR : t ∈ ball (0 : ℂ) R :=
    closedBall_subset_ball hrR (sphere_subset_closedBall ht)
  exact ⟨F t, (hF t htR).1, (hF t htR).2.1, (hF t htR).2.2,
    hδsub (closedBall_subset_ball hrδ (sphere_subset_closedBall ht)), hlong⟩

theorem exists_longer_centered_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p) (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧ length p < length q := by
  obtain ⟨q, hq, hdq, hcq, _, hlong⟩ := exists_longer_centered_near_of_off_circle_critical
    n hn p hp hd hc ζ hζ hoff univ (univ_mem : univ ∈ 𝓝 (Polynomial.toFn n p))
  exact ⟨q, hq, hdq, hcq, hlong⟩

theorem isCriticalPoint_comp_translate (p : ℂ[X]) (a ζ : ℂ) :
    IsCriticalPoint (p.comp (X + C a)) (ζ - a) ↔ IsCriticalPoint p ζ := by
  simp only [IsCriticalPoint, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]

/-- Centering removes no off-circle critical value and preserves length,
so the strict improvement applies to arbitrary monic polynomials. -/
theorem exists_longer_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ length p < length q := by
  obtain ⟨hpc, hdc, hcc, hlc⟩ := centeredPolynomial_spec p hp (by omega)
  have hζc : IsCriticalPoint (centeredPolynomial p) (ζ - centeringShift p) :=
    (isCriticalPoint_comp_translate p (centeringShift p) ζ).mpr hζ
  have heval : (centeredPolynomial p).eval (ζ - centeringShift p) = p.eval ζ := by
    simp only [centeredPolynomial, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  obtain ⟨q, hq, hdq, _, hlong⟩ := exists_longer_centered_of_off_circle_critical n hn
    (centeredPolynomial p) hpc (hdc.trans hd) hcc (ζ - centeringShift p) hζc (by simpa only [heval] using hoff)
  exact ⟨q, hq, hdq, by simpa only [hlc] using hlong⟩

/-- Every global maximizer has all its finite critical values on the unit
circle. This is a necessary condition; it does not assert existence of a
maximizer or prove that its critical values coincide. -/
theorem critical_values_on_unit_circle_of_maximal
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hmax : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p) :
    ∀ v ∈ criticalValues p, ‖v‖ = 1 := by
  rintro v ⟨ζ, hζ, rfl⟩
  by_contra hoff
  obtain ⟨q, hq, hdq, hlong⟩ := exists_longer_of_off_circle_critical n hn p hp hd ζ hζ hoff
  exact (not_lt_of_ge (hmax q hq hdq)) hlong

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

/-- The Crofton estimate on a disk is uniform in all coefficients and
in all critical-point collisions. The measure is geometric H¹. -/
theorem lemniscate_length_in_closedBall (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    μH[1] (lemniscate p ∩ closedBall a r) ≤
      ENNReal.ofReal (2 * Real.pi * p.natDegree * r) := by
  let S := lemniscate p ∩ closedBall a r
  have hS : MeasurableSet S := (isClosed_lemniscate p).measurableSet.inter
    isClosed_closedBall.measurableSet
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤
      (2 * p.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
    have hsupport := projection_count_support_closedBall S a r θ inter_subset_right
    rw [← setLIntegral_eq_of_support_subset hsupport]
    calc
      (∫⁻ h in Icc (normalProjection θ a - r) (normalProjection θ a + r),
          curveIntersectionCount S θ h) ≤
          ∫⁻ _h in Icc (normalProjection θ a - r) (normalProjection θ a + r),
            (2 * p.natDegree : ℝ≥0∞) := by
        apply lintegral_mono
        intro h
        exact (curveIntersectionCount_mono inter_subset_left θ h).trans
          (lemniscate_intersection_count_le p hp hn θ h)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc]
        congr 2
        ring
  have houter := setLIntegral_mono' (μ := volume) (s := Icc (0 : ℝ) Real.pi)
    measurableSet_Icc (fun θ _ => hinner θ)
  rw [crofton_polynomial_circle_subset p hn S hS inter_subset_left,
    setLIntegral_const, Real.volume_Icc, sub_zero] at houter
  have he : (2 * p.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * r) *
      ENNReal.ofReal Real.pi =
      2 * ENNReal.ofReal (2 * Real.pi * p.natDegree * r) := by
    rw [show (2 * p.natDegree : ℝ≥0∞) = ENNReal.ofReal (2 * (p.natDegree : ℝ)) by simp]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [he] at houter
  have hcancel := mul_le_mul_of_nonneg_left houter
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using hcancel

end EHP

end
-- ===== EHP.RootDiskCover =====
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EHP

theorem norm_eval_eq_root_distance_product (p : ℂ[X]) (hp : p.Monic) (z : ℂ) :
    ‖p.eval z‖ = (p.roots.map (fun a => ‖z - a‖)).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp]
  have he := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map (z - ·))
  simpa only [Multiset.map_map, Function.comp_def, normHom_apply] using he

theorem pow_le_root_distance_product (s : Multiset ℂ) (z : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hs : ∀ a ∈ s, r ≤ ‖z - a‖) :
    r ^ s.card ≤ (s.map (fun a => ‖z - a‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    rw [mul_comm (r ^ s.card) r]
    exact mul_le_mul (hs a (Multiset.mem_cons_self _ _))
      (ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)))
      (pow_nonneg hr _) (norm_nonneg _)

/-- If two zeros are far apart, the entire unit lemniscate lies in
small disks around the zeros. Multiplicities enter the product estimate. -/
theorem lemniscate_root_disk_cover_of_separated_roots
    (p : ℂ[X]) (hp : p.Monic) (r : ℝ) (hr : 0 < r) (a b : ℂ)
    (ha : a ∈ p.roots) (hb : b ∈ p.roots)
    (hab : 2 / r ^ (p.natDegree - 1) < ‖a - b‖) :
    lemniscate p ⊆ ⋃ c ∈ p.roots.toFinset, closedBall c r := by
  classical
  intro z hz
  by_contra hnot
  have hdist (c : ℂ) (hc : c ∈ p.roots) : r < ‖z - c‖ := by
    apply lt_of_not_ge
    intro hd
    apply hnot
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr
      ⟨Multiset.mem_toFinset.mpr hc, by simpa only [mem_closedBall, dist_eq_norm] using hd⟩⟩
  have hpow : 0 < r ^ (p.natDegree - 1) := pow_pos hr _
  have hfar : ∃ c ∈ p.roots, (r ^ (p.natDegree - 1))⁻¹ < ‖z - c‖ := by
    by_contra H
    push Not at H
    have htriangle : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using dist_triangle a z b
    have ha' := H a ha
    have hb' := H b hb
    rw [div_eq_mul_inv] at hab
    linarith
  obtain ⟨c, hc, hfar⟩ := hfar
  have hrest := pow_le_root_distance_product (p.roots.erase c) z r hr.le
    (fun d hd => (hdist d (Multiset.mem_of_mem_erase hd)).le)
  rw [Multiset.card_erase_of_mem hc,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hrest
  have hprod : ‖p.eval z‖ = ‖z - c‖ *
      ((p.roots.erase c).map (fun d => ‖z - d‖)).prod := by
    rw [norm_eval_eq_root_distance_product p hp]
    conv_lhs => rw [← Multiset.cons_erase hc, Multiset.map_cons, Multiset.prod_cons]
  have hlarge : 1 < ‖z - c‖ * r ^ (p.natDegree - 1) := by
    have H := (mul_lt_mul_iff_right₀ hpow).mpr hfar
    simpa only [mul_inv_cancel₀ hpow.ne', mul_comm] using H
  have hle := mul_le_mul_of_nonneg_left hrest (norm_nonneg (z - c))
  have hz' : ‖p.eval z‖ = 1 := hz
  rw [← hprod, hz'] at hle
  exact (not_lt_of_ge hle) hlarge

/-- A finite disk cover gives a global length estimate by the local
Crofton bound. Repeated zeros need not be counted twice in the cover. -/
theorem length_le_of_root_disk_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (r : ℝ) (hr : 0 ≤ r)
    (hcover : lemniscate p ⊆ ⋃ c ∈ p.roots.toFinset, closedBall c r) :
    length p ≤ ENNReal.ofReal (2 * Real.pi * p.natDegree ^ 2 * r) := by
  classical
  have hcover' : lemniscate p ⊆
      ⋃ c ∈ p.roots.toFinset, lemniscate p ∩ closedBall c r := by
    intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hcover hz)
    obtain ⟨hc, hzball⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hz, hzball⟩⟩
  have hcard : p.roots.toFinset.card ≤ p.natDegree := by
    exact (Multiset.toFinset_card_le _).trans (card_roots' p)
  calc
    length p ≤ μH[1] (⋃ c ∈ p.roots.toFinset, lemniscate p ∩ closedBall c r) :=
      measure_mono hcover'
    _ ≤ ∑ c ∈ p.roots.toFinset, μH[1] (lemniscate p ∩ closedBall c r) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ p.roots.toFinset, ENNReal.ofReal (2 * Real.pi * p.natDegree * r) :=
      Finset.sum_le_sum (fun c _ => lemniscate_length_in_closedBall p hp hn c r hr)
    _ ≤ (p.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi * p.natDegree * r) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
    _ = _ := by
      rw [show (p.natDegree : ℝ≥0∞) = ENNReal.ofReal (p.natDegree : ℝ) by simp,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem length_le_of_separated_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (r : ℝ) (hr : 0 < r) (a b : ℂ)
    (ha : a ∈ p.roots) (hb : b ∈ p.roots)
    (hab : 2 / r ^ (p.natDegree - 1) < ‖a - b‖) :
    length p ≤ ENNReal.ofReal (2 * Real.pi * p.natDegree ^ 2 * r) :=
  length_le_of_root_disk_cover p hp hn r hr.le
    (lemniscate_root_disk_cover_of_separated_roots p hp r hr a b ha hb hab)

end EHP

end
-- ===== EHP.LengthCoercivity =====
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EHP

theorem root_norm_le_of_centered_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (D : ℝ)
    (hD : ∀ a ∈ p.roots, ∀ b ∈ p.roots, ‖a - b‖ ≤ D) :
    ∀ a ∈ p.roots, ‖a‖ ≤ D := by
  intro a ha
  have hsum := (isCentered_iff_sum_roots p hp hn).mp hc
  have he : (p.roots.map (fun b => a - b)).sum = (p.natDegree : ℂ) * a := by
    change (p.roots.map (fun b => (fun _ : ℂ => a) b - id b)).sum = _
    rw [Multiset.sum_map_sub]
    simp only [id_eq, Multiset.map_const', Multiset.sum_replicate,
      Multiset.map_id', hsum, sub_zero, nsmul_eq_mul,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have hle := (norm_multiset_sum_le (p.roots.map (fun b => a - b))).trans
    (Multiset.sum_le_card_nsmul _ D (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
      exact hD a ha c hc))
  rw [he] at hle
  simp only [norm_mul, norm_natCast, Multiset.card_map,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, nsmul_eq_mul] at hle
  have hpos : (0 : ℝ) < p.natDegree := by exact_mod_cast hn
  nlinarith

/-- Every positive length superlevel in centered coefficient space is
bounded. This is the compactness-at-infinity part of the existence argument;
upper semicontinuity is a separate obligation. -/
theorem length_superlevel_bounded (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) →
      ENNReal.ofReal δ ≤ length (monicFromCoefficients n a) → ‖a‖ ≤ B := by
  let r := δ / (4 * Real.pi * (n : ℝ) ^ 2)
  let D := 2 / r ^ (n - 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by dsimp [r]; positivity
  have he : 2 * Real.pi * (n : ℝ) ^ 2 * r = δ / 2 := by
    dsimp [r]
    field_simp
    ring
  refine ⟨max D 1 ^ n * n.choose (n / 2), ?_⟩
  intro a hc hlen
  let p := monicFromCoefficients n a
  have hp : p.Monic := monicFromCoefficients_monic n a
  have hd : p.natDegree = n := monicFromCoefficients_natDegree n a
  have hdiam : ∀ z ∈ p.roots, ∀ w ∈ p.roots, ‖z - w‖ ≤ D := by
    intro z hz w hw
    by_contra hnot
    have hlarge : 2 / r ^ (p.natDegree - 1) < ‖z - w‖ := by
      simpa only [hd] using lt_of_not_ge hnot
    have hle := length_le_of_separated_roots p hp (by omega) r hr z w hz hw hlarge
    rw [hd, he] at hle
    have hbad := hlen.trans hle
    have hreal : δ ≤ δ / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbad
    linarith
  have hroots := root_norm_le_of_centered_diameter p hp (by omega) hc D hdiam
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hb := coeff_bdd_of_roots_le (RingHom.id ℂ) hp
    (by simpa only [Polynomial.map_id] using IsAlgClosed.splits p)
    (show p.natDegree ≤ n by omega)
    (by simpa only [Polynomial.map_id] using hroots) j.val
  simpa only [p, Polynomial.map_id, monicFromCoefficients_coeff_low] using hb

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
-- ===== EHP.MaximizerExistence =====
section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace EHP

theorem upperSemicontinuous_length_coefficients (n : ℕ) (hn : 0 < n) :
    UpperSemicontinuous (fun a : Fin n → ℂ => length (monicFromCoefficients n a)) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro y
  apply isSeqClosed_iff_isClosed.mp
  intro a v ha hv
  have H := limsup_length_le_of_coeff_tendsto
    (fun k => monicFromCoefficients n (a k)) (monicFromCoefficients n v)
    (monicFromCoefficients_monic n v) (by rwa [monicFromCoefficients_natDegree])
    (fun k => monicFromCoefficients_monic n (a k))
    (fun k => by simp only [monicFromCoefficients_natDegree])
    (fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hv)
  have hle : ∀ k, y ≤ length (monicFromCoefficients n (a k)) := ha
  exact (le_limsup_of_frequently_le (Eventually.of_forall hle).frequently).trans H

theorem isClosed_centered_coefficients (n : ℕ) (hn : 0 < n) :
    IsClosed {a : Fin n → ℂ | IsCentered (monicFromCoefficients n a)} := by
  have heq : {a : Fin n → ℂ | IsCentered (monicFromCoefficients n a)} =
      {a | a ⟨n - 1, by omega⟩ = 0} := by
    ext a
    exact monicFromCoefficients_centered n hn a
  rw [heq]
  exact isClosed_eq (continuous_apply _) continuous_const

/-- A maximum exists in the full centered coefficient space, without any
assumption on critical values or on regularity of the unit level. -/
theorem exists_centered_length_maximizer (n : ℕ) (hn : 0 < n) :
    ∃ a : Fin n → ℂ, IsCentered (monicFromCoefficients n a) ∧
      ∀ b : Fin n → ℂ, IsCentered (monicFromCoefficients n b) →
        length (monicFromCoefficients n b) ≤ length (monicFromCoefficients n a) := by
  let f : (Fin n → ℂ) → ℝ≥0∞ := fun a => length (monicFromCoefficients n a)
  have hf := upperSemicontinuous_length_coefficients n hn
  let δ := (f 0).toReal
  have hdegree : 0 < (monicFromCoefficients n 0).natDegree := by
    rwa [monicFromCoefficients_natDegree]
  have hfinite : f 0 ≠ ⊤ := (length_lt_top _ hdegree).ne
  have hpos : 0 < δ := ENNReal.toReal_pos (length_pos _ hdegree).ne' hfinite
  have hδ : ENNReal.ofReal δ = f 0 := ENNReal.ofReal_toReal hfinite
  let S : Set (Fin n → ℂ) := {a | IsCentered (monicFromCoefficients n a)} ∩ f ⁻¹' Ici (f 0)
  have hSclosed : IsClosed S :=
    (isClosed_centered_coefficients n hn).inter (hf.isClosed_preimage (f 0))
  obtain ⟨B, hB⟩ := length_superlevel_bounded n hn δ hpos
  have hSbound : S ⊆ closedBall 0 B := by
    intro a ha
    simp only [mem_closedBall, dist_zero_right]
    apply hB a ha.1
    rw [hδ]
    exact ha.2
  have hScompact : IsCompact S := (isCompact_closedBall (0 : Fin n → ℂ) B).of_isClosed_subset
    hSclosed hSbound
  have hzero : (0 : Fin n → ℂ) ∈ S := by
    refine ⟨(monicFromCoefficients_centered n hn 0).mpr rfl, ?_⟩
    change f 0 ≤ f 0
    exact le_rfl
  obtain ⟨a, ha, hmax⟩ := (hf.upperSemicontinuousOn S).exists_isMaxOn ⟨0, hzero⟩ hScompact
  refine ⟨a, ha.1, ?_⟩
  intro b hb
  by_cases hge : f 0 ≤ f b
  · exact hmax ⟨hb, hge⟩
  · exact (le_of_lt (lt_of_not_ge hge)).trans ha.2

/-- Existence of a monic maximizer against every monic polynomial of the
same degree. Translation supplies the reduction to centered coefficients. -/
theorem exists_length_maximizer (n : ℕ) (hn : 0 < n) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p := by
  obtain ⟨a, ha, hmax⟩ := exists_centered_length_maximizer n hn
  refine ⟨monicFromCoefficients n a, monicFromCoefficients_monic n a,
    monicFromCoefficients_natDegree n a, ha, ?_⟩
  intro q hq hdq
  obtain ⟨hcq, hdcq, hccq, hlcq⟩ := centeredPolynomial_spec q hq (by omega)
  have heq := monicFromCoefficients_toFn_of_degree (centeredPolynomial q) n hcq (by omega)
  have H := hmax (Polynomial.toFn n (centeredPolynomial q)) (by simpa only [heq] using hccq)
  simpa only [heq, hlcq] using H

/-- The extremizer reduction is now an existence theorem, rather than a
conditional assertion about hypothetical maximizers. -/
theorem exists_length_maximizer_on_unit_circle (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      (∀ v ∈ criticalValues p, ‖v‖ = 1) ∧
      ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p := by
  obtain ⟨p, hp, hd, hc, hm⟩ := exists_length_maximizer n (by omega)
  exact ⟨p, hp, hd, hc, critical_values_on_unit_circle_of_maximal n hn p hp hd hm, hm⟩

end EHP

end

open Polynomial in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro n hn
  obtain ⟨p, hp, hd, hc, hcv, hm⟩ := EHP.exists_length_maximizer_on_unit_circle n hn
  exact ⟨p, hp, hd, by simpa only [EHP.IsCentered, hd] using hc,
    fun z hz => hcv _ ⟨z, hz, rfl⟩, fun q hq hqd => hm q hq hqd⟩
