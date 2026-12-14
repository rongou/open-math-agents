import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.lean (LTS 8df6f28). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.lean (via LTS Wiki)

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 (the negative part of the boundary deficit has vanishing mean).

This ports Zhang's Lean development `EHP` (arXiv:2611.12830, written for Lean 4.35.0) to Lean 4.33.1
and the pinned Mathlib. Only the declarations in the dependency closure of the cited theorems are
kept, in the import order of `EHP`, with comments removed. The proof is Zhang's
`tendsto_negative_boundary_mass` and `tendsto_negative_boundary_average`, with the support of the
negative part (Zhang `exists_exceptional_direction_support`) taken from the premise: the negative
part is at most C (1 - r^2)^(-1/n) by the uniform length bound (`exists_uniform_real_length_bound`,
from `exists_length_maximizer`), and it vanishes outside arcs of total length O(1 - r^2), so its
integral is O((1 - r^2)^(1 - 1/n)) (`tendsto_lintegral_shrinking_pole_support`).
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
theorem isClosed_lemniscate (p : ℂ[X]) : IsClosed (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact Metric.isClosed_sphere.preimage p.continuous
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
theorem inverse_length_compact (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ Set.univ)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K Set.univ MeasurableSet.univ,
    Set.univ_inter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
theorem length_eq_inverseSpeed_circle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ w in sphere (0 : ℂ) 1, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  unfold length
  rw [lemniscate_eq_preimage_sphere]
  exact inverse_length_compact p hn _ (isCompact_sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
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
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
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
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_sub (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z - w) = normalProjection θ z - normalProjection θ w := by
  simp [normalProjection, mul_sub, Complex.sub_im]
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
open Polynomial Filter
open scoped Topology
namespace EHP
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
theorem crofton_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (lemniscate p) θ h) = 2 * length p := by
  exact crofton_polynomial_circle_subset p hn (lemniscate p)
    (isClosed_lemniscate p).measurableSet (Subset.refl _)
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
open Polynomial Metric Set Filter Complex
open scoped Topology
namespace EHP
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
open scoped ENNReal NNReal ComplexConjugate BigOperators
namespace EHP
theorem unitCircle_closedBall_length_le (v : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (sphere (0 : ℂ) 1 ∩ closedBall v R) ≤ ENNReal.ofReal (2 * Real.pi * R) := by
  have he : lemniscate (X : ℂ[X]) = sphere (0 : ℂ) 1 := by
    ext z; simp only [mem_lemniscate, eval_X, mem_sphere, dist_zero_right]
  simpa only [he, natDegree_X, Nat.cast_one, mul_one] using
    lemniscate_length_in_closedBall (X : ℂ[X]) monic_X (by simp) v R hR
def poleDirectionNeighborhoods (S : Finset ℂ) (R : ℝ) : Set ℂ :=
  ⋃ v ∈ S, sphere (0 : ℂ) 1 ∩ closedBall (conj v) R
theorem measurableSet_poleDirectionNeighborhoods (S : Finset ℂ) (R : ℝ) :
    MeasurableSet (poleDirectionNeighborhoods S R) := by
  classical
  exact S.finite_toSet.measurableSet_biUnion (fun _ _ =>
    isClosed_sphere.measurableSet.inter isClosed_closedBall.measurableSet)
theorem poleDirectionNeighborhoods_length_le (S : Finset ℂ) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (poleDirectionNeighborhoods S R) ≤
      ENNReal.ofReal (2 * Real.pi * S.card * R) := by
  calc
    _ ≤ ∑ v ∈ S, μH[1] (sphere (0 : ℂ) 1 ∩ closedBall (conj v) R) :=
      measure_biUnion_finset_le S _
    _ ≤ ∑ _v ∈ S, ENNReal.ofReal (2 * Real.pi * R) :=
      Finset.sum_le_sum (fun v _ => unitCircle_closedBall_length_le (conj v) R hR)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [show (S.card : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) by simp,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
end EHP
end
section
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate
namespace EHP
theorem lintegral_unitCircle_le_of_pole_support (S : Finset ℂ) (R B : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (f : ℂ → ℝ≥0∞)
    (hbound : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≤ ENNReal.ofReal B)
    (hsupport : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S R) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, f ξ ∂(μH[1] : Measure ℂ) ≤
      ENNReal.ofReal (B * (2 * Real.pi * S.card * R)) := by
  classical
  let E := poleDirectionNeighborhoods S R
  have hE : MeasurableSet E := measurableSet_poleDirectionNeighborhoods S R
  calc
    _ ≤ ∫⁻ ξ in sphere (0 : ℂ) 1, E.indicator (fun _ => ENNReal.ofReal B) ξ
        ∂(μH[1] : Measure ℂ) := by
      apply setLIntegral_mono' isClosed_sphere.measurableSet
      intro ξ hξ
      by_cases he : ξ ∈ E
      · rw [indicator_of_mem he]
        exact hbound ξ hξ
      · have hz : f ξ = 0 := by by_contra hz; exact he (hsupport ξ hξ hz)
        rw [hz]
        exact zero_le
    _ ≤ ∫⁻ ξ, E.indicator (fun _ => ENNReal.ofReal B) ξ ∂(μH[1] : Measure ℂ) :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal B * μH[1] E := by rw [lintegral_indicator hE, setLIntegral_const]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 * Real.pi * S.card * R) :=
      mul_le_mul_of_nonneg_left (poleDirectionNeighborhoods_length_le S R hR) zero_le
    _ = _ := (ENNReal.ofReal_mul hB).symm
theorem lintegral_unitCircle_le_shrinking_support (S : Finset ℂ) (R C x t : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (ht : 0 < t) (f : ℂ → ℝ≥0∞)
    (hbound : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≤ ENNReal.ofReal (C * t ^ (-x)))
    (hsupport : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S (R * t)) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, f ξ ∂(μH[1] : Measure ℂ) ≤
      ENNReal.ofReal ((2 * Real.pi * S.card * R * C) * t ^ (1 - x)) := by
  have H := lintegral_unitCircle_le_of_pole_support S (R * t) (C * t ^ (-x))
    (mul_nonneg hR ht.le) (mul_nonneg hC (Real.rpow_nonneg ht.le _)) f hbound hsupport
  have he : C * t ^ (-x) * (2 * Real.pi * S.card * (R * t)) =
      (2 * Real.pi * S.card * R * C) * t ^ (1 - x) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
    ring
  rwa [he] at H
theorem tendsto_lintegral_shrinking_pole_support (S : Finset ℂ) (R C x : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hx : x < 1) (f : ℝ → ℂ → ℝ≥0∞)
    (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ξ ∈ sphere (0 : ℂ) 1,
      f r ξ ≤ ENNReal.ofReal (C * (1 - r ^ 2) ^ (-x)))
    (hsupport : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ξ ∈ sphere (0 : ℂ) 1,
      f r ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S (R * (1 - r ^ 2))) :
    Tendsto (fun r => ∫⁻ ξ in sphere (0 : ℂ) 1, f r ξ ∂(μH[1] : Measure ℂ))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : Tendsto (fun r : ℝ => 1 - r ^ 2) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
    simpa only [one_pow, sub_self] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hid.pow 2))
  have hpow := hbase.rpow_const_nhds_zero (by linarith : 0 < 1 - x)
  have hzero : Tendsto (fun r : ℝ =>
      ENNReal.ofReal ((2 * Real.pi * S.card * R * C) * (1 - r ^ 2) ^ (1 - x)))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] using!
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (show Tendsto (fun r : ℝ => (2 * Real.pi * S.card * R * C) * (1 - r ^ 2) ^ (1 - x))
          (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) from by simpa using hpow.const_mul _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · exact Eventually.of_forall (fun _ => zero_le)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact lintegral_unitCircle_le_shrinking_support S R C x (1 - r ^ 2) hR hC
      (by nlinarith [hr.1, hr.2]) (f r) (hbound r hr) (hsupport r hr)
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate
namespace EHP
theorem exists_uniform_real_length_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → (length p).toReal ≤ C := by
  obtain ⟨q, hq, hdeg, _, hmax⟩ := exists_length_maximizer n hn
  refine ⟨(length q).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro p hp hd
  exact ENNReal.toReal_mono (length_lt_top q (by omega)).ne (hmax p hp hd)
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
open scoped Topology in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n hn F hF hder hu N hN R hR hsup
  classical
  have hF' : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ EHP.IsCentered (F β) :=
    fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1, by
      simpa only [EHP.IsCentered, (hF β hβ).2.1] using (hF β hβ).2.2⟩
  have hNe : N = EHP.normalizedLengthDeficit n F := by
    funext r ξ
    rw [hN]
    rfl
  subst hNe
  obtain ⟨Cc, hC, hbound⟩ := EHP.exists_uniform_real_length_bound n (by omega)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hfin := EHP.criticalValues_finite (F 0) (by rw [(hF 0 h0).2.1]; omega)
  let S := hfin.toFinset
  let q (r : ℝ) (ξ : ℂ) := EHP.circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
    (EHP.circleNormalizationScale n ((r : ℂ) * ξ))
  have hspec (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) :
      (q r ξ).Monic ∧ (q r ξ).natDegree = n := by
    have hu' : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
    have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1, hu', mul_one] using hr.2
    have H := EHP.normalized_mobius_flow_spec n hn F hF' (fun j β hβ => hder j β hβ)
      (fun ζ h => hu ζ h) _ hβ
    exact ⟨H.1, H.2.1⟩
  have Hs : Tendsto (fun r : ℝ => ∫⁻ ξ in sphere (0 : ℂ) 1,
      ENNReal.ofReal (-EHP.normalizedLengthDeficit n F r ξ) ∂(μH[1] : Measure ℂ))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
    apply EHP.tendsto_lintegral_shrinking_pole_support S R Cc ((n : ℝ)⁻¹) hR hC
      (by have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
          exact inv_lt_one_of_one_lt₀ hnreal)
    · intro r hr ξ hξ
      apply ENNReal.ofReal_le_ofReal
      have hb := hbound (q r ξ) (hspec r hr ξ hξ).1 (hspec r hr ξ hξ).2
      have ht : 0 ≤ (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) :=
        Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _
      have hm := ENNReal.toReal_nonneg (a := EHP.length (EHP.model n))
      unfold EHP.normalizedLengthDeficit
      change -((1 - r ^ 2) ^ (-(n : ℝ)⁻¹) * ((EHP.length (EHP.model n)).toReal -
        (EHP.length (q r ξ)).toReal)) ≤ Cc * (1 - r ^ 2) ^ (-(n : ℝ)⁻¹)
      nlinarith [mul_le_mul_of_nonneg_left hb ht, mul_nonneg ht hm]
    · intro r hr ξ hξ hne
      have hpos := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
      have hneg : EHP.normalizedLengthDeficit n F r ξ < 0 := by linarith
      obtain ⟨x, hx, hdist⟩ := hsup r hr.1.le hr.2 ξ
        (by simpa only [mem_sphere, dist_zero_right] using hξ) hneg
      have hv : (F 0).eval x ∈ EHP.criticalValues (F 0) := ⟨x, hx, rfl⟩
      exact mem_iUnion.mpr ⟨(F 0).eval x, mem_iUnion.mpr ⟨hfin.mem_toFinset.mpr hv, ⟨hξ, hdist⟩⟩⟩
  have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have H' := ENNReal.Tendsto.const_mul Hs (Or.inr (ENNReal.inv_ne_top.mpr hpi))
  rw [mul_zero] at H'
  refine H'.congr (fun r => ?_)
  rw [lintegral_smul_measure, smul_eq_mul]
