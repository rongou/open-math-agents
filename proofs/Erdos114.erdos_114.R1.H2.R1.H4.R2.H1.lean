import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2
import Mathlib

/-!
# Erdős 114, reduction `R1.H2.R1.H4.R2`, hypothesis `H1`: the cubic case

A monic complex cubic whose critical values lie on the unit circle and take at least
two distinct values has a strictly shorter lemniscate than `z ^ 3 - 1` (Dahlke's cubic case).

The proof ports the needed part of Zhang's `EHP` Lean development
(`zhang-verification/lean/EHP`, written for Lean 4.35.0) to Lean 4.33.1 / the pinned Mathlib.
Only the declarations in the dependency closure of `EHP.cubic_unit_distinct_strict`
are kept. The chain is:

* `length_eq_real_circle_parameter_integral`: the Hausdorff length of a lemniscate equals a
  real-line integral of the inverse speed over a Möbius parametrisation of the unit circle;
* `cubic_normal_length_le_two_integrals`: for the normal form `z^3 - 3ζ^2 z + b`, the three
  inverse branches give an upper bound by two explicit one-variable integrals;
* `cubic_model_length_real_integral`, `cubic_two_integrals_strict`: the model length and the
  scalar comparison that makes the bound strict;
* `cubic_unit_normalization`: rotation and translation to the normal form.

`cubic_unit_two_values_strict` assembles these for the hypothesis of `H1`.
-/

-- ported from EHP.Definitions
noncomputable section

open Polynomial

open scoped MeasureTheory ENNReal

namespace OMAH4R2H1.EHP

def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

def model (n : ℕ) : ℂ[X] := X ^ n - 1

def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

section UnitCircle
open MeasureTheory
open scoped NNReal

theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0:ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t:ℂ) * Complex.I)
  have hsub : Metric.sphere (0:ℂ) 1 ⊆ f '' Set.Icc (-Real.pi) Real.pi := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1] at h
    simpa [f] using h
  have hderiv : ∀ t : ℝ, HasDerivAt f (Complex.I * f t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t:ℂ) * Complex.I) (1 * Complex.I) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
    exact h1.cexp.congr_deriv (by simp only [f]; ring)
  have hlip : LipschitzWith 1 f := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hderiv t).differentiableAt)
    intro t
    rw [(hderiv t).deriv]
    have : ‖Complex.I * f t‖ = 1 := by
      simp [f, Complex.norm_exp_ofReal_mul_I]
    rw [← NNReal.coe_le_coe, coe_nnnorm, this]; simp
  calc μH[1] (Metric.sphere (0:ℂ) 1) ≤ μH[1] (f '' Set.Icc (-Real.pi) Real.pi) := measure_mono hsub
    _ ≤ (1:ℝ≥0∞) ^ (1:ℝ) * μH[1] (Set.Icc (-Real.pi) Real.pi) := by
        simpa using (hlip.lipschitzOnWith (s := Set.Icc (-Real.pi) Real.pi)).hausdorffMeasure_image_le
          (d := 1) zero_le_one
    _ = ENNReal.ofReal (2 * Real.pi) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.one_rpow, one_mul]; congr 1; ring

end UnitCircle

end OMAH4R2H1.EHP

end

-- ported from EHP.Symmetries
noncomputable section

open Polynomial

open scoped MeasureTheory

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.Normalization
noncomputable section

open Polynomial

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.CriticalValues
noncomputable section

open Polynomial

namespace OMAH4R2H1.EHP

def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}

end OMAH4R2H1.EHP

end

-- ported from EHP.AffinePolynomial
noncomputable section

open Polynomial

namespace OMAH4R2H1.EHP

def affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)

theorem affineNormalizedPolynomial_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).eval z =
      (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, eval_comp]

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicNormalForm
noncomputable section

open Polynomial Complex Set

namespace OMAH4R2H1.EHP

def cubicNormalPolynomial (ζ b : ℂ) : ℂ[X] :=
  X^3-C (3*ζ^2)*X+C b

theorem cubicNormalPolynomial_normalization (ζ b : ℂ) :
    (cubicNormalPolynomial ζ b).Monic ∧
    (cubicNormalPolynomial ζ b).natDegree=3 ∧
    IsCentered (cubicNormalPolynomial ζ b) := by
  have hlow : (C (-(3*ζ^2))*X+C b : ℂ[X]).degree<3 := by
    apply (degree_add_le _ _).trans_lt
    exact max_lt_iff.mpr ⟨(degree_C_mul_X_le _).trans_lt (by norm_num),
      degree_C_le.trans_lt (by norm_num)⟩
  have he : cubicNormalPolynomial ζ b=X^3+(C (-(3*ζ^2))*X+C b) := by
    simp only [cubicNormalPolynomial,map_neg]
    ring
  have hd : (cubicNormalPolynomial ζ b).natDegree=3 := by
    rw [he,natDegree_add_eq_left_of_degree_lt (by simpa using hlow),natDegree_X_pow]
  refine ⟨?_,hd,?_⟩
  · rw [he]
    exact (monic_X_pow 3).add_of_left (by simpa using hlow)
  · unfold IsCentered
    rw [hd]
    simp only [cubicNormalPolynomial,coeff_add,coeff_sub,
      coeff_X_pow,coeff_C_mul_X,coeff_C]
    norm_num

theorem centered_cubic_expansion (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=3) (hc : IsCentered p) :
    p=X^3+C (p.coeff 1)*X+C (p.coeff 0) := by
  have h3 : p.coeff 3=1 := by simpa only [hd] using hp.coeff_natDegree
  have h2 : p.coeff 2=0 := by simpa only [IsCentered,hd] using hc
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree<4 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
    pow_one,h3,h2,map_one,map_zero,one_mul,zero_mul,add_zero]
  ring

theorem centered_cubic_normal_form (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=3) (hc : IsCentered p) :
    ∃ ζ : ℂ, p=cubicNormalPolynomial ζ (p.coeff 0) := by
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-p.coeff 1/3) (by norm_num : 0<(2:ℕ))
  refine ⟨ζ,?_⟩
  rw [cubicNormalPolynomial,hζ]
  conv_lhs => rw [centered_cubic_expansion p hp hd hc]
  apply Polynomial.funext
  intro z
  simp only [eval_sub,eval_add,eval_C,eval_mul,eval_X,eval_pow]
  ring

theorem cubicNormalPolynomial_eval (ζ b z : ℂ) :
    (cubicNormalPolynomial ζ b).eval z=z^3-3*ζ^2*z+b := by
  simp [cubicNormalPolynomial]

theorem cubicNormalPolynomial_derivative (ζ b : ℂ) :
    (cubicNormalPolynomial ζ b).derivative=C 3*(X-C ζ)*(X+C ζ) := by
  simp only [cubicNormalPolynomial,derivative_add,derivative_sub,derivative_C_mul,
    derivative_X_pow,derivative_X,derivative_C,mul_one,add_zero]
  norm_num
  apply Polynomial.funext
  intro z
  simp
  ring

theorem cubicNormalPolynomial_critical_points (ζ b z : ℂ) :
    IsCriticalPoint (cubicNormalPolynomial ζ b) z ↔ z=ζ ∨ z= -ζ := by
  rw [IsCriticalPoint,cubicNormalPolynomial_derivative]
  simp only [eval_mul,eval_C,eval_sub,eval_add,eval_X,mul_eq_zero,
    OfNat.ofNat_ne_zero,false_or,sub_eq_zero,add_eq_zero_iff_eq_neg]

theorem cubicNormalPolynomial_critical_values (ζ b : ℂ) :
    criticalValues (cubicNormalPolynomial ζ b)={b-2*ζ^3,b+2*ζ^3} := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases (cubicNormalPolynomial_critical_points ζ b z).mp hz with rfl | rfl
    · simp only [cubicNormalPolynomial_eval,Set.mem_insert_iff,Set.mem_singleton_iff]
      left
      ring
    · simp only [cubicNormalPolynomial_eval,Set.mem_insert_iff,Set.mem_singleton_iff]
      right
      ring
  · intro hv
    rcases (show v=b-2*ζ^3 ∨ v=b+2*ζ^3 from hv) with rfl | rfl
    · refine ⟨ζ,(cubicNormalPolynomial_critical_points ζ b ζ).mpr (Or.inl rfl),?_⟩
      change (cubicNormalPolynomial ζ b).eval ζ=b-2*ζ^3
      rw [cubicNormalPolynomial_eval]
      ring
    · refine ⟨-ζ,(cubicNormalPolynomial_critical_points ζ b (-ζ)).mpr (Or.inr rfl),?_⟩
      change (cubicNormalPolynomial ζ b).eval (-ζ)=b+2*ζ^3
      rw [cubicNormalPolynomial_eval]
      ring

theorem cubic_joukowski_identity (ζ b u : ℂ) (hu : u≠0) :
    (cubicNormalPolynomial ζ b).eval (ζ*(u+u⁻¹)) =
      b+ζ^3*(u^3+u⁻¹^3) := by
  rw [cubicNormalPolynomial_eval]
  field_simp
  ring

theorem cubic_unit_critical_relations (ζ b : ℂ)
    (hm : ‖b-2*ζ^3‖=1) (hp : ‖b+2*ζ^3‖=1) :
    ‖b‖^2+‖2*ζ^3‖^2=1 ∧ (b*star (2*ζ^3)).re=0 := by
  let d := 2*ζ^3
  have hm' := congrArg (fun x : ℝ => x^2) hm
  have hp' := congrArg (fun x : ℝ => x^2) hp
  change ‖b-d‖^2=1^2 at hm'
  change ‖b+d‖^2=1^2 at hp'
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,add_re,add_im,
    one_pow] at hm' hp'
  constructor
  · change ‖b‖^2+‖d‖^2=1
    simp only [Complex.sq_norm,Complex.normSq_apply]
    nlinarith
  · change (b*star d).re=0
    simp only [mul_re,Complex.star_def,conj_re,conj_im]
    nlinarith

end OMAH4R2H1.EHP

end

-- ported from EHP.RegularFibers
noncomputable section

open Polynomial

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.BasicGeometry
noncomputable section

open Polynomial MeasureTheory

open scoped ENNReal

namespace OMAH4R2H1.EHP

theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]

theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)

end OMAH4R2H1.EHP

end

-- ported from EHP.RegularLength
noncomputable section

open Polynomial MeasureTheory Filter

open scoped ENNReal Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.RegularCovering
noncomputable section

open Polynomial Topology Filter

open scoped Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.LocalPower
noncomputable section

open Polynomial

namespace OMAH4R2H1.EHP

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
    refine ((hlinear.mul_const b).mul hroot).congr_deriv ?_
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

end OMAH4R2H1.EHP

end

-- ported from EHP.PowerCurves
noncomputable section

open Polynomial MeasureTheory Filter

open scoped ENNReal Topology

namespace OMAH4R2H1.EHP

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
    rw [show (X ^ m + 1 : ℂ[X]) = X ^ m + C 1 by simp, natDegree_X_pow_add_C]; exact hm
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

end OMAH4R2H1.EHP

end

-- ported from EHP.LengthFiniteness
noncomputable section

open Polynomial MeasureTheory Filter

open scoped ENNReal Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.HausdorffDistortion
noncomputable section

open Polynomial MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.ImageLengthMeasure
noncomputable section

open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.ConformalLength
noncomputable section

open Polynomial MeasureTheory Filter Metric

open scoped ENNReal NNReal Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.InverseLength
noncomputable section

open Polynomial MeasureTheory Topology Filter

open scoped ENNReal NNReal Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.InverseLengthGlobal
noncomputable section

open Polynomial MeasureTheory Topology Filter Metric

open scoped ENNReal NNReal Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicFibers
noncomputable section

open Polynomial Complex Set

open scoped ENNReal NNReal BigOperators

namespace OMAH4R2H1.EHP

theorem cubic_joukowski_injective (u v U : ℂ) (hu : u≠0) (hv : v≠0)
    (hu3 : u^3=U) (hv3 : v^3=U) (hU : U^2≠1)
    (he : u+u⁻¹=v+v⁻¹) : u=v := by
  have hfactor : (u-v)*(u*v-1)=0 := by
    field_simp at he
    linear_combination he
  rcases mul_eq_zero.mp hfactor with hh|hh
  · exact sub_eq_zero.mp hh
  · have hprod := sub_eq_zero.mp hh
    apply False.elim
    apply hU
    calc
      U^2=u^3*v^3 := by rw [hu3,hv3]; ring
      _=(u*v)^3 := (mul_pow _ _ _).symm
      _=1 := by rw [hprod]; norm_num

theorem cubic_joukowski_target_regular (ζ b u : ℂ) (hζ : ζ≠0) (hu : u≠0)
    (hu6 : u^6≠1) :
    b+ζ^3*(u^3+u⁻¹^3) ∉ criticalValues (cubicNormalPolynomial ζ b) := by
  rw [cubicNormalPolynomial_critical_values]
  simp only [mem_insert_iff,mem_singleton_iff,not_or]
  have hu3 : u^3≠0 := pow_ne_zero _ hu
  have hn (e : ℂ) (he : e^2=1)
      (h : b+ζ^3*(u^3+u⁻¹^3)=b+2*ζ^3*e) : False := by
    have hh : u^3+u⁻¹^3=2*e := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hζ)
      linear_combination h
    have hf : (u^3-e)^2=0 := by
      rw [inv_pow] at hh
      have hh' := (div_eq_iff hu3).mp (show 1/u^3=2*e-u^3 by
        rw [one_div]; linear_combination hh)
      linear_combination hh'+he
    have huE : u^3=e := sub_eq_zero.mp (sq_eq_zero_iff.mp hf)
    apply hu6
    calc u^6=(u^3)^2 := by ring
         _=1 := by rw [huE,he]
  constructor
  · intro h
    apply hn (-1) (by norm_num)
    linear_combination h
  · intro h
    apply hn 1 (by norm_num)
    simpa only [mul_one] using h

theorem cubic_joukowski_fiber_bijective (ζ b u ω : ℂ)
    (hζ : ζ≠0) (hu : u≠0) (hu6 : u^6≠1) (hω : IsPrimitiveRoot ω 3) :
    ∃ e : Fin 3 ≃ ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}),
      ∀ j, (e j).1=ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹) := by
  classical
  have hω0 : ω≠0 := hω.isUnit (by norm_num) |>.ne_zero
  have hj0 (j : Fin 3) : u*ω^(j:ℕ)≠0 := mul_ne_zero hu (pow_ne_zero _ hω0)
  have hj3 (j : Fin 3) : (u*ω^(j:ℕ))^3=u^3 := by
    rw [mul_pow,←pow_mul,pow_mul',hω.pow_eq_one,one_pow,mul_one]
  let f : Fin 3 → ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}) := fun j =>
    ⟨ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹),by
      change (cubicNormalPolynomial ζ b).eval _=_
      rw [cubic_joukowski_identity _ _ _ (hj0 j),inv_pow,hj3,←inv_pow]⟩
  have hf : Function.Injective f := by
    intro j k h
    have hh := congrArg Subtype.val h
    change ζ*(_+_)=ζ*(_+_) at hh
    have hsum := mul_left_cancel₀ hζ hh
    have hr := cubic_joukowski_injective (u*ω^(j:ℕ)) (u*ω^(k:ℕ)) (u^3)
      (hj0 j) (hj0 k) (hj3 j) (hj3 k) (by simpa only [←pow_mul] using hu6) hsum
    exact Fin.ext (hω.pow_inj j.isLt k.isLt (mul_left_cancel₀ hu hr))
  have hn : 0<(cubicNormalPolynomial ζ b).natDegree := by
    rw [(cubicNormalPolynomial_normalization ζ b).2.1]; norm_num
  let : Fintype ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}) := (fiber_finite _ hn _).fintype
  have hcard : Fintype.card (Fin 3)=Fintype.card
      ((cubicNormalPolynomial ζ b).eval ⁻¹' {b+ζ^3*(u^3+u⁻¹^3)}) := by
    rw [Fintype.card_fin,Set.fintypeCard_eq_ncard]
    change 3= {z : ℂ | (cubicNormalPolynomial ζ b).eval z=
      b+ζ^3*(u^3+u⁻¹^3)}.ncard
    rw [regular_fiber_ncard _ hn _ (cubic_joukowski_target_regular ζ b u hζ hu hu6),
      (cubicNormalPolynomial_normalization ζ b).2.1]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩),
    fun _ => rfl⟩

theorem cubic_joukowski_derivative_product (ζ b u : ℂ) (hu : u≠0) :
    (cubicNormalPolynomial ζ b).derivative.eval (ζ*(u+u⁻¹))*(u-u⁻¹)=
      3*ζ^2*(u^3-u⁻¹^3) := by
  rw [cubicNormalPolynomial_derivative]
  simp only [eval_mul,eval_C,eval_sub,eval_add,eval_X]
  field_simp
  ring

theorem cubic_resolvent_difference_ne_zero (u : ℂ) (hu : u≠0) (hu6 : u^6≠1) :
    u^3-u⁻¹^3≠0 := by
  intro h
  have hh := sub_eq_zero.mp h
  rw [inv_pow] at hh
  have hh' : u^3*u^3=1 := by
    calc u^3*u^3=u^3*(u^3)⁻¹ := congrArg (fun x : ℂ => u^3*x) hh
         _=1 := mul_inv_cancel₀ (pow_ne_zero 3 hu)
  apply hu6
  convert hh' using 1 <;> ring

theorem cubic_joukowski_inverse_speed (ζ b u ω : ℂ)
    (hζ : ζ≠0) (hu : u≠0) (hu6 : u^6≠1) (hω : IsPrimitiveRoot ω 3) :
    inverseSpeed (cubicNormalPolynomial ζ b) (b+ζ^3*(u^3+u⁻¹^3)) =
      ENNReal.ofReal ((∑ j : Fin 3, ‖u*ω^(j:ℕ)-(u*ω^(j:ℕ))⁻¹‖)/
        (3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
  classical
  obtain ⟨e,he⟩ := cubic_joukowski_fiber_bijective ζ b u ω hζ hu hu6 hω
  have hω0 : ω≠0 := hω.isUnit (by norm_num) |>.ne_zero
  have hden : 0<3*‖ζ‖^2*‖u^3-u⁻¹^3‖ :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hζ)))
      (norm_pos_iff.mpr (cubic_resolvent_difference_ne_zero u hu hu6))
  have hterm (j : Fin 3) :
      (‖(cubicNormalPolynomial ζ b).derivative.eval
        (ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹))‖₊ : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (‖u*ω^(j:ℕ)-(u*ω^(j:ℕ))⁻¹‖/
        (3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
    let s := u*ω^(j:ℕ)
    have hs0 : s≠0 := mul_ne_zero hu (pow_ne_zero _ hω0)
    have hs3 : s^3=u^3 := by
      dsimp only [s]
      rw [mul_pow,←pow_mul,pow_mul',hω.pow_eq_one,one_pow,mul_one]
    have hp := congrArg norm (cubic_joukowski_derivative_product ζ b s hs0)
    rw [inv_pow,hs3,←inv_pow] at hp
    simp only [norm_mul,norm_pow,norm_ofNat] at hp
    have hdpos : 0<‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖ := by
      have hh : 0<‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖*
          ‖s-s⁻¹‖ := by rwa [hp]
      exact (mul_pos_iff.mp hh).resolve_right (by
        rintro ⟨hh,_⟩; exact (norm_nonneg _).not_gt hh) |>.1
    have hr : ‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖⁻¹ =
        ‖s-s⁻¹‖/(3*‖ζ‖^2*‖u^3-u⁻¹^3‖) := by
      apply (eq_div_iff hden.ne').mpr
      rw [←hp]
      rw [←mul_assoc,inv_mul_cancel₀ hdpos.ne',one_mul]
    rw [←ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal ‖(cubicNormalPolynomial ζ b).derivative.eval
      (ζ*(s+s⁻¹))‖)⁻¹=ENNReal.ofReal _
    rw [←ENNReal.ofReal_inv_of_pos hdpos,hr]
  rw [inverseSpeed,←e.tsum_eq]
  simp only [he,hterm,tsum_fintype]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_div]

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicJoukowskiBound
noncomputable section

namespace OMAH4R2H1.EHP

theorem cubic_sqrt_quadratic_majorant (a b x : ℝ) (ha : 0≤a) (hb : 1≤b)
    (hab : a^2=b^2+3) (hx : x∈Set.Icc (-1:ℝ) 1) :
    Real.sqrt (b^2+1-2*x) ≤
      b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2) := by
  let D := (a+b)^2
  let y := x-1/2
  have hb0 : 0<b := by linarith
  have ha2 : 2≤a := by nlinarith
  have hD : 9≤D := by dsimp only [D]; nlinarith
  have hD0 : 0<D := by linarith
  have hy : -(3/2:ℝ)≤y ∧ y≤1/2 := by dsimp only [y]; constructor <;> linarith [hx.1,hx.2]
  have hy2 : y^2≤9/4 := by nlinarith [sq_nonneg (y-1/2)]
  have hDrel : D^2-(4*b^2+6)*D+9=0 := by
    dsimp only [D]
    linear_combination (a^2+4*a*b+3*b^2-3)*hab
  let N := b^2*D-y*D-2*y^2
  have hN : 0≤N := by
    dsimp only [N]
    nlinarith [mul_nonneg hD0.le (by nlinarith : 0≤b^2-1),
      mul_nonneg hD0.le (sub_nonneg.mpr hy.2)]
  have hpoly : N^2-b^2*D^2*(b^2-2*y) =
      4*y^2*(y+3/2)*(y+D-3/2) := by
    dsimp only [N]
    linear_combination y^2*hDrel
  have hright : 0≤4*y^2*(y+3/2)*(y+D-3/2) := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg y)) (by linarith)
    · linarith
  have hsq : b^2*D^2*(b^2-2*y)≤N^2 := by linarith
  have hP : b-y/b-2*y^2/(b*D)=N/(b*D) := by
    dsimp only [N]
    field_simp
  rw [show b^2+1-2*x=b^2-2*y by dsimp only [y]; ring]
  change Real.sqrt (b^2-2*y)≤b-y/b-2*y^2/(b*D)
  rw [hP]
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg hN (mul_pos hb0 hD0).le, ?_⟩
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos (mul_pos hb0 hD0)), mul_pow]
  simpa only [mul_comm] using hsq

theorem cubic_three_square_roots_bound (a b x y z : ℝ) (ha : 0≤a) (hb : 1≤b)
    (hab : a^2=b^2+3)
    (hx : x∈Set.Icc (-1:ℝ) 1) (hy : y∈Set.Icc (-1:ℝ) 1) (hz : z∈Set.Icc (-1:ℝ) 1)
    (hs : x+y+z=0) (hq : x^2+y^2+z^2=3/2) :
    Real.sqrt (b^2+1-2*x)+Real.sqrt (b^2+1-2*y)+Real.sqrt (b^2+1-2*z) ≤ a+2*b := by
  have h1 := cubic_sqrt_quadratic_majorant a b x ha hb hab hx
  have h2 := cubic_sqrt_quadratic_majorant a b y ha hb hab hy
  have h3 := cubic_sqrt_quadratic_majorant a b z ha hb hab hz
  have hb0 : b≠0 := by linarith
  have hab0 : a+b≠0 := by linarith
  have hs1 : (x-1/2)+(y-1/2)+(z-1/2)=-(3/2:ℝ) := by linarith
  have hs2 : (x-1/2)^2+(y-1/2)^2+(z-1/2)^2=9/4 := by nlinarith
  have he : (b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2))+
      (b-(y-1/2)/b-2*(y-1/2)^2/(b*(a+b)^2))+
      (b-(z-1/2)/b-2*(z-1/2)^2/(b*(a+b)^2))=a+2*b := by
    have he1 : (b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2))+
        (b-(y-1/2)/b-2*(y-1/2)^2/(b*(a+b)^2))+
        (b-(z-1/2)/b-2*(z-1/2)^2/(b*(a+b)^2)) =
        3*b-((x-1/2)+(y-1/2)+(z-1/2))/b -
          2*((x-1/2)^2+(y-1/2)^2+(z-1/2)^2)/(b*(a+b)^2) := by ring
    rw [he1,hs1,hs2]
    field_simp
    linear_combination (12-8*b*(a+b))*hab
  linarith

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicJoukowskiBranches
noncomputable section

open Complex Real

namespace OMAH4R2H1.EHP

theorem cubic_cosine_moments (t : ℝ) :
    Real.cos t + Real.cos (t+2*Real.pi/3) + Real.cos (t+4*Real.pi/3) = 0 ∧
    (Real.cos t)^2+(Real.cos (t+2*Real.pi/3))^2+(Real.cos (t+4*Real.pi/3))^2=3/2 := by
  have ha : 2*Real.pi/3=Real.pi-Real.pi/3 := by ring
  have hb : 4*Real.pi/3=Real.pi/3+Real.pi := by ring
  rw [ha,hb, Real.cos_add,Real.cos_add,Real.cos_pi_sub,Real.sin_pi_sub,
    Real.cos_add_pi,Real.sin_add_pi,Real.cos_pi_div_three,Real.sin_pi_div_three]
  constructor
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq t, Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem joukowski_branch_norm (ρ θ : ℝ) (hρ : 0<ρ) :
    ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖ =
      Real.sqrt (ρ^2+ρ⁻¹^2-2*Real.cos (2*θ)) := by
  have hs : ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖^2 =
      ρ^2+ρ⁻¹^2-2*Real.cos (2*θ) := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,
      zero_mul,mul_zero,sub_zero,add_zero,zero_add]
    rw [Real.cos_two_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ,
      mul_nonneg (sq_nonneg (ρ^2-1)) (sq_nonneg (Real.sin θ))]
  rw [← hs,Real.sqrt_sq (norm_nonneg _)]

theorem joukowski_three_branch_sharp (ρ θ : ℝ) (hρ : 1≤ρ) :
    ‖(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-θ:ℝ):ℂ)*I)‖ +
    ‖(ρ:ℂ)*Complex.exp (((θ+2*Real.pi/3:ℝ):ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-(θ+2*Real.pi/3):ℝ):ℂ)*I)‖ +
    ‖(ρ:ℂ)*Complex.exp (((θ+4*Real.pi/3:ℝ):ℂ)*I) -
      (ρ⁻¹:ℝ)*Complex.exp (((-(θ+4*Real.pi/3):ℝ):ℂ)*I)‖ ≤
      ρ+ρ⁻¹+2*Real.sqrt (ρ^2+ρ⁻¹^2-1) := by
  have hρ0 : 0<ρ := by linarith
  let b := Real.sqrt (ρ^2+ρ⁻¹^2-1)
  have hv : 1≤ρ^2+ρ⁻¹^2-1 := by
    have hh := sq_nonneg (ρ-ρ⁻¹)
    have hprod := mul_inv_cancel₀ hρ0.ne'
    nlinarith
  have hb : 1≤b := by
    apply (Real.le_sqrt (by norm_num : (0:ℝ)≤1) (by linarith : 0≤ρ^2+ρ⁻¹^2-1)).mpr
    simpa using hv
  have hbq : b^2=ρ^2+ρ⁻¹^2-1 := Real.sq_sqrt (by linarith)
  have hab : (ρ+ρ⁻¹)^2=b^2+3 := by nlinarith [mul_inv_cancel₀ hρ0.ne']
  have hm := cubic_cosine_moments (2*θ)
  have hc (v : ℝ) : Real.cos v ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨Real.neg_one_le_cos v,Real.cos_le_one v⟩
  have hh := cubic_three_square_roots_bound (ρ+ρ⁻¹) b
    (Real.cos (2*θ)) (Real.cos (2*θ+2*Real.pi/3)) (Real.cos (2*θ+4*Real.pi/3))
    (by positivity) hb hab (hc _) (hc _) (hc _) hm.1 hm.2
  rw [joukowski_branch_norm ρ θ hρ0, joukowski_branch_norm ρ _ hρ0,
    joukowski_branch_norm ρ _ hρ0]
  have he1 : 2*(θ+2*Real.pi/3)=2*θ+4*Real.pi/3 := by ring
  have he2 : 2*(θ+4*Real.pi/3)=(2*θ+2*Real.pi/3)+2*Real.pi := by ring
  rw [he1,he2,Real.cos_add_two_pi]
  rw [hbq] at hh
  convert hh using 1 <;> (try dsimp only [b]) <;> ring

theorem joukowski_radial_bound (ρ : ℝ) (hρ : 1≤ρ) :
    ρ+ρ⁻¹+2*Real.sqrt (ρ^2+ρ⁻¹^2-1) ≤ 3*ρ+ρ⁻¹^3 := by
  have hρ0 : 0<ρ := by linarith
  have hs : Real.sqrt (ρ^2+ρ⁻¹^2-1) ≤ ρ-ρ⁻¹/2+ρ⁻¹^3/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · have hi : 0<ρ⁻¹ := inv_pos.mpr hρ0
      have hi1 : ρ⁻¹≤1 := (inv_le_one₀ hρ0).mpr hρ
      have hi3 : 0≤ρ⁻¹^3 := pow_nonneg hi.le 3
      linarith
    · have he : (ρ-ρ⁻¹/2+ρ⁻¹^3/2)^2-(ρ^2+ρ⁻¹^2-1) =
          (ρ^2-1)^2/(4*ρ^6) := by field_simp; ring
      have hh : 0≤(ρ^2-1)^2/(4*ρ^6) := by positivity
      linarith
  linarith

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicInverseSpeedBound
noncomputable section

open Polynomial Complex Set

open scoped ENNReal NNReal BigOperators

namespace OMAH4R2H1.EHP

theorem cubic_root_branch_sum_bound (u : ℂ) (hu : 1≤‖u‖) :
    (∑ j : Fin 3,
      ‖u*Complex.exp (2*Real.pi*I/3)^(j:ℕ)-
        (u*Complex.exp (2*Real.pi*I/3)^(j:ℕ))⁻¹‖) ≤
      3*‖u‖+‖u‖⁻¹^3 := by
  let ρ := ‖u‖
  let θ := u.arg
  have hρ : 1≤ρ := hu
  have hpolar : u=(ρ:ℂ)*Complex.exp ((θ:ℂ)*I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  have he (j : Fin 3) :
      u*Complex.exp (2*Real.pi*I/3)^(j:ℕ)=
      (ρ:ℂ)*Complex.exp (((θ+2*Real.pi*(j:ℕ)/3:ℝ):ℂ)*I) := by
    rw [hpolar,←Complex.exp_nat_mul,mul_assoc,←Complex.exp_add]
    congr 2
    push_cast
    ring
  have hi (t : ℝ) : ((ρ:ℂ)*Complex.exp ((t:ℂ)*I))⁻¹=
      (ρ⁻¹:ℝ)*Complex.exp (((-t:ℝ):ℂ)*I) := by
    rw [mul_inv_rev,←Complex.exp_neg]
    push_cast
    ring
  simp_rw [he,hi]
  rw [Fin.sum_univ_three]
  norm_num only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,mul_zero,mul_one,zero_div,add_zero]
  have h2 : θ+2*Real.pi*2/3=θ+4*Real.pi/3 := by ring
  rw [h2]
  exact (joukowski_three_branch_sharp ρ θ hρ).trans (joukowski_radial_bound ρ hρ)

theorem cubic_inverse_speed_bound (ζ b u : ℂ) (hζ : ζ≠0)
    (hu : 1≤‖u‖) (hu6 : u^6≠1) :
    inverseSpeed (cubicNormalPolynomial ζ b) (b+ζ^3*(u^3+u⁻¹^3)) ≤
      ENNReal.ofReal ((3*‖u‖+‖u‖⁻¹^3)/(3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
  have hu0 : u≠0 := norm_pos_iff.mp (by linarith)
  rw [cubic_joukowski_inverse_speed ζ b u (Complex.exp (2*Real.pi*I/3))
    hζ hu0 hu6 (Complex.isPrimitiveRoot_exp 3 (by norm_num))]
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (cubic_root_branch_sum_bound u hu) (by positivity)

end OMAH4R2H1.EHP

end

-- ported from EHP.WeightedConformalLength
noncomputable section

open MeasureTheory

open scoped ENNReal NNReal

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.CircleIntegral
noncomputable section

open Polynomial MeasureTheory Filter Metric

open scoped ENNReal NNReal Topology

namespace OMAH4R2H1.EHP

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

end OMAH4R2H1.EHP

end

-- ported from EHP.RealCurveIntegral
noncomputable section

open Polynomial Complex MeasureTheory Set

open scoped ENNReal NNReal Topology

namespace OMAH4R2H1.EHP

theorem lintegral_real_curve_interval (f df : ℂ → ℂ) (a b : ℝ)
    (hm : Measurable f)
    (hinj : InjOn f (Complex.ofReal '' Icc a b))
    (hd : ∀ t ∈ Icc a b, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t ∈ Icc a b, df t≠0)
    (hdfc : ContinuousOn df (Complex.ofReal '' Icc a b))
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' (Complex.ofReal '' Icc a b), g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖df (t:ℂ)‖*g (f t) := by
  let S := Complex.ofReal '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S<⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real,Real.volume_Icc]
  have hder (w : ℂ) (hw : w∈S) : HasStrictDerivAt f (df w) w := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hd t ht
  have hne (w : ℂ) (hw : w∈S) : df w≠0 := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hdf t ht
  have he := weighted_hausdorff_image f df S hS hfinite hinj hm hdfc hder hne g hg
  rw [←map_ofReal_restrict (Icc a b)] at he
  have hdfm : AEMeasurable (fun z : ℂ => (‖df z‖₊:ℝ≥0∞)*g (f z))
      (Measure.map Complex.ofReal (volume.restrict (Icc a b))) := by
    rw [map_ofReal_restrict]
    exact hdfc.enorm.aemeasurable hS.measurableSet |>.mul ((hg.comp hm).aemeasurable)
  rw [lintegral_map' hdfm Complex.continuous_ofReal.measurable.aemeasurable] at he
  simpa only [ENNReal.coe_nnreal_eq,coe_nnnorm] using he

theorem inverse_real_curve_interval_length (p : ℂ[X]) (hn : 0<p.natDegree)
    (f df : ℂ → ℂ) (a b : ℝ) (hm : Measurable f)
    (hinj : InjOn f (Complex.ofReal '' Icc a b))
    (hd : ∀ t ∈ Icc a b, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t ∈ Icc a b, df t≠0)
    (hdfc : ContinuousOn df (Complex.ofReal '' Icc a b)) :
    μH[1] (p.eval ⁻¹' (f '' (Complex.ofReal '' Icc a b))) =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
  let S := Complex.ofReal '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hder (w : ℂ) (hw : w∈S) : HasStrictDerivAt f (df w) w := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hd t ht
  have hc : ContinuousOn f S := fun w hw => (hder w hw).hasDerivAt.continuousAt.continuousWithinAt
  have hfin : μH[1] (f '' S)<⊤ := by
    apply hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS
    · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
      simp [hausdorffMeasure_real,Real.volume_Icc]
    · exact fun w hw => ⟨df w,hder w hw⟩
  rw [inverse_length_compact p hn _ (hS.image_of_continuousOn hc) hfin]
  exact lintegral_real_curve_interval f df a b hm hinj hd hdf hdfc
    (inverseSpeed p) (inverseSpeed_measurable p hn)

theorem inverse_real_curve_length (p : ℂ[X]) (hn : 0<p.natDegree)
    (f df : ℂ → ℂ) (hm : Measurable f)
    (hinj : InjOn f (range Complex.ofReal))
    (hd : ∀ t : ℝ, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t : ℝ, df t≠0)
    (hdfc : ContinuousOn df (range Complex.ofReal)) :
    μH[1] (p.eval ⁻¹' (f '' range Complex.ofReal)) =
      ∫⁻ t : ℝ, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
  let S : ℕ → Set ℝ := fun k => Icc (-(k:ℝ)) (k:ℝ)
  have hSm : Monotone S := by
    intro j k hjk
    have hh : (j:ℝ)≤k := by exact_mod_cast hjk
    exact Icc_subset_Icc (by linarith) hh
  have hcover : (⋃ k, S k)=univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨k,hk⟩ := exists_nat_ge |t|
    exact mem_iUnion.mpr ⟨k,abs_le.mp ((le_abs_self t).trans hk |> fun _ => hk)⟩
  let T : ℕ → Set ℂ := fun k => p.eval ⁻¹' (f '' (Complex.ofReal '' S k))
  have hTm : Monotone T := fun j k hjk => preimage_mono (image_mono (image_mono (hSm hjk)))
  have hTcover : (⋃ k,T k)=p.eval ⁻¹' (f '' range Complex.ofReal) := by
    simp only [T,←preimage_iUnion,←image_iUnion,hcover,image_univ]
  have hlim := setLIntegral_iUnion_of_directed (μ:=volume)
    (fun t : ℝ => ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t)) hSm.directed_le
  rw [hcover,Measure.restrict_univ] at hlim
  calc
    _=⨆ k,μH[1] (T k) := by rw [←hTcover]; exact hTm.measure_iUnion
    _=⨆ k,∫⁻ t in S k, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
      apply iSup_congr
      intro k
      have hsub : Complex.ofReal '' S k⊆range Complex.ofReal := image_subset_range _ _
      exact inverse_real_curve_interval_length p hn f df _ _ hm
        (hinj.mono hsub) (fun t _ => hd t) (fun t _ => hdf t) (hdfc.mono hsub)
    _=_ := hlim.symm

end OMAH4R2H1.EHP

end

-- ported from EHP.MaximizerCriticalValues
noncomputable section

open Polynomial Metric Set MeasureTheory Filter

open scoped ENNReal Topology

namespace OMAH4R2H1.EHP

theorem isCriticalPoint_comp_translate (p : ℂ[X]) (a ζ : ℂ) :
    IsCriticalPoint (p.comp (X + C a)) (ζ - a) ↔ IsCriticalPoint p ζ := by
  simp only [IsCriticalPoint, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]

end OMAH4R2H1.EHP

end

-- ported from EHP.UnitCircleArcGeometry
noncomputable section

open Complex Set Metric

open scoped ComplexConjugate

namespace OMAH4R2H1.EHP

theorem unit_norm_coordinates (z : ℂ) (hz : ‖z‖ = 1) :
    z.re^2+z.im^2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using
    (Complex.sq_norm z).symm.trans (congrArg (fun x : ℝ => x^2) hz)

end OMAH4R2H1.EHP

end

-- ported from EHP.UnitCircleRealParameter
noncomputable section

open Polynomial Complex MeasureTheory Set Metric

open scoped ENNReal NNReal Topology

namespace OMAH4R2H1.EHP

def unitCircleRealParameter (q z : ℂ) : ℂ := (q-z)/(1-q*z)

theorem unitCircleRealParameter_real_no_pole (q : ℂ) (hq : q.im≠0) (t : ℝ) :
    1-q*(t:ℂ)≠0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [sub_im,one_im,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,zero_im] at hi
  have ht : t=0 := (mul_eq_zero.mp (show q.im*t=0 by linarith)).resolve_left hq
  simp [ht] at h

theorem nonreal_sq_ne_one (q : ℂ) (hq : q.im≠0) : q^2≠1 := by
  intro h
  have hh : q^2=(1:ℂ)^2 := by simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h <;> simp [h] at hq

theorem unitCircleRealParameter_inverse (q z : ℂ) (hq : q^2≠1)
    (hz : 1-q*z≠0) :
    unitCircleRealParameter q (unitCircleRealParameter q z)=z := by
  have hnum : 1-q^2≠0 := sub_ne_zero.mpr (Ne.symm hq)
  have hden : 1-q*((q-z)/(1-q*z))=(1-q^2)/(1-q*z) := by field_simp; ring
  unfold unitCircleRealParameter
  rw [hden]
  field_simp
  ring

theorem unitCircleRealParameter_injOn (q : ℂ) (hq : q^2≠1) :
    InjOn (unitCircleRealParameter q) {z : ℂ | 1-q*z≠0} := by
  intro z hz w hw he
  have hh := congrArg (unitCircleRealParameter q) he
  simpa only [unitCircleRealParameter_inverse q z hq hz,
    unitCircleRealParameter_inverse q w hq hw] using hh

theorem unitCircleRealParameter_hasDerivAt (q z : ℂ) (hz : 1-q*z≠0) :
    HasDerivAt (unitCircleRealParameter q)
      ((q^2-1)/(1-q*z)^2) z := by
  have hh := ((hasDerivAt_const z q).sub (hasDerivAt_id z)).div
    ((hasDerivAt_const z 1).sub ((hasDerivAt_id z).const_mul q)) hz
  simp only [Pi.sub_apply,id_eq,zero_sub,mul_one] at hh
  convert hh using 1 <;> first | rfl | ring

theorem unitCircleRealParameter_norm (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) (t : ℝ) :
    ‖unitCircleRealParameter q t‖=1 := by
  have hq2 := unit_norm_coordinates q hq
  have he : ‖q-(t:ℂ)‖=‖1-q*(t:ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,mul_re,mul_im,
      ofReal_re,ofReal_im,one_re,one_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add]
    linear_combination (1-t^2)*hq2
  rw [unitCircleRealParameter,norm_div,he]
  exact div_self (norm_ne_zero_iff.mpr (unitCircleRealParameter_real_no_pole q hqi t))

theorem unitCircleRealParameter_real_of_unit (q w : ℂ) (hq : ‖q‖=1) (hw : ‖w‖=1) :
    (unitCircleRealParameter q w).im=0 := by
  have hq2 := unit_norm_coordinates q hq
  have hw2 := unit_norm_coordinates w hw
  unfold unitCircleRealParameter
  rw [div_im,←sub_div]
  apply div_eq_zero_iff.mpr
  left
  simp only [sub_re,sub_im,mul_re,mul_im,one_re,one_im]
  linear_combination -q.im*hw2+w.im*hq2

theorem unitCircleRealParameter_range (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) :
    (unitCircleRealParameter q '' range Complex.ofReal) ∪ {q⁻¹}=sphere (0:ℂ) 1 := by
  have hq0 : q≠0 := norm_pos_iff.mp (by rw [hq]; norm_num)
  ext w
  constructor
  · rintro (⟨z,⟨t,rfl⟩,rfl⟩|hw)
    · simpa only [mem_sphere,dist_zero_right] using unitCircleRealParameter_norm q hq hqi t
    · rw [mem_singleton_iff] at hw
      simp [hw,hq]
  · intro hw
    have hwn : ‖w‖=1 := by simpa only [mem_sphere,dist_zero_right] using hw
    by_cases hend : w=q⁻¹
    · exact Or.inr hend
    have hpole : 1-q*w≠0 := by
      intro he
      apply hend
      apply (mul_left_cancel₀ hq0)
      rw [mul_inv_cancel₀ hq0]
      exact (sub_eq_zero.mp he).symm
    left
    refine ⟨unitCircleRealParameter q w,?_,unitCircleRealParameter_inverse q w
      (nonreal_sq_ne_one q hqi) hpole⟩
    refine ⟨(unitCircleRealParameter q w).re,?_⟩
    apply Complex.ext
    · simp
    · simpa only [ofReal_im] using (unitCircleRealParameter_real_of_unit q w hq hwn).symm

theorem length_eq_real_circle_parameter_integral (p : ℂ[X]) (hn : 0<p.natDegree)
    (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) :
    length p=∫⁻ t : ℝ,
      ENNReal.ofReal (‖q^2-1‖/‖1-q*(t:ℂ)‖^2)*
        inverseSpeed p (unitCircleRealParameter q t) := by
  let f := unitCircleRealParameter q
  let df : ℂ → ℂ := fun z => (q^2-1)/(1-q*z)^2
  have hpole (t : ℝ) := unitCircleRealParameter_real_no_pole q hqi t
  have hdf (t : ℝ) : df t≠0 :=
    div_ne_zero (sub_ne_zero.mpr (nonreal_sq_ne_one q hqi)) (pow_ne_zero 2 (hpole t))
  have hder (t : ℝ) : HasStrictDerivAt f (df t) (t:ℂ) := by
    have ha : AnalyticAt ℂ f (t:ℂ) :=
      (analyticAt_const.sub analyticAt_id).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (hpole t)
    have h := ha.hasStrictDerivAt
    rwa [(unitCircleRealParameter_hasDerivAt q t (hpole t)).deriv] at h
  have hi : InjOn f (range Complex.ofReal) :=
    (unitCircleRealParameter_injOn q (nonreal_sq_ne_one q hqi)).mono (by
      rintro z ⟨t,rfl⟩; exact hpole t)
  have hdc : ContinuousOn df (range Complex.ofReal) := by
    apply continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
    rintro z ⟨t,rfl⟩
    exact pow_ne_zero 2 (hpole t)
  have he := inverse_real_curve_length p hn f df
    (by change Measurable (fun z : ℂ => (q-z)/(1-q*z)); fun_prop) hi hder hdf hdc
  have hlen : length p=μH[1] (p.eval ⁻¹' (f '' range Complex.ofReal)) := by
    letI : NullSingletonClass (μH[1] : Measure ℂ) :=
      Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
    have hz : μH[1] (p.eval ⁻¹' {q⁻¹})=0 := (fiber_finite p hn _).measure_zero _
    rw [length,lemniscate_eq_preimage_sphere,←unitCircleRealParameter_range q hq hqi,
      preimage_union]
    apply le_antisymm
    · exact (measure_union_le _ _).trans_eq (by rw [hz,add_zero])
    · exact measure_mono subset_union_left
  rw [hlen,he]
  apply lintegral_congr
  intro t
  simp only [df,f,norm_div,norm_pow]

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicResolventGeometry
noncomputable section

open Polynomial Complex Set

open scoped ENNReal NNReal

namespace OMAH4R2H1.EHP

def cubicResolvent (η : ℂ) : ℂ := (1+η)/(1-η)

theorem cubicResolvent_nonzero (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η≠0 := div_ne_zero hp hm

theorem cubicResolvent_sum (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η+(cubicResolvent η)⁻¹=2*(1+η^2)/(1-η^2) := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  unfold cubicResolvent
  field_simp
  ring

theorem cubicResolvent_difference (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η-(cubicResolvent η)⁻¹=4*η/(1-η^2) := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  unfold cubicResolvent
  field_simp
  ring

theorem cubicResolvent_norm_ge_one (η : ℂ) (hη : 0≤η.re) (hm : 1-η≠0) :
    1≤‖cubicResolvent η‖ := by
  rw [cubicResolvent,norm_div,le_div_iff₀ (norm_pos_iff.mpr hm),one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,add_re,add_im,
    one_re,one_im,zero_add,zero_sub]
  nlinarith

theorem cubicResolvent_cubic_regular (η u : ℂ) (hm : 1-η≠0) (hp : 1+η≠0)
    (hη : η≠0) (hu3 : u^3=cubicResolvent η) : u≠0 ∧ u^6≠1 := by
  have hU := cubicResolvent_nonzero η hm hp
  have hu : u≠0 := by intro h; simp [h] at hu3; exact hU hu3.symm
  refine ⟨hu,?_⟩
  intro he
  have hUsq : (cubicResolvent η)^2=1 := by rw [←hu3]; convert he using 1 <;> ring
  have hUinv : (cubicResolvent η)⁻¹=cubicResolvent η := by
    apply mul_left_cancel₀ hU
    rw [mul_inv_cancel₀ hU,←pow_two,hUsq]
  have hd := cubicResolvent_difference η hm hp
  rw [hUinv,sub_self] at hd
  have hzero := (div_eq_zero_iff.mp hd.symm).resolve_right (by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp)
  exact hη ((mul_eq_zero.mp hzero).resolve_left (by norm_num))

theorem cubicResolvent_target_identity (ζ b q η x : ℂ)
    (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hm : 1-η≠0) (hp : 1+η≠0) (hη : η^2=q*x) :
    b+ζ^3*(cubicResolvent η+(cubicResolvent η)⁻¹)=unitCircleRealParameter q x := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  have hdx : 1-q*x≠0 := by rwa [hη] at hd
  rw [cubicResolvent_sum η hm hp,hη,unitCircleRealParameter]
  field_simp
  linear_combination -x*hprod-hq

theorem cubic_circle_parameter_numerator (ζ b q : ℂ)
    (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1) (hqn : ‖q‖=1) :
    ‖q^2-1‖=4*‖ζ‖^3 := by
  have he : q^2-1=4*q*ζ^3 := by
    linear_combination q*hq+hprod
  rw [he,norm_mul,norm_mul,norm_pow,norm_ofNat,hqn,mul_one]

theorem nonreal_ray_resolvent_no_poles (v : ℂ) (hvi : v.im≠0) (t : ℝ) (ht : 0<t) :
    1-(t:ℂ)*v≠0 ∧ 1+(t:ℂ)*v≠0 := by
  have him : ((t:ℂ)*v).im≠0 := by
    simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_ne_zero ht.ne' hvi
  constructor
  · intro h
    have hh := congrArg Complex.im h
    simp only [sub_im,one_im,zero_im] at hh
    apply him
    linarith
  · intro h
    have hh := congrArg Complex.im h
    simp only [add_im,one_im,zero_im,zero_add] at hh
    exact him hh

theorem cubicResolvent_ray_norm_sq (v : ℂ) (hv : ‖v‖=1) (t : ℝ) :
    ‖1+(t:ℂ)*v‖^2=1+t^2+2*t*v.re ∧
    ‖1-(t:ℂ)*v‖^2=1+t^2-2*t*v.re := by
  have hv2 := unit_norm_coordinates v hv
  constructor <;>
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,
      mul_re,mul_im,one_re,one_im,ofReal_re,ofReal_im,mul_zero,zero_mul,
      zero_add,add_zero,sub_zero] <;>
    linear_combination t^2*hv2

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicMajorantCertificate
noncomputable section

namespace OMAH4R2H1.EHP

def cubicIntegralMajorant (u : ℝ) : ℝ :=
  4+8/3*u^2+8/27*u^3+7/2*u^4

theorem cubic_integrand_majorant_certificate (u : ℝ) (hu : 0≤u) (hu1 : u≤5/7) :
    27*(1+u)^2≤(cubicIntegralMajorant u*(1+u)-1)^3*(1-u)^2 := by
  have hs : 0≤1-7*u/5 := by linarith
  have he : (cubicIntegralMajorant u*(1+u)-1)^3*(1-u)^2-27*(1+u)^2 =
      u^3*(12*(7*u/5)^0*(1-7*u/5)^14 +
        (8611/42:ℝ)*(7*u/5)^1*(1-7*u/5)^13 +
        (100981/63:ℝ)*(7*u/5)^2*(1-7*u/5)^12 +
        (421609033/55566:ℝ)*(7*u/5)^3*(1-7*u/5)^11 +
        (14158249036/583443:ℝ)*(7*u/5)^4*(1-7*u/5)^10 +
        (2715618996913/49009212:ℝ)*(7*u/5)^5*(1-7*u/5)^9 +
        (861784178210213/9262741068:ℝ)*(7*u/5)^6*(1-7*u/5)^8 +
        (539442222998191/4631370534:ℝ)*(7*u/5)^7*(1-7*u/5)^7 +
        (24713379484409491/226937156166:ℝ)*(7*u/5)^8*(1-7*u/5)^6 +
        (477963147059103067/6354240372648:ℝ)*(7*u/5)^9*(1-7*u/5)^5 +
        (118686955181327663/3177120186324:ℝ)*(7*u/5)^10*(1-7*u/5)^4 +
        (491977883007145202/38919722282469:ℝ)*(7*u/5)^11*(1-7*u/5)^3 +
        (11300594208296717/4324413586941:ℝ)*(7*u/5)^12*(1-7*u/5)^2 +
        (362575981939786/1441471195647:ℝ)*(7*u/5)^13*(1-7*u/5)^1 +
        (2925171025844/1441471195647:ℝ)*(7*u/5)^14*(1-7*u/5)^0) := by
    unfold cubicIntegralMajorant
    ring
  have hp : 0≤u^3*(12*(7*u/5)^0*(1-7*u/5)^14 +
        (8611/42:ℝ)*(7*u/5)^1*(1-7*u/5)^13 +
        (100981/63:ℝ)*(7*u/5)^2*(1-7*u/5)^12 +
        (421609033/55566:ℝ)*(7*u/5)^3*(1-7*u/5)^11 +
        (14158249036/583443:ℝ)*(7*u/5)^4*(1-7*u/5)^10 +
        (2715618996913/49009212:ℝ)*(7*u/5)^5*(1-7*u/5)^9 +
        (861784178210213/9262741068:ℝ)*(7*u/5)^6*(1-7*u/5)^8 +
        (539442222998191/4631370534:ℝ)*(7*u/5)^7*(1-7*u/5)^7 +
        (24713379484409491/226937156166:ℝ)*(7*u/5)^8*(1-7*u/5)^6 +
        (477963147059103067/6354240372648:ℝ)*(7*u/5)^9*(1-7*u/5)^5 +
        (118686955181327663/3177120186324:ℝ)*(7*u/5)^10*(1-7*u/5)^4 +
        (491977883007145202/38919722282469:ℝ)*(7*u/5)^11*(1-7*u/5)^3 +
        (11300594208296717/4324413586941:ℝ)*(7*u/5)^12*(1-7*u/5)^2 +
        (362575981939786/1441471195647:ℝ)*(7*u/5)^13*(1-7*u/5)^1 +
        (2925171025844/1441471195647:ℝ)*(7*u/5)^14*(1-7*u/5)^0) := by positivity
  linarith

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicIntegralMajorant
noncomputable section

open Real MeasureTheory Set

namespace OMAH4R2H1.EHP

theorem cubic_integrand_polynomial_bound (u A : ℝ) (hu : 0≤u) (hu1 : u≤5/7)
    (hA : 0≤A) (hA3 : A^3*(1-u)^2*(1+u)=1) :
    3*A+1/(1+u)≤cubicIntegralMajorant u := by
  have hm : 0<1-u := by linarith
  have hp : 0<1+u := by linarith
  have hQ : 4≤cubicIntegralMajorant u := by
    unfold cubicIntegralMajorant
    have hrest : 0≤8/3*u^2+8/27*u^3+7/2*u^4 := by positivity
    linarith
  let V := cubicIntegralMajorant u*(1+u)-1
  have hV : 0≤V := by dsimp only [V]; nlinarith
  have hcert := cubic_integrand_majorant_certificate u hu hu1
  have hpow : A^3≤(V/(3*(1+u)))^3 := by
    rw [div_pow,le_div_iff₀ (pow_pos (by positivity : 0<3*(1+u)) 3)]
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    calc
      A^3*(3*(1+u))^3*(1-u)^2=27*(1+u)^2*(A^3*(1-u)^2*(1+u)) := by ring
      _=27*(1+u)^2 := by rw [hA3,mul_one]
      _≤V^3*(1-u)^2 := hcert
  have hbound : A≤V/(3*(1+u)) :=
    (pow_le_pow_iff_left₀ hA (div_nonneg hV (by positivity)) (by norm_num : (3:ℕ)≠0)).mp hpow
  have he : 3*(V/(3*(1+u)))+1/(1+u)=cubicIntegralMajorant u := by
    dsimp only [V]
    field_simp
    ring
  linarith

def cubicComparisonIntegrand (u : ℝ) : ℝ :=
  3*((1-u)^2*(1+u))^(-(1/3:ℝ))+1/(1+u)

theorem cubic_comparison_integrand_bound (u : ℝ) (hu : 0≤u) (hu1 : u≤5/7) :
    cubicComparisonIntegrand u≤cubicIntegralMajorant u := by
  have hD : 0<(1-u)^2*(1+u) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  apply cubic_integrand_polynomial_bound u _ hu hu1 (rpow_nonneg hD.le _)
  have he : (((1-u)^2*(1+u))^(-(1/3:ℝ)))^3=((1-u)^2*(1+u))⁻¹ := by
    rw [←rpow_mul_natCast hD.le]
    norm_num [rpow_neg_one]
  rw [he,mul_assoc,inv_mul_cancel₀ hD.ne']

theorem cubicIntegralMajorant_mono (u v : ℝ) (hu : 0≤u) (huv : u≤v) :
    cubicIntegralMajorant u≤cubicIntegralMajorant v := by
  unfold cubicIntegralMajorant
  gcongr

theorem integral_cubic_polynomial_majorant :
    (∫ t in (0:ℝ)..(Real.pi/2), cubicIntegralMajorant ((5/7)*Real.cos t))<8 := by
  have hcos2 : (∫ t in (0:ℝ)..(Real.pi/2), Real.cos t^2)=Real.pi/4 := by
    rw [integral_cos_sq]
    simp
    ring
  have hcos3 : (∫ t in (0:ℝ)..(Real.pi/2), Real.cos t^3)=2/3 := by
    rw [integral_cos_pow_three]
    norm_num
  have hcos4 : (∫ t in (0:ℝ)..(Real.pi/2), Real.cos t^4)=3*Real.pi/16 := by
    rw [show (4:ℕ)=2+2 from rfl,integral_cos_pow,hcos2]
    simp
    ring
  have hi (k : ℕ) : IntervalIntegrable (fun t : ℝ => Real.cos t^k)
      volume 0 (Real.pi/2) := (Real.continuous_cos.pow k).intervalIntegrable _ _
  have he : (fun t : ℝ => cubicIntegralMajorant ((5/7)*Real.cos t))=
      fun t => 4+(8/3*(5/7)^2)*Real.cos t^2+
        (8/27*(5/7)^3)*Real.cos t^3+(7/2*(5/7)^4)*Real.cos t^4 := by
    funext t
    unfold cubicIntegralMajorant
    ring
  rw [he,intervalIntegral.integral_add
    ((intervalIntegrable_const.add ((hi 2).const_mul _)).add ((hi 3).const_mul _))
    ((hi 4).const_mul _),
    intervalIntegral.integral_add (intervalIntegrable_const.add ((hi 2).const_mul _))
      ((hi 3).const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const ((hi 2).const_mul _)]
  simp only [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    hcos2,hcos3,hcos4,sub_zero,smul_eq_mul]
  nlinarith [Real.pi_lt_d4]

theorem continuous_cubic_comparison_integrand_cos (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    Continuous (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t)) := by
  have hm (t : ℝ) : 0<1-c*Real.cos t := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t) hc]
  have hp (t : ℝ) : 0<1+c*Real.cos t := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hc]
  have hD (t : ℝ) : 0<(1-c*Real.cos t)^2*(1+c*Real.cos t) :=
    mul_pos (sq_pos_of_pos (hm t)) (hp t)
  unfold cubicComparisonIntegrand
  apply Continuous.add
  · apply Continuous.const_mul
    apply Continuous.rpow_const (by fun_prop)
    intro t
    exact Or.inl (hD t).ne'
  · exact continuous_const.div (by fun_prop) (fun t => (hp t).ne')

theorem cubic_comparison_integral_lt_eight (c : ℝ) (hc : 0≤c) (hc1 : c≤5/7) :
    (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t))<8 := by
  have hi : IntervalIntegrable (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t))
      volume 0 (Real.pi/2) :=
    (continuous_cubic_comparison_integrand_cos c hc (by linarith)).intervalIntegrable _ _
  have hmajor : IntervalIntegrable (fun t : ℝ => cubicIntegralMajorant ((5/7)*Real.cos t))
      volume 0 (Real.pi/2) := by
    apply Continuous.intervalIntegrable
    unfold cubicIntegralMajorant
    fun_prop
  apply lt_of_le_of_lt (intervalIntegral.integral_mono_on
    (by positivity : (0:ℝ)≤Real.pi/2) hi hmajor ?_) integral_cubic_polynomial_majorant
  intro t ht
  have hcos : 0≤Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,ht.1],ht.2⟩
  have hct : 0≤c*Real.cos t := mul_nonneg hc hcos
  have hct1 : c*Real.cos t≤5/7 :=
    (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one t) hc : c*Real.cos t≤c).trans hc1
  exact (cubic_comparison_integrand_bound _ hct hct1).trans
    (cubicIntegralMajorant_mono _ _ hct (mul_le_mul_of_nonneg_right hc1 hcos))

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicHalfAngle
noncomputable section

open Real MeasureTheory Set

namespace OMAH4R2H1.EHP

theorem cubic_cos_two_arctan (t : ℝ) :
    Real.cos (2*Real.arctan t)=(1-t^2)/(1+t^2) := by
  rw [Real.cos_two_mul,Real.cos_sq_arctan]
  field_simp
  ring

theorem cubic_comparison_integral_half_angle (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t))=
      ∫ t in (0:ℝ)..1,
        cubicComparisonIntegrand (c*((1-t^2)/(1+t^2)))*(2/(1+t^2)) := by
  have he := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=1) (f:=fun t : ℝ => 2*Real.arctan t)
    (f':=fun t : ℝ => 2/(1+t^2))
    (g:=fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t))
    (fun t _ => ((Real.hasDerivAt_arctan t).const_mul 2).congr_deriv (by ring))
    ((continuous_const.div (by fun_prop) (fun t => by positivity)).continuousOn)
    (continuous_cubic_comparison_integrand_cos c hc hc1)
  simp only [Function.comp_def,cubic_cos_two_arctan,Real.arctan_zero,mul_zero,
    Real.arctan_one,show (2:ℝ)*(Real.pi/4)=Real.pi/2 by ring] at he
  exact he.symm

theorem cubic_half_angle_integrand (τ t : ℝ) (hτ : 0<τ) :
    cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*((1-t^2)/(1+t^2)))*
        (2/(1+t^2))=
      (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))*(1+τ^2*t^2)^(-(1/3:ℝ))+
        1/(1+τ^2*t^2)) := by
  have hL : 0<1+τ^2 := by positivity
  have hT : 0<1+t^2 := by positivity
  have hA : 0<τ^2+t^2 := by nlinarith [sq_pos_of_pos hτ,sq_nonneg t]
  have hB : 0<1+τ^2*t^2 := by positivity
  have hm : 1-((1-τ^2)/(1+τ^2))*((1-t^2)/(1+t^2))=
      2*(τ^2+t^2)/((1+τ^2)*(1+t^2)) := by field_simp; ring
  have hp : 1+((1-τ^2)/(1+τ^2))*((1-t^2)/(1+t^2))=
      2*(1+τ^2*t^2)/((1+τ^2)*(1+t^2)) := by field_simp; ring
  have hD : (2*(τ^2+t^2)/((1+τ^2)*(1+t^2)))^2*
      (2*(1+τ^2*t^2)/((1+τ^2)*(1+t^2)))=
      (2/((1+τ^2)*(1+t^2)))^3*(τ^2+t^2)^2*(1+τ^2*t^2) := by ring
  unfold cubicComparisonIntegrand
  rw [hm,hp,hD,Real.mul_rpow (by positivity) hB.le,
    Real.mul_rpow (by positivity) (sq_nonneg _),
    ←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast_mul hA.le]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)*(-(1/3:ℝ))= -1 by norm_num,
    show (2:ℝ)*(-(1/3:ℝ))= -(2/3:ℝ) by norm_num,Real.rpow_neg_one]
  field_simp <;> ring

end OMAH4R2H1.EHP

end

-- ported from EHP.RealSquareIntegral
noncomputable section

open Real MeasureTheory Set

open scoped ENNReal

namespace OMAH4R2H1.EHP

theorem lintegral_positive_square_parameter (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0:ℝ), g x)=
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (t^2) := by
  have him : (fun t : ℝ => t^2) '' Ioi (0:ℝ)=Ioi (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact sq_pos_of_pos (show (0:ℝ) < t from ht)
    · intro hx
      exact ⟨Real.sqrt x,Real.sqrt_pos.mpr hx,Real.sq_sqrt hx.le⟩
  have hi : InjOn (fun t : ℝ => t^2) (Ioi 0) := by
    intro s hs t ht he
    exact (sq_eq_sq₀ (le_of_lt hs) (le_of_lt ht)).mp he
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f:=fun t : ℝ => t^2) (f':=fun t : ℝ => 2*t)
    (fun t _ => by simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one] using
      (hasDerivAt_pow 2 t).hasDerivWithinAt (s:=Ioi (0:ℝ)))
    hi g
  rw [him] at he
  rw [he]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_of_pos (mul_pos (by norm_num) ht)]

theorem lintegral_negative_square_parameter (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Iio (0:ℝ), g x)=
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (-t^2) := by
  have him : (fun t : ℝ => -t^2) '' Ioi (0:ℝ)=Iio (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact neg_neg_of_pos (sq_pos_of_pos (show (0:ℝ) < t from ht))
    · intro hx
      refine ⟨Real.sqrt (-x),Real.sqrt_pos.mpr (neg_pos.mpr hx),?_⟩
      dsimp only
      rw [Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hx)),neg_neg]
  have hi : InjOn (fun t : ℝ => -t^2) (Ioi 0) := by
    intro s hs t ht he
    exact (sq_eq_sq₀ (le_of_lt hs) (le_of_lt ht)).mp (neg_injective he)
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f:=fun t : ℝ => -t^2) (f':=fun t : ℝ => -(2*t))
    (fun t _ => by
      have hd : HasDerivAt (fun x : ℝ => -x^2) (-(2*t)) t := by
        exact ((hasDerivAt_pow 2 t).neg).congr_deriv (by norm_num)
      exact hd.hasDerivWithinAt)
    hi g
  rw [him] at he
  rw [he]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_neg,abs_of_pos (mul_pos (by norm_num) ht)]

theorem lintegral_real_square_halves (g : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, g x)=
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (t^2))+
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*g (-t^2)) := by
  have he := lintegral_add_compl (μ:=volume) g (measurableSet_Ioi (a:=(0:ℝ)))
  rw [compl_Ioi,←setLIntegral_congr (Iio_ae_eq_Iic (a:=(0:ℝ)))] at he
  rw [lintegral_positive_square_parameter,lintegral_negative_square_parameter] at he
  exact he.symm

theorem lintegral_reciprocal_tail (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (1:ℝ), g x)=
      ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t⁻¹^2)*g t⁻¹ := by
  have him : (fun t : ℝ => t⁻¹) '' Ioo (0:ℝ) 1=Ioi (1:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (one_lt_inv₀ ht.1).mpr ht.2
    · intro hx
      have hxp : 0<x := lt_trans zero_lt_one hx
      exact ⟨x⁻¹,⟨inv_pos.mpr hxp,(inv_lt_one₀ hxp).mpr hx⟩,inv_inv x⟩
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f:=fun t : ℝ => t⁻¹) (f':=fun t : ℝ => -(t⁻¹^2))
    (fun t ht => by simpa only [inv_pow] using
      (hasDerivAt_inv ht.1.ne').hasDerivWithinAt (s:=Ioo (0:ℝ) 1)) inv_injective.injOn g
  rw [him] at he
  simpa only [abs_neg,abs_sq] using he

theorem lintegral_positive_reciprocal_symmetry (g : ℝ → ℝ≥0∞)
    (hg : ∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (t⁻¹^2)*g t⁻¹=g t) :
    (∫⁻ t in Ioi (0:ℝ), g t)=2*∫⁻ t in Ioo (0:ℝ) 1, g t := by
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
  rw [←hu,lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    ←setLIntegral_congr (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=1)),lintegral_reciprocal_tail]
  rw [setLIntegral_congr_fun measurableSet_Ioo hg,two_mul]

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicRayMajorant
noncomputable section

open Real MeasureTheory Set

open scoped ENNReal

namespace OMAH4R2H1.EHP

def cubicRayMajorant (c t : ℝ) : ℝ :=
  (1+t^2)⁻¹*cubicComparisonIntegrand (2*c*t/(1+t^2))

theorem cubicRayMajorant_expansion (c t : ℝ)
    (hm : 0<1+t^2-2*c*t) (hp : 0<1+t^2+2*c*t) :
    cubicRayMajorant c t=
      3*(1+t^2-2*c*t)^(-(2/3:ℝ))*(1+t^2+2*c*t)^(-(1/3:ℝ))+
        1/(1+t^2+2*c*t) := by
  have hD : 0<1+t^2 := by positivity
  have hminus : 1-2*c*t/(1+t^2)=(1+t^2-2*c*t)/(1+t^2) := by field_simp <;> ring
  have hplus : 1+2*c*t/(1+t^2)=(1+t^2+2*c*t)/(1+t^2) := by field_simp <;> ring
  have hprod : ((1+t^2-2*c*t)/(1+t^2))^2*((1+t^2+2*c*t)/(1+t^2))=
      ((1+t^2-2*c*t)^2*(1+t^2+2*c*t))/(1+t^2)^3 := by field_simp <;> ring
  unfold cubicRayMajorant cubicComparisonIntegrand
  rw [hminus,hplus,hprod,Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (sq_nonneg _) hp.le,
    ←Real.rpow_natCast_mul hm.le,←Real.rpow_natCast_mul hD.le]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)*(-(1/3:ℝ))= -1 by norm_num,
    show (2:ℝ)*(-(1/3:ℝ))= -(2/3:ℝ) by norm_num,Real.rpow_neg_one]
  field_simp <;> ring

theorem cubicRayMajorant_reciprocal (c t : ℝ) (ht : 0<t) :
    t⁻¹^2*cubicRayMajorant c t⁻¹=cubicRayMajorant c t := by
  have hD : 0<1+t^2 := by positivity
  have hDi : 0<1+t⁻¹^2 := by positivity
  have harg : 2*c*t⁻¹/(1+t⁻¹^2)=2*c*t/(1+t^2) := by field_simp; ring
  unfold cubicRayMajorant
  rw [harg]
  field_simp <;> ring

theorem cubic_ray_quadratics_pos (c t : ℝ) (hc : 0≤c) (hc1 : c<1) :
    0<1+t^2-2*c*t ∧ 0<1+t^2+2*c*t := by
  constructor
  · by_cases ht : 0≤t
    · by_cases hz : t=0
      · simp [hz]
      · nlinarith [sq_nonneg (t-1),mul_pos (sub_pos.mpr hc1) (lt_of_le_of_ne ht (Ne.symm hz))]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge ht),sq_nonneg t]
  · by_cases ht : 0≤t
    · nlinarith [mul_nonneg hc ht,sq_nonneg t]
    · nlinarith [sq_nonneg (t+1),mul_neg_of_pos_of_neg (sub_pos.mpr hc1) (lt_of_not_ge ht)]

theorem continuous_cubicRayMajorant (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    Continuous (cubicRayMajorant c) := by
  have he : cubicRayMajorant c=fun t : ℝ =>
      3*(1+t^2-2*c*t)^(-(2/3:ℝ))*(1+t^2+2*c*t)^(-(1/3:ℝ))+
        1/(1+t^2+2*c*t) := by
    funext t
    exact cubicRayMajorant_expansion c t (cubic_ray_quadratics_pos c t hc hc1).1
      (cubic_ray_quadratics_pos c t hc hc1).2
  rw [he]
  apply Continuous.add
  · apply Continuous.mul
    · exact ((by fun_prop : Continuous (fun t : ℝ => 1+t^2-2*c*t)).rpow_const
        (fun t => Or.inl (cubic_ray_quadratics_pos c t hc hc1).1.ne')).const_mul 3
    · exact (by fun_prop : Continuous (fun t : ℝ => 1+t^2+2*c*t)).rpow_const
        (fun t => Or.inl (cubic_ray_quadratics_pos c t hc hc1).2.ne')
  · exact continuous_const.div (by fun_prop)
      (fun t => (cubic_ray_quadratics_pos c t hc hc1).2.ne')

theorem cubicRayMajorant_nonneg (c t : ℝ) (hc : 0≤c) (hc1 : c<1) :
    0≤cubicRayMajorant c t := by
  rw [cubicRayMajorant_expansion c t (cubic_ray_quadratics_pos c t hc hc1).1
      (cubic_ray_quadratics_pos c t hc hc1).2]
  have hp := (cubic_ray_quadratics_pos c t hc hc1).2
  have hm := (cubic_ray_quadratics_pos c t hc hc1).1
  positivity

theorem cubic_sin_two_arctan (t : ℝ) :
    Real.sin (2*Real.arctan t)=2*t/(1+t^2) := by
  rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  have hD : 0<1+t^2 := by positivity
  have hs := Real.sq_sqrt hD.le
  field_simp
  linear_combination -t*hs

theorem cubic_ray_interval_integral (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    2*(∫ t in (0:ℝ)..1, cubicRayMajorant c t)=
      ∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t) := by
  have hsin : Continuous (fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t)) := by
    have heq : (fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t))=
        (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t)) ∘ (fun t : ℝ => Real.pi/2-t) := by
      funext t
      dsimp only [Function.comp_def]
      rw [Real.cos_pi_div_two_sub]
    rw [heq]
    exact (continuous_cubic_comparison_integrand_cos c hc hc1).comp
      (continuous_const.sub continuous_id)
  have he := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=1) (f:=fun t : ℝ => 2*Real.arctan t)
    (f':=fun t : ℝ => 2/(1+t^2))
    (g:=fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t))
    (fun t _ => ((Real.hasDerivAt_arctan t).const_mul 2).congr_deriv (by ring))
    ((continuous_const.div (by fun_prop) (fun t => by positivity)).continuousOn) hsin
  simp only [Function.comp_def,cubic_sin_two_arctan,Real.arctan_zero,mul_zero,
    Real.arctan_one,show (2:ℝ)*(Real.pi/4)=Real.pi/2 by ring] at he
  have hr := intervalIntegral.integral_comp_sub_left
    (a:=(0:ℝ)) (b:=Real.pi/2)
    (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t)) (Real.pi/2)
  simp only [sub_self,sub_zero,Real.cos_pi_div_two_sub] at hr
  rw [←hr,←he,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  unfold cubicRayMajorant
  rw [show c*(2*t/(1+t^2))=2*c*t/(1+t^2) by ring]
  ring

theorem cubic_ray_lintegral (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (cubicRayMajorant c t))=
      ENNReal.ofReal (∫ t in (0:ℝ)..(Real.pi/2),
        cubicComparisonIntegrand (c*Real.cos t)) := by
  rw [lintegral_positive_reciprocal_symmetry _ (by
    intro t ht
    rw [←ENNReal.ofReal_mul (by positivity),cubicRayMajorant_reciprocal c t ht.1])]
  have hi : IntegrableOn (cubicRayMajorant c) (Ioo 0 1) :=
    (continuous_cubicRayMajorant c hc hc1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun t => cubicRayMajorant_nonneg c t hc hc1))]
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=1)),
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    cubic_ray_interval_integral c hc hc1]

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicRadialDensity
noncomputable section

open Real

namespace OMAH4R2H1.EHP

theorem cubic_radial_density_identity (A B ρ : ℝ) (hA : 0<A) (hB : 0<B)
    (hρ : 0<ρ) (hρ3 : ρ^3=B/A) :
    (3*ρ+ρ⁻¹^3)/(A*B)=
      3*(A^2)^(-(2/3:ℝ))*(B^2)^(-(1/3:ℝ))+1/B^2 := by
  have hfirst : ρ/(A*B)=(A^2)^(-(2/3:ℝ))*(B^2)^(-(1/3:ℝ)) := by
    apply (pow_left_inj₀ (by positivity) (by positivity)
      (by norm_num : (3:ℕ)≠0)).mp
    simp only [div_pow,mul_pow]
    rw [←Real.rpow_mul_natCast (sq_nonneg A),
      ←Real.rpow_mul_natCast (sq_nonneg B),hρ3]
    norm_num [Real.rpow_neg (sq_nonneg A),Real.rpow_neg (sq_nonneg B)]
    field_simp <;> ring
  have hsecond : ρ⁻¹^3/(A*B)=1/B^2 := by
    rw [inv_pow,hρ3]
    field_simp <;> ring
  calc
    (3*ρ+ρ⁻¹^3)/(A*B)=3*(ρ/(A*B))+ρ⁻¹^3/(A*B) := by ring
    _=_ := by rw [hfirst,hsecond]; ring

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicRaySpeed
noncomputable section

open Polynomial Complex Real Set

open scoped ENNReal

namespace OMAH4R2H1.EHP

theorem cubic_ray_inverse_speed_bound (ζ b q v : ℂ) (σ t : ℝ)
    (hζ : ζ≠0) (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hqn : ‖q‖=1) (hv : ‖v‖=1) (hvi : v.im≠0) (hvr : 0≤v.re)
    (hv2 : v^2=q*(σ:ℂ)) (ht : 0<t) :
    ENNReal.ofReal (2*t*(‖q^2-1‖/‖1-q*(σ*t^2:ℝ)‖^2))*
        inverseSpeed (cubicNormalPolynomial ζ b)
          (unitCircleRealParameter q (σ*t^2:ℝ))≤
      ENNReal.ofReal ((2*‖ζ‖/3)*cubicRayMajorant v.re t) := by
  let η := (t:ℂ)*v
  let A := ‖1-η‖
  let B := ‖1+η‖
  have hmp := nonreal_ray_resolvent_no_poles v hvi t ht
  have hA : 0<A := norm_pos_iff.mpr hmp.1
  have hB : 0<B := norm_pos_iff.mpr hmp.2
  have hv0 : v≠0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hη0 : η≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hv0
  have hη2 : η^2=q*(σ*t^2:ℝ) := by
    dsimp only [η]
    rw [mul_pow,hv2]
    push_cast
    ring
  have hD : ‖1-q*(σ*t^2:ℝ)‖=A*B := by
    rw [←hη2,show 1-η^2=(1-η)*(1+η) by ring,norm_mul]
  have hDe : ‖1-η^2‖=A*B := by rw [hη2,hD]
  obtain ⟨u,hu3⟩ := IsAlgClosed.exists_pow_nat_eq (cubicResolvent η)
    (by norm_num : 0<(3:ℕ))
  have hureg := cubicResolvent_cubic_regular η u hmp.1 hmp.2 hη0 hu3
  have hρ3 : ‖u‖^3=B/A := by
    rw [←norm_pow,hu3,cubicResolvent,norm_div]
  have hρpos : 0<‖u‖ := norm_pos_iff.mpr hureg.1
  have hρ : 1≤‖u‖ := by
    have hge := cubicResolvent_norm_ge_one η (by
      dsimp only [η]
      simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg ht.le hvr) hmp.1
    rw [←hu3,norm_pow] at hge
    by_contra hn
    exact (pow_lt_one₀ (norm_nonneg u) (lt_of_not_ge hn) (by norm_num : (3:ℕ)≠0)).not_ge hge
  have htarget : b+ζ^3*(u^3+u⁻¹^3)=unitCircleRealParameter q (σ*t^2:ℝ) := by
    rw [inv_pow,hu3]
    exact cubicResolvent_target_identity ζ b q η _ hq hprod hmp.1 hmp.2 hη2
  have hdiff : ‖u^3-u⁻¹^3‖=4*t/(A*B) := by
    rw [inv_pow,hu3,cubicResolvent_difference η hmp.1 hmp.2,norm_div,norm_mul,
      Complex.norm_ofNat,hDe]
    dsimp only [η]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,hv,mul_one]
  have hspeed := cubic_inverse_speed_bound ζ b u hζ hρ hureg.2
  rw [htarget,hdiff] at hspeed
  have hpos : 0<‖ζ‖ := norm_pos_iff.mpr hζ
  have hA2 : A^2=1+t^2-2*v.re*t := by
    convert (cubicResolvent_ray_norm_sq v hv t).2 using 1 <;> ring
  have hB2 : B^2=1+t^2+2*v.re*t := by
    convert (cubicResolvent_ray_norm_sq v hv t).1 using 1 <;> ring
  have hmajor : (3*‖u‖+‖u‖⁻¹^3)/(A*B)=cubicRayMajorant v.re t := by
    rw [cubic_radial_density_identity A B ‖u‖ hA hB hρpos hρ3,hA2,hB2,
      cubicRayMajorant_expansion v.re t
        (by rw [←hA2]; positivity) (by rw [←hB2]; positivity)]
  calc
    _≤ENNReal.ofReal (2*t*(‖q^2-1‖/‖1-q*(σ*t^2:ℝ)‖^2))*
        ENNReal.ofReal ((3*‖u‖+‖u‖⁻¹^3)/(3*‖ζ‖^2*(4*t/(A*B)))) :=
      mul_le_mul' le_rfl hspeed
    _=ENNReal.ofReal ((2*‖ζ‖/3)*((3*‖u‖+‖u‖⁻¹^3)/(A*B))) := by
      rw [←ENNReal.ofReal_mul (by positivity),hD,cubic_circle_parameter_numerator ζ b q hq hprod hqn]
      congr 1
      field_simp <;> ring
    _=_ := by rw [hmajor]

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicCircleBound
noncomputable section

open Polynomial Complex Real MeasureTheory Set

open scoped ENNReal

namespace OMAH4R2H1.EHP

theorem cubic_circle_parameter_half_bound (ζ b q v : ℂ) (σ : ℝ)
    (hζ : ζ≠0) (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hqn : ‖q‖=1) (hv : ‖v‖=1) (hvi : v.im≠0) (hvr : 0≤v.re)
    (hv2 : v^2=q*(σ:ℂ)) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*
      (ENNReal.ofReal (‖q^2-1‖/‖1-q*(σ*t^2:ℝ)‖^2)*
        inverseSpeed (cubicNormalPolynomial ζ b)
          (unitCircleRealParameter q (σ*t^2:ℝ))))≤
      ENNReal.ofReal ((2*‖ζ‖/3)*
        ∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v.re*Real.cos t)) := by
  have hv1 : v.re<1 := by
    have hn := unit_norm_coordinates v hv
    nlinarith [sq_pos_of_ne_zero hvi]
  calc
    _≤∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((2*‖ζ‖/3)*cubicRayMajorant v.re t) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      rw [←mul_assoc,←ENNReal.ofReal_mul (le_of_lt (mul_pos (by norm_num) ht))]
      exact cubic_ray_inverse_speed_bound ζ b q v σ t hζ hq hprod hqn hv hvi hvr hv2 ht
    _=ENNReal.ofReal (2*‖ζ‖/3)*
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (cubicRayMajorant v.re t) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤2*‖ζ‖/3)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _=_ := by
      rw [cubic_ray_lintegral v.re hvr hv1,←ENNReal.ofReal_mul (by positivity : 0≤2*‖ζ‖/3)]

theorem cubic_comparison_integral_nonneg (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    0≤∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t) := by
  rw [←cubic_ray_interval_integral c hc hc1]
  apply mul_nonneg (by norm_num)
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun t _ => cubicRayMajorant_nonneg c t hc hc1)

theorem cubic_normal_length_le_two_integrals (ζ b q v₁ v₂ : ℂ)
    (hζ : ζ≠0) (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hqn : ‖q‖=1) (hqi : q.im≠0)
    (hvp : ‖v₁‖=1) (hvm : ‖v₂‖=1)
    (hvip : v₁.im≠0) (hvim : v₂.im≠0)
    (hvrp : 0≤v₁.re) (hvrm : 0≤v₂.re)
    (hv2p : v₁^2=q) (hv2m : v₂^2= -q) :
    length (cubicNormalPolynomial ζ b)≤
      ENNReal.ofReal ((2*‖ζ‖/3)*
        ((∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v₁.re*Real.cos t))+
         (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v₂.re*Real.cos t)))) := by
  have hdeg := (cubicNormalPolynomial_normalization ζ b).2.1
  rw [length_eq_real_circle_parameter_integral _ (by rw [hdeg]; norm_num) q hqn hqi,
    lintegral_real_square_halves]
  have hp := cubic_circle_parameter_half_bound ζ b q v₁ 1 hζ hq hprod hqn hvp hvip hvrp
    (by simpa using hv2p)
  have hm := cubic_circle_parameter_half_bound ζ b q v₂ (-1) hζ hq hprod hqn hvm hvim hvrm
    (by simpa using hv2m)
  simp only [one_mul,neg_one_mul] at hp hm
  have hpn : 0≤(2*‖ζ‖/3)*
      (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v₁.re*Real.cos t)) := by
    apply mul_nonneg (by positivity)
    apply cubic_comparison_integral_nonneg _ hvrp
    nlinarith [unit_norm_coordinates v₁ hvp,sq_pos_of_ne_zero hvip]
  have hmn : 0≤(2*‖ζ‖/3)*
      (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v₂.re*Real.cos t)) := by
    apply mul_nonneg (by positivity)
    apply cubic_comparison_integral_nonneg _ hvrm
    nlinarith [unit_norm_coordinates v₂ hvm,sq_pos_of_ne_zero hvim]
  have hadd := add_le_add hp hm
  rw [←ENNReal.ofReal_add hpn hmn,←mul_add] at hadd
  exact hadd

end OMAH4R2H1.EHP

end

-- ported from EHP.InverseSpeedSquare
noncomputable section

open Polynomial Complex Set

open scoped ENNReal NNReal BigOperators

namespace OMAH4R2H1.EHP

theorem inverseSpeed_eq_indicator_sum (p : ℂ[X]) (w : ℂ) :
    inverseSpeed p w = ∑' z : ℂ,
      if p.eval z = w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold inverseSpeed
  simpa only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using
    (tsum_subtype (p.eval ⁻¹' {w}) (fun z : ℂ => (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹))

end OMAH4R2H1.EHP

end

-- ported from EHP.InverseSpeedAffineTarget
noncomputable section

open Polynomial Complex Set

open scoped ENNReal NNReal

namespace OMAH4R2H1.EHP

theorem inverseSpeed_affine_target (p : ℂ[X]) (a b w : ℂ) (ha : a≠0) :
    inverseSpeed (C a*p+C b) w=
      (ENNReal.ofReal ‖a‖)⁻¹*inverseSpeed p ((w-b)/a) := by
  classical
  have htest (z : ℂ) : (C a*p+C b).eval z=w ↔ p.eval z=(w-b)/a := by
    simp only [eval_add,eval_mul,eval_C]
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linear_combination h
  have hder (z : ℂ) : (‖(C a*p+C b).derivative.eval z‖₊:ℝ≥0∞)=
      ENNReal.ofReal ‖a‖*(‖p.derivative.eval z‖₊:ℝ≥0∞) := by
    simp only [derivative_add,derivative_C_mul,derivative_C,add_zero,eval_mul,
      eval_C,nnnorm_mul,ENNReal.coe_mul]
    rw [ENNReal.coe_nnreal_eq,coe_nnnorm]
  simp only [inverseSpeed_eq_indicator_sum]
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases hz : p.eval z=(w-b)/a
  · simp only [htest,hz,ite_true]
    rw [hder,ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
  · simp only [htest,hz,ite_false,mul_zero]

theorem inverseSpeed_affine_target_unit (p : ℂ[X]) (a b w : ℂ) (ha : ‖a‖=1) :
    inverseSpeed (C a*p+C b) w=inverseSpeed p ((w-b)/a) := by
  rw [inverseSpeed_affine_target p a b w (norm_pos_iff.mp (by rw [ha]; norm_num)),ha]
  norm_num

end OMAH4R2H1.EHP

end

-- ported from EHP.PowerInverseSpeed
noncomputable section

open Polynomial Complex Set

open scoped ENNReal NNReal

namespace OMAH4R2H1.EHP

theorem inverseSpeed_X_pow (n : ℕ) (hn : 2 ≤ n) (w : ℂ) (hw : w ≠ 0) :
    inverseSpeed (X ^ n : ℂ[X]) w = ENNReal.ofReal (‖w‖ ^ ((n : ℝ)⁻¹ - 1)) := by
  classical
  let p : ℂ[X] := X ^ n
  have hn0 : 0 < n := by omega
  have hnp : 0 < p.natDegree := by simpa [p] using hn0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hreg : w ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    have hz : (n : ℂ) * ζ ^ (n - 1) = 0 := by
      simpa [p, IsCriticalPoint, derivative_X_pow] using hζ
    have hz0 : ζ = 0 := (pow_eq_zero_iff (by omega : n - 1 ≠ 0)).mp
      ((mul_eq_zero.mp hz).resolve_left hnC)
    have he0 : w = 0 := by simpa [p, hz0, hn0.ne'] using he.symm
    exact hw he0
  let r : ℝ := ‖w‖ ^ (n : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _
  have hrpow : r ^ n = ‖w‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne'
  have hroot (z : ℂ) (hz : p.eval z = w) : ‖z‖ = r := by
    have H : ‖z‖ ^ n = r ^ n := by
      rw [hrpow, ← norm_pow]
      congr 1
      simpa [p] using hz
    exact le_antisymm (le_of_pow_le_pow_left₀ hn0.ne' hr.le H.le)
      (le_of_pow_le_pow_left₀ hn0.ne' (norm_nonneg _) H.ge)
  have hdnorm (z : ℂ) (hz : p.eval z = w) :
      ‖p.derivative.eval z‖ = (n : ℝ) * r ^ (n - 1) := by
    simp [p, derivative_X_pow, norm_mul, norm_pow, hroot z hz]
  have hI : (p.eval ⁻¹' {w}).Finite := fiber_finite p hnp w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  have hcard : Fintype.card (p.eval ⁻¹' {w}) = n := by
    rw [Set.fintypeCard_eq_ncard]
    change {z : ℂ | p.eval z = w}.ncard = n
    simpa only [p, natDegree_X_pow] using regular_fiber_ncard p hnp w hreg
  have hterm (z : p.eval ⁻¹' {w}) :
      ((‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    have hd : ‖p.derivative.eval z.1‖ ≠ 0 := by rw [hdnorm z.1 z.2]; positivity
    simpa using (norm_ne_zero_iff.mp hd)
  have hfinite : inverseSpeed p w < ⊤ := by
    rw [inverseSpeed, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun z _ => (hterm z).lt_top)
  have hs : (inverseSpeed p w).toReal = 1 / r ^ (n - 1) := by
    rw [inverseSpeed, tsum_fintype, ENNReal.toReal_sum (fun z _ => hterm z)]
    simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnnorm]
    have hzval (z : p.eval ⁻¹' {w}) : ‖p.derivative.eval z.1‖ =
        (n : ℝ) * r ^ (n - 1) := hdnorm z.1 z.2
    simp_rw [hzval]
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    field_simp
  have he : 1 / r ^ (n - 1) = ‖w‖ ^ ((n : ℝ)⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    dsimp only [r]
    rw [← Real.rpow_mul (norm_nonneg w)]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  rw [← ENNReal.ofReal_toReal hfinite.ne, hs, he]

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicModelIntegral
noncomputable section

open Polynomial Complex Real MeasureTheory Set

open scoped ENNReal NNReal

namespace OMAH4R2H1.EHP

theorem cubic_model_integrand_identity (D : ℝ) (hD : 0<D) :
    2/D*(2/Real.sqrt D)^(-(2/3:ℝ))=
      (2:ℝ)^(1/3:ℝ)*D^(-(2/3:ℝ)) := by
  have hs := Real.sqrt_pos.mpr hD
  rw [Real.div_rpow (by norm_num) hs.le,Real.sqrt_eq_rpow,←Real.rpow_mul hD.le]
  norm_num
  have h2 : (2:ℝ)*2^(-(2/3:ℝ))=2^(1/3:ℝ) := by
    calc (2:ℝ)*2^(-(2/3:ℝ))=2^(1:ℝ)*2^(-(2/3:ℝ)) := by rw [Real.rpow_one]
         _=2^((1:ℝ)-(2/3:ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
         _=_ := by norm_num
  have hpow : D⁻¹*(D^(-(1/3:ℝ)))⁻¹=D^(-(2/3:ℝ)) := by
    rw [←Real.rpow_neg hD.le,neg_neg,←Real.rpow_neg_one,←Real.rpow_add hD]
    norm_num
  calc
    2/D*(2^(-(2/3:ℝ))/D^(-(1/3:ℝ)))=
        (2*2^(-(2/3:ℝ)))*(D⁻¹*(D^(-(1/3:ℝ)))⁻¹) := by ring
    _=_ := by rw [h2,hpow]

theorem cubic_model_kernel_integrable :
    Integrable (fun t : ℝ => (1+t^2)^(-(2/3:ℝ))) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (r:=4/3)
    (by norm_num)
  convert h using 1
  funext t
  norm_num [Real.norm_eq_abs,sq_abs]

theorem cubic_model_length_real_integral :
    length (model 3)=ENNReal.ofReal ((2:ℝ)^(1/3:ℝ)*
      ∫ t : ℝ, (1+t^2)^(-(2/3:ℝ))) := by
  let P : ℂ[X] := C I*X^3+C (-I)
  have hP : P=C I*model 3 := by
    dsimp only [P,model]
    simp only [map_neg,map_one]
    ring
  have hlen : length P=length (model 3) := by
    rw [hP,length_mul_unit (model 3) Complex.norm_I]
  have hd : P.natDegree=3 := by
    dsimp only [P]
    rw [natDegree_add_C,natDegree_C_mul I_ne_zero,natDegree_X_pow]
  have he := length_eq_real_circle_parameter_integral P (by rw [hd]; norm_num)
    I Complex.norm_I (by simp)
  rw [hlen] at he
  have hint (t : ℝ) :
      ENNReal.ofReal (‖I^2-1‖/‖1-I*(t:ℂ)‖^2)*
        inverseSpeed P (unitCircleRealParameter I t)=
      ENNReal.ofReal ((2:ℝ)^(1/3:ℝ)*(1+t^2)^(-(2/3:ℝ))) := by
    have hden := unitCircleRealParameter_real_no_pole I (by simp) t
    have ht : (unitCircleRealParameter I t- -I)/I=2/(1-I*(t:ℂ)) := by
      unfold unitCircleRealParameter
      field_simp
      linear_combination (norm := (ring_nf;simp)) 0
    have hn : ‖1-I*(t:ℂ)‖^2=1+t^2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply,pow_two]
    have hnorm : ‖1-I*(t:ℂ)‖=Real.sqrt (1+t^2) := by
      rw [←hn,Real.sqrt_sq (norm_nonneg _)]
    dsimp only [P]
    rw [inverseSpeed_affine_target_unit (X^3) I (-I) _ Complex.norm_I,ht,
      inverseSpeed_X_pow 3 (by norm_num) _ (div_ne_zero (by norm_num) hden),
      norm_div,Complex.norm_ofNat,hnorm]
    norm_num only [Complex.I_sq,show (-1:ℂ)-1= -2 by ring,norm_neg,Complex.norm_ofNat,
      Nat.cast_ofNat,show (3:ℝ)⁻¹-1= -(2/3:ℝ) by norm_num]
    rw [Real.sq_sqrt (by positivity : 0≤1+t^2),←ENNReal.ofReal_mul (by positivity : 0≤2/(1+t^2)),
      cubic_model_integrand_identity _ (by positivity)]
  rw [he]
  simp_rw [hint]
  rw [←ofReal_integral_eq_lintegral_ofReal
    (cubic_model_kernel_integrable.const_mul _) (Filter.Eventually.of_forall (fun _ => by positivity)),
    integral_const_mul]

theorem cubic_model_length_positive_integral :
    length (model 3)=ENNReal.ofReal ((2:ℝ)^(4/3:ℝ)*
      ∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ))) := by
  have he : (∫ t : ℝ, (1+t^2)^(-(2/3:ℝ)))=
      2*∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)) := by
    calc
      (∫ t : ℝ, (1+t^2)^(-(2/3:ℝ)))=
          ∫ t : ℝ, (1+|t|^2)^(-(2/3:ℝ)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by
          dsimp only
          congr 2
          exact (_root_.sq_abs t).symm)
      _=_ := integral_comp_abs (f:=fun t : ℝ => (1+t^2)^(-(2/3:ℝ)))
  rw [cubic_model_length_real_integral,he]
  congr 1
  rw [←mul_assoc,show (2:ℝ)^(1/3:ℝ)*2=2^(4/3:ℝ) by
    calc (2:ℝ)^(1/3:ℝ)*2=2^(1/3:ℝ)*2^(1:ℝ) := by rw [Real.rpow_one]
         _=2^((1/3:ℝ)+1) := (Real.rpow_add (by norm_num) _ _).symm
         _=_ := by norm_num]

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicKernelTail
noncomputable section

open Real MeasureTheory Set

namespace OMAH4R2H1.EHP

theorem cubic_kernel_bernoulli (s : ℝ) (hs : 0≤ s) :
    1-(2/3)*s≤(1+s)^(-(2/3:ℝ)) := by
  have hp : 0<1+s := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (by linarith : -1≤ s)
    (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)≤1)
  rw [Real.rpow_neg hp.le]
  have hq : 0<(1+s)^(2/3:ℝ) := Real.rpow_pos_of_pos hp _
  have ha : (1+(2/3)*s)⁻¹≤((1+s)^(2/3:ℝ))⁻¹ :=
    (inv_le_inv₀ (by positivity) hq).mpr hb
  have hsmall : 1-(2/3)*s≤(1+(2/3)*s)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  exact hsmall.trans ha

theorem cubic_kernel_tail_pointwise (t : ℝ) (ht : 0< t) :
    t^(-(4/3:ℝ))-(2/3)*t^(-(10/3:ℝ))≤(1+t^2)^(-(2/3:ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (cubic_kernel_bernoulli (t⁻¹^2) (by positivity))
    (Real.rpow_nonneg ht.le (-(4/3:ℝ)))
  have he : (1+t^2)^(-(2/3:ℝ))=
      t^(-(4/3:ℝ))*(1+t⁻¹^2)^(-(2/3:ℝ)) := by
    rw [show 1+t^2=t^2*(1+t⁻¹^2) by field_simp; ring,
      Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul ht.le]
    norm_num
  have hpow : t^(-(4/3:ℝ))*t⁻¹^2=t^(-(10/3:ℝ)) := by
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast ht.le,←Real.rpow_add ht]
    norm_num
  rw [he]
  refine le_trans (le_of_eq ?_) h
  linear_combination (2/3)*hpow

theorem cubic_kernel_tail_lower_bound (R : ℝ) (hR : 0< R) :
    3*R^(-(1/3:ℝ))-(2/7)*R^(-(7/3:ℝ))≤
      ∫ t in Ioi R, (1+t^2)^(-(2/3:ℝ)) := by
  have h4 := integrableOn_Ioi_rpow_of_lt (by norm_num : -(4/3:ℝ)< -1) hR
  have h10 := integrableOn_Ioi_rpow_of_lt (by norm_num : -(10/3:ℝ)< -1) hR
  have hmono := setIntegral_mono_on (h4.sub (h10.const_mul (2/3)))
    cubic_model_kernel_integrable.integrableOn measurableSet_Ioi
    (fun t ht => cubic_kernel_tail_pointwise t (hR.trans ht))
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub h4 (h10.const_mul (2/3)),integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : -(4/3:ℝ)< -1) hR,
    integral_Ioi_rpow_of_lt (by norm_num : -(10/3:ℝ)< -1) hR] at hmono
  norm_num at hmono
  linarith

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicNearIntegral
noncomputable section

open Real MeasureTheory Set

namespace OMAH4R2H1.EHP

theorem cubic_shifted_kernel_scaling (τ : ℝ) (hτ : 0< τ) :
    (∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))=
      τ^(-(1/3:ℝ))*(∫ t in (0:ℝ)..τ⁻¹, (1+t^2)^(-(2/3:ℝ))) := by
  have he (t : ℝ) : (τ^2+t^2)^(-(2/3:ℝ))=
      τ^(-(4/3:ℝ))*(1+(t/τ)^2)^(-(2/3:ℝ)) := by
    rw [show τ^2+t^2=τ^2*(1+(t/τ)^2) by field_simp <;> ring,
      Real.mul_rpow (sq_nonneg _) (by positivity),←Real.rpow_natCast_mul hτ.le]
    norm_num
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t : ℝ => (1+t^2)^(-(2/3:ℝ))) hτ.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  rw [←mul_assoc,show τ^(-(4/3:ℝ))*τ=τ^(-(1/3:ℝ)) by
    calc τ^(-(4/3:ℝ))*τ=τ^(-(4/3:ℝ))*τ^(1:ℝ) := by rw [Real.rpow_one]
         _=τ^(-(4/3:ℝ)+1) := (Real.rpow_add hτ _ _).symm
         _=_ := by norm_num]
  norm_num

theorem cubic_shifted_kernel_bound (τ : ℝ) (hτ : 0< τ) :
    (∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))≤
      τ^(-(1/3:ℝ))*((∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)))-
        3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ)) := by
  rw [cubic_shifted_kernel_scaling τ hτ]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
  have hi := intervalIntegral.integral_interval_add_Ioi
    (a:=(0:ℝ)) (b:=τ⁻¹) cubic_model_kernel_integrable.integrableOn
    cubic_model_kernel_integrable.integrableOn
  have ht := cubic_kernel_tail_lower_bound τ⁻¹ (inv_pos.mpr hτ)
  have hpow (a : ℝ) : (τ⁻¹)^(-a)=τ^a := by
    rw [Real.inv_rpow hτ.le,←Real.rpow_neg hτ.le,neg_neg]
  rw [hpow,hpow] at ht
  linarith

theorem cubic_comparison_near_one_bound (τ : ℝ) (hτ : 0< τ) (hτ1 : τ≤1) :
    (∫ t in (0:ℝ)..(Real.pi/2),
      cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))≤
      3*(1+τ^2)*τ^(-(1/3:ℝ))*
        ((∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)))-
          3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+(1+τ^2) := by
  have hL : 0<1+τ^2 := by positivity
  have hc : 0≤(1-τ^2)/(1+τ^2) := by
    apply div_nonneg _ hL.le
    nlinarith
  have hc1 : (1-τ^2)/(1+τ^2)<1 := by
    rw [div_lt_one hL]
    nlinarith [sq_pos_of_pos hτ]
  have hA (t : ℝ) : 0< τ^2+t^2 := by nlinarith [sq_pos_of_pos hτ,sq_nonneg t]
  have hB (t : ℝ) : 0<1+τ^2*t^2 := by positivity
  have hAc : Continuous (fun t : ℝ => (τ^2+t^2)^(-(2/3:ℝ))) :=
    (by fun_prop : Continuous (fun t : ℝ => τ^2+t^2)).rpow_const
      (fun t => Or.inl (hA t).ne')
  have hBc : Continuous (fun t : ℝ => (1+τ^2*t^2)^(-(1/3:ℝ))) :=
    (by fun_prop : Continuous (fun t : ℝ => 1+τ^2*t^2)).rpow_const
      (fun t => Or.inl (hB t).ne')
  have hBic : Continuous (fun t : ℝ => 1/(1+τ^2*t^2)) :=
    continuous_const.div (by fun_prop) (fun t => (hB t).ne')
  rw [cubic_comparison_integral_half_angle _ hc hc1]
  simp_rw [cubic_half_angle_integrand τ _ hτ]
  have hb : (∫ t in (0:ℝ)..1,
      (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))*(1+τ^2*t^2)^(-(1/3:ℝ))+
        1/(1+τ^2*t^2)))≤
      ∫ t in (0:ℝ)..1, (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))+1) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (((((hAc.const_mul 3).mul hBc).add hBic).const_mul _).intervalIntegrable _ _)
      ((((hAc.const_mul 3).add continuous_const).const_mul _).intervalIntegrable _ _)
    intro t _
    dsimp only [Pi.add_apply,Pi.mul_apply]
    have hbase : 1≤1+τ^2*t^2 := le_add_of_nonneg_right (by positivity)
    have hpower := Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num : -(1/3:ℝ)≤0)
    have hinv : 1/(1+τ^2*t^2)≤1 := (div_le_one (hB t)).mpr hbase
    apply mul_le_mul_of_nonneg_left _ hL.le
    have hpos : 0≤3*(τ^2+t^2)^(-(2/3:ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpower hpos]
  have hval : (∫ t in (0:ℝ)..1, (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))+1))=
      (1+τ^2)*(3*(∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))+1) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hAc.const_mul 3).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    norm_num
  rw [hval] at hb
  have hbound := mul_le_mul_of_nonneg_left (cubic_shifted_kernel_bound τ hτ)
    (show 0≤3*(1+τ^2) by positivity)
  nlinarith

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicScalarComparison
noncomputable section

open Real MeasureTheory Set

open scoped ENNReal

namespace OMAH4R2H1.EHP

theorem cubic_two_integrals_strict (τ s : ℝ) (hτ : 0< τ) (hτ1 : τ<1)
    (hs : 0≤ s) (hs3 : s^3=2*τ*(1-τ^2)/(1+τ^2)^2)
    (hb : 2*τ/(1+τ^2)≤5/7) :
    (2*s/3)*
      ((∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))+
       (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand ((2*τ/(1+τ^2))*Real.cos t)))<
      (length (model 3)).toReal := by
  let I := ∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ))
  have hI : 0≤ I := integral_nonneg (fun _ => by positivity)
  have hL : 0<1+τ^2 := by positivity
  have hm : 0<1-τ^2 := by nlinarith
  have hspos : 0< s := by
    have hp : 0< s^3 := hs3 ▸ div_pos (mul_pos (by positivity) hm) (sq_pos_of_pos hL)
    exact lt_of_le_of_ne hs (by intro he; simpa [←he] using hp.ne')
  have hnear := cubic_comparison_near_one_bound τ hτ hτ1.le
  have hsmall := cubic_comparison_integral_lt_eight (2*τ/(1+τ^2)) (by positivity) hb
  have hcancel1 : τ^(-(1/3:ℝ))*τ^(1/3:ℝ)=1 := by
    rw [←Real.rpow_add hτ]
    norm_num
  have hcancel7 : τ^(-(1/3:ℝ))*τ^(7/3:ℝ)=τ^2 := by
    rw [←Real.rpow_add hτ]
    norm_num
  have hrewrite :
      3*(1+τ^2)*τ^(-(1/3:ℝ))*(I-3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+
        (1+τ^2)+8=
      3*(1+τ^2)*τ^(-(1/3:ℝ))*I-(50/7)*τ^2+(6/7)*τ^4 := by
    linear_combination -9*(1+τ^2)*hcancel1+(6/7)*(1+τ^2)*hcancel7
  have hneg : -(50/7)*τ^2+(6/7)*τ^4<0 := by
    have hsqr : τ^2<1 := by nlinarith
    nlinarith [sq_pos_of_pos hτ,mul_lt_mul_of_pos_left hsqr (sq_pos_of_pos hτ)]
  have hsum :
      (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))+
       (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand ((2*τ/(1+τ^2))*Real.cos t))<
      3*(1+τ^2)*τ^(-(1/3:ℝ))*I := by
    change _≤3*(1+τ^2)*τ^(-(1/3:ℝ))*(I-3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+(1+τ^2) at hnear
    linarith
  have hcube : (τ^(-(1/3:ℝ)))^3=τ⁻¹ := by
    rw [←Real.rpow_mul_natCast hτ.le]
    norm_num [Real.rpow_neg_one]
  have hAPow : (2*s*(1+τ^2)*τ^(-(1/3:ℝ)))^3=16*(1-τ^4) := by
    simp only [mul_pow,hs3,hcube]
    field_simp
    ring
  have hBPow : ((2:ℝ)^(4/3:ℝ))^3=16 := by
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hAB : 2*s*(1+τ^2)*τ^(-(1/3:ℝ))≤(2:ℝ)^(4/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by norm_num : (3:ℕ)≠0)).mp
    rw [hAPow,hBPow]
    nlinarith [pow_nonneg hτ.le 4]
  rw [cubic_model_length_positive_integral,ENNReal.toReal_ofReal (by positivity)]
  change _<(2:ℝ)^(4/3:ℝ)*I
  calc
    _<(2*s/3)*(3*(1+τ^2)*τ^(-(1/3:ℝ))*I) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    _=(2*s*(1+τ^2)*τ^(-(1/3:ℝ)))*I := by ring
    _≤(2:ℝ)^(4/3:ℝ)*I := mul_le_mul_of_nonneg_right hAB hI

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicRealParameters
noncomputable section

open Real

namespace OMAH4R2H1.EHP

theorem cubic_real_parameters (C S : ℝ) (hC : 0≤ C) (hS : 0< S)
    (hCS : C^2+S^2=1) :
    ∃ a b τ : ℝ,
      0< b ∧ b≤ a ∧ 0< a ∧ a^2+b^2=1 ∧
      C=a^2-b^2 ∧ S=2*a*b ∧
      0< τ ∧ τ<1 ∧ a=(1-τ^2)/(1+τ^2) ∧
      b=2*τ/(1+τ^2) ∧ b≤5/7 := by
  have hC1 : C<1 := by nlinarith [sq_pos_of_pos hS]
  let a := Real.sqrt ((1+C)/2)
  let b := Real.sqrt ((1-C)/2)
  have ha : 0< a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0< b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a^2=(1+C)/2 := Real.sq_sqrt (by positivity)
  have hb2 : b^2=(1-C)/2 := Real.sq_sqrt (by linarith)
  have hba : b≤ a := by nlinarith
  have hab : a^2+b^2=1 := by linarith
  have hdiff : C=a^2-b^2 := by linarith
  have hprod : S=2*a*b := by
    apply (sq_eq_sq₀ hS.le (by positivity)).mp
    nlinarith [sq_nonneg (a^2-b^2),sq_nonneg (a^2+b^2),hCS]
  have hb1 : b<1 := by nlinarith [sq_pos_of_pos ha]
  let τ := b/(1+a)
  have hden : 0<1+a := by positivity
  have hτ : 0< τ := div_pos hb hden
  have hτ1 : τ<1 := by
    dsimp only [τ]
    rw [div_lt_one hden]
    linarith
  have hτden : 0<1+τ^2 := by positivity
  have haτ : a=(1-τ^2)/(1+τ^2) := by
    apply (eq_div_iff hτden.ne').mpr
    dsimp only [τ]
    field_simp
    linear_combination (a+1)*hab
  have hbτ : b=2*τ/(1+τ^2) := by
    apply (eq_div_iff hτden.ne').mpr
    dsimp only [τ]
    field_simp
    linear_combination hab
  have hbmax : b≤5/7 := by nlinarith
  exact ⟨a,b,τ,hb,hba,ha,hab,hdiff,hprod,hτ,hτ1,haτ,hbτ,hbmax⟩

end OMAH4R2H1.EHP

end

-- ported from EHP.ShortArcPolynomialInverse
noncomputable section

open Polynomial Complex Set Metric

open scoped Topology ENNReal

namespace OMAH4R2H1.EHP

theorem affineNormalizedPolynomial_unit_length (p : ℂ[X]) (a : ℂ) (ha : ‖a‖=1) :
    length (affineNormalizedPolynomial p a 0)=length p := by
  unfold affineNormalizedPolynomial
  rw [length_mul_unit _ (by simp only [norm_inv, norm_pow, ha, one_pow, inv_one])]
  exact length_comp_affine p ha 0

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicUnitNormalization
noncomputable section

open Polynomial Complex Real Set

namespace OMAH4R2H1.EHP

theorem rotate_unit_pair (b d : ℂ) (hd : d≠0)
    (hm : ‖b-d‖=1) (hp : ‖b+d‖=1) :
    ∃ r : ℂ, ‖r‖=1 ∧ r*b= -(‖b‖:ℂ) ∧ (r*d).re=0 := by
  by_cases hb : b=0
  · let r := I*(‖d‖:ℂ)/d
    have hdpos : 0<‖d‖ := norm_pos_iff.mpr hd
    have hr : ‖r‖=1 := by
      dsimp only [r]
      rw [norm_div,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hdpos,div_self hdpos.ne']
    have he : r*d=I*(‖d‖:ℂ) := by dsimp only [r]; field_simp
    refine ⟨r,hr,by simp [hb],?_⟩
    rw [he]
    simp
  · let C := ‖b‖
    have hC : 0< C := norm_pos_iff.mpr hb
    let r := -(C:ℂ)/b
    have hr : ‖r‖=1 := by
      dsimp only [r,C]
      rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hb)]
    have he : r*b= -(C:ℂ) := by dsimp only [r]; field_simp
    have hm' : ‖-(C:ℂ)-r*d‖^2=1 := by
      rw [←he,←mul_sub,norm_mul,hr,one_mul,hm]
      norm_num
    have hp' : ‖-(C:ℂ)+r*d‖^2=1 := by
      rw [←he,←mul_add,norm_mul,hr,one_mul,hp]
      norm_num
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,
      neg_re,neg_im,ofReal_re,ofReal_im,neg_zero,zero_add,zero_sub] at hm' hp'
    have hprod : C*(r*d).re=0 := by nlinarith
    exact ⟨r,hr,he,(mul_eq_zero.mp hprod).resolve_left hC.ne'⟩

theorem cubic_normal_source_rotation (ζ b a : ℂ) (ha : a≠0) :
    affineNormalizedPolynomial (cubicNormalPolynomial ζ b) a 0=
      cubicNormalPolynomial (ζ/a) (b/a^3) := by
  apply Polynomial.funext
  intro z
  rw [affineNormalizedPolynomial_eval,(cubicNormalPolynomial_normalization ζ b).2.1]
  simp only [cubicNormalPolynomial_eval,add_zero]
  field_simp <;> ring

theorem cubicNormalPolynomial_neg (ζ b : ℂ) :
    cubicNormalPolynomial (-ζ) b=cubicNormalPolynomial ζ b := by
  simp only [cubicNormalPolynomial,neg_sq]

theorem cubic_unit_normalization (ζ b : ℂ) (hζ : ζ≠0)
    (hm : ‖b-2*ζ^3‖=1) (hp : ‖b+2*ζ^3‖=1) :
    ∃ ζ' : ℂ, ∃ C S : ℝ,
      length (cubicNormalPolynomial ζ b)=length (cubicNormalPolynomial ζ' (-(C:ℂ))) ∧
      0≤ C ∧ 0< S ∧ C^2+S^2=1 ∧ 2*ζ'^3=(S:ℂ)*I := by
  let d := 2*ζ^3
  have hd : d≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hζ)
  obtain ⟨r,hr,hrb,hrd⟩ := rotate_unit_pair b d hd hm hp
  obtain ⟨a,ha3⟩ := IsAlgClosed.exists_pow_nat_eq r⁻¹ (by norm_num : 0<(3:ℕ))
  have han3 : ‖a‖^3=1 := by rw [←norm_pow,ha3,norm_inv,hr,inv_one]
  have han : ‖a‖=1 :=
    (pow_left_inj₀ (norm_nonneg a) zero_le_one (by norm_num : (3:ℕ)≠0)).mp
      (by simpa only [one_pow] using han3)
  have ha : a≠0 := norm_ne_zero_iff.mp (by rw [han]; norm_num)
  let ζ₀ := ζ/a
  have hζ₀ : ζ₀≠0 := div_ne_zero hζ ha
  have hval : 2*ζ₀^3=r*d := by
    dsimp only [ζ₀,d]
    rw [div_pow,ha3,div_inv_eq_mul]
    ring
  have hb : b/a^3= -(‖b‖:ℂ) := by rw [ha3,div_inv_eq_mul,mul_comm,hrb]
  have hlen : length (cubicNormalPolynomial ζ₀ (-(‖b‖:ℂ)))=
      length (cubicNormalPolynomial ζ b) := by
    rw [←hb,←cubic_normal_source_rotation ζ b a ha,
      affineNormalizedPolynomial_unit_length _ a han]
  have hnorm : ‖r*d‖=‖d‖ := by rw [norm_mul,hr,one_mul]
  have hid : |(r*d).im|=‖d‖ := by
    have he : r*d=((r*d).im:ℂ)*I := by
      have hh := (Complex.re_add_im (r*d)).symm
      simpa only [hrd,ofReal_zero,zero_add] using hh
    conv_rhs => rw [←hnorm,he]
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hS : 0<‖d‖ := norm_pos_iff.mpr hd
  have hCS : ‖b‖^2+‖d‖^2=1 := (cubic_unit_critical_relations ζ b hm hp).1
  by_cases him : 0≤(r*d).im
  · refine ⟨ζ₀,‖b‖,‖d‖,hlen.symm,norm_nonneg _,hS,hCS,?_⟩
    rw [hval]
    apply Complex.ext
    · simp [hrd]
    · rw [abs_of_nonneg him] at hid
      calc (r*d).im = ‖d‖ := hid
           _ = ((‖d‖:ℂ)*I).im := by simp
  · refine ⟨-ζ₀,‖b‖,‖d‖,?_,norm_nonneg _,hS,hCS,?_⟩
    · rw [cubicNormalPolynomial_neg]
      exact hlen.symm
    · rw [show 2*(-ζ₀)^3= -(2*ζ₀^3) by ring,hval]
      apply Complex.ext
      · simp [hrd]
      · rw [abs_of_nonpos (le_of_not_ge him)] at hid
        calc (-(r*d)).im = -(r*d).im := neg_im _
             _ = ‖d‖ := hid
             _ = ((‖d‖:ℂ)*I).im := by simp

end OMAH4R2H1.EHP

end

-- ported from EHP.CubicStrictComparison
noncomputable section

open Polynomial Complex Real MeasureTheory Set

open scoped ENNReal

namespace OMAH4R2H1.EHP

theorem cubic_normalized_distinct_strict (ζ : ℂ) (C S : ℝ)
    (hC : 0≤ C) (hS : 0< S) (hCS : C^2+S^2=1) (hζ3 : 2*ζ^3=(S:ℂ)*I) :
    length (cubicNormalPolynomial ζ (-(C:ℂ)))< length (model 3) := by
  obtain ⟨a,b,τ,hb,hba,ha,hab,hdiff,hprod,hτ,hτ1,haτ,hbτ,hbmax⟩ :=
    cubic_real_parameters C S hC hS hCS
  let q : ℂ := -(C:ℂ)+(S:ℂ)*I
  let v₁ : ℂ := (b:ℂ)+(a:ℂ)*I
  let v₂ : ℂ := (a:ℂ)-(b:ℂ)*I
  have hζ : ζ≠0 := by
    intro h
    have hi := congrArg Complex.im hζ3
    simp [h] at hi
    linarith
  have hq : q= -(C:ℂ)+2*ζ^3 := by rw [hζ3]
  have hqp : q*(-(C:ℂ)-2*ζ^3)=1 := by
    rw [hζ3]
    dsimp only [q]
    apply Complex.ext <;>
      simp only [mul_re,mul_im,add_re,add_im,sub_re,sub_im,neg_re,neg_im,
        ofReal_re,ofReal_im,I_re,I_im,one_re,one_im] <;> nlinarith
  have hqn : ‖q‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg q) zero_le_one).mp
    rw [Complex.sq_norm]
    dsimp only [q]
    simp only [Complex.normSq_apply,add_re,add_im,neg_re,neg_im,mul_re,mul_im,
      ofReal_re,ofReal_im,I_re,I_im]
    nlinarith
  have hqi : q.im≠0 := by dsimp only [q]; simpa using hS.ne'
  have hvp : ‖v₁‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg v₁) zero_le_one).mp
    rw [Complex.sq_norm]
    dsimp only [v₁]
    simp only [Complex.normSq_apply,add_re,add_im,mul_re,mul_im,
      ofReal_re,ofReal_im,I_re,I_im]
    nlinarith
  have hvm : ‖v₂‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg v₂) zero_le_one).mp
    rw [Complex.sq_norm]
    dsimp only [v₂]
    simp only [Complex.normSq_apply,sub_re,sub_im,mul_re,mul_im,
      ofReal_re,ofReal_im,I_re,I_im]
    nlinarith
  have hvip : v₁.im≠0 := by dsimp only [v₁]; simpa using ha.ne'
  have hvim : v₂.im≠0 := by dsimp only [v₂]; simpa using hb.ne'
  have hvrp : v₁.re=b := by simp [v₁]
  have hvrm : v₂.re=a := by simp [v₂]
  have hv2p : v₁^2=q := by
    dsimp only [v₁,q]
    apply Complex.ext <;>
      simp only [pow_two,add_re,add_im,neg_re,neg_im,mul_re,mul_im,
        ofReal_re,ofReal_im,I_re,I_im] <;> nlinarith
  have hv2m : v₂^2= -q := by
    dsimp only [v₂,q]
    apply Complex.ext <;>
      simp only [pow_two,sub_re,sub_im,add_re,add_im,neg_re,neg_im,mul_re,mul_im,
        ofReal_re,ofReal_im,I_re,I_im] <;> nlinarith
  have hbound := cubic_normal_length_le_two_integrals ζ (-(C:ℂ)) q v₁ v₂
    hζ hq hqp hqn hqi hvp hvm hvip hvim (by rw [hvrp]; exact hb.le)
    (by rw [hvrm]; exact ha.le) hv2p hv2m
  rw [hvrp,hvrm,add_comm] at hbound
  have hζnorm : ‖ζ‖^3=a*b := by
    have hh := congrArg norm hζ3
    rw [norm_mul,norm_pow,Complex.norm_ofNat,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hS,norm_I,mul_one,hprod] at hh
    linarith
  have hs3 : ‖ζ‖^3=2*τ*(1-τ^2)/(1+τ^2)^2 := by
    rw [hζnorm,haτ,hbτ]
    field_simp
  have hstrict := cubic_two_integrals_strict τ ‖ζ‖ hτ hτ1 (norm_nonneg _) hs3
    (by rw [←hbτ]; exact hbmax)
  rw [←haτ,←hbτ] at hstrict
  have ha1 : a<1 := by nlinarith [sq_pos_of_pos hb]
  have hb1 : b<1 := by nlinarith [sq_pos_of_pos ha]
  have hnonneg : 0≤(2*‖ζ‖/3)*
      ((∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (a*Real.cos t))+
       (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (b*Real.cos t))) :=
    mul_nonneg (by positivity) (add_nonneg (cubic_comparison_integral_nonneg a ha.le ha1)
      (cubic_comparison_integral_nonneg b hb.le hb1))
  have hf : length (model 3)≠⊤ :=
    (length_lt_top _ (by
      change 0 < (X^3-Polynomial.C (1:ℂ)).natDegree
      rw [natDegree_X_pow_sub_C]
      norm_num)).ne
  apply lt_of_le_of_lt hbound
  conv_rhs => rw [←ENNReal.ofReal_toReal hf]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mpr hstrict

theorem cubic_unit_distinct_strict (ζ b : ℂ) (hζ : ζ≠0)
    (hm : ‖b-2*ζ^3‖=1) (hp : ‖b+2*ζ^3‖=1) :
    length (cubicNormalPolynomial ζ b)< length (model 3) := by
  obtain ⟨ζ',C,S,hlen,hC,hS,hCS,hζ3⟩ := cubic_unit_normalization ζ b hζ hm hp
  rw [hlen]
  exact cubic_normalized_distinct_strict ζ' C S hC hS hCS hζ3

end OMAH4R2H1.EHP

end

-- ported from EHP.Wrapper
noncomputable section

open Polynomial

namespace OMAH4R2H1.EHP

theorem cubic_unit_two_values_strict (q : ℂ[X]) (hq : q.Monic) (hd : q.natDegree = 3)
    (hunit : ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1)
    (htwo : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) :
    length q < length (model 3) := by
  obtain ⟨hcm, hcd, hcc, hcl⟩ := centeredPolynomial_spec q hq (by omega)
  obtain ⟨ζ, hform⟩ := centered_cubic_normal_form (centeredPolynomial q) hcm (hcd.trans hd) hcc
  set p := centeredPolynomial q with hpdef
  set s := centeringShift q
  have hcv : criticalValues p = {p.coeff 0 - 2 * ζ ^ 3, p.coeff 0 + 2 * ζ ^ 3} := by
    conv_lhs => rw [hform]
    exact cubicNormalPolynomial_critical_values ζ (p.coeff 0)
  -- critical values of `p` are critical values of `q`
  have hpq : ∀ v ∈ criticalValues p, ∃ x, q.derivative.IsRoot x ∧ q.eval x = v := by
    rintro v ⟨w, hw, rfl⟩
    have hw' : IsCriticalPoint (q.comp (X + C s)) ((w + s) - s) := by
      rw [add_sub_cancel_right]; exact hw
    refine ⟨w + s, (isCriticalPoint_comp_translate q s (w + s)).mp hw', ?_⟩
    simp only [p, centeredPolynomial, s, eval_comp, eval_add, eval_X, eval_C]
  -- critical values of `q` are critical values of `p`
  have hqp : ∀ x, q.derivative.IsRoot x → q.eval x ∈ criticalValues p := by
    intro x hx
    refine ⟨x - s, (isCriticalPoint_comp_translate q s x).mpr hx, ?_⟩
    simp only [p, centeredPolynomial, s, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  have hnorm : ∀ v ∈ criticalValues p, ‖v‖ = 1 := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := hpq v hv
    exact hunit x hx
  have hm : ‖p.coeff 0 - 2 * ζ ^ 3‖ = 1 := hnorm _ (by rw [hcv]; simp)
  have hp : ‖p.coeff 0 + 2 * ζ ^ 3‖ = 1 := hnorm _ (by rw [hcv]; simp)
  have hζ : ζ ≠ 0 := by
    rintro rfl
    obtain ⟨x, y, hx, hy, hxy⟩ := htwo
    have h1 := hqp x hx
    have h2 := hqp y hy
    rw [hcv] at h1 h2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      add_zero, Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at h1 h2
    exact hxy (h1.trans h2.symm)
  have hlt := cubic_unit_distinct_strict ζ (p.coeff 0) hζ hm hp
  rw [← hform, hcl] at hlt
  exact hlt

end OMAH4R2H1.EHP

end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2.H1 := by
  intro q hq hd hunit htwo
  exact le_of_lt (OMAH4R2H1.EHP.cubic_unit_two_values_strict q hq hd hunit htwo)
