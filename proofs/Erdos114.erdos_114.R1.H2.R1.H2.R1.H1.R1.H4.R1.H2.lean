import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib
noncomputable section
-- ===== EHP.Certificates.DerivativeDescentData =====
section
open Finset
namespace EHP.Certificates
def samplingPiLower : ℚ := 31415926/10000000
def samplingPiUpper : ℚ := 31415927/10000000
def samplingAngleUpper (k : ℕ) : ℚ := samplingPiUpper/(2*(k:ℚ))
def samplingSinLower (k : ℕ) : ℚ :=
  samplingPiLower/(2*(k:ℚ))-(samplingAngleUpper k)^3/6
def samplingCosLower (k : ℕ) : ℚ := 1-(samplingAngleUpper k)^2/2
namespace DerivativeDescentStep
end DerivativeDescentStep
end EHP.Certificates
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
      by_cases hrr : r   <   R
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
theorem inverse_distance_superlevel (a : ℂ) (t : ℝ) (ht : 0   <   t) :
    {z : ℂ | t   <   ‖z-a‖⁻¹} = ball a t⁻¹ \ {a} := by
  ext z
  by_cases hz : z=a
  · simp [hz,ht.le]
  have hn : 0   <   ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  simp only [Set.mem_setOf_eq,Set.mem_sdiff,Set.mem_singleton_iff,mem_ball,dist_eq_norm,
    hz,not_false_eq_true,and_true]
  rw [inv_eq_one_div,lt_div_iff₀ hn,inv_eq_one_div,lt_div_iff₀ ht]
  constructor <;> intro h <;> nlinarith
theorem inverse_distance_superlevel_measure (a : ℂ) (t : ℝ) (ht : 0   <   t)
    (S : Set ℂ) :
    (volume.restrict S) {z : ℂ | t   <   ‖z-a‖⁻¹} = volume (ball a t⁻¹ ∩ S) := by
  rw [inverse_distance_superlevel a t ht,
    Measure.restrict_apply (measurableSet_ball.diff (measurableSet_singleton a))]
  rw [show (ball a t⁻¹ \ {a}) ∩ S=(ball a t⁻¹ ∩ S) \ {a} by ext z; simp; tauto]
  exact measure_sdiff_null' (measure_mono_null Set.inter_subset_right (measure_singleton a))
theorem inverse_distance_rearrangement (a : ℂ) (R : ℝ) (hR : 0   <   R)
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
theorem root_enumeration_directional_logarithmic_derivative (P : ℂ[X]) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots)
    (u z : ℂ) (hz : P.eval z ≠ 0) :
    u * P.derivative.eval z / P.eval z = ∑ j, u / (z - ξ j) := by
  rw [mul_div_assoc, root_enumeration_logarithmic_derivative P ξ hξ z hz,
    Finset.mul_sum]
  simp only [mul_one_div]
end EHP
end
-- ===== EHP.LogDerivativeDisk =====
section
open Polynomial MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem lintegral_logDerivative_disk_le (p : ℂ[X]) (hp : p≠0)
    (b : ℂ) (R : ℝ) (hR : 0   <   R) :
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
    (b : ℂ) (R : ℝ) (hR : 0   <   R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖)
      (volume.restrict (closedBall b R)) from (by fun_prop : Measurable
        (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => norm_nonneg _))).mp
  exact ne_of_lt ((lintegral_logDerivative_disk_le p hp b R hR).trans_lt ENNReal.ofReal_lt_top)
end EHP
end
-- ===== EHP.RootProjectionAverage =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
def rootTriangleDefect {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℝ :=
  (∑ j, ‖1 / (z - ξ j)‖) - ‖∑ j, 1 / (z - ξ j)‖
theorem rootTriangleDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    0 ≤ rootTriangleDefect ξ z := by
  exact sub_nonneg.mpr (norm_sum_le _ _)
theorem measurable_rootTriangleDefect {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (rootTriangleDefect ξ) := by
  unfold rootTriangleDefect
  fun_prop
end EHP
end
-- ===== EHP.WeightedRootEnergy =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ j, w j * ‖1 / (z - ξ j)‖) -
    ‖∑ j, w j • (1 / (z - ξ j))‖
theorem weightedRootDefect_one {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    weightedRootDefect ξ (fun _ => 1) z = rootTriangleDefect ξ z := by
  simp [weightedRootDefect, rootTriangleDefect]
/-- The nonnegative root energy is kept in ENNReal until its finiteness
has been proved, so no divergent integral is converted to a real number. -/
def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ *
    ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)
end EHP
end
-- ===== EHP.RootEnergyDisk =====
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal
namespace EHP
theorem integrable_inverse_distance_closedBall (a b : ℂ) (R : ℝ) (hR : 0  <  R) :
    IntegrableOn (fun z : ℂ => ‖z-a‖⁻¹) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖z-a‖⁻¹)
      (volume.restrict (closedBall b R)) from (by fun_prop :
        Measurable (fun z : ℂ => ‖z-a‖⁻¹)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))).mp
  exact ne_of_lt ((inverse_distance_rearrangement a R hR _ measurableSet_closedBall
    (by simp)).trans_lt ENNReal.ofReal_lt_top)
theorem integral_inverse_distance_closedBall_le (a b : ℂ) (R : ℝ) (hR : 0  <  R) :
    (∫ z in closedBall b R, ‖z-a‖⁻¹) ≤ 2*Real.pi*R := by
  have h := inverse_distance_rearrangement a R hR (closedBall b R)
    measurableSet_closedBall (by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_inverse_distance_closedBall a b R hR)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
theorem rootTriangleDefect_integrable_disk {m : ℕ} (ξ : Fin m → ℂ)
    (b : ℂ) (R : ℝ) (hR : 0  <  R) :
    IntegrableOn (rootTriangleDefect ξ) (closedBall b R) := by
  have hsum : IntegrableOn (fun z : ℂ => ∑ j, ‖z-ξ j‖⁻¹) (closedBall b R) :=
    integrable_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) b R hR)
  apply hsum.mono' (measurable_rootTriangleDefect ξ).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (rootTriangleDefect_nonneg ξ z)]
  dsimp only [rootTriangleDefect]
  simp only [norm_div,norm_one,one_div,norm_inv]
  simpa only [one_div] using sub_le_self (∑ j, ‖z-ξ j‖⁻¹)
    (norm_nonneg (∑ j, (1:ℂ)/(z-ξ j)))
theorem root_energy_disk_bound (p : ℂ[X]) (hp : p≠0)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (T : ℝ) (hT : 0  <  T) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤ 
      2*(p.natDegree:ℝ)*T-
        (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖)/Real.pi := by
  classical
  have hsum : IntegrableOn (fun z : ℂ => ∑ j, ‖z-ξ j‖⁻¹) (closedBall 0 T) :=
    integrable_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) 0 T hT)
  have hV := integrable_logDerivative_norm_disk p hp 0 T hT
  have hae : ∀ᵐ z : ℂ, p.eval z≠0 :=
    compl_mem_ae_iff.mpr ((Polynomial.finite_setOfPred_isRoot hp).measure_zero volume)
  have he : (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)=
      (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹)-
        (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖) := by
    rw [← integral_sub hsum hV]
    apply integral_congr_ae
    filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    rw [root_enumeration_logarithmic_derivative p ξ hξ z hz]
    simp only [rootTriangleDefect,norm_div,norm_one,one_div,norm_inv]
  have hs : (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹) ≤ 
      2*Real.pi*(p.natDegree:ℝ)*T := by
    rw [integral_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) 0 T hT)]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => integral_inverse_distance_closedBall_le (ξ j) 0 T hT)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_comm,mul_left_comm,mul_assoc] using hh
  rw [he,sub_div]
  have hh := (div_le_div_of_nonneg_right hs Real.pi_pos.le)
  have heq : (2*Real.pi*(p.natDegree:ℝ)*T)/Real.pi=2*(p.natDegree:ℝ)*T := by
    field_simp
  rw [heq] at hh
  exact sub_le_sub_right hh _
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
theorem sampledSine_periodic (k : ℕ) (hk : 0   <   k) :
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
theorem sampledSine_formula (k : ℕ) (hk : 0   <   k) (v : ℝ)
    (hv : v ∈ Icc (0 : ℝ) Real.pi) :
    sampledSine k v = Real.cos ((v-Real.pi/2)/(k : ℝ)) /
      ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsin : 0   <   Real.sin (Real.pi/(2*(k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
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
theorem sampledSine_denominator_pos (k : ℕ) (hk : 0   <   k) :
    0   <   (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply mul_pos hkR
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
theorem sampledSine_bounds (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    Real.cos (Real.pi/(2*(k : ℝ)))/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) ≤ 
      sampledSine k v ∧
    sampledSine k v ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  obtain ⟨u,hu,he⟩ := (sampledSine_periodic k hk).exists_mem_Ico₀ Real.pi_pos v
  rw [he, sampledSine_formula k hk u ⟨hu.1,hu.2.le⟩]
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : |(u-Real.pi/2)/(k : ℝ)| ≤ Real.pi/(2*(k : ℝ)) := by
    rw [abs_div, abs_of_pos hkR, show Real.pi/(2*(k : ℝ)) = (Real.pi/2)/(k : ℝ) by ring]
    apply (div_le_div_iff_of_pos_right hkR).mpr
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  have hδ : Real.pi/(2*(k : ℝ)) ≤ Real.pi := by
    apply (div_le_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((u-Real.pi/2)/(k : ℝ))) hδ ha
  rw [Real.cos_abs] at hc
  exact ⟨div_le_div_of_nonneg_right hc (sampledSine_denominator_pos k hk).le,
    div_le_div_of_nonneg_right (Real.cos_le_one _) (sampledSine_denominator_pos k hk).le⟩
end EHP
end
-- ===== EHP.SampledFourier =====
section
open Real Set MeasureTheory
open scoped Real BigOperators
namespace EHP
theorem sampled_fourier_denominator_ne (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2 ≠ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (1 : ℝ) ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  nlinarith
def sampledSineCircle (k : ℕ) (hk : 0   <   k) : C(AddCircle Real.pi, ℂ) where
  toFun := ((sampledSine_periodic k hk).comp Complex.ofReal).lift
  continuous_toFun := continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp (continuous_sampledSine k))
@[simp] theorem sampledSineCircle_coe (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    sampledSineCircle k hk (v : AddCircle Real.pi) = (sampledSine k v : ℂ) := by
  rfl
theorem sampled_fourier_integral (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      2/(1-4*(k : ℂ)^2*(q : ℂ)^2) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdenC : (1 : ℂ)-4*(k : ℂ)^2*(q : ℂ)^2 ≠ 0 := by
    exact_mod_cast sampled_fourier_denominator_ne k hk q
  have hsR : Real.sin (Real.pi/(2*(k : ℝ))) ≠ 0 := by
    intro hz
    have hpos := sampledSine_denominator_pos k hk
    rw [hz,mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hsC : Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ))) ≠ 0 := by
    have hcast : (Real.sin (Real.pi/(2*(k : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsR
    simpa only [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using hcast
  let D : ℂ := (k : ℂ)*Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ)))
  have hD : D ≠ 0 := mul_ne_zero hkC hsC
  let A (z : ℂ) := (z-(Real.pi : ℂ)/2)/(k : ℂ)
  let H (z : ℂ) := ((k : ℂ)*Complex.sin (A z)-
      2*Complex.I*(k : ℂ)^2*(q : ℂ)*Complex.cos (A z))*
    Complex.exp (-2*Complex.I*(q : ℂ)*z)/(D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
  let g (v : ℝ) := Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*Complex.cos (A v)/D
  have hd (z : ℂ) : HasDerivAt H
      (Complex.exp (-2*Complex.I*(q : ℂ)*z)*Complex.cos (A z)/D) z := by
    have hA : HasDerivAt A (1/(k : ℂ)) z :=
      ((hasDerivAt_id z).sub_const ((Real.pi : ℂ)/2)).div_const (k : ℂ)
    have hs := (Complex.hasDerivAt_sin (A z)).comp z hA
    have hc := (Complex.hasDerivAt_cos (A z)).comp z hA
    have he := (Complex.hasDerivAt_exp (-2*Complex.I*(q : ℂ)*z)).comp z
      ((hasDerivAt_id z).const_mul (-2*Complex.I*(q : ℂ)))
    have h := (((hs.const_mul (k : ℂ)).sub
      (hc.const_mul (2*Complex.I*(k : ℂ)^2*(q : ℂ)))).mul he).div_const
      (D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    all_goals try rfl
    dsimp only [Function.comp_apply, Pi.sub_apply]
    apply (div_eq_div_iff hD (mul_ne_zero hD hdenC)).mpr
    field_simp [hkC]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hi : IntervalIntegrable g volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [g,A]
    fun_prop
  have hreplace : (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      ∫ v in (0 : ℝ)..Real.pi, g v := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [sampledSine_formula k hk v (by simpa only [uIcc_of_le Real.pi_pos.le] using hv)]
    dsimp [g,A,D]
    push_cast
    ring
  rw [hreplace, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => (hd (v : ℂ)).comp_ofReal) hi]
  have he : Complex.exp (-2*Complex.I*(q : ℂ)*(Real.pi : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-q) using 1
    push_cast
    congr 1
    ring
  dsimp [H,A]
  rw [he]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show ((Real.pi : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      (Real.pi : ℂ)/(2*(k : ℂ)) by ring,
    show ((0 : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      -((Real.pi : ℂ)/(2*(k : ℂ))) by ring,
    Complex.sin_neg, Complex.cos_neg]
  dsimp [D]
  rw [← sub_div]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hkC hsC) hdenC) hdenC).mpr
  ring
end EHP
end
-- ===== EHP.Certificates.TrigTaylor =====
section
open scoped BigOperators
namespace EHP
/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)
theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩
def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)
/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y| ≤ 1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)| ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ) ≠ x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)
theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))
end EHP
end
-- ===== EHP.SampledFourierSeries =====
section
open Real Set MeasureTheory Filter
open scoped Real BigOperators
namespace EHP
local instance : Fact (0  <  Real.pi) := ⟨Real.pi_pos⟩
theorem sampledSineCircle_fourierCoeff (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    fourierCoeff (sampledSineCircle k hk) q =
      ((2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  have hfourier (v : ℝ) : @fourier Real.pi (-q) (v : AddCircle Real.pi) =
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  simp_rw [hfourier, sampledSineCircle_coe, smul_eq_mul]
  rw [sampled_fourier_integral k hk q]
  push_cast
  rw [Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
theorem sampled_fourier_coefficient_norm_bound (k : ℕ) (hk : 0   <   k)
    (q : ℤ) (hq : q ≠ 0) :
    ‖fourierCoeff (sampledSineCircle k hk) q‖ ≤ 
      (2/Real.pi)*(1/(q : ℝ)^2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (q : ℝ)^2 ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  have hneg : (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2   <   0 := by nlinarith
  rw [sampledSineCircle_fourierCoeff, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_neg hneg]
  rw [abs_of_pos (by norm_num : (0 : ℝ)   <   2)]
  rw [show -((1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2)=4*(k : ℝ)^2*(q : ℝ)^2-1 by ring]
  calc
    _ = (2/Real.pi)*(1/(4*(k : ℝ)^2*(q : ℝ)^2-1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
theorem summable_sampled_fourier_coefficients (k : ℕ) (hk : 0   <   k) :
    Summable (fourierCoeff (sampledSineCircle k hk)) := by
  have hs := (Real.summable_one_div_int_pow.mpr (by norm_num : 1   <   (2 : ℕ))).mul_left
    (2/Real.pi)
  apply hs.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with q hq
  exact sampled_fourier_coefficient_norm_bound k hk q hq
theorem sampledSine_complex_fourier_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℤ =>
      (((2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)) : ℝ) : ℂ)*
        Complex.exp (2*Complex.I*(q : ℂ)*(v : ℂ))))
      (sampledSine k v : ℂ) := by
  have h := has_pointwise_sum_fourier_series_of_summable
    (summable_sampled_fourier_coefficients k hk) (v : AddCircle Real.pi)
  rw [sampledSineCircle_coe] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  rw [sampledSineCircle_fourierCoeff, smul_eq_mul, fourier_coe_apply]
  congr 2
  field_simp
theorem sampledSine_real_fourier_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℤ =>
      (2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)))*Real.cos (2*(q : ℝ)*v))
      (sampledSine k v) := by
  have h := Complex.hasSum_re (sampledSine_complex_fourier_series k hk v)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  norm_num [Complex.mul_re, Complex.mul_im]
theorem sampledSine_cosine_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℕ =>
      (4/(Real.pi*(4*(k : ℝ)^2*((q : ℝ)+1)^2-1)))*
        Real.cos (2*((q : ℝ)+1)*v))
      (2/Real.pi-sampledSine k v) := by
  have h := (sampledSine_real_fourier_series k hk v).nat_add_neg
  have hs := (hasSum_nat_add_iff' 1).mpr h
  have hn := hs.neg
  convert hn using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  · funext q
    push_cast
    rw [show 2*(-((q : ℝ)+1))*v = -(2*((q : ℝ)+1)*v) by ring, Real.cos_neg]
    simp only [neg_sq]
    rw [show (1 : ℝ)-4*(k : ℝ)^2*((q : ℝ)+1)^2 =
      -(4*(k : ℝ)^2*((q : ℝ)+1)^2-1) by ring, mul_neg, div_neg]
    ring
  · norm_num
theorem sampledSine_cosine_coefficient_sum (k : ℕ) (hk : 0   <   k) :
    HasSum (fun q : ℕ => 4/(Real.pi*(4*(k : ℝ)^2*((q : ℝ)+1)^2-1)))
      (2/Real.pi-Real.cos (Real.pi/(2*(k : ℝ)))/
        ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))) := by
  have h := sampledSine_cosine_series k hk 0
  rw [sampledSine_formula k hk 0 ⟨le_rfl,Real.pi_pos.le⟩] at h
  rw [show ((0 : ℝ)-Real.pi/2)/(k : ℝ)=-(Real.pi/(2*(k : ℝ))) by ring,
    Real.cos_neg] at h
  simpa only [mul_zero,Real.cos_zero,mul_one] using h
end EHP
end
-- ===== EHP.SampledInterior =====
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampledSine_upper_error_nonneg (k : ℕ) (hk : 0   <   k) :
    0 ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))-2/Real.pi := by
  have hd := sampledSine_denominator_pos k hk
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hsin := Real.sin_le (by positivity : 0 ≤ Real.pi/(2*(k : ℝ)))
  have he : (k : ℝ)*(Real.pi/(2*(k : ℝ)))=Real.pi/2 := by field_simp
  have hD : (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) ≤ Real.pi/2 := by
    calc
      _ ≤ (k : ℝ)*(Real.pi/(2*(k : ℝ))) := mul_le_mul_of_nonneg_left hsin hkR.le
      _ = _ := he
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ Real.pi_pos hd).mpr
  linarith
theorem sampled_interior_integrable (p : ℂ[X]) (hp : p≠0) (k : ℕ) (hk : 0   <   k)
    (ψ R : ℝ) (hR : 0   <   R) :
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
theorem inverse_disk_nonzero (v : ℂ) (r : ℝ) (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    1-v≠0 := by
  intro h
  have he : v=1 := (sub_eq_zero.mp h).symm
  rw [he,norm_one] at hv
  linarith
theorem inverse_disk_realpart_bound (v : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    1/(1+r) ≤ ((1-v)⁻¹).re := by
  have hne := inverse_disk_nonzero v r hr1 hv
  have hd : 0   <   Complex.normSq (1-v) := Complex.normSq_pos.mpr hne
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
  apply (div_le_div_iff₀ (by positivity : 0   <   1+r) hd).mpr
  rw [he,Complex.sub_re,Complex.one_re]
  nlinarith
theorem inverse_disk_norm_bound (v : ℂ) (r : ℝ)
    (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    ‖(1-v)⁻¹‖ ≤ 1/(1-r) := by
  have hnorm : 1-r ≤ ‖1-v‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one] at hh
    linarith
  rw [norm_inv,one_div]
  exact inv_anti₀ (by linarith : 0   <   1-r) hnorm
theorem rootProduct_bounds {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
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
theorem rootResolvent_realpart_bound {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
    1/(1+r) ≤ (rootResolvent ξ t).re := by
  have hmR : (0 : ℝ)   <   m := by exact_mod_cast hm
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
theorem rootResolvent_norm_bounds {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
    1/(1+r) ≤ ‖rootResolvent ξ t‖ ∧ ‖rootResolvent ξ t‖ ≤ 1/(1-r) := by
  constructor
  · exact (rootResolvent_realpart_bound hm ξ hξ t r hr hr1 ht).trans (Complex.re_le_norm _)
  · have hmR : (0 : ℝ)   <   m := by exact_mod_cast hm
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
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0   <   R)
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
-- ===== EHP.RootResolventAnalytic =====
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem rootProduct_analytic {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) :
    AnalyticAt ℂ (rootProduct ξ) t := by
  exact Finset.analyticAt_fun_prod _ (fun j _ => analyticAt_const.sub
    (analyticAt_const.mul analyticAt_id))
theorem rootProduct_ne_zero {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (ht : ‖t‖   <   1) : rootProduct ξ t≠0 := by
  have h := (rootProduct_bounds ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl).1
  exact norm_ne_zero_iff.mp (ne_of_gt ((pow_pos (by linarith : 0   <   1-‖t‖) m).trans_le h))
theorem rootResolvent_analytic {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    AnalyticOnNhd ℂ (rootResolvent ξ) (ball (0 : ℂ) 1) := by
  intro t ht
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro j hj
  apply (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv
  apply inverse_disk_nonzero (ξ j*t) ‖t‖ (mem_ball_zero_iff.mp ht)
  rw [norm_mul]
  nlinarith [hξ j,norm_nonneg t,norm_nonneg (ξ j)]
theorem rootResolvent_ne_zero {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (t : ℂ) (ht : ‖t‖   <   1) :
    rootResolvent ξ t≠0 := by
  have h := rootResolvent_realpart_bound hm ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl
  have hp : 0   <   (rootResolvent ξ t).re := (by positivity : 0   <   1/(1+‖t‖)).trans_le h
  intro he
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp
theorem rootResolvent_zero {m : ℕ} (hm : 0   <   m) (ξ : Fin m → ℂ) :
    rootResolvent ξ 0=1 := by
  have hmC : (m : ℂ)≠0 := by exact_mod_cast hm.ne'
  simp [rootResolvent,hmC]
theorem rootResolvent_square_root {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    ∃ H : ℂ → ℂ, H 0=1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H t^2=rootResolvent ξ t ∧ H t≠0 ∧
        ‖H t‖^2=‖rootResolvent ξ t‖ := by
  exact exists_normalized_analytic_square_root (rootResolvent ξ) 1 zero_lt_one
    (rootResolvent_analytic ξ hξ)
    (fun t ht => rootResolvent_ne_zero hm ξ hξ t (mem_ball_zero_iff.mp ht))
    (rootResolvent_zero hm ξ)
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
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1   <   ‖z‖) :
    p.derivative.eval z/p.eval z = (p.natDegree : ℂ)*rootResolvent ξ z⁻¹/z := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖   <   1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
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
-- ===== EHP.AnnulusAverage =====
section
open Complex MeasureTheory Filter Set Metric Real
open scoped Topology ComplexConjugate
namespace EHP
theorem circleAverage_eq_on_annulus (f : ℂ → ℂ) (r R : ℝ)
    (hr : 0   <   r) (hrR : r ≤ R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, AnalyticAt ℂ f z) :
    circleAverage f 0 R = circleAverage f 0 r := by
  rw [circleAverage_eq_circleIntegral (hr.trans_le hrR).ne',
    circleAverage_eq_circleIntegral hr.ne']
  congr 1
  apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR (s := ∅) Set.countable_empty
  · exact fun z hz => (hf z hz).continuousAt.continuousWithinAt
  · intro z hz
    exact (hf z ⟨ball_subset_closedBall hz.1.1,
      fun h => hz.1.2 (ball_subset_closedBall h)⟩).differentiableAt
theorem norm_circleAverage_le_on_sphere (f : ℂ → ℂ) (R B : ℝ) (hR : 0   <   R)
    (hf : ContinuousOn f (sphere 0 R)) (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖circleAverage f 0 R‖ ≤ B := by
  have hh : ‖circleAverage f 0 R‖ ≤ circleAverage (fun z => ‖f z‖) 0 R := by
    rw [circleAverage_def, circleAverage_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (inv_nonneg.mpr Real.two_pi_pos.le)
  apply hh.trans
  apply circleAverage_mono_on_of_le_circle
  · exact ContinuousOn.circleIntegrable hR.le hf.norm
  · simpa only [abs_of_pos hR] using hB
theorem circleAverage_annulus_bound (f : ℂ → ℂ) (R B : ℝ) (hR : 1 ≤ R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 1, AnalyticAt ℂ f z)
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖circleAverage f 0 1‖ ≤ B := by
  rw [← circleAverage_eq_on_annulus f 1 R zero_lt_one hR hf]
  apply norm_circleAverage_le_on_sphere f R B (lt_of_lt_of_le zero_lt_one hR) _ hB
  intro z hz
  have hn : ‖z‖=R := mem_sphere_zero_iff_norm.mp hz
  apply (hf z ?_).continuousAt.continuousWithinAt
  constructor
  · exact mem_closedBall_zero_iff.mpr hn.le
  · simpa only [mem_ball_zero_iff,hn,not_lt] using hR
theorem analytic_conjugate_reflection (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) (ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have hc : conj z ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff,norm_conj] using hz
  have hd := (hf (conj z) hc).differentiableAt.conj_conj
  simpa only [conj_conj,Function.comp_apply] using! hd.differentiableWithinAt
end EHP
end
-- ===== EHP.RootExteriorModes =====
section
open Complex Real MeasureTheory Filter Set Metric Finset
open scoped Topology ComplexConjugate
namespace EHP
def exteriorModePlus {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ) (k q : ℕ) (t : ℂ) : ℂ :=
  H t * (rootResolvent ξ t ^ k / rootProduct ξ t)^q
def exteriorModeMinus {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ) (k q : ℕ) (t : ℂ) : ℂ :=
  H t * (rootProduct ξ t / rootResolvent ξ t ^ k)^q
theorem exterior_modes_analytic {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ) :
    AnalyticOnNhd ℂ (exteriorModePlus ξ H k q) (ball (0 : ℂ) 1) ∧
    AnalyticOnNhd ℂ (exteriorModeMinus ξ H k q) (ball (0 : ℂ) 1) := by
  constructor <;> intro t ht
  · exact (hH t ht).mul (((rootResolvent_analytic ξ hξ t ht).pow k).div
      (rootProduct_analytic ξ t) (rootProduct_ne_zero ξ hξ t (mem_ball_zero_iff.mp ht)) |>.pow q)
  · exact (hH t ht).mul (((rootProduct_analytic ξ t).div
      ((rootResolvent_analytic ξ hξ t ht).pow k)
      (pow_ne_zero k (rootResolvent_ne_zero hm ξ hξ t (mem_ball_zero_iff.mp ht)))).pow q)
end EHP
end
-- ===== EHP.ComplexPhasePowers =====
section
open Complex Real
open scoped ComplexConjugate
namespace EHP
theorem exp_twice_arg (z : ℂ) (hz : z≠0) :
    Complex.exp (2*(z.arg : ℂ)*Complex.I)=z/conj z := by
  have hn : (‖z‖ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : Complex.exp ((z.arg : ℂ)*Complex.I)=z/(‖z‖ : ℂ) := by
    apply (eq_div_iff hn).mpr
    simpa only [mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  have hc : Complex.exp (-((z.arg : ℂ)*Complex.I))=conj z/(‖z‖ : ℂ) := by
    have hh := congrArg (conj : ℂ → ℂ) he
    simpa only [map_div₀,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_I,
      mul_neg,neg_mul] using hh
  rw [show 2*(z.arg : ℂ)*Complex.I=(z.arg : ℂ)*Complex.I-
    (-((z.arg : ℂ)*Complex.I)) by ring,Complex.exp_sub,he,hc]
  field_simp
theorem exp_phase_difference (V G : ℂ) (hV : V≠0) (hG : G≠0) (k q : ℕ) :
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I)=
      ((V/conj V)^k/(G/conj G))^q := by
  rw [show 2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I=
    (q : ℂ)*((k : ℂ)*(2*(V.arg : ℂ)*Complex.I)-2*(G.arg : ℂ)*Complex.I) by
      push_cast; ring]
  rw [Complex.exp_nat_mul,Complex.exp_sub,Complex.exp_nat_mul,
    exp_twice_arg V hV,exp_twice_arg G hG]
theorem sqrt_mode_product (A B H : ℂ) (hH : ‖H‖^2=‖A‖) (k q : ℕ) :
    (H*(A^k/B)^q)*conj (H*(B/A^k)^q)=
      (‖A‖ : ℂ)*((A/conj A)^k/(B/conj B))^q := by
  simp only [map_mul,map_pow,map_div₀]
  have hn : H*conj H=(‖A‖ : ℂ) := by
    rw [Complex.mul_conj',← Complex.ofReal_pow,hH]
  calc
    _ = (H*conj H)*((A^k/B)*(conj B/conj A^k))^q := by
      rw [mul_pow]; ring
    _ = _ := by
      rw [hn]
      congr 2
      rw [div_pow,div_div]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
end EHP
end
-- ===== EHP.FiniteRootDiskGrowth =====
section
open Complex Polynomial Finset
namespace EHP
/-- The mixed term in the mean square vanishes at the barycenter. -/
theorem centered_sum_squared_distances {m : ℕ} (ξ : Fin m → ℂ) (hc : ∑ i, ξ i=0) (z : ℂ) :
    (∑ i, ‖z-ξ i‖^2)=(m:ℝ)*‖z‖^2+∑ i, ‖ξ i‖^2 := by
  simp only [norm_sub_sq_real,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,
    ←inner_sum,hc,inner_zero_right,mul_zero,sub_zero]
end EHP
end
-- ===== EHP.CenteredContourFactors =====
section
open Finset Complex Real MeasureTheory Set Metric
namespace EHP
/-- The product on the outer contour is controlled by its quadratic mean.
The linear term in the mean vanishes because the roots are centered. -/
theorem rootProduct_le_mean_square {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (t : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hs : (∑ i, ‖ξ i*t‖^2) ≤ (m:ℝ)*(B^2-1)) :
    ‖rootProduct ξ t‖ ≤ B^m := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hcent : (∑ i, ξ i*t)=0 := by rw [←sum_mul,hc,zero_mul]
  have hsum := centered_sum_squared_distances (fun i => ξ i*t) hcent 1
  simp only [norm_one,one_pow,mul_one] at hsum
  have hmean : (∑ i, ‖1-ξ i*t‖^2)/(m:ℝ) ≤ B^2 := by
    apply (div_le_iff₀ hmR).mpr
    linarith only [hsum,hs]
  let a := fun i => ‖1-ξ i*t‖^2
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin m => (1:ℝ)) a
    (fun _ _ => zero_le_one) (by simpa using hmR) (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hprod := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) _)
    (h.trans hmean) m
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) hm.ne'] at hprod
  apply (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hB m)).mp
  simpa only [rootProduct,norm_prod,Finset.prod_pow,a,←pow_mul,mul_comm m 2] using hprod
theorem centered_rootProduct_unit {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖ ≤ 1) (hc : ∑ i, ξ i=0) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖rootProduct ξ t‖ ≤ (17/12:ℝ)^m := by
  apply rootProduct_le_mean_square hm ξ hc t _ (by norm_num)
  have hh : (∑ i, ‖ξ i*t‖^2) ≤ ∑ _ : Fin m, (1:ℝ) := by
    apply sum_le_sum
    intro i _
    have h := mul_le_mul (hξ i) ht (norm_nonneg _) zero_le_one
    simpa only [norm_mul,one_mul,one_pow] using
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) m]
private theorem sqrt_resolvent_power (A X Y : ℝ) (hA : 1/2 ≤ A)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : X^2 ≤ 2) (hy : Y^2=A) (N : ℕ) (hN : 0  <  N) :
    X*Y*(A⁻¹)^N ≤ 2^N := by
  have hpos : 0  <  A := by linarith
  have hpair : X*Y ≤ 2*A := by
    apply (sq_le_sq₀ (mul_nonneg hX hY) (by positivity)).mp
    rw [mul_pow,hy]
    nlinarith only [mul_le_mul_of_nonneg_right hx hpos.le,
      mul_le_mul_of_nonneg_right hA hpos.le]
  have hi : A⁻¹ ≤ 2 := by rw [inv_eq_one_div]; apply (div_le_iff₀ hpos).mpr; linarith
  have hxy : X*Y*A⁻¹ ≤ 2 := by
    have hh : X*Y*A⁻¹ ≤ 2*A*A⁻¹ := mul_le_mul_of_nonneg_right hpair (inv_nonneg.mpr hpos.le)
    rwa [mul_assoc 2 A A⁻¹, mul_inv_cancel₀ hpos.ne', mul_one] at hh
  cases N with
  | zero => omega
  | succ j =>
    rw [pow_succ',pow_succ',←mul_assoc]
    exact mul_le_mul hxy (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi j) (by positivity) (by norm_num)
/-- Absorb both square roots into one inverse resolvent factor before
estimating the remaining factors of the outer mode. -/
theorem outer_mode_bound_of_resolvent {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0  <  k) (hq : 0  <  q) (t u : ℂ)
    (h₁ : ‖H t‖^2 ≤ 2) (hu : ‖u‖  <  1) (B : ℝ) (hB : ‖rootProduct ξ u‖ ≤ B) :
    ‖H t‖*‖exteriorModeMinus ξ H k q u‖ ≤ ((2:ℝ)^k*B)^q := by
  have h₂ := (rootResolvent_norm_bounds hm ξ hξ u ‖u‖ (norm_nonneg _) hu le_rfl).1
  have ha : 1/2 ≤ ‖rootResolvent ξ u‖ := le_trans
    (one_div_le_one_div_of_le (by positivity) (by linarith : 1+‖u‖ ≤ 2)) h₂
  have hh := sqrt_resolvent_power _ _ _ ha (norm_nonneg _) (norm_nonneg _) h₁
    (hH u (mem_ball_zero_iff.mpr hu)) (k*q) (Nat.mul_pos hk hq)
  calc
    _ = (‖H t‖*‖H u‖*(‖rootResolvent ξ u‖⁻¹)^(k*q))*‖rootProduct ξ u‖^q := by
      simp only [exteriorModeMinus,norm_mul,norm_pow,norm_div,norm_inv,div_eq_mul_inv,mul_pow,inv_pow,pow_mul]
      ring
    _ ≤ 2^(k*q)*B^q := mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) hB _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,pow_mul]
end EHP
end
-- ===== EHP.CenteredDiskFactors =====
section
open Finset Complex Real Set
namespace EHP
private theorem shifted_disk_ratio (z : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1) (hz : ‖z‖ ≤ a) :
    ‖z-(a^2:ℝ)‖ ≤ a*‖1-z‖ := by
  have hzsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h := mul_nonneg (show 0 ≤ 1-a^2 by nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (by linarith : 0 ≤ 1+a)])
    (sub_nonneg.mpr hzsq)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] at h ⊢
  linarith only [h]
private theorem corrected_inverse_bound (z : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1)
    (hz : ‖z‖ ≤ a) : ‖(1-z)⁻¹-z/((1-a^2:ℝ):ℂ)‖ ≤ 1/(1-a^2) := by
  have hD : 0  <  1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha') (by linarith : 0  <  1+a)]
  have hDc : ((1-a^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have h₁ := inverse_disk_nonzero z a ha' hz
  have hnorm := norm_pos_iff.mpr h₁
  have hid : (1-z)⁻¹-z/((1-a^2:ℝ):ℂ)=1+z*(z-(a^2:ℝ))/((1-z)*((1-a^2:ℝ):ℂ)) := by
    field_simp [h₁,hDc]
    push_cast
    ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hD.le]
  have hb := mul_le_mul hz (shifted_disk_ratio z a ha ha' hz) (norm_nonneg _) ha
  have hrem : ‖z‖*‖z-(a^2:ℝ)‖/(‖1-z‖*(1-a^2)) ≤ a^2/(1-a^2) := by
    rw [← div_div]
    gcongr
    apply (div_le_iff₀ hnorm).mpr
    linarith only [hb]
  calc
    _ ≤ 1+a^2/(1-a^2) := by linarith only [hrem]
    _ = _ := by field_simp; ring
/-- Subtract a linear term from the resolvent before taking the mean.
Its average vanishes for centered roots. -/
theorem centered_disk_resolvent {m : ℕ} (hm : 0  <  m) (ξ : Fin m → ℂ)
    (hc : ∑ i,ξ i=0) (t : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1)
    (hξ : ∀ i, ‖ξ i*t‖ ≤ a) : ‖rootResolvent ξ t‖ ≤ 1/(1-a^2) := by
  have hsum : (∑ i, ξ i*t/((1-a^2:ℝ):ℂ))=0 := by rw [←Finset.sum_div,←sum_mul,hc,zero_mul,zero_div]
  have hle := norm_sum_le (Finset.univ : Finset (Fin m))
    (fun i => (1-ξ i*t)⁻¹-ξ i*t/((1-a^2:ℝ):ℂ))
  rw [sum_sub_distrib,hsum,sub_zero] at hle
  have hb := hle.trans (sum_le_sum (fun i _ => corrected_inverse_bound (ξ i*t) a ha ha' (hξ i)))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  rw [rootResolvent,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)  <  m)).mpr
  linarith only [hb]
private theorem log_chord_lower (a x : ℝ) (ha : 0 < a) (ha' : a < 1) (hx : |x| ≤ a) :
    (a+x)*Real.log (1-a)+(a-x)*Real.log (1+a) ≤ 2*a*Real.log (1-x) := by
  let l := (a+x)/(2*a)
  let r := (a-x)/(2*a)
  have h₁ : 0 ≤ l := div_nonneg (by linarith only [(abs_le.mp hx).1]) (by positivity)
  have h₂ : 0 ≤ r := div_nonneg (by linarith only [(abs_le.mp hx).2]) (by positivity)
  have hsum : l+r=1 := by dsimp [l,r]; field_simp; ring
  have harg : l*(1-a)+r*(1+a)=1-x := by dsimp [l,r]; field_simp; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 1-a∈Ioi (0:ℝ) by exact sub_pos.mpr ha')
    (show (0:ℝ) < 1+a by positivity) h₁ h₂ hsum
  simp only [smul_eq_mul,harg] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a by positivity)
  dsimp only [l,r] at hh
  field_simp [ha.ne'] at hh
  linarith only [hh]
/-- A centered tuple cancels the slope of the chord of the logarithm.
The parameter b can be a rational lower bound for the square root. -/
theorem centered_disk_product {m : ℕ} (ξ : Fin m → ℂ) (hc : ∑ i,ξ i=0) (t : ℂ)
    (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hs : b^2 ≤ 1-a^2)
    (hξ : ∀ i, ‖ξ i*t‖ ≤ a) : b^m ≤ ‖rootProduct ξ t‖ := by
  let x := fun i => (ξ i*t).re
  have hx (i : Fin m) : |x i| ≤ a := (Complex.abs_re_le_norm _).trans (hξ i)
  have hx₁ (i : Fin m) : 0 < 1-x i := by linarith only [(abs_le.mp (hx i)).2,ha']
  have hsum : ∑ i, x i=0 := by
    dsimp only [x]
    rw [←Complex.re_sum,←sum_mul,hc,zero_mul,Complex.zero_re]
  have hs₁ := Finset.sum_le_sum (s:=univ) (fun i _ => log_chord_lower a (x i) ha ha' (hx i))
  simp only [sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,hsum,
    add_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs₁
  have hl : 2*Real.log b ≤ Real.log (1-a)+Real.log (1+a) := by
    rw [←Real.log_mul (by linarith : 1-a≠0) (by positivity : 1+a≠0)]
    have hh := Real.log_le_log (sq_pos_of_pos hb) (show b^2 ≤ (1-a)*(1+a) by linarith only [hs])
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hlogs : (m:ℝ)*Real.log b ≤ ∑ i,Real.log (1-x i) := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2*a by positivity)).mp
    linarith only [hs₁,mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ha.le)]
  have hp := Real.exp_le_exp.mpr hlogs
  rw [←Real.log_pow,Real.exp_log (pow_pos hb _),←Real.log_prod (fun i _ => (hx₁ i).ne'),
    Real.exp_log (prod_pos (fun i _ => hx₁ i))] at hp
  rw [rootProduct,norm_prod]
  exact hp.trans (prod_le_prod (fun i _ => (hx₁ i).le) (fun i _ =>
    by simpa only [x,Complex.sub_re,Complex.one_re] using Complex.re_le_norm (1-ξ i*t)))
end EHP
end
-- ===== EHP.ExteriorModeKernel =====
section
open Complex Real MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate
namespace EHP
def exteriorModeKernel {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ)
    (k q : ℕ) (r : ℝ) (w : ℂ) : ℂ :=
  (w^(2*(m+k)*q))⁻¹ * exteriorModePlus ξ H k q ((r*w)⁻¹) *
    conj (exteriorModeMinus ξ H k q (conj (w/r)))
theorem exteriorModeKernel_analytic {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ)
    (r : ℝ) (hr : 0   <   r) (w : ℂ) (hw : 1/r   <   ‖w‖ ∧ ‖w‖   <   r) :
    AnalyticAt ℂ (exteriorModeKernel ξ H k q r) w := by
  have hw0 : w≠0 := norm_ne_zero_iff.mp (ne_of_gt ((by positivity : 0   <   1/r).trans hw.1))
  have hrC : (r : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ht₁ : (↑r*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply inv_lt_one_of_one_lt₀
    have := (div_lt_iff₀ hr).mp hw.1
    nlinarith
  have ht₂ : w/↑r ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).mpr hw.2
  obtain ⟨hplus,hminus⟩ := exterior_modes_analytic hm ξ hξ H hH k q
  have hreflection := analytic_conjugate_reflection (exteriorModeMinus ξ H k q) hminus
  have ha : AnalyticAt ℂ (fun z : ℂ => (↑r*z)⁻¹) w :=
    (analyticAt_const.mul analyticAt_id).inv (mul_ne_zero hrC hw0)
  have hb : AnalyticAt ℂ (fun z : ℂ => z/↑r) w := analyticAt_id.div_const
  have hpcomp := (hplus _ ht₁).comp (f := fun z : ℂ => (↑r*z)⁻¹) ha
  have hmcomp := (hreflection _ ht₂).comp (f := fun z : ℂ => z/↑r) hb
  exact (((analyticAt_id.pow (2*(m+k)*q)).inv (pow_ne_zero _ hw0)).mul
    hpcomp).mul hmcomp
end EHP
end
-- ===== EHP.ExteriorModeIdentity =====
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
theorem unit_circle_inverse_argument (r : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    conj (w/(r:ℂ))=((r:ℂ)*w)⁻¹ := by
  rw [map_div₀,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
  simp only [div_eq_mul_inv,mul_inv_rev]
theorem root_phase_algebra (m k q : ℕ) (hm : 0   <   m) (r : ℝ) (hr : 0   <   r)
    (w A B : ℂ) (hw : ‖w‖=1) (hA : A≠0) (hB : B≠0) :
    ((((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)))^k /
      ((((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)))^q =
      (w^(2*(m+k)*q))⁻¹*((A/conj A)^k/(B/conj B))^q := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hAc : conj A≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hA
  have hBc : conj B≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hB
  have hv : ((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)) =
      (A/conj A)/w^2 := by
    simp only [map_div₀,map_mul,Complex.conj_natCast,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    field_simp
  have hg : (((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)=w^(2*m)*(B/conj B) := by
    simp only [map_mul,map_pow,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    simp only [mul_pow,inv_pow,pow_mul]
    field_simp
    ring
  rw [hv,hg]
  have hwq : (w^(2*(m+k)*q))⁻¹=((w^(2*(m+k)))⁻¹)^q := by
    rw [pow_mul,inv_pow]
  rw [hwq,← mul_pow]
  congr 1
  simp only [div_pow,pow_mul,pow_add]
  field_simp
def polynomialExteriorMode (p : ℂ[X]) (k q : ℕ) (z : ℂ) : ℂ :=
  (‖p.derivative.eval z/p.eval z‖ : ℂ)*
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*(p.derivative.eval z/p.eval z).arg-
      (p.eval z).arg : ℝ) : ℂ)*Complex.I)
theorem polynomialExteriorMode_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1   <   r) (w : ℂ) (hw : ‖w‖=1) :
    polynomialExteriorMode p k q ((r:ℂ)*w)=
      ((p.natDegree:ℂ)/(r:ℂ))*exteriorModeKernel ξ H k q r w := by
  have hr0 : 0   <   r := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hz0 : (r:ℂ)*w≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
  have hzn : ‖(r:ℂ)*w‖=r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,mul_one]
  have hzn1 : 1   <   ‖(r:ℂ)*w‖ := by rwa [hzn]
  have ht : ((r:ℂ)*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,hzn]
    exact inv_lt_one_of_one_lt₀ hr
  have hA := rootResolvent_ne_zero hn ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hB := rootProduct_ne_zero ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hP := rootProduct_polynomial_identity p hp ξ hξ ((r:ℂ)*w) hz0
  have hV := rootResolvent_logDerivative p hp hn ξ hξ hunit ((r:ℂ)*w) hzn1
  have hmC : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hPn : p.eval ((r:ℂ)*w)≠0 := by rw [hP]; exact mul_ne_zero (pow_ne_zero _ hz0) hB
  have hVn : p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)≠0 := by
    rw [hV]; exact div_ne_zero (mul_ne_zero hmC hA) hz0
  have hnorm : ‖p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)‖=
      (p.natDegree:ℝ)/r*‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ := by
    rw [hV,norm_div,norm_mul,Complex.norm_natCast,hzn]
    ring
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ hVn hPn k q,hnorm,hV,hP,
    root_phase_algebra p.natDegree k q hn r hr0 w _ _ hw hA hB]
  unfold exteriorModeKernel exteriorModePlus exteriorModeMinus
  rw [unit_circle_inverse_argument r w hw]
  have hs := sqrt_mode_product (rootResolvent ξ ((r:ℂ)*w)⁻¹)
    (rootProduct ξ ((r:ℂ)*w)⁻¹) (H ((r:ℂ)*w)⁻¹) (hH _ ht) k q
  push_cast
  calc
    _ = ((p.natDegree:ℂ)/(r:ℂ))*(w^(2*(p.natDegree+k)*q))⁻¹*
        ((‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ : ℂ)*
        ((rootResolvent ξ ((r:ℂ)*w)⁻¹/conj (rootResolvent ξ ((r:ℂ)*w)⁻¹))^k /
          (rootProduct ξ ((r:ℂ)*w)⁻¹/conj (rootProduct ξ ((r:ℂ)*w)⁻¹)))^q) := by ring
    _ = _ := by rw [← hs]; ring
end EHP
end
-- ===== EHP.ExteriorModeDecay =====
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
theorem polynomialExteriorMode_average_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1   <   r) :
    circleAverage (polynomialExteriorMode p k q) 0 r=
      ((p.natDegree:ℂ)/(r:ℂ))*circleAverage (exteriorModeKernel ξ H k q r) 0 1 := by
  calc
    _ = circleAverage (fun w : ℂ => ((p.natDegree:ℂ)/(r:ℂ))*
        exteriorModeKernel ξ H k q r w) 0 1 := by
      rw [circleAverage_eq_circleAverage_zero_one]
      apply circleAverage_congr_sphere
      intro w hw
      have hwn : ‖w‖=1 := by simpa only [abs_one,mem_sphere_zero_iff_norm] using hw
      simpa only [add_zero] using polynomialExteriorMode_kernel p hp hn ξ hξ hunit H hH k q r hr w hwn
    _ = _ := by simpa only [smul_eq_mul] using
        (circleAverage_fun_smul (a := (p.natDegree:ℂ)/(r:ℂ))
          (f := exteriorModeKernel ξ H k q r) (c := 0) (R := 1))
end EHP
end
-- ===== EHP.CenteredDiskContour =====
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
def diskContourRate (m k : ℕ) (c T A b : ℝ) : ℝ :=
  (2*A)^k*(17/12:ℝ)^m/((c*T)^(2*(m+k))*b^m)
theorem diskContourRate_nonneg (m k : ℕ) (c T A b : ℝ) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hb : 0 ≤ b) : 0 ≤ diskContourRate m k c T A b := by
  unfold diskContourRate
  positivity
private theorem disk_kernel_bound {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖ ≤ 1) (hcent : ∑ j,ξ j=0) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (c T r a A b : ℝ)
    (hc : 0 < c) (hc₁ : c < 1) (hT : 0 < T) (hr : T ≤ r)
    (ha : 0 < a) (ha₁ : a < 1) (hcut : 1/(c*T^2) ≤ a)
    (hA : 1/(1-a^2) ≤ A) (hA₂ : A ≤ 2) (hb : 0 < b) (hb₂ : b^2 ≤ 1-a^2)
    (w : ℂ) (hw : ‖w‖=c*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤ 
      (diskContourRate m k c T A b*(T/r)^(2*(m+k)))^q := by
  have hr₀ := hT.trans_le hr
  have hD : 0 < 1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0 < 1+a)]
  have hA₀ : 0 < A := (one_div_pos.mpr hD).trans_le hA
  let t : ℂ := ((r:ℂ)*w)⁻¹
  let u : ℂ := conj (w/(r:ℂ))
  have ht : ‖t‖ ≤ a := by
    calc
      _ = 1/(c*r^2) := by
        simp only [t,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
        ring
      _ ≤ 1/(c*T^2) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hr _) hc.le)
      _ ≤ a := hcut
  have hu : ‖u‖=c := by
    simp only [u,norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
    field_simp
  have hξt (j : Fin m) : ‖ξ j*t‖ ≤ a := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hξ j) ht (norm_nonneg _) zero_le_one
  have hres := (centered_disk_resolvent hm ξ hcent t a ha.le ha₁ hξt).trans hA
  have hprod := centered_disk_product ξ hcent t a b ha ha₁ hb hb₂ hξt
  have hratio : ‖rootResolvent ξ t^k/rootProduct ξ t‖ ≤ A^k/b^m := by
    rw [norm_div,norm_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hres _) (pow_pos hb _) hprod
  have hminus := outer_mode_bound_of_resolvent hm ξ hξ H hH k q hk hq t u
    (by rw [hH t (mem_ball_zero_iff.mpr (ht.trans_lt ha₁))]; exact hres.trans hA₂)
    (hu.trans_lt hc₁) _ (centered_rootProduct_unit hm ξ hξ hcent u (hu.le.trans hc₁.le))
  let v := (A^k/b^m)^q
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hboth : ‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖ ≤ 
      v*((2:ℝ)^k*(17/12:ℝ)^m)^q := by
    calc
      _ = ‖rootResolvent ξ t^k/rootProduct ξ t‖^q*(‖H t‖*‖exteriorModeMinus ξ H k q u‖) := by
        simp only [exteriorModePlus,norm_mul,norm_pow]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hratio _) hminus
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hv
  calc
    _ = ((c*r)^(2*(m+k)*q))⁻¹*(‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖) := by
      simp only [exteriorModeKernel,norm_mul,norm_inv,norm_pow,norm_conj,hw,t,u,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = _ := by
      dsimp only [v,diskContourRate]
      have hscale : ((c*r)^(2*(m+k)))⁻¹ = ((c*T)^(2*(m+k)))⁻¹*(T/r)^(2*(m+k)) := by
        simp only [←inv_pow, ←mul_pow]
        congr 1
        field_simp
        <;> ring
      rw [pow_mul,←inv_pow,hscale]
      simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
      ring
/-- Decay of each positive Fourier mode obtained by estimating both
factors on concentric disks using the vanishing first root moment. -/
theorem disk_polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (hcent : ∑ i,ξ i=0) (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (c T r a A b : ℝ) (hc : 0 < c) (hc₁ : c < 1) (hT : 1 < T) (hcr : 1 ≤ c*T) (hr : T ≤ r)
    (ha : 0 < a) (ha₁ : a < 1) (hcut : 1/(c*T^2) ≤ a)
    (hA : 1/(1-a^2) ≤ A) (hA₂ : A ≤ 2) (hb : 0 < b) (hb₂ : b^2 ≤ 1-a^2)
    (hrate : diskContourRate p.natDegree k c T A b ≤ 1) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤ 
      (p.natDegree:ℝ)/r*(diskContourRate p.natDegree k c T A b*(T/r)^(2*(p.natDegree+k))) := by
  have hT₀ : 0 < T := by linarith
  have hr₀ := hT₀.trans_le hr
  have hr₁ := hT.trans_le hr
  have hcr' := hcr.trans (mul_le_mul_of_nonneg_left hr hc.le)
  obtain ⟨H,_,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hs := fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hs k q r hr₁,
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let ρ := diskContourRate p.natDegree k c T A b*(T/r)^(2*(p.natDegree+k))
  apply le_trans (b:=ρ^q)
  · apply circleAverage_annulus_bound _ (c*r) _ hcr'
    · intro w hw
      have hlo : 1 ≤ ‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
      exact exteriorModeKernel_analytic hn ξ hunit H hHa k q r hr₀ w
        ⟨((div_lt_one hr₀).mpr hr₁).trans_le hlo,
          (mem_closedBall_zero_iff.mp hw.1).trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc₁) hr₀])⟩
    · exact fun w hw => disk_kernel_bound hn ξ hunit hcent H hs k q hk hq c T r a A b hc hc₁
        hT₀ hr ha ha₁ hcut hA hA₂ hb hb₂ w (mem_sphere_zero_iff_norm.mp hw)
  · have haD : 0 < 1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0 < 1+a)]
    have hρ := diskContourRate_nonneg p.natDegree k c T A b hc.le hT₀.le
      ((one_div_pos.mpr haD).le.trans hA) hb.le
    exact pow_le_of_le_one (mul_nonneg hρ (by positivity))
      (mul_le_one₀ hrate (by positivity) (pow_le_one₀ (div_nonneg hT₀.le hr₀.le) ((div_le_one hr₀).mpr hr))) hq.ne'
end EHP
end
-- ===== EHP.LinearTailSeries =====
section
open Complex Filter Set
open scoped Topology BigOperators
namespace EHP
def linearTailWeight (q x : ℝ) (k : ℕ) : ℝ := q ^ (k+1) / (2 * (k+1 : ℕ) - x)
end EHP
end
-- ===== EHP.RadialLinearKernel =====
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialLinearKernel (c x : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  r^(x-1) * (c/r)^(2*(k+1))
theorem radialLinearKernel_eq (c x : ℝ) (k : ℕ) (r : ℝ) (hr : 0   <   r) :
    radialLinearKernel c x k r = c^(2*(k+1)) * r^(x-1-(2*(k+1) : ℕ)) := by
  unfold radialLinearKernel
  rw [div_pow, ← Real.rpow_natCast r, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  calc
    _ = c^(2*(k+1)) * (r^(x-1) * r^(-((2*(k+1) : ℕ) : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2
theorem radialLinearKernel_integral (c x R : ℝ) (k : ℕ) (hR : 0   <   R) (hx : x   <   2) :
    IntegrableOn (radialLinearKernel c x k) (Ioi R) ∧
      (∫ r in Ioi R, radialLinearKernel c x k r) =
        R^x * linearTailWeight ((c/R)^2) x k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hp : x-1-((2*(k+1) : ℕ) : ℝ)   <   -1 := by push_cast; linarith
  have he : radialLinearKernel c x k =ᵐ[volume.restrict (Ioi R)]
      (fun r => c^(2*(k+1)) * r^(x-1-((2*(k+1) : ℕ) : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialLinearKernel_eq c x k r (hR.trans hr)
  have hi := (integrableOn_Ioi_rpow_of_lt hp hR).const_mul (c^(2*(k+1)))
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_Ioi_rpow_of_lt hp hR]
  rw [show x-1-((2*(k+1) : ℕ) : ℝ)+1 = x-((2*(k+1) : ℕ) : ℝ) by ring]
  rw [Real.rpow_sub hR, Real.rpow_natCast]
  unfold linearTailWeight
  rw [← pow_mul, div_pow]
  have hd : (x - ((2*(k+1) : ℕ) : ℝ)) = -(2*(k+1 : ℕ)-x) := by push_cast; ring
  rw [hd, div_neg, neg_div, neg_neg]
  ring
end EHP
end
-- ===== EHP.ExteriorSeriesTail =====
section
open Real MeasureTheory Set Filter
namespace EHP
theorem sampled_cosine_coefficient_nonneg (k q : ℕ) (hk : 0   <   k) :
    0 ≤ 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)) := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hq0 : 0 ≤ (q:ℝ) := by positivity
  have hk2 : 1 ≤ (k:ℝ)^2 := by nlinarith
  have hq2 : 1 ≤ ((q:ℝ)+1)^2 := by nlinarith
  have hd : 0   <   4*(k:ℝ)^2*((q:ℝ)+1)^2-1 := by nlinarith
  positivity
end EHP
end
-- ===== EHP.WeightedSampledFourier =====
section
open Real MeasureTheory Set Filter
namespace EHP
theorem weighted_sampled_fourier_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : ℕ) (hk : 0   <   k) (w θ : α → ℝ)
    (hw : Integrable w μ) (hθ : Measurable θ) :
    HasSum (fun q : ℕ => ∫ z, w z*(4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      Real.cos (2*((q:ℝ)+1)*θ z) ∂μ)
      (∫ z, w z*(2/Real.pi-sampledSine k (θ z)) ∂μ) := by
  let a := fun q : ℕ => 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1))
  have ha : ∀ q, 0 ≤ a q := fun q => sampled_cosine_coefficient_nonneg k q hk
  have has := sampledSine_cosine_coefficient_sum k hk
  apply hasSum_integral_of_dominated_convergence (fun q z => |w z| * a q)
  · intro q
    exact (hw.aestronglyMeasurable.mul_const (a q)).mul
      ((Real.continuous_cos.measurable.comp (hθ.const_mul (2*((q:ℝ)+1)))).aestronglyMeasurable)
  · intro q
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (ha q)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (ha q)) (Real.abs_cos_le_one _))
  · exact Eventually.of_forall (fun z => has.summable.mul_left |w z|)
  · simpa only [tsum_mul_left,a,has.tsum_eq] using hw.abs.mul_const
      (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))
  · exact Eventually.of_forall (fun z => by
      simpa only [mul_assoc] using (sampledSine_cosine_series k hk (θ z)).mul_left (w z))
theorem weighted_sampled_fourier_circle (k : ℕ) (hk : 0   <   k) (w θ : ℂ → ℝ)
    (c : ℂ) (r : ℝ) (hw : CircleIntegrable w c r) (hθ : Measurable θ) :
    HasSum (fun q : ℕ => circleAverage (fun z =>
      w z*(4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
        Real.cos (2*((q:ℝ)+1)*θ z)) c r)
      (circleAverage (fun z => w z*(2/Real.pi-sampledSine k (θ z))) c r) := by
  have hi : Integrable (fun t : ℝ => w (circleMap c r t))
      (volume.restrict (Ioc 0 (2*Real.pi))) := hw.1
  have ht : Measurable (fun t : ℝ => θ (circleMap c r t)) :=
    hθ.comp (continuous_circleMap c r).measurable
  have h := (weighted_sampled_fourier_integral (volume.restrict (Ioc 0 (2*Real.pi)))
    k hk (fun t => w (circleMap c r t)) (fun t => θ (circleMap c r t)) hi ht).mul_left
      ((2*Real.pi)⁻¹)
  simpa only [circleAverage,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le] using h
end EHP
end
-- ===== EHP.ExteriorModeContinuity =====
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped Topology ComplexConjugate
namespace EHP
theorem polynomialExteriorMode_continuous (p : ℂ[X]) (k q : ℕ) :
    ContinuousOn (polynomialExteriorMode p k q)
      {z : ℂ | p.eval z≠0 ∧ p.derivative.eval z≠0} := by
  let S := {z : ℂ | p.eval z≠0 ∧ p.derivative.eval z≠0}
  let V := fun z : ℂ => p.derivative.eval z/p.eval z
  let f := fun z : ℂ => (‖V z‖ : ℂ)*((V z/conj (V z))^k/(p.eval z/conj (p.eval z)))^q
  have hf : ContinuousOn f S := by
    intro z hz
    have hv0 : V z≠0 := div_ne_zero hz.2 hz.1
    have hvc0 : conj (V z)≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hv0
    have hpc0 : conj (p.eval z)≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hz.1
    have hv : ContinuousAt V z := p.derivative.continuous.continuousAt.div p.continuous.continuousAt hz.1
    have hvc : ContinuousAt (fun z => conj (V z)) z := Complex.continuous_conj.continuousAt.comp hv
    have hpc : ContinuousAt (fun z => conj (p.eval z)) z := Complex.continuous_conj.continuousAt.comp p.continuous.continuousAt
    exact ((Complex.continuous_ofReal.continuousAt.comp hv.norm).mul (((hv.div hvc hvc0).pow k).div
      (p.continuous.continuousAt.div hpc hpc0) (div_ne_zero hz.1 hpc0) |>.pow q)).continuousWithinAt
  apply hf.congr
  intro z hz
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ (div_ne_zero hz.2 hz.1) hz.1 k q]
theorem polynomial_exterior_nonzero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1   <   ‖z‖) : p.eval z≠0 ∧ p.derivative.eval z≠0 := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖   <   1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hB := rootProduct_ne_zero ξ hunit z⁻¹ ht
  have hA := rootResolvent_ne_zero hn ξ hunit z⁻¹ ht
  have hm : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hP : p.eval z≠0 := by
    rw [rootProduct_polynomial_identity p hp ξ hξ z hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) hB
  refine ⟨hP,?_⟩
  have hV : p.derivative.eval z/p.eval z≠0 := by
    rw [rootResolvent_logDerivative p hp hn ξ hξ hunit z hz]
    exact div_ne_zero (mul_ne_zero hm hA) hz0
  intro he
  exact hV (by rw [he,zero_div])
end EHP
end
-- ===== EHP.SampledCircleFourier =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate
namespace EHP
theorem shifted_exponential_real (a ψ t : ℝ) (q : ℕ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))).re =
        a*Real.cos (2*(q:ℝ)*(ψ+t)) := by
  rw [show Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
    ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))=
    (a:ℂ)*(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I)) by ring,
    ← Complex.exp_add,Complex.re_ofReal_mul,Complex.exp_re]
  norm_num [Complex.mul_re,Complex.mul_im]
  congr 2
  ring
  all_goals simp
theorem polynomialExteriorMode_shifted_real (p : ℂ[X]) (k q : ℕ) (ψ : ℝ) (z : ℂ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*polynomialExteriorMode p k q z).re =
      ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
        (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [polynomialExteriorMode,shifted_exponential_real]
  congr 2
  ring
theorem polynomialExteriorMode_cosine_average (p : ℂ[X]) (k q : ℕ) (ψ r : ℝ)
    (hi : CircleIntegrable (polynomialExteriorMode p k q) 0 r) :
    circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r =
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      circleAverage (polynomialExteriorMode p k q) 0 r).re := by
  simp_rw [← polynomialExteriorMode_shifted_real p k q ψ]
  have hc : CircleIntegrable (fun z => Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      polynomialExteriorMode p k q z) 0 r := by
    simpa only [Pi.smul_apply,smul_eq_mul] using!
      (hi.const_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)))
  have he := Complex.reCLM.circleAverage_comp_comm hc
  have hs := circleAverage_fun_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I))
    (f := polynomialExteriorMode p k q) (c := 0) (R := r)
  simp only [Function.comp_def,Complex.reCLM_apply] at he
  rw [he]
  simpa only [smul_eq_mul] using congrArg Complex.re hs
theorem polynomial_sampled_circle_fourier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0   <   k) (ψ r : ℝ) (hr : 1   <   r) :
    HasSum (fun q : ℕ => (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (Complex.exp (2*(q+1:ℕ)*(ψ:ℂ)*Complex.I)*
        circleAverage (polynomialExteriorMode p k (q+1)) 0 r).re)
      (circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ *
        (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
          (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hnone (z : ℂ) (hz : z ∈ sphere 0 r) : p.eval z≠0 ∧ p.derivative.eval z≠0 :=
    polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr)
  have hv : ContinuousOn (fun z => ‖p.derivative.eval z/p.eval z‖) (sphere 0 r) := by
    intro z hz
    exact ((p.derivative.continuous.continuousAt.div p.continuous.continuousAt
      (hnone z hz).1).norm).continuousWithinAt
  have hw : CircleIntegrable (fun z => ‖p.derivative.eval z/p.eval z‖) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) hv
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have h := weighted_sampled_fourier_circle k hk _ _ 0 r hw hθ
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  have hi : CircleIntegrable (polynomialExteriorMode p k (q+1)) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) ((polynomialExteriorMode_continuous p k (q+1)).mono hnone)
  rw [← polynomialExteriorMode_cosine_average p k (q+1) ψ r hi]
  have hs := circleAverage_fun_smul
    (a := 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))
    (f := fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q+1:ℕ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) (c := 0) (R := r)
  simp only [smul_eq_mul] at hs
  rw [← hs]
  congr 1
  funext z
  push_cast
  ring
end EHP
end
-- ===== EHP.SampledExteriorAverage =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem abs_re_phase_mul_le (q : ℕ) (ψ : ℝ) (z : ℂ) :
    |(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*z).re| ≤ ‖z‖ := by
  have he : ‖Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  simpa only [norm_mul,he,one_mul] using
    Complex.abs_re_le_norm (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*z)
theorem measurable_sampled_circle_average (p : ℂ[X]) (k : ℕ) (ψ : ℝ) :
    Measurable (fun r : ℝ => circleAverage (fun z =>
      ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hsample : Measurable (sampledSine k) := (continuous_sampledSine k).measurable
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have hf : Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) := by
    exact (p.derivative.continuous.measurable.div p.continuous.measurable).norm.mul
      (measurable_const.sub (hsample.comp hθ))
  simp only [circleAverage,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hmap : Measurable (fun x : ℝ × ℝ => circleMap (0:ℂ) x.1 x.2) := by
    unfold circleMap
    fun_prop
  have hunc : StronglyMeasurable (Function.uncurry (fun r θ : ℝ =>
      ‖p.derivative.eval (circleMap 0 r θ)/p.eval (circleMap 0 r θ)‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval (circleMap 0 r θ)).arg+
        (k:ℝ)*(p.derivative.eval (circleMap 0 r θ)/p.eval (circleMap 0 r θ)).arg)))) :=
    (hf.comp hmap).stronglyMeasurable
  exact (hunc.integral_prod_right (ν := volume.restrict (Ioc 0 (2*Real.pi)))).measurable.const_smul
    ((2*Real.pi)⁻¹ : ℝ)
end EHP
end
-- ===== EHP.SampledExteriorRadial =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem sampledSine_lower_error_nonneg (k : ℕ) (hk : 0   <   k) :
    0 ≤ 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
      ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))) := by
  rw [← (sampledSine_cosine_coefficient_sum k hk).tsum_eq]
  exact tsum_nonneg (fun q => sampled_cosine_coefficient_nonneg k q hk)
end EHP
end
-- ===== EHP.PlaneCircleAverage =====
section
open Complex Real MeasureTheory Set Filter
namespace EHP
theorem polar_symm_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ)=circleMap 0 r θ := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply,circleMap_zero_re,circleMap_zero_im,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
theorem integrable_polar_transform (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hpolar : Measurable (fun x : ℝ × ℝ => Complex.polarCoord.symm x) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.mul (hm.comp hpolar)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he := Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖f z‖)
  have hnorm :
      (∫⁻ x : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ‖x.1*f (Complex.polarCoord.symm x)‖)=
      ∫⁻ z : ℂ, ENNReal.ofReal ‖f z‖ := by
    rw [← he,polarCoord_target]
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x hx
    change ENNReal.ofReal |x.1*f (Complex.polarCoord.symm x)| =
      ENNReal.ofReal x.1 * ENNReal.ofReal |f (Complex.polarCoord.symm x)|
    rw [abs_mul,abs_of_pos hx.1,ENNReal.ofReal_mul hx.1.le]
  rw [hnorm]
  exact (hasFiniteIntegral_iff_norm f).mp hi.hasFiniteIntegral
theorem integral_polar_angle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r,θ))) =
      2*Real.pi*circleAverage f 0 r := by
  simp_rw [polar_symm_circleMap]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he := ((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi+2*Real.pi=Real.pi := by ring
  simp only [hπ,zero_add,Function.comp_def] at he
  rw [he,circleAverage,smul_eq_mul]
  field_simp
theorem integral_complex_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    (∫ z : ℂ, f z) = ∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage f 0 r := by
  have ht := integrable_polar_transform f hm hi
  rw [← Complex.integral_comp_polarCoord_symm f,polarCoord_target]
  simp only [smul_eq_mul]
  have ht' : IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using ht
  have hprod := setIntegral_prod _ ht'
  simp only [← Measure.volume_eq_prod] at hprod
  rw [hprod]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫ θ in Ioo (-Real.pi) Real.pi, r*f (Complex.polarCoord.symm (r,θ))) = _
  rw [integral_const_mul,integral_polar_angle_eq_circleAverage]
  ring
end EHP
end
-- ===== EHP.AnnularCircleAverage =====
section
open Complex Real MeasureTheory Set Filter Metric
namespace EHP
theorem circleAverage_norm_indicator (f : ℂ → ℝ) (S : Set ℝ) (r : ℝ) (hr : 0 ≤ r) :
    circleAverage ((fun z : ℂ => ‖z‖) ⁻¹' S |>.indicator f) 0 r =
      S.indicator (fun t => circleAverage f 0 t) r := by
  classical
  by_cases hrs : r ∈ S
  · rw [Set.indicator_of_mem hrs]
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
    exact Set.indicator_of_mem (show z ∈ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
  · rw [Set.indicator_of_notMem hrs]
    calc
      _ = circleAverage (fun _ : ℂ => (0:ℝ)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
        exact Set.indicator_of_notMem (show z ∉ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
      _ = 0 := circleAverage_const 0 0 r
theorem integral_annulus_circleAverage (f : ℂ → ℝ) (hm : Measurable f)
    (a b : ℝ) (ha : 0 ≤ a)
    (hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b)) :
    (∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, f z)=
      ∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hind := integral_complex_circleAverage (S.indicator f)
    (hm.indicator hS) (hi.integrable_indicator hS)
  rw [integral_indicator hS] at hind
  rw [hind]
  have he : (∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage (S.indicator f) 0 r)=
      ∫ r in Ioi (0:ℝ), (Ioo a b).indicator
        (fun r => 2*Real.pi*r*circleAverage f 0 r) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [show circleAverage (S.indicator f) 0 r=
      (Ioo a b).indicator (fun t => circleAverage f 0 t) r from
        circleAverage_norm_indicator f (Ioo a b) r hr.le]
    by_cases hab : r ∈ Ioo a b <;> simp [Set.indicator,hab]
  rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Ioo a b ⊆ Ioi (0:ℝ) := by intro r hr; exact ha.trans_lt hr.1
  rw [Set.inter_eq_left.mpr hsub]
end EHP
end
-- ===== EHP.SampledDiskError =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem integral_closedBall_split_radius (f : ℂ → ℝ) (a T : ℝ) (haT : a ≤ T)
    (hi : IntegrableOn f (closedBall 0 T)) :
    (∫ z in closedBall (0:ℂ) T, f z) = (∫ z in closedBall (0:ℂ) a, f z)+
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T, f z := by
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hsub : S ⊆ closedBall 0 T := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.2.le
  have hdis : Disjoint (closedBall (0:ℂ) a) S := by
    apply Set.disjoint_left.mpr
    intro z hz hzs
    exact (not_lt_of_ge (mem_closedBall_zero_iff.mp hz)) hzs.1
  have he : (fun z : ℂ => z ∈ closedBall (0:ℂ) T) =ᵐ[volume] (fun z : ℂ => z ∈ closedBall (0:ℂ) a ∪ S) := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0:ℂ) T)] with z hz
    have hn : ‖z‖≠T := by
      intro h
      exact hz (mem_sphere_zero_iff_norm.mpr h)
    apply propext
    change z ∈ closedBall (0:ℂ) T ↔ z ∈ (closedBall (0:ℂ) a : Set ℂ) ∪ S
    simp only [mem_closedBall_zero_iff,mem_union,S,mem_preimage,mem_Ioo]
    constructor
    · intro h
      by_cases hza : ‖z‖ ≤ a
      · exact Or.inl hza
      · exact Or.inr ⟨lt_of_not_ge hza,lt_of_le_of_ne h hn⟩
    · rintro (h | h)
      · exact h.trans haT
      · exact h.2.le
  calc
    _ = ∫ z in (closedBall (0:ℂ) a ∪ S : Set ℂ), f z := setIntegral_congr_set he
    _ = _ := setIntegral_union hdis hS
      (hi.mono_set (closedBall_subset_closedBall haT)) (hi.mono_set hsub)
end EHP
end
-- ===== EHP.ExteriorRootEnergyDisk =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace EHP
private theorem circleAverage_single_pole (a : ℂ) (r : ℝ) (ha : ‖a‖  <  r) :
    circleAverage (fun z : ℂ => z/(z-a)) 0 r=1 := by
  have hr := (norm_nonneg a).trans_lt ha
  rw [circleAverage_eq_circleIntegral hr.ne']
  have hk : (∮ z in C(0,r), (z-0)⁻¹ • (z/(z-a))) =
      ∮ z in C(0,r), (z-a)⁻¹ := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hzn := mem_sphere_zero_iff_norm.mp hz
    have hz₀ : z≠0 := norm_ne_zero_iff.mp (hzn.trans_ne hr.ne')
    simp [sub_zero,smul_eq_mul,div_eq_mul_inv,hz₀]
  rw [hk,circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr ha)]
  rw [smul_eq_mul]
  exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
/-- Outside all the zeros the radial component of the logarithmic
derivative has circle mean equal to the degree divided by the radius. -/
theorem root_radial_projection_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (r : ℝ) (hr : 1  <  r) :
    circleAverage (fun z : ℂ => (z*(p.derivative.eval z/p.eval z)).re/‖z‖) 0 r =
      (p.natDegree:ℝ)/r := by
  have hr₀ : 0  <  r := by linarith
  let f (z : ℂ) := z*(p.derivative.eval z/p.eval z)
  have hnz (z : ℂ) (hz : z∈sphere 0 r) : p.eval z≠0 :=
    (polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rwa [mem_sphere_zero_iff_norm.mp hz])).1
  have hcont : ContinuousOn f (sphere 0 r) :=
    continuousOn_id.mul (p.derivative.continuous.continuousOn.div p.continuous.continuousOn hnz)
  have hmean : circleAverage f 0 r=(p.natDegree:ℂ) := by
    calc
      _ = circleAverage (fun z : ℂ => ∑ j, z/(z-ξ j)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        rw [abs_of_pos hr₀] at hz
        simpa only [f,mul_div_assoc] using root_enumeration_directional_logarithmic_derivative
          p ξ hξ z z (hnz z hz)
      _ = ∑ j, circleAverage (fun z : ℂ => z/(z-ξ j)) 0 r := by
        apply circleAverage_fun_sum
        intro j _
        apply ContinuousOn.circleIntegrable hr₀.le
        apply continuousOn_id.div (continuousOn_id.sub continuousOn_const)
        intro z hz
        change z - ξ j ≠ 0
        apply sub_ne_zero.mpr
        intro he
        have hnorm := mem_sphere_zero_iff_norm.mp hz
        rw [he] at hnorm
        exact ((hunit j).trans_lt hr).ne hnorm
      _ = _ := by simp only [circleAverage_single_pole _ r ((hunit _).trans_lt hr),
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hreal := Complex.reCLM.circleAverage_comp_comm (hcont.circleIntegrable hr₀.le)
  simp only [Function.comp_def,Complex.reCLM_apply,hmean,Complex.natCast_re] at hreal
  calc
    _ = circleAverage (fun z : ℂ => r⁻¹ • (f z).re) 0 r := by
      apply circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hr₀] at hz
      change (f z).re / ‖z‖ = r⁻¹ • (f z).re
      rw [mem_sphere_zero_iff_norm.mp hz,div_eq_inv_mul,smul_eq_mul]
    _ = _ := by rw [circleAverage_fun_smul,hreal,smul_eq_mul,div_eq_inv_mul]
private theorem radial_projection_norm_bound (z v : ℂ) : |(z*v).re/‖z‖| ≤ ‖v‖ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [abs_div,abs_of_nonneg (norm_nonneg z)]
    apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
    simpa only [norm_mul,mul_comm] using Complex.abs_re_le_norm (z*v)
/-- The integral of the norm over a root-free annulus is at least the
integral for a power of the same degree. -/
theorem logDerivative_annulus_lower (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    2*Real.pi*(p.natDegree:ℝ)*(b-a) ≤ 
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, ‖p.derivative.eval z/p.eval z‖ := by
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  let f (z : ℂ) := (z*V z).re/‖z‖
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have him : Measurable f := by dsimp [f,V]; fun_prop
  have hi : IntegrableOn (fun z => ‖V z‖) S :=
    (integrable_logDerivative_norm_disk p hp.ne_zero 0 b (by linarith)).mono_set
      (fun _ hz => mem_closedBall_zero_iff.mpr hz.2.le)
  have hfi : IntegrableOn f S := hi.mono' him.aestronglyMeasurable
    (Eventually.of_forall (fun z => radial_projection_norm_bound z (V z)))
  have hproj := integral_annulus_circleAverage f him a b (by linarith) hfi
  have he : (∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r) =
      ∫ _r in Ioo a b, 2*Real.pi*(p.natDegree:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only [f,V]
    rw [root_radial_projection_mean p hp hn ξ hξ hunit r (ha.trans_lt hr.1)]
    field_simp [(by linarith [hr.1] : r≠0)]
  rw [he,setIntegral_const,Real.volume_real_Ioo_of_le hab,smul_eq_mul,mul_comm (b-a)] at hproj
  exact hproj.ge.trans (integral_mono_ae hfi hi
    (Eventually.of_forall (fun z => (le_abs_self _).trans (radial_projection_norm_bound z (V z)))))
end EHP
end
-- ===== EHP.RootEnergyExhaustion =====
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace EHP
/-- An upper bound for the normalized integrals of the nonnegative root
defect on all centered disks is also an upper bound for the full energy. -/
theorem weightedRootEnergy_le_of_disk_bounds {m : ℕ} (ξ : Fin m → ℂ) (B : ℝ)
    (hR : ∀ R : ℝ, 0  <  R →
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi ≤ B) :
    weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal B := by
  have hglobal : (∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z)) ≤ 
      ENNReal.ofReal (Real.pi*B) := by
    let S : ℕ → Set ℂ := fun j => closedBall 0 ((j:ℝ)+1)
    have hcover : (⋃ j, S j)=univ := by
      apply eq_univ_of_forall
      intro z
      obtain ⟨j,hj⟩ := exists_nat_gt ‖z‖
      exact mem_iUnion.mpr ⟨j,mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hmono : Monotone S := by
      intro i j hij
      apply closedBall_subset_closedBall
      exact_mod_cast (Nat.add_le_add_right hij 1)
    rw [← setLIntegral_univ,← hcover,setLIntegral_iUnion_of_directed _ hmono.directed_le]
    apply iSup_le
    intro j
    have hj : 0  <  (j:ℝ)+1 := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (rootTriangleDefect_integrable_disk ξ 0 _ hj)
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))]
    apply ENNReal.ofReal_le_ofReal
    have hh := (div_le_iff₀ Real.pi_pos).mp (hR _ hj)
    simpa only [mul_comm] using hh
  calc
    weightedRootEnergy ξ (fun _ => 1) =
        (ENNReal.ofReal Real.pi)⁻¹*(∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z)) := by
      simp only [weightedRootEnergy,weightedRootDefect_one]
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹*ENNReal.ofReal (Real.pi*B) := by gcongr
    _ = ENNReal.ofReal B := by
      rw [ENNReal.ofReal_mul Real.pi_pos.le,← mul_assoc,
        ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top,one_mul]
/-- The energy of all the roots reduces the available integral of the
logarithmic derivative on any disk containing the closed unit disk. -/
theorem integral_logDerivative_norm_disk_with_root_energy (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (a : ℝ) (ha : 1 ≤ a) :
    (∫ z in closedBall (0:ℂ) a, ‖p.derivative.eval z/p.eval z‖) +
      Real.pi*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤ 2*Real.pi*(p.natDegree:ℝ)*a := by
  let V (z : ℂ) := ‖p.derivative.eval z/p.eval z‖
  let J := 2*(p.natDegree:ℝ)*a-(∫ z in closedBall (0:ℂ) a, V z)/Real.pi
  have hpi := Real.pi_pos
  have hR (R : ℝ) (hR : 0  <  R) :
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi ≤ J := by
    let T := max a R
    have haT : a ≤ T := le_max_left _ _
    have hRT : R ≤ T := le_max_right _ _
    have hT := hR.trans_le hRT
    have hmono := setIntegral_mono_set (rootTriangleDefect_integrable_disk ξ 0 T hT)
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))
      (Eventually.of_forall (closedBall_subset_closedBall hRT))
    apply (div_le_div_of_nonneg_right hmono hpi.le).trans
    have hdisk := root_energy_disk_bound p hp.ne_zero ξ hξ T hT
    apply hdisk.trans
    change 2*(p.natDegree:ℝ)*T-(∫ z in closedBall (0:ℂ) T, V z)/Real.pi ≤ 
      2*(p.natDegree:ℝ)*a-(∫ z in closedBall (0:ℂ) a, V z)/Real.pi
    have hsplit := integral_closedBall_split_radius V a T haT
      (integrable_logDerivative_norm_disk p hp.ne_zero 0 T hT)
    have hann := logDerivative_annulus_lower p hp hn ξ hξ hunit a T ha haT
    change 2*Real.pi*(p.natDegree:ℝ)*(T-a) ≤ 
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T, V z at hann
    apply (mul_le_mul_iff_of_pos_right hpi).mp
    simp only [sub_mul,div_mul_cancel₀ _ hpi.ne']
    linarith only [hsplit,hann]
  have hnon : 0 ≤ ∫ z in closedBall (0:ℂ) 1, rootTriangleDefect ξ z :=
    integral_nonneg (fun z => rootTriangleDefect_nonneg ξ z)
  have hJ : 0 ≤ J := (div_nonneg hnon hpi.le).trans (hR 1 zero_lt_one)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightedRootEnergy_le_of_disk_bounds ξ J hR)
  rw [ENNReal.toReal_ofReal hJ] at he
  dsimp only [J] at he
  have hh := mul_le_mul_of_nonneg_right he hpi.le
  rw [sub_mul,div_mul_cancel₀ _ hpi.ne'] at hh
  change (∫ z in closedBall (0:ℂ) a, V z) + _ ≤ _
  linarith only [hh]
end EHP
end
-- ===== EHP.ExteriorSamplingIntegral =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
/-- Signed error between the circle mean and the sampled sine in the
logarithmic derivative integral. -/
def sampledBias (p : ℂ[X]) (k : ℕ) (ψ : ℝ) (z : ℂ) : ℝ :=
  ‖p.derivative.eval z/p.eval z‖*(2/Real.pi-sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))
def sampledLowerError (k : ℕ) : ℝ :=
  2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))
theorem sampledBias_average_of_modes (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ r C : ℝ) (hr : 1  <  r)
    (hmodes : ∀ q : ℕ, ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ C) :
    |circleAverage (sampledBias p k ψ) 0 r| ≤ sampledLowerError k*C := by
  have hs := polynomial_sampled_circle_fourier p hp hn ξ hξ hunit k hk ψ r hr
  have hc := (sampledSine_cosine_coefficient_sum k hk).mul_right C
  have hb := hs.norm_le_of_bounded hc (fun q => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sampled_cosine_coefficient_nonneg k q hk)]
    exact mul_le_mul_of_nonneg_left ((abs_re_phase_mul_le (q+1) ψ _).trans (hmodes q))
      (sampled_cosine_coefficient_nonneg k q hk))
  unfold sampledBias sampledLowerError
  simpa only [Real.norm_eq_abs] using hb
theorem exterior_power_integral_at (T : ℝ) (hT : 0  <  T) (n : ℕ) (hn : 0  <  n) :
    IntegrableOn (fun r : ℝ => (T/r)^(2*n)) (Ioi T) ∧
      (∫ r : ℝ in Ioi T, (T/r)^(2*n))=T/(2*(n:ℝ)-1) := by
  have he : radialLinearKernel T 1 (n-1)=(fun r : ℝ => (T/r)^(2*n)) := by
    ext r
    simp only [radialLinearKernel,sub_self,Real.rpow_zero,one_mul,show n-1+1=n by omega]
  have h := radialLinearKernel_integral T 1 T (n-1) hT (by norm_num)
  rw [he] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  simp [linearTailWeight,show n-1+1=n by omega,div_self hT.ne',div_eq_mul_inv]
/-- Integrating the common majorant for every nonconstant Fourier mode
gives a signed-area error uniform in the outer radius. -/
theorem sampledBias_annulus_of_modes (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ T C S : ℝ)
    (hT : 1  <  T) (hC : 0 ≤ C) (hS : T ≤ S)
    (hmodes : ∀ r : ℝ, T ≤ r → ∀ q : ℕ,
      ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ 
      (p.natDegree:ℝ)/r*(C*(T/r)^(2*(p.natDegree+k)))) :
    |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, sampledBias p k ψ z)| ≤ 
      Real.pi*(p.natDegree:ℝ)*sampledLowerError k*C*T/(2*((p.natDegree+k:ℕ):ℝ)-1) := by
  let f := sampledBias p k ψ
  let E := fun r : ℝ => circleAverage f 0 r
  let D := Real.pi*(p.natDegree:ℝ)*sampledLowerError k*C
  let N := p.natDegree+k
  have hβ : 0 ≤ sampledLowerError k := sampledSine_lower_error_nonneg k hk
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hT₀ : 0  <  T := by linarith
  have hS₀ := hT₀.trans_le hS
  have hpow := exterior_power_integral_at T hT₀ N (by dsimp [N]; omega)
  have hiM : IntegrableOn (fun r : ℝ => D*(T/r)^(2*N)) (Ioi T) := hpow.1.const_mul D
  have hnM : 0 ≤ᵐ[volume.restrict (Ioi T)] (fun r : ℝ => D*(T/r)^(2*N)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ := hT₀.trans (show T  <  r from hr)
    positivity
  have hm : Measurable f := by
    dsimp only [f,sampledBias]
    apply Measurable.mul (by fun_prop)
    exact measurable_const.sub ((continuous_sampledSine k).measurable.comp (by fun_prop))
  have hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo T S) := by
    have h := ((sampled_interior_integrable p hp.ne_zero k hk ψ S hS₀).neg).mono_set
      (show (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S ⊆ closedBall 0 S from
        fun z hz => mem_closedBall_zero_iff.mpr hz.2.le)
    convert h using 1
    funext z
    simp only [f,sampledBias,Pi.neg_apply]; ring
  have hpolar : (1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, f z)=
      ∫ r in Ioo T S, Real.pi*r*E r := by
    rw [integral_annulus_circleAverage f hm T S hT₀.le hi,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by dsimp [E]; ring)
  have hsub : Ioo T S ⊆ Ioi T := fun _ h => h.1
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.pi*r*E r) (volume.restrict (Ioo T S)) := by
    exact ((measurable_const.mul measurable_id).mul (measurable_sampled_circle_average p k ψ)).aestronglyMeasurable
  have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioo T S), ‖Real.pi*r*E r‖ ≤ D*(T/r)^(2*N) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hTr : T  <  r := hr.1
    have hr₀ := hT₀.trans hTr
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos Real.pi_pos hr₀)]
    have hh := sampledBias_average_of_modes p hp hn ξ hξ hunit k hk ψ r _
      (hT.trans hTr) (hmodes r hTr.le)
    apply (mul_le_mul_of_nonneg_left hh (mul_pos Real.pi_pos hr₀).le).trans_eq
    dsimp only [D,N]
    field_simp
  have hmaj := hiM.mono_set hsub
  have hlocal := hmaj.mono' hmeas hbound
  rw [show sampledBias p k ψ=f by rfl,hpolar]
  calc
    _ ≤ ∫ r in Ioo T S, ‖Real.pi*r*E r‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun r : ℝ => Real.pi*r*E r) (μ:=volume.restrict (Ioo T S))
    _ ≤ ∫ r in Ioo T S, D*(T/r)^(2*N) := integral_mono_ae hlocal.norm hmaj hbound
    _ ≤ ∫ r in Ioi T, D*(T/r)^(2*N) :=
      setIntegral_mono_set hiM hnM (Eventually.of_forall (fun _ h => hsub h))
    _ = _ := by rw [integral_const_mul,hpow.2]; dsimp only [D,N]; ring
end EHP
end
-- ===== EHP.Certificates.ConditionalDescentData =====
section
open Finset
namespace EHP.Certificates
def samplingFactorLower (k : ℕ) : ℚ :=
  1/(1-(samplingPiLower/(2*(k:ℚ)))^2/6+(samplingAngleUpper k)^4/120)
def rationalContourSamplingUpper (n k : ℕ) (T ρ : ℚ) : ℚ :=
  samplingPiUpper*((n-k:ℕ):ℚ)*T*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
      (2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))*
        ρ/(2*(n:ℚ)-1))
def descentDiskRate (n k : ℕ) : ℚ :=
  (2*(5/4:ℚ))^k*(17/12:ℚ)^(n-k)/
    (((999/1000:ℚ)*(3/2))^(2*n)*(179/200:ℚ)^(n-k))
def diskSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (3/2) (descentDiskRate n k)
namespace DescentRadiusBand
end DescentRadiusBand
end EHP.Certificates
end
-- ===== EHP.SampledEnergyGain =====
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace EHP
/-- The maximum of the sampled sine divided by its circle mean. -/
def sampledEnergyFactor (k : ℕ) : ℝ :=
  Real.pi / (2*((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))
theorem sampledEnergyFactor_eq (k : ℕ) :
    sampledEnergyFactor k =
      1+Real.pi/2*(1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi) := by
  let s := (k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))
  change Real.pi/(2*s) = 1 + Real.pi/2*(1/s-2/Real.pi)
  rw [mul_sub,show Real.pi/2*(2/Real.pi)=1 by field_simp]
  ring
def sampledUpperError (k : ℕ) : ℝ :=
  1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi
theorem sampled_inner_disk_energy (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ a₀ : ℝ) (ha₀ : 1 ≤ a₀) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) a₀, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      Real.pi*(p.natDegree:ℝ)*a₀*sampledUpperError k -
        Real.pi/2*sampledUpperError k*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let α := sampledUpperError k
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  have hα : 0 ≤ α := sampledSine_upper_error_nonneg k hk
  have hi := sampled_interior_integrable p hp.ne_zero k hk ψ a₀ (by linarith)
  have hV := integrable_logDerivative_norm_disk p hp.ne_zero 0 a₀ (by linarith)
  have hm : (∫ z in closedBall (0:ℂ) a₀, ‖V z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(V z).arg)-2/Real.pi)) ≤ 
      ∫ z in closedBall (0:ℂ) a₀, ‖V z‖*α := by
    apply integral_mono_ae hi (hV.mul_const α)
    exact Eventually.of_forall (fun z => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (sampledSine_bounds k hk _).2 _) (norm_nonneg _))
  rw [integral_mul_const] at hm
  have hcorr := integral_logDerivative_norm_disk_with_root_energy p hp hn ξ hξ hunit a₀ ha₀
  change (∫ z in closedBall (0:ℂ) a₀, ‖V z‖) + Real.pi*U ≤ _ at hcorr
  change (1/2:ℝ)*_ ≤ Real.pi*(p.natDegree:ℝ)*a₀*α-Real.pi/2*α*U
  linarith only [hm,mul_le_mul_of_nonneg_right hcorr hα]
end EHP
end
-- ===== EHP.CenteredContourEnergy =====
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal
namespace EHP
def sampledContourError (m k : ℕ) (T ρ : ℝ) : ℝ :=
  Real.pi*(m:ℝ)*T*(sampledUpperError k+sampledLowerError k*ρ/(2*((m+k:ℕ):ℝ)-1))
end EHP
end
-- ===== EHP.DescentSamplingBound =====
section
namespace EHP
open Certificates
theorem sampled_trig_error_enclosures (k : ℕ) (hk : 2 ≤ k)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k) :
    let K := (k:ℝ)
    let x := Real.pi/(2*K)
    (1/(K*Real.sin x)-2/Real.pi ≤ 1/(K*(samplingSinLower k:ℝ))-2/(samplingPiUpper:ℝ)) ∧
    (2/Real.pi-Real.cos x/(K*Real.sin x) ≤ 
      2/(samplingPiLower:ℝ)-(samplingCosLower k:ℝ)/(K*(samplingAngleUpper k:ℝ))) := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let y := (samplingAngleUpper k:ℝ)
  let lo := (samplingPiLower:ℝ)
  let hi := (samplingPiUpper:ℝ)
  have hpiL : lo ≤ Real.pi := by norm_num [lo,samplingPiLower]; linarith only [Real.pi_gt_d20]
  have hpiU : Real.pi ≤ hi := by norm_num [hi,samplingPiUpper]; linarith only [Real.pi_lt_d20]
  have hhi : 0 < hi := Real.pi_pos.trans_le hpiU
  have hlo : 0 < lo := by norm_num [lo,samplingPiLower]
  have hK : 0 < K := by dsimp [K]; exact_mod_cast (by omega : 0 < k)
  have hden : 0 < 2*K := by positivity
  have hy : y=hi/(2*K) := by simp [y,hi,K,samplingAngleUpper]
  have hx : 0 < x := by dsimp [x]; positivity
  have hxy : x ≤ y := by rw [hy]; exact div_le_div_of_nonneg_right hpiU hden.le
  have hlx : lo/(2*K) ≤ x := div_le_div_of_nonneg_right hpiL hden.le
  have hbot : (samplingSinLower k:ℝ) ≤ Real.sin x := by
    have h := Real.sin_ge_sub_cube hx.le
    have hrepr : (samplingSinLower k:ℝ)=lo/(2*K)-y^3/6 := by simp [lo,K,y,samplingSinLower]
    rw [hrepr]
    linarith only [h,hlx,pow_le_pow_left₀ hx.le hxy 3]
  have htop : Real.sin x ≤ y := (Real.sin_le hx.le).trans hxy
  have hc : (samplingCosLower k:ℝ) ≤ Real.cos x := by
    have hrepr : (samplingCosLower k:ℝ)=1-y^2/2 := by simp [y,samplingCosLower]
    rw [hrepr]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=x),pow_le_pow_left₀ hx.le hxy 2]
  have hA := mul_pos hK ((Rat.cast_pos (K:=ℝ)).mpr hsin)
  have hlow := mul_le_mul_of_nonneg_left hbot hK.le
  have hhigh := mul_le_mul_of_nonneg_left htop hK.le
  have hAs := hA.trans_le hlow
  have hα : 1/(K*Real.sin x)-2/Real.pi ≤ 1/(K*(samplingSinLower k:ℝ))-2/hi :=
    sub_le_sub (one_div_le_one_div_of_le hA hlow)
      (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpiU)
  have hβ : 2/Real.pi-Real.cos x/(K*Real.sin x) ≤ 2/lo-(samplingCosLower k:ℝ)/(K*y) := by
    apply sub_le_sub (div_le_div_of_nonneg_left (by norm_num) hlo hpiL)
    exact (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hcos) hAs hhigh).trans
      (div_le_div_of_nonneg_right hc hAs.le)
  exact ⟨hα,hβ⟩
end EHP
end
-- ===== EHP.ConditionalSamplingBound =====
section
namespace EHP
open Certificates
theorem samplingFactorLower_le (k : ℕ) (hk : 2 ≤ k) :
    (samplingFactorLower k:ℝ) ≤ sampledEnergyFactor k := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let lo := (samplingPiLower:ℝ)/(2*K)
  let hi := (samplingAngleUpper k:ℝ)
  let A := 1-lo^2/6+hi^4/120
  have hK : (2:ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hden : 0  <  2*K := by linarith
  have hx : 0  <  x := div_pos Real.pi_pos hden
  have hsin : 0  <  Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx
    (div_lt_self Real.pi_pos (by linarith : 1  <  2*K))
  have hlx : lo ≤ x := div_le_div_of_nonneg_right
    (by norm_num [samplingPiLower]; linarith only [Real.pi_gt_d20]) hden.le
  have hlo : 0 ≤ lo := div_nonneg (by norm_num [samplingPiLower]) hden.le
  have hhi : hi=(samplingPiUpper:ℝ)/(2*K) := by simp [hi,K,samplingAngleUpper]
  have hxh : x ≤ hi := by
    rw [hhi]
    exact div_le_div_of_nonneg_right (by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]) hden.le
  have ht := (abs_le.mp (sinTaylor_error 4 x)).2
  have htay : sinTaylor 4 x=x-x^3/6 := by
    norm_num [sinTaylor,Finset.sum_range_succ,trigZeroCoeff,Nat.factorial]
    <;> ring
  rw [htay,abs_of_pos hx] at ht
  norm_num [Nat.factorial] at ht
  have hv : Real.sin x ≤ x*(1-x^2/6+x^4/120) := by linarith only [ht]
  have hquad : 1-x^2/6+x^4/120 ≤ A := by
    dsimp only [A]
    linarith only [pow_le_pow_left₀ hlo hlx 2,pow_le_pow_left₀ hx.le hxh 4]
  have hupper := hv.trans (mul_le_mul_of_nonneg_left hquad hx.le)
  have hA : 0  <  A := pos_of_mul_pos_right (hsin.trans_le hupper) hx.le
  have hrepr : sampledEnergyFactor k=x/Real.sin x := by
    unfold sampledEnergyFactor
    change Real.pi/(2*(K*Real.sin x))=(Real.pi/(2*K))/Real.sin x
    ring
  rw [hrepr]
  have hr : (samplingFactorLower k:ℝ)=1/A := by
    simp [samplingFactorLower,A,hi,lo,K]
  rw [hr]
  exact (div_le_div_iff₀ hA hsin).mpr (by simpa only [one_mul] using hupper)
end EHP
end
-- ===== EHP.CertifiedContourSampling =====
section
open Polynomial
namespace EHP
open Certificates
theorem rational_contour_sampling_bound (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k) (T ρ : ℚ)
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ) :
    sampledContourError (n-k) k T ρ ≤ (rationalContourSamplingUpper n k T ρ:ℝ) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hden : 0 ≤ 2*(n:ℝ)-1 := by linarith
  have hrate : 0 ≤ (ρ:ℝ) := by exact_mod_cast hρ
  have hTr : 0 ≤ (T:ℝ) := by exact_mod_cast hT
  obtain ⟨ha,hb⟩ := sampled_trig_error_enclosures k hk hsin hcos
  have hsum := add_le_add ha (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hrate) hden)
  have hsum₀ := add_nonneg (sampledSine_upper_error_nonneg k (by omega)) (div_nonneg
    (mul_nonneg (sampledSine_lower_error_nonneg k (by omega)) hrate) hden)
  have hpi : Real.pi ≤ (samplingPiUpper:ℝ) := by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]
  unfold sampledContourError rationalContourSamplingUpper
  rw [Nat.sub_add_cancel hkn.le]
  push_cast
  have hpU : 0 ≤ (samplingPiUpper:ℝ) := Real.pi_pos.le.trans hpi
  apply mul_le_mul _ hsum hsum₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)) hTr
end EHP
end
namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1) = 0
theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

theorem sampled_bias_exterior_modes {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree = m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0  <  k) (ψ T ρ : ℝ) (hT : 1  <  T) (hT₂ : T ≤ 2) (hρ : 0 ≤ ρ)
    (hmodes : (∑ j, ξ j)=0 → ∀ r, T ≤ r → ∀ q : ℕ,
      ‖Real.circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ 
      (m:ℝ)/r*(ρ*(T/r)^(2*(m+k)))) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      sampledContourError m k T ρ -
      (Real.pi/2*sampledUpperError k)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let Z := Real.pi/2*sampledUpperError k*U
  let K := sampledContourError p.natDegree k T ρ
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*(sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)
  have hcent : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots p hp (by omega)).mp hc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hneg : sampledBias p k ψ = -f := by
    funext z
    simp only [sampledBias,f,Pi.neg_apply]
    ring
  have hinner := sampled_inner_disk_energy p hp (by omega) ξ hξ hunit k hk ψ T hT.le
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, f z) ≤ 
    Real.pi*(p.natDegree:ℝ)*T*sampledUpperError k-Z at hinner
  have hTS := hT₂.trans hS
  have hext := sampledBias_annulus_of_modes p hp (by omega) ξ hξ hunit k hk ψ T
    ρ S hT hρ hTS (hmodes hcent)
  rw [hneg] at hext
  change |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, -f z)| ≤ _ at hext
  rw [integral_neg,mul_neg,abs_neg] at hext
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, f z) ≤ K-Z
  rw [integral_closedBall_split_radius f T S hTS
    (sampled_interior_integrable p hp.ne_zero k hk ψ S (by linarith)),mul_add]
  apply (add_le_add hinner ((le_abs_self _).trans hext)).trans_eq
  dsimp only [K,sampledContourError]
  ring

end
end EHP
namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates
theorem sampled_bias_disk {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 2 ≤ k) (ψ : ℝ) (sample gain : ℚ)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k)
    (hrate : descentDiskRate (m+k) k ≤ 1) (hsample : diskSamplingUpper (m+k) k ≤ sample)
    (hgain : gain ≤ samplingFactorLower k) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤
      (sample:ℝ)-((gain:ℝ)-1)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let ρ := descentDiskRate (p.natDegree+k) k
  have hrepr : (ρ:ℝ)=diskContourRate p.natDegree k (999/1000) (3/2) (5/4) (179/200) := by
    unfold ρ descentDiskRate diskContourRate
    push_cast
    rw [Nat.add_sub_cancel]
  have hρr : 0≤(ρ:ℝ) := by
    rw [hrepr]
    apply diskContourRate_nonneg <;> norm_num
  have he := sampled_bias_exterior_modes p hp hn rfl hc ξ hξ hunit k (by omega) ψ
    (3/2) (ρ:ℝ) (by norm_num) (by norm_num) hρr (fun hcent x hx q => by
      rw [hrepr]
      exact disk_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent k (q+1)
        (by omega) (by omega) (999/1000) (3/2) x (89/200) (5/4) (179/200)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [←hrepr]; exact_mod_cast hrate)) S hS
  have herr := rational_contour_sampling_bound (p.natDegree+k) k hk (by omega) hsin hcos (3/2) ρ
      (by norm_num) (by exact_mod_cast hρr)
  rw [Nat.add_sub_cancel] at herr
  have hupp : sampledContourError p.natDegree k (3/2) (ρ:ℝ) ≤ (sample:ℝ) := by
    exact (by simpa only [diskSamplingUpper, ρ, Rat.cast_div, Rat.cast_ofNat] using herr :
      sampledContourError p.natDegree k (3/2) (ρ:ℝ) ≤ (diskSamplingUpper (p.natDegree+k) k:ℝ)).trans
        ((Rat.cast_le (K:=ℝ)).mpr hsample)
  have hg := ((Rat.cast_le (K:=ℝ)).mpr hgain).trans (samplingFactorLower_le k hk)
  rw [sampledEnergyFactor_eq] at hg
  have hgg : (gain:ℝ)-1 ≤ Real.pi/2*sampledUpperError k := by
    change (gain:ℝ) ≤ 1+Real.pi/2*sampledUpperError k at hg
    linarith only [hg]
  exact he.trans (sub_le_sub hupp (mul_le_mul_of_nonneg_right hgg ENNReal.toReal_nonneg))
end
end EHP


namespace EHP
noncomputable section
open Polynomial Complex Real MeasureTheory Filter Set Metric Finset
open scoped Topology ComplexConjugate
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem rootResolvent_ratio_bounds {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r  <  1) (ht : ‖t‖ ≤ r) :
    ‖rootResolvent ξ t ^ k / rootProduct ξ t‖ ≤ (1-r)⁻¹ ^ (m+k) ∧
    ‖rootProduct ξ t / rootResolvent ξ t ^ k‖ ≤ (1+r) ^ (m+k) := by
  have hA := rootResolvent_norm_bounds hm ξ hξ t r hr hr1 ht
  have hB := rootProduct_bounds ξ hξ t r hr hr1 ht
  have hminus : 0  <  1-r := by linarith
  have hplus : 0  <  1+r := by positivity
  have hAp : 0  <  ‖rootResolvent ξ t‖ := (by positivity : 0  <  1/(1+r)).trans_le hA.1
  have hBp : 0  <  ‖rootProduct ξ t‖ := (pow_pos hminus m).trans_le hB.1
  simp only [norm_div,norm_pow]
  constructor
  · calc
      ‖rootResolvent ξ t‖^k / ‖rootProduct ξ t‖
 ≤ (1/(1-r))^k / (1-r)^m := by
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hA.2 k)
          (pow_pos hminus m) hB.1
      _ = (1-r)⁻¹^(m+k) := by rw [one_div,pow_add,div_eq_mul_inv,inv_pow]; ring
  · calc
      ‖rootProduct ξ t‖ / ‖rootResolvent ξ t‖^k
 ≤ (1+r)^m / (1/(1+r))^k := by
        exact div_le_div₀ (by positivity) hB.2 (pow_pos (by positivity) k)
          (pow_le_pow_left₀ (by positivity) hA.1 k)
      _ = (1+r)^(m+k) := by rw [one_div,inv_pow,div_inv_eq_mul,pow_add]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exterior_modes_norm_bounds {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ) (k q : ℕ)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r  <  1) (ht : ‖t‖ ≤ r) :
    ‖exteriorModePlus ξ H k q t‖ ≤ ‖H t‖ * ((1-r)⁻¹ ^ (m+k))^q ∧
    ‖exteriorModeMinus ξ H k q t‖ ≤ ‖H t‖ * ((1+r) ^ (m+k))^q := by
  have hb := rootResolvent_ratio_bounds hm ξ hξ k t r hr hr1 ht
  simp only [exteriorModePlus,exteriorModeMinus,norm_mul,norm_pow]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.1 q) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.2 q) (norm_nonneg _)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_annulus {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ)
    (r : ℝ) (hr : 2 ≤ r) :
    ∀ w ∈ closedBall (0 : ℂ) ((9/10:ℝ)*r) \ ball 0 1,
      AnalyticAt ℂ (exteriorModeKernel ξ H k q r) w := by
  intro w hw
  have hlo : 1 ≤ ‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
  have hup : ‖w‖ ≤ (9/10:ℝ)*r := mem_closedBall_zero_iff.mp hw.1
  apply exteriorModeKernel_analytic hm ξ hξ H hH k q r (by linarith) w
  constructor
  · have : 1/r  <  1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  · linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem rootResolvent_sqrt_pair_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (t u : ℂ) (ht : ‖t‖ ≤ 5/18) (hu : ‖u‖ ≤ 9/10) :
    ‖H t‖*‖H u‖ ≤ 4 := by
  have ht1 : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have h₁ := (rootResolvent_norm_bounds hm ξ hξ t (5/18) (by norm_num) (by norm_num) ht).2
  have h₂ := (rootResolvent_norm_bounds hm ξ hξ u (9/10) (by norm_num) (by norm_num) hu).2
  rw [← hH t ht1] at h₁
  rw [← hH u hu1] at h₂
  norm_num at h₁ h₂
  have hs : (‖H t‖*‖H u‖)^2 ≤ (18/13:ℝ)*10 := by
    rw [mul_pow]
    exact mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)
  nlinarith [mul_nonneg (norm_nonneg (H t)) (norm_nonneg (H u))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_sphere_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) (w : ℂ)
    (hw : ‖w‖=(9/10:ℝ)*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤ 
      4*((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
  have hr0 : 0  <  r := by linarith
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hden : 0  <  (9/10:ℝ)*r^2 := by positivity
  let a : ℝ := 1/((9/10:ℝ)*r^2)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha5 : a ≤ 5/18 := by
    dsimp [a]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have ha1 : a  <  1 := by linarith
  have ht : ‖((r:ℂ)*w)⁻¹‖=a := by
    simp only [norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,a]
    ring
  have hu : ‖conj (w/(r:ℂ))‖=(9/10:ℝ) := by
    rw [norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw]
    field_simp
  have hplus := (exterior_modes_norm_bounds hm ξ hξ H k q ((r*w)⁻¹) a
    ha0 ha1 ht.le).1
  have hminus := (exterior_modes_norm_bounds hm ξ hξ H k q (conj (w/r)) (9/10)
    (by norm_num) (by norm_num) hu.le).2
  have hpair := rootResolvent_sqrt_pair_bound hm ξ hξ H hH ((r*w)⁻¹) (conj (w/r))
    (ht.le.trans ha5) hu.le
  have hfactors :
      ‖exteriorModePlus ξ H k q ((r*w)⁻¹)‖ *
        ‖exteriorModeMinus ξ H k q (conj (w/r))‖ ≤ 
      4 * (((1-a)⁻¹)^((m+k)*q) * (1+(9/10:ℝ))^((m+k)*q)) := by
    calc
      _ ≤ (‖H ((r*w)⁻¹)‖*((1-a)⁻¹^(m+k))^q) *
          (‖H (conj (w/r))‖*((1+(9/10:ℝ))^(m+k))^q) :=
        mul_le_mul hplus hminus (norm_nonneg _) (by positivity)
      _ = (‖H ((r*w)⁻¹)‖*‖H (conj (w/r))‖) *
          (((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q)) := by
        simp only [pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpair (by positivity)
  have halgebra :
      (((9/10:ℝ)*r)^(2*(m+k)*q))⁻¹ *
        (((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q)) =
      ((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
    rw [Nat.mul_assoc 2 (m+k) q,pow_mul,← inv_pow,← mul_pow,← mul_pow]
    congr 1
    dsimp [a]
    field_simp
  unfold exteriorModeKernel
  rw [norm_mul,norm_mul,norm_inv,norm_pow,norm_conj,hw,mul_assoc]
  calc
    _ ≤ (((9/10:ℝ)*r)^(2*(m+k)*q))⁻¹ *
        (4*(((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q))) :=
      mul_le_mul_of_nonneg_left hfactors (by positivity)
    _ = _ := by rw [← mul_assoc,mul_comm _ 4,mul_assoc,halgebra]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_average_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (exteriorModeKernel ξ H k q r) 0 1‖ ≤ 
      4*((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
  apply circleAverage_annulus_bound _ ((9/10:ℝ)*r) _ (by linarith)
    (exteriorModeKernel_annulus hm ξ hξ H hHa k q r hr)
  intro w hw
  exact exteriorModeKernel_sphere_bound hm ξ hξ H hH k q r hr w
    (mem_sphere_zero_iff_norm.mp hw)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exterior_mode_scalar_decay (r : ℝ) (hr : 2 ≤ r) :
    (1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)) ≤ (95/117:ℝ)*(2/r)^2 := by
  have hr0 : 0  <  r := by linarith
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hd : 0  <  (9/10:ℝ)^2*r^2-(9/10:ℝ) := by nlinarith
  apply (div_le_iff₀ hd).mpr
  rw [div_pow]
  field_simp
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_average_decay {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (exteriorModeKernel ξ H k q r) 0 1‖ ≤ 
      4*((95/117:ℝ)*(2/r)^2)^((m+k)*q) := by
  apply (exteriorModeKernel_average_bound hm ξ hξ H hHa hH k q r hr).trans
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hd : 0  <  (9/10:ℝ)^2*r^2-(9/10:ℝ) := by nlinarith
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity)
    (exterior_mode_scalar_decay r hr) _

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤ 
      4*(p.natDegree:ℝ)/r*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q) := by
  obtain ⟨H,hH0,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hHnorm : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖ :=
    fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hHnorm k q r (by linarith),
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
  calc
    _ ≤ ((p.natDegree:ℝ)/r)*(4*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q)) :=
      mul_le_mul_of_nonneg_left (exteriorModeKernel_average_decay hn ξ hunit H hHa hHnorm k q r hr)
        (by positivity)
    _ = _ := by ring


end
end EHP

namespace EHP.Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingUpper (n k : ℕ) : ℚ :=
  2*samplingPiUpper*((n-k:ℕ):ℚ)*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
    4*(2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))/
      (2*(n:ℚ)-1)*(95/117:ℚ)^n)


end EHP.Certificates

namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem sampled_bias_default {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) (ψ : ℝ) (sample gain : ℚ)
    (hsin : 0  <  samplingSinLower k) (hcos : 0 ≤ samplingCosLower k)
    (hsample : samplingUpper (m+k) k ≤ sample)
    (hgain : gain ≤ samplingFactorLower k) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      (sample:ℝ)-((gain:ℝ)-1)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let ρ : ℚ := 4*(95/117)^(p.natDegree+k)
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρr : 0 ≤ (ρ:ℝ) := by exact_mod_cast hρ
  have he := sampled_bias_exterior_modes p hp hn rfl hc ξ hξ hunit k (by omega) ψ
    2 (ρ:ℝ) (by norm_num) (by norm_num) hρr (fun _ r hr q => by
      have h := polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit k (q+1) r hr
      let x : ℝ := (95/117)*(2/r)^2
      have hx : 0 ≤ x := by dsimp only [x]; positivity
      have hx1 : x ≤ 1 := by
        dsimp only [x]
        exact mul_le_one₀ (by norm_num) (by positivity)
          (pow_le_one₀ (by positivity) ((div_le_one (by linarith : 0 < r)).mpr hr))
      have hpw : x^((p.natDegree+k)*(q+1)) ≤ x^(p.natDegree+k) := by
        rw [pow_mul]
        exact pow_le_of_le_one (pow_nonneg hx _) (pow_le_one₀ hx hx1) (by omega)
      calc
        _ ≤ 4*(p.natDegree:ℝ)/r*x^(p.natDegree+k) :=
          h.trans (mul_le_mul_of_nonneg_left hpw (by positivity))
        _ = _ := by
          dsimp only [x,ρ]
          push_cast
          rw [mul_pow,←pow_mul]
          ring) S hS
  have herr := rational_contour_sampling_bound (p.natDegree+k) k hk (by omega) hsin hcos 2 ρ
      (by norm_num) hρ
  rw [Nat.add_sub_cancel] at herr
  have hupp : sampledContourError p.natDegree k 2 (ρ:ℝ) ≤ (sample:ℝ) := by
    have hrepr : rationalContourSamplingUpper (p.natDegree+k) k 2 ρ = samplingUpper (p.natDegree+k) k := by
      unfold rationalContourSamplingUpper samplingUpper ρ
      ring
    rw [hrepr, Rat.cast_ofNat] at herr
    exact herr.trans ((Rat.cast_le (K:=ℝ)).mpr hsample)
  have hg := ((Rat.cast_le (K:=ℝ)).mpr hgain).trans (samplingFactorLower_le k hk)
  rw [sampledEnergyFactor_eq] at hg
  have hgg : (gain:ℝ)-1 ≤ Real.pi/2*sampledUpperError k := by
    change (gain:ℝ) ≤ 1+Real.pi/2*sampledUpperError k at hg
    linarith only [hg]
  exact he.trans (sub_le_sub hupp (mul_le_mul_of_nonneg_right hgg ENNReal.toReal_nonneg))
end
end EHP

namespace EHP
noncomputable section
open Real Polynomial Complex MeasureTheory Filter Set Metric
open scoped ENNReal Topology
def sampledErrorBound (m k : ℕ) : ℝ :=
  2*Real.pi*(m:ℝ)*
    (1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi+
      4*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
        ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))/
        (2*((m+k:ℕ):ℝ)-1)*(95/117:ℝ)^(m+k))

theorem sampledErrorBound_nonneg (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    0 ≤ sampledErrorBound m k := by
  have hα := sampledSine_upper_error_nonneg k hk
  have hβ := sampledSine_lower_error_nonneg k hk
  have hmk : (1:ℝ) ≤ ((m+k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ m+k)
  have hd : 0 < 2*((m+k:ℕ):ℝ)-1 := by linarith
  unfold sampledErrorBound
  positivity

theorem sampling_alpha_bound (k : ℕ) (hk : 32 ≤ k) :
    (k:ℝ)^2*(1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi) ≤ 
      Real.pi/(12*(1999/2000:ℝ)) := by
  let K : ℝ := k
  let v : ℝ := Real.pi/(2*K)
  let A : ℝ := K*Real.sin v
  have hK : (32:ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hk
  have hKp : 0 < K := by linarith
  have hv : 0 < v := by dsimp only [v]; positivity
  have hKv : K*v=Real.pi/2 := by dsimp only [v]; field_simp
  have hp : Real.pi^2 < (99/10:ℝ) := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have hv2 : v^2 ≤ (3/1000:ℝ) := by
    have hs : K^2*v^2=Real.pi^2/4 := by
      calc
        K^2*v^2=(K*v)^2 := by ring
        _ = _ := by rw [hKv]; ring
    have hK2 : (1024:ℝ) ≤ K^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hK2) (sq_nonneg v)]
  have hs := Real.sin_ge_sub_cube hv.le
  have hAs : A ≥ K*(v-v^3/6) := mul_le_mul_of_nonneg_left hs hKp.le
  have hAv : K*v^3=(Real.pi/2)*v^2 := by nlinarith [hKv]
  have hA : A ≥ (Real.pi/2)*(1999/2000:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hv2 Real.pi_pos.le
    nlinarith
  have hAp : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hsquare : K^2*v^2=Real.pi^2/4 := by
    calc
      K^2*v^2=(K*v)^2 := by ring
      _ = _ := by rw [hKv]; ring
  have hnum : K^2*(Real.pi-2*A) ≤ Real.pi^3/24 := by
    have h₁ : Real.pi-2*A ≤ Real.pi*v^2/6 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg K)
    have h₃ := congrArg (fun t : ℝ => Real.pi*t/6) hsquare
    nlinarith
  have hden : Real.pi^3/24 ≤ (Real.pi/(12*(1999/2000:ℝ)))*(A*Real.pi) := by
    have hh := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ Real.pi^2/(12*(1999/2000:ℝ)))
    norm_num at hh ⊢
    nlinarith
  have he : K^2*(1/A-2/Real.pi)=K^2*(Real.pi-2*A)/(A*Real.pi) := by
    field_simp
  change K^2*(1/A-2/Real.pi) ≤ _
  rw [he]
  exact (div_le_iff₀ (mul_pos hAp Real.pi_pos)).mpr (hnum.trans hden)

theorem sampling_beta_bound (k : ℕ) (hk : 32 ≤ k) :
    (k:ℝ)^2*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
      ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))) ≤ Real.pi/4 := by
  let K : ℝ := k
  let v : ℝ := Real.pi/(2*K)
  have hK : (32:ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hk
  have hKp : 0 < K := by linarith
  have hv : 0 < v := by dsimp only [v]; positivity
  have hKv : K*v=Real.pi/2 := by dsimp only [v]; field_simp
  have hv1 : v < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*K)).mpr
    linarith [Real.pi_lt_four]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := v)
  have hcos0 : 0 ≤ Real.cos v := by nlinarith
  have hs := Real.sin_le hv.le
  have hA : K*Real.sin v ≤ Real.pi/2 := by nlinarith
  have hAp : 0 < K*Real.sin v := sampledSine_denominator_pos k (by omega)
  have hh : Real.cos v/(Real.pi/2) ≤ Real.cos v/(K*Real.sin v) :=
    div_le_div_of_nonneg_left hcos0 hAp hA
  have hh' : 2/Real.pi-Real.cos v/(K*Real.sin v) ≤ v^2/Real.pi := by
    have h₁ : 2/Real.pi-Real.cos v/(Real.pi/2) ≤ v^2/Real.pi := by
      apply (le_of_mul_le_mul_right (a := Real.pi) ?_ Real.pi_pos)
      field_simp
      nlinarith
    linarith
  have hm := mul_le_mul_of_nonneg_left hh' (sq_nonneg K)
  have he : K^2*(v^2/Real.pi)=Real.pi/4 := by
    dsimp only [v]
    field_simp
    ring
  rw [he] at hm
  exact hm

theorem sampledErrorBound_large_degree (n k : ℕ) (hn : 256 ≤ n)
    (hk : 0 < k) (hkn : k+2 ≤ n) (hksq : 4*n ≤ k^2) :
    sampledErrorBound (n-k) k < (423/1000:ℝ) := by
  have hk32 : 32 ≤ k := by nlinarith
  let A := 1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi
  let B := 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
    ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))
  let m : ℝ := (n-k:ℕ)
  have hA : 0 ≤ A := sampledSine_upper_error_nonneg k hk
  have hB : 0 ≤ B := sampledSine_lower_error_nonneg k hk
  have ha : (k:ℝ)^2*A ≤ Real.pi/(12*(1999/2000:ℝ)) := sampling_alpha_bound k hk32
  have hb : (k:ℝ)^2*B ≤ Real.pi/4 := sampling_beta_bound k hk32
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hmle : m ≤ (n:ℝ) := by dsimp only [m]; exact_mod_cast (Nat.sub_le n k)
  have hkR : 4*(n:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hksq
  have hma : m*A ≤ Real.pi/(48*(1999/2000:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (show 4*m ≤ (k:ℝ)^2 by linarith) hA
    norm_num at ha ⊢
    nlinarith
  have hmb : m*B ≤ Real.pi/16 := by
    have hh := mul_le_mul_of_nonneg_right (show 4*m ≤ (k:ℝ)^2 by linarith) hB
    nlinarith
  have hnR : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (511:ℝ) ≤ 2*(n:ℝ)-1 := by linarith
  have hdp : 0 < 2*(n:ℝ)-1 := by linarith
  have hpow : (95/117:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htail : 4*B/(2*(n:ℝ)-1)*(95/117:ℝ)^n ≤ 4*B/511 := by
    calc
      _ ≤ 4*B/(2*(n:ℝ)-1) := mul_le_of_le_one_right (by positivity) hpow
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
  have hsum : m*(A+4*B/(2*(n:ℝ)-1)*(95/117:ℝ)^n) ≤ 
      Real.pi/(48*(1999/2000:ℝ))+Real.pi/(4*511) := by
    have hh := mul_le_mul_of_nonneg_left htail hm
    norm_num at hma ⊢
    nlinarith
  have he : sampledErrorBound (n-k) k=
      2*Real.pi*(m*(A+4*B/(2*(n:ℝ)-1)*(95/117:ℝ)^n)) := by
    dsimp only [sampledErrorBound,A,B,m]
    rw [Nat.sub_add_cancel (show k ≤ n by omega)]
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*Real.pi)).trans_lt
  have hp : Real.pi^2 < (99/10:ℝ) := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  norm_num
  nlinarith


end
end EHP

open EHP Polynomial MeasureTheory Filter Set Metric
open scoped ENNReal Topology
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro m k hm hk hn hks q hq hd hc ξ hξ hunit ψ T hT
  subst m
  let ρ : ℝ := 4*(95/117:ℝ)^(q.natDegree+k)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have he := sampled_bias_exterior_modes q hq hm rfl hc ξ hξ hunit k (by omega) ψ
    2 ρ (by norm_num) (by norm_num) hρ (fun _ r hr j => by
      have h := polynomialExteriorMode_decay q hq (by omega) ξ hξ hunit k (j+1) r hr
      let x : ℝ := (95/117)*(2/r)^2
      have hx : 0 ≤ x := by dsimp [x]; positivity
      have hx1 : x ≤ 1 := by
        dsimp only [x]
        exact mul_le_one₀ (by norm_num) (by positivity)
          (pow_le_one₀ (by positivity) ((div_le_one (by linarith : 0<r)).mpr hr))
      have hpw : x^((q.natDegree+k)*(j+1)) ≤ x^(q.natDegree+k) := by
        rw [pow_mul]
        exact pow_le_of_le_one (pow_nonneg hx _) (pow_le_one₀ hx hx1) (by omega)
      calc
        _ ≤ 4*(q.natDegree:ℝ)/r*x^(q.natDegree+k) :=
          h.trans (mul_le_mul_of_nonneg_left hpw (by positivity))
        _ = _ := by
          dsimp only [x,ρ]
          rw [mul_pow,←pow_mul]
          ring) T hT
  have hnon : 0 ≤ Real.pi/2*sampledUpperError k*(weightedRootEnergy ξ (fun _ => 1)).toReal :=
    mul_nonneg (mul_nonneg (by positivity) (sampledSine_upper_error_nonneg k (by omega))) ENNReal.toReal_nonneg
  have hbound := he.trans (sub_le_self _ hnon)
  have heq : sampledContourError q.natDegree k 2 ρ = sampledErrorBound q.natDegree k := by
    dsimp [sampledContourError, sampledErrorBound, sampledUpperError, sampledLowerError, ρ]
    ring
  rw [heq] at hbound
  have hnum := sampledErrorBound_large_degree (q.natDegree+k) k hn (by omega) (by omega) hks
  rw [Nat.add_sub_cancel] at hnum
  exact (by simpa only [sampledSine] using hbound.trans hnum.le)
