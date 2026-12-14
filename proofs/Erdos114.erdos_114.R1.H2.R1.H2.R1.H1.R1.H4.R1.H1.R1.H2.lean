import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

noncomputable section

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

theorem integrable_inverse_distance_closedBall (a b : ℂ) (R : ℝ) (hR : 0<R) :
    IntegrableOn (fun z : ℂ => ‖z-a‖⁻¹) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖z-a‖⁻¹)
      (volume.restrict (closedBall b R)) from (by fun_prop :
        Measurable (fun z : ℂ => ‖z-a‖⁻¹)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))).mp
  exact ne_of_lt ((inverse_distance_rearrangement a R hR _ measurableSet_closedBall
    (by simp)).trans_lt ENNReal.ofReal_lt_top)

theorem integral_inverse_distance_closedBall_le (a b : ℂ) (R : ℝ) (hR : 0<R) :
    (∫ z in closedBall b R, ‖z-a‖⁻¹)≤2*Real.pi*R := by
  have h := inverse_distance_rearrangement a R hR (closedBall b R)
    measurableSet_closedBall (by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_inverse_distance_closedBall a b R hR)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

theorem rootTriangleDefect_integrable_disk {m : ℕ} (ξ : Fin m → ℂ)
    (b : ℂ) (R : ℝ) (hR : 0<R) :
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
    (T : ℝ) (hT : 0<T) :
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
  have hs : (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹)≤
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
-- ===== EHP.RootEnergyExhaustion =====
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped Topology ENNReal

namespace EHP

/-- An upper bound for the normalized integrals of the nonnegative root
defect on all centered disks is also an upper bound for the full energy. -/
theorem weightedRootEnergy_le_of_disk_bounds {m : ℕ} (ξ : Fin m → ℂ) (B : ℝ)
    (hR : ∀ R : ℝ, 0<R →
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi ≤ B) :
    weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal B := by
  have hglobal : (∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z))≤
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
    have hj : 0<(j:ℝ)+1 := by positivity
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

end EHP

end
-- ===== EHP.SampledUnitRootBound =====
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

theorem sampled_root_energy_disk_bound_of_error (p : ℂ[X]) (hp : p.Monic)
    (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (k : ℕ) (hk : 0<k) (ψ T K : ℝ) (hT : 0<T)
    (herr : (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ K) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
      2*(p.natDegree:ℝ)*T-
        (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
          sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))+
        K := by
  have hroot := root_energy_disk_bound p hp.ne_zero ξ hξ T hT
  have hi := sampled_density_integrable p hp.ne_zero k hk ψ T hT
  have hV := integrable_logDerivative_norm_disk p hp.ne_zero 0 T hT
  have he : (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi))=
      (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))-
      (2/Real.pi)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖) := by
    simp_rw [mul_sub]
    rw [integral_sub hi (hV.mul_const _),integral_mul_const,mul_comm]
  rw [he] at herr
  have hcalc (a b c d K : ℝ) (h₁ : a≤d-b/Real.pi)
      (h₂ : (1/2:ℝ)*(c-2/Real.pi*b)≤K) : a≤d-(1/2:ℝ)*c+K := by
    ring_nf at h₁ h₂ ⊢
    linarith
  exact hcalc _ _ _ _ _ hroot herr

end EHP

end

namespace EHP
open MeasureTheory Filter Set Metric Polynomial
open scoped ENNReal Topology
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)
def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ
def sampledLineDeficit (G : ℂ[X]) (k : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
    (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h
theorem root_energy_le_of_sampled_disk_bounds (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ K : ℝ)
    (hlim0 : Tendsto (fun T : ℝ => 2*(p.natDegree:ℝ)*T-
      (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)))
      atTop (𝓝 (sampledLineDeficit p k ψ).toReal))
    (hKdisk : ∀ T : ℝ, 2≤T →
      (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
        2*(p.natDegree:ℝ)*T - (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T,
          ‖p.derivative.eval z/p.eval z‖ * sampledSine k
            (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))+K) :
    weightedRootEnergy ξ (fun _ => 1) ≤
      ENNReal.ofReal ((sampledLineDeficit p k ψ).toReal+K) ∧
      0 ≤ (sampledLineDeficit p k ψ).toReal+K := by
  let D := (sampledLineDeficit p k ψ).toReal
  have hlim := hlim0.add_const K
  have hR (R : ℝ) (hR : 0<R) :
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi≤D+K := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (max 2 R)] with T hT
    have h2T : 2≤T := (le_max_left _ _).trans hT
    have hRT : R≤T := (le_max_right _ _).trans hT
    have hi := rootTriangleDefect_integrable_disk ξ 0 T (by linarith)
    have hm := setIntegral_mono_set hi
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))
      (Eventually.of_forall (closedBall_subset_closedBall hRT))
    exact (div_le_div_of_nonneg_right hm Real.pi_pos.le).trans
      (hKdisk T h2T)
  have hnon : 0 ≤ ∫ z in closedBall (0:ℂ) 1, rootTriangleDefect ξ z :=
    integral_nonneg (fun z => rootTriangleDefect_nonneg ξ z)
  exact ⟨weightedRootEnergy_le_of_disk_bounds ξ (D+K) hR,
    (div_nonneg hnon Real.pi_pos.le).trans (hR 1 zero_lt_one)⟩


end EHP

open EHP Polynomial Filter MeasureTheory Set Metric Finset
open scoped ENNReal Topology
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro hlim
  dsimp only [OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1]
  intro m k hm hk q hq hd hc ξ hξ hunit ψ K hb
  subst m
  have hL := hlim q.natDegree k hm hk q hq rfl hc ξ hξ hunit ψ
  have hL' : Tendsto (fun T : ℝ => 2*(q.natDegree:ℝ)*T-
      (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖*
        sampledSine k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)))
      atTop (𝓝 (sampledLineDeficit q k ψ).toReal) := by
    simpa only [sampledSine, sampledLineDeficit, polynomialAngularCount, targetAngleCount, neg_mul] using hL
  have hK (T : ℝ) (hT : 2≤T) := sampled_root_energy_disk_bound_of_error q hq ξ hξ
    k hk ψ T K (by linarith) (hb T hT)
  have h := root_energy_le_of_sampled_disk_bounds q hq hm ξ hξ hunit k hk ψ K hL' hK
  simpa only [weightedRootEnergy, weightedRootDefect_one, rootTriangleDefect,
    sampledLineDeficit, polynomialAngularCount, targetAngleCount, neg_mul] using h
