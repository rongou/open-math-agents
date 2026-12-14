import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
The equilibrium set is closed because the force of each nonzero charge dominates
near its site. Nonzero total charge gives boundedness by rescaling at infinity.
The inverse function theorem isolates each equilibrium, so compactness gives finiteness.
The force formula and compactness argument follow
`Arxiv.2607.27197.maxwell_conjecture.variants.three_charges.R1.H1`.
-/

namespace OMA.MaxwellFiniteEquilibria

open Arxiv.«2607.27197» Filter InnerProductSpace Set
open scoped BigOperators Gradient Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)

private noncomputable def coulombTerm (c : ℝ) (v : E) : E :=
  (-c / ‖v‖ ^ 3) • v

private noncomputable def force (x : E) : E :=
  ∑ j, coulombTerm (q j) (x - a j)

private theorem continuousAt_coulombTerm (c : ℝ) {v : E} (hv : v ≠ 0) :
    ContinuousAt (coulombTerm c) v := by
  have hn := norm_ne_zero_iff.mpr hv
  unfold coulombTerm
  fun_prop (disch := exact pow_ne_zero _ hn)

private theorem norm_sub_derivative {b x : E} (hne : x ≠ b) :
    HasFDerivAt (fun y : E => ‖y - b‖) (‖x - b‖⁻¹ • innerSL ℝ (x - b)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hs : HasFDerivAt (fun y : E => ‖y - b‖ ^ 2)
      (2 • innerSL ℝ (x - b)) x := by
    simpa using ((hasFDerivAt_id x).sub_const b).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [hn]
    norm_num

private theorem coulomb_hasGradient (c : ℝ) {b x : E} (hne : x ≠ b) :
    HasGradientAt (fun y : E => c / dist y b) (coulombTerm c (x - b)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := ((hasDerivAt_inv hn).comp_hasFDerivAt x (norm_sub_derivative hne)).const_mul c
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hd using 1
  ext v
  simp [coulombTerm, toDual_apply_apply, div_eq_mul_inv, smul_smul]
  field_simp [hn]
  simp

private theorem mem_equilibria_iff (x : E) :
    x ∈ equilibria q a ↔ x ∉ range a ∧ force q a x = 0 := by
  change (_ ∧ _) ↔ _
  apply and_congr_right
  intro hx
  have hg : HasGradientAt (potential q a) (force q a x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    unfold potential force
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun j _ =>
      (coulomb_hasGradient (q j) (fun h => hx ⟨j, h.symm⟩)).hasFDerivAt
  rw [hg.gradient]

/-- At an equilibrium the Hessian makes the derivative of the differential invertible. -/
private theorem equilibria_discrete
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    IsDiscrete (equilibria q a) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let V := potential q a
  let H := fderiv ℝ (fderiv ℝ V) x
  have hker : H.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra h
    obtain ⟨w, hw⟩ := hnd x hx v h
    apply hw
    simpa [iteratedFDeriv_two_apply, H, V] using congrArg (fun l : E →L[ℝ] ℝ => l w) hv
  have hdim := (toDual ℝ E).toLinearEquiv.finrank_eq
  let L := ContinuousLinearEquiv.ofBijective H hker
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker)
  have hs : ContDiffAt ℝ 2 V x := by
    apply ContDiffAt.sum
    intro j _
    have hne : x ≠ a j := fun h => hx.1 ⟨j, h.symm⟩
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const hne)
      (dist_ne_zero.mpr hne)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ V) x := hs.fderiv_right (by norm_num)
  have hl : HasStrictFDerivAt (fderiv ℝ V) (L : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    hd.hasStrictFDerivAt (by norm_num)
  let U := hl.toOpenPartialHomeomorph (fderiv ℝ V)
  have hxU : x ∈ U.source := hl.mem_toOpenPartialHomeomorph_source
  refine ⟨U.source, U.open_source, Set.ext fun y => ?_⟩
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hyU, hy⟩ => U.injOn hyU hxU ?_, fun h => h ▸ ⟨hxU, hx⟩⟩
  change fderiv ℝ V y = fderiv ℝ V x
  exact (toDual ℝ E).symm.injective (hy.2.trans hx.2.symm)

/-- The force of the other charges is continuous at the given site. -/
private theorem eventually_not_equilibrium_at_site
    (ha : Function.Injective a) (i : Fin n) (hq : q i ≠ 0) :
    ∀ᶠ x in 𝓝 (a i), x ∉ equilibria q a := by
  let rest (x : E) := ∑ j ∈ Finset.univ.erase i, coulombTerm (q j) (x - a j)
  have hc : ContinuousAt rest (a i) := by
    apply tendsto_finsetSum
    intro j hj
    have hne : a i - a j ≠ 0 :=
      sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hj).symm)
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun y : E => y - a j) (x := a i) (by fun_prop)
  have hc' : ContinuousAt (fun x => ‖rest x‖ * ‖x - a i‖ ^ 2) (a i) :=
    hc.norm.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2)
  have hne : ‖rest (a i)‖ * ‖a i - a i‖ ^ 2 ≠ |q i| := by
    simpa using (abs_pos.mpr hq).ne
  filter_upwards [hc'.eventually_ne hne] with x hx
  intro he
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp he
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hsrc ⟨i, h.symm⟩)
  have hrest : rest x = -coulombTerm (q i) (x - a i) := eq_neg_of_add_eq_zero_left
    ((Finset.sum_erase_add Finset.univ (fun j => coulombTerm (q j) (x - a j))
      (Finset.mem_univ i)).trans hzero)
  apply hx
  rw [hrest, norm_neg, coulombTerm, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  field_simp [hn]

private theorem equilibria_closed (ha : Function.Injective a) (hq : ∀ i, q i ≠ 0) :
    IsClosed (equilibria q a) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hsrc : x ∈ range a
  · obtain ⟨i, rfl⟩ := hsrc
    exact eventually_not_equilibrium_at_site q a ha i (hq i)
  have hc : ContinuousAt (force q a) x := by
    apply tendsto_finsetSum
    intro j _
    have hne : x - a j ≠ 0 := sub_ne_zero.mpr fun h => hsrc ⟨j, h.symm⟩
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun y : E => y - a j) (x := x) (by fun_prop)
  have hne : force q a x ≠ 0 :=
    fun h => hx ((mem_equilibria_iff q a x).mpr ⟨hsrc, h⟩)
  exact (hc.eventually_ne hne).mono fun y hy he => hy ((mem_equilibria_iff q a y).mp he).2

private noncomputable def scaledForce (t : ℝ) (e : E) : E :=
  ∑ j, coulombTerm (q j) (e - t • a j)

/-- At reciprocal radius zero the rescaled force is the monopole field. -/
private theorem eventually_scaledForce_ne_zero (htotal : (∑ j, q j) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e ∈ Metric.sphere (0 : E) 1, scaledForce q a t e ≠ 0 := by
  apply (isCompact_sphere (0 : E) (1 : ℝ)).eventually_forall_of_forall_eventually
  intro e he
  have hu : ‖e‖ = 1 := by simpa using he
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at hu
  have hc : ContinuousAt (fun z : ℝ × E => scaledForce q a z.1 z.2) (0, e) := by
    apply tendsto_finsetSum
    intro j _
    have hne : e - (0 : ℝ) • a j ≠ 0 := by simpa using he0
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun z : ℝ × E => z.2 - z.1 • a j) (x := (0, e)) (by fun_prop)
  have hne : scaledForce q a 0 e ≠ 0 := by
    simpa [scaledForce, coulombTerm, hu, ← Finset.sum_smul] using
      smul_ne_zero (neg_ne_zero.mpr htotal) he0
  exact hc.eventually_ne hne

private theorem rescale_force (x : E) (t : ℝ) (ht : 0 < t) (hx : x ∉ range a) :
    scaledForce q a t (t • x) = (1 / t ^ 2) • force q a x := by
  rw [scaledForce, force, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hn : ‖x - a j‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => hx ⟨j, h.symm⟩)
  rw [coulombTerm, coulombTerm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    smul_smul, smul_smul, mul_pow]
  congr 1
  field_simp

private theorem equilibria_bounded (htotal : (∑ j, q j) ≠ 0) :
    Bornology.IsBounded (equilibria q a) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (eventually_scaledForce_ne_zero q a htotal)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨δ⁻¹, fun x hx => ?_⟩
  by_contra! hlarge
  have hnorm : 0 < ‖x‖ := (inv_pos.mpr hδ).trans hlarge
  let t := ‖x‖⁻¹
  have ht : 0 < t := inv_pos.mpr hnorm
  have hsmall : t < δ := (inv_lt_comm₀ hnorm hδ).mpr hlarge
  have htb : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Real.dist_eq, abs_of_pos ht] using hsmall
  have hunit : t • x ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, t, hnorm.ne']
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp hx
  exact hball htb (t • x) hunit (by rw [rescale_force q a x t ht hsrc, hzero, smul_zero])

theorem finite_equilibria (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    (htotal : (∑ j, q j) ≠ 0)
    (hmorse : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    (equilibria q a).Finite :=
  (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨equilibria_closed q a ha hq, equilibria_bounded q a htotal⟩).finite
    (equilibria_discrete q a hmorse)

end OMA.MaxwellFiniteEquilibria

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.H1 := by
  intro n _ q a ha hq htotal hmorse
  exact MaxwellFiniteEquilibria.finite_equilibria q a ha hq htotal hmorse
