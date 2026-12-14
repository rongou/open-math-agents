import OMAStatements.S_mo_346534
import Mathlib

-- Problem: mo-346534
-- Upstream: https://mathoverflow.net/questions/346534
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_346534

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal

private abbrev X := OnePoint ℕ

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private def points : ℕ ≃ X where
  toFun
    | 0 => OnePoint.infty
    | n + 1 => ↑n
  invFun := OnePoint.rec 0 Nat.succ
  left_inv := by intro n; cases n <;> rfl
  right_inv := by intro x; induction x using OnePoint.rec <;> rfl

private noncomputable def mass (x : X) : ℝ≥0∞ := (2⁻¹) ^ points.symm x

private noncomputable def μ : Measure X := Measure.sum fun x : X => mass x • Measure.dirac x

private theorem mass_singleton (x : X) : μ {x} = mass x :=
  Measure.sum_smul_dirac_singleton

local instance : IsFiniteMeasure μ where
  measure_univ_lt_top := by
    change Measure.sum (fun x : X => mass x • Measure.dirac x) univ < ∞
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← points.tsum_eq]
    simp [mass]

private theorem mass_ne_zero (x : X) : μ {x} ≠ 0 := by
  rw [mass_singleton]
  exact pow_ne_zero _ (by norm_num)

local instance : μ.IsOpenPosMeasure where
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    exact ne_of_gt ((pos_iff_ne_zero.mpr (mass_ne_zero x)).trans_le
      (measure_mono (singleton_subset_iff.mpr hx)))

private theorem ae_point {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) (x : X) : p x := by
  by_contra hx
  exact mass_ne_zero x (measure_mono_null (singleton_subset_iff.mpr hx) (ae_iff.mp h))

private noncomputable abbrev H := Lp ℝ 2 μ

private noncomputable def ind (x : X) : X → ℝ := Set.indicator {x} fun _ => 1

private noncomputable def basisVector (x : X) : H :=
  indicatorConstLp 2 (measurableSet_singleton x) (measure_ne_top μ _) 1

private theorem basis_apply (x y : X) : basisVector x y = ind x y :=
  ae_point indicatorConstLp_coeFn y

private theorem inner_basis (x : X) (f : H) :
    ⟪basisVector x, f⟫_ℝ = μ.real {x} * f x := by
  rw [basisVector, L2.inner_indicatorConstLp_one, integral_singleton, smul_eq_mul]

private theorem mass_real_pos (x : X) : 0 < μ.real {x} := by
  exact ENNReal.toReal_pos (mass_ne_zero x) (measure_ne_top μ _)

private noncomputable def evalAt (x : X) : H →L[ℝ] ℝ :=
  (μ.real {x})⁻¹ • innerSL ℝ (basisVector x)

private theorem evalAt_apply (x : X) (f : H) : evalAt x f = f x := by
  rw [evalAt, smul_apply, innerSL_apply_apply, inner_basis, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (mass_real_pos x).ne', one_mul]

private noncomputable def weight (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (n + 1)

private theorem real_mass_nat (n : ℕ) : μ.real {(n : X)} = weight n := by
  rw [measureReal_def, mass_singleton, mass, ENNReal.toReal_pow]
  congr 1
  norm_num

private theorem summable_weight : Summable weight :=
  summable_geometric_two.comp_injective Nat.succ_injective

private noncomputable def rankTerm (n : ℕ) : H →L[ℝ] H :=
  rankOne ℝ (basisVector (n : X)) (basisVector (n : X))

private theorem rankTerm_summable : Summable rankTerm := by
  apply summable_weight.of_norm_bounded
  intro n
  rw [rankTerm, norm_rankOne, ← real_inner_self_eq_norm_mul_norm,
    inner_basis, basis_apply, real_mass_nat]
  simp [ind]

private noncomputable def S : H →L[ℝ] H := ∑' n, rankTerm n

private theorem S_apply (f : H) (x : X) :
    S f x = x.elim 0 (fun n => weight n * f (n : X)) := by
  let E := (evalAt x).comp (ContinuousLinearMap.apply ℝ H f)
  have hE (L : H →L[ℝ] H) : E L = L f x := by
    change evalAt x (L f) = L f x
    exact evalAt_apply x (L f)
  have hTerm (n : ℕ) : E (rankTerm n) = weight n * f (n : X) * ind (n : X) x := by
    rw [hE, rankTerm, rankOne_apply, inner_basis, real_mass_nat]
    exact (ae_point (Lp.coeFn_smul _ _) x).trans (by simp [basis_apply, smul_eq_mul])
  rw [← hE, S, E.map_tsum rankTerm_summable]
  simp only [hTerm]
  induction x using OnePoint.rec with
  | infty => simp [ind]
  | coe k =>
    rw [tsum_eq_single k]
    · simp [ind]
    · intro n hn
      have hkn : (k : X) ≠ (n : X) := fun h => hn (OnePoint.coe_injective h).symm
      simp [ind, hkn]

private theorem S_positive : S.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro f g
    change ⟪S f, g⟫_ℝ = ⟪f, S g⟫_ℝ
    simp only [L2.inner_def, Real.inner_apply]
    apply congrArg (integral μ)
    funext x
    rw [S_apply, S_apply]
    induction x using OnePoint.rec with
    | infty => simp
    | coe n => simp only [OnePoint.elim_some]; ring
  · intro f
    rw [L2.inner_def]
    apply integral_nonneg
    intro x
    change 0 ≤ ⟪S f x, f x⟫_ℝ
    rw [Real.inner_apply, S_apply]
    induction x using OnePoint.rec with
    | infty => simp
    | coe n =>
      change 0 ≤ weight n * f (n : X) * f (n : X)
      rw [mul_assoc, ← sq]
      exact mul_nonneg (by unfold weight; positivity) (sq_nonneg _)

private theorem S_compact : IsCompactOperator S := by
  apply isCompactOperator_of_tendsto rankTerm_summable.hasSum
  apply Eventually.of_forall
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change IsCompactOperator (0 : H → H)
    exact isCompactOperator_zero
  | insert n s hn ih =>
    rw [Finset.sum_insert hn]
    have hc : IsCompactOperator (rankTerm n) := by
      change IsCompactOperator ((innerSL ℝ (basisVector (n : X))).smulRight (basisVector (n : X)))
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (basisVector (n : X)))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℝ (basisVector (n : X)))
    exact hc.add ih

private noncomputable def T : H →L[ℝ] H := S ∘L S

private theorem T_positive : T.IsPositive := by
  have h : ContinuousLinearMap.adjoint S = S := S_positive.isSelfAdjoint
  simpa only [h, T] using ContinuousLinearMap.isPositive_adjoint_comp_self S

private noncomputable def K (x y : X) : ℝ :=
  ∑' n, weight n * ind (n : X) x * ind (n : X) y

private theorem K_cont : Continuous (fun p : X × X => K p.1 p.2) := by
  have hInd (n : ℕ) : Continuous (ind (n : X)) := by
    have hOpen : IsOpen ({(n : X)} : Set X) := by
      simpa only [image_singleton] using OnePoint.isOpenMap_coe _ (isOpen_discrete ({n} : Set ℕ))
    exact IsClopen.continuous_indicator ⟨isClosed_singleton, hOpen⟩ continuous_const
  refine continuous_tsum (fun n => ?_) summable_weight ?_
  · exact (continuous_const.mul ((hInd n).comp continuous_fst)).mul
      ((hInd n).comp continuous_snd)
  · intro n p
    have hw : 0 ≤ weight n := by unfold weight; positivity
    by_cases h₁ : p.1 = (n : X) <;> by_cases h₂ : p.2 = (n : X) <;>
      simp [ind, h₁, h₂, abs_of_nonneg hw, hw]

private theorem integral_ind (x : X) (g : X → ℝ) :
    (∫ y, ind x y * g y ∂μ) = μ.real {x} * g x := by
  calc
    (∫ y, ind x y * g y ∂μ) = ∫ y, Set.indicator {x} g y ∂μ := by
      apply congrArg (integral μ)
      funext y
      by_cases h : y = x <;> simp [ind, h]
    _ = _ := by rw [integral_indicator (measurableSet_singleton x), integral_singleton, smul_eq_mul]

private theorem T_kernel (f : H) :
    (T f : X → ℝ) =ᵐ[μ] fun x => ∫ y, K x y * f y ∂μ := by
  apply Eventually.of_forall
  intro x
  change S (S f) x = _
  induction x using OnePoint.rec with
  | infty => simp [S_apply, K, ind]
  | coe n =>
    have hK (y : X) : K ↑n y = weight n * ind ↑n y := by
      unfold K
      rw [tsum_eq_single n]
      · simp [ind]
      · intro k hk
        have hnk : (n : X) ≠ (k : X) := fun h => hk (OnePoint.coe_injective h).symm
        simp [ind, hnk]
    simp only [hK, S_apply, OnePoint.elim_some, mul_assoc]
    rw [integral_const_mul, integral_ind, real_mass_nat]

private theorem no_continuous_kernel (k : X → X → ℝ)
    (hc : Continuous (fun p : X × X => k p.1 p.2))
    (hk : ∀ f : H, (S f : X → ℝ) =ᵐ[μ] fun x => ∫ y, k x y * f y ∂μ) : False := by
  have hDiag (x : X) : S (basisVector x) x = μ.real {x} * k x x := by
    rw [ae_point (hk (basisVector x)) x]
    calc
      (∫ y, k x y * basisVector x y ∂μ) = ∫ y, ind x y * k x y ∂μ := by
        simp only [basis_apply, mul_comm (k x _)]
      _ = _ := integral_ind x (k x)
  have hInfinity : k OnePoint.infty OnePoint.infty = 0 := by
    have h := hDiag OnePoint.infty
    rw [S_apply, OnePoint.elim_infty] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mass_real_pos _).ne'
  have hNat (n : ℕ) : k ↑n ↑n = 1 := by
    have h := hDiag (n : X)
    rw [S_apply, OnePoint.elim_some, basis_apply, real_mass_nat] at h
    apply mul_left_cancel₀ (show weight n ≠ 0 by rw [← real_mass_nat]; exact (mass_real_pos _).ne')
    simpa [ind] using h.symm
  have hLimit := (OnePoint.continuous_iff_from_nat (fun x => k x x)).mp
    (hc.comp (continuous_id.prodMk continuous_id))
  simp only [hNat, hInfinity] at hLimit
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hLimit)

private theorem counterexample : ¬ (type_of% @OMA.S_mo_346534.main) := by
  intro h
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨k, hc, hk⟩ := h X μ T K T_positive (S_compact.clm_comp S) K_cont T_kernel S S_positive rfl
  exact no_continuous_kernel k hc hk

end OMA.Aux_mo_346534

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346534.main) := by
  exact OMA.Aux_mo_346534.counterexample
