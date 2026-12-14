import OMAStatements.S_mo_314747

-- Credit: @mrcoven94 (The Based Mathematician)
-- Agent: Codex
-- Model: gpt-6.2-sol
-- Lease: a939e159-a1d9-44fb-8506-8509a3e1f8b6

-- Adapted from https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/889f4624b950124dab9523ecdc195ba4b8fe76d6/src/Lib/TateThesis/LatticePoissonBasic.lean (Apache-2.0).
namespace OMAPoisson

open MeasureTheory Module Set Filter Topology
open scoped RealInnerProductSpace FourierTransform SchwartzMap

noncomputable section

section DualLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem innerₗ_nondegenerate : (innerₗ E : LinearMap.BilinForm ℝ E).Nondegenerate :=
  ⟨fun x hx => inner_self_eq_zero.mp (hx x), fun y hy => inner_self_eq_zero.mp (hy y)⟩

def dualLattice (L : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) L

theorem mem_dualLattice {L : Submodule ℤ E} {μ : E} :
    μ ∈ dualLattice L ↔ ∀ ℓ ∈ L, ∃ k : ℤ, ⟪μ, ℓ⟫ = k := by
  simp only [dualLattice, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one,
    innerₗ_apply_apply, algebraMap_int_eq, eq_intCast]
  exact forall₂_congr fun ℓ _ => exists_congr fun k => eq_comm

theorem dualLattice_span_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    dualLattice (Submodule.span ℤ (Set.range b)) = Submodule.span ℤ
      (Set.range (LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate b)) :=
  LinearMap.BilinForm.dualSubmodule_span_of_basis _ _ b

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem dualLattice_eq_span : dualLattice L = Submodule.span ℤ
    (Set.range (LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate
      ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L))) := by
  classical
  conv_lhs => rw [← (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ]
  exact dualLattice_span_eq _

instance : DiscreteTopology (dualLattice L) := by
  rw [dualLattice_eq_span L]; infer_instance

end DualLattice

section Summability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


omit [FiniteDimensional ℝ E] in
theorem exists_norm_le_inv_one_add_pow (g : 𝓢(E, F)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C * ((1 + ‖x‖) ^ k)⁻¹ := by
  refine ⟨2 ^ k * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ k 0 g), by positivity,
    fun x => ?_⟩
  have h1 : ‖g x‖ ≤ SchwartzMap.seminorm ℝ 0 0 g := by
    simpa using g.norm_pow_mul_le_seminorm ℝ 0 x
  have h2 : ‖x‖ ^ (0 + k) * ‖g x‖ ≤ SchwartzMap.seminorm ℝ k 0 g := by
    simpa using g.norm_pow_mul_le_seminorm ℝ k x
  have := pow_mul_le_of_le_of_pow_mul_le (norm_nonneg x) (norm_nonneg _) h1 h2
  simpa using this

theorem exists_summable_bound_comp_add (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (g : 𝓢(E, F)) (R : ℝ) :
    ∃ u : Λ → ℝ, Summable u ∧ ∀ ℓ : Λ, ∀ x : E, ‖x‖ ≤ R → ‖g (x + ℓ)‖ ≤ u ℓ := by
  set k := finrank ℤ Λ + 1
  obtain ⟨C, hC, hg⟩ := exists_norm_le_inv_one_add_pow g k
  set R' := max R 0
  refine ⟨fun ℓ => C * (1 + R') ^ k * ((1 + ‖ℓ‖) ^ k)⁻¹, ?_, ?_⟩
  · apply Summable.mul_left
    have hs := ZLattice.summable_norm_pow_inv (L := Λ) k (by omega)
    refine Summable.of_norm_bounded_eventually hs ?_
    filter_upwards [(Set.finite_singleton (0 : Λ)).compl_mem_cofinite] with ℓ hℓ
    have hpos : 0 < ‖ℓ‖ := norm_pos_iff.mpr hℓ
    rw [Real.norm_of_nonneg (by positivity), inv_pow]
    gcongr
    linarith
  · intro ℓ x hx
    have hR : ‖x‖ ≤ R' := hx.trans (le_max_left _ _)
    have hR0 : 0 ≤ R' := le_max_right _ _
    have key : 1 + ‖ℓ‖ ≤ (1 + R') * (1 + ‖x + ℓ‖) := by
      have : ‖(ℓ : E)‖ ≤ ‖x + ℓ‖ + ‖x‖ := by
        calc ‖(ℓ : E)‖ = ‖(x + ℓ) - x‖ := by simp
          _ ≤ ‖x + ℓ‖ + ‖x‖ := norm_sub_le _ _
      have h' : ‖ℓ‖ ≤ ‖x + ℓ‖ + ‖x‖ := this
      nlinarith [norm_nonneg (x + ℓ)]
    calc ‖g (x + ℓ)‖ ≤ C * ((1 + ‖x + ℓ‖) ^ k)⁻¹ := hg _
      _ = C * ((1 + R') ^ k * (((1 + R') * (1 + ‖x + ℓ‖)) ^ k)⁻¹) := by
          rw [mul_pow, mul_inv, ← mul_assoc ((1 + R') ^ k), mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ C * ((1 + R') ^ k * ((1 + ‖ℓ‖) ^ k)⁻¹) := by
          gcongr
      _ = C * (1 + R') ^ k * ((1 + ‖ℓ‖) ^ k)⁻¹ := by ring

theorem summable_norm_comp_add (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (g : 𝓢(E, F)) (x : E) : Summable fun ℓ : Λ => ‖g (x + ℓ)‖ := by
  obtain ⟨u, hu, hb⟩ := exists_summable_bound_comp_add Λ g ‖x‖
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => hb ℓ x le_rfl)

theorem continuous_tsum_comp_add [CompleteSpace F] (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] (g : 𝓢(E, F)) : Continuous fun x => ∑' ℓ : Λ, g (x + ℓ) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  obtain ⟨u, hu, hb⟩ := exists_summable_bound_comp_add Λ g (‖x₀‖ + 1)
  have hc : ContinuousOn (fun x => ∑' ℓ : Λ, g (x + ℓ)) (Metric.closedBall 0 (‖x₀‖ + 1)) :=
    continuousOn_tsum (fun ℓ => (g.continuous.comp (continuous_id.add continuous_const)).continuousOn)
      hu (fun ℓ x hx => hb ℓ x (by simpa using hx))
  exact hc.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))

end Summability

end

end OMAPoisson

-- Adapted from https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/889f4624b950124dab9523ecdc195ba4b8fe76d6/src/Lib/TateThesis/LatticePoisson.lean (Apache-2.0).
namespace OMAPoisson

open MeasureTheory Module Set Filter Topology
open scoped RealInnerProductSpace FourierTransform SchwartzMap

noncomputable section

theorem fourierChar_add_intCast (x : ℝ) (k : ℤ) : 𝐞 (x + k) = 𝐞 x := by
  rw [AddChar.map_add_eq_mul, Real.fourierChar_apply' (k : ℝ), Circle.exp_two_pi_mul_int, mul_one]

namespace LatticePoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L)

def dualB : Basis ι ℝ E :=
  LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate (b.ofZLatticeBasis ℝ L)

theorem inner_dualB (i j : ι) :
    ⟪dualB b i, b.ofZLatticeBasis ℝ L j⟫ = if j = i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left innerₗ_nondegenerate _ i j

def dualPt (m : ι → ℤ) : E := ∑ i, (m i : ℝ) • dualB b i

theorem inner_dualPt_basis (m : ι → ℤ) (j : ι) :
    ⟪dualPt b m, b.ofZLatticeBasis ℝ L j⟫ = m j := by
  simp only [dualPt, sum_inner, real_inner_smul_left, inner_dualB, mul_ite, mul_one, mul_zero]
  simp

theorem inner_equivFun_symm_dualPt (x : ι → ℝ) (m : ι → ℤ) :
    ⟪(b.ofZLatticeBasis ℝ L).equivFun.symm x, dualPt b m⟫ = ∑ i, (m i : ℝ) * x i := by
  rw [Basis.equivFun_symm_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_comm, inner_dualPt_basis, mul_comm]

theorem inner_dualPt_mem (m : ι → ℤ) (ℓ : L) :
    ⟪dualPt b m, (ℓ : E)⟫ = ((∑ i, m i * b.repr ℓ i : ℤ) : ℝ) := by
  conv_lhs => rw [← (b.ofZLatticeBasis ℝ L).sum_repr (ℓ : E)]
  rw [inner_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, inner_dualPt_basis, Basis.ofZLatticeBasis_repr_apply ℝ L b ℓ i]
  ring

theorem dualPt_mem (m : ι → ℤ) : dualPt b m ∈ dualLattice L :=
  mem_dualLattice.mpr fun ℓ hℓ => ⟨_, inner_dualPt_mem b m ⟨ℓ, hℓ⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem basis_mem (j : ι) : b.ofZLatticeBasis ℝ L j ∈ L := by
  rw [Basis.ofZLatticeBasis_apply ℝ L b j]; exact (b j).2

def dualEquiv : (ι → ℤ) ≃ dualLattice L :=
  Equiv.ofBijective (fun m => ⟨dualPt b m, dualPt_mem b m⟩) ⟨fun m m' h => by
      funext j
      have : ⟪dualPt b m, b.ofZLatticeBasis ℝ L j⟫ = ⟪dualPt b m', b.ofZLatticeBasis ℝ L j⟫ :=
        congrArg (fun v : dualLattice L => ⟪(v : E), b.ofZLatticeBasis ℝ L j⟫) h
      rw [inner_dualPt_basis, inner_dualPt_basis] at this
      exact_mod_cast this,
    fun μ => by
      have hμ := mem_dualLattice.mp μ.2
      choose m hm using fun j => hμ _ (basis_mem b j)
      refine ⟨m, Subtype.ext ?_⟩
      change dualPt b m = (μ : E)
      conv_rhs => rw [← (dualB b).sum_repr (μ : E)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dualB, LinearMap.BilinForm.dualBasis_repr_apply, innerₗ_apply_apply, hm]⟩

theorem coe_dualEquiv (m : ι → ℤ) : (dualEquiv b m : E) = dualPt b m := rfl

def toTorus : C(ι → ℝ, UnitAddTorus ι) :=
  ⟨fun x i => (x i : UnitAddCircle),
    continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem isQuotientMap_toTorus : Topology.IsQuotientMap (toTorus (ι := ι)) :=
  (IsOpenQuotientMap.piMap (A := fun _ : ι => ℝ) (B := fun _ => UnitAddCircle)
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

omit [DecidableEq ι] in
theorem mFourier_toTorus (m : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier m (toTorus x) = 𝐞 (∑ i, (m i : ℝ) * x i) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus, fourier_coe_apply,
    Real.fourierChar_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def per (L : Submodule ℤ E) (f : 𝓢(E, ℂ)) (x : E) : ℂ := ∑' ℓ : L, f (x + ℓ)

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] [Fintype ι] [DecidableEq ι] in
theorem per_add (f : 𝓢(E, ℂ)) (x : E) {v : E} (hv : v ∈ L) : per L f (x + v) = per L f x := by
  unfold per
  rw [← (Equiv.addLeft (⟨v, hv⟩ : L)).tsum_eq (fun ℓ : L => f (x + ℓ))]
  simp [add_assoc]

def perCoord (f : 𝓢(E, ℂ)) : C(ι → ℝ, ℂ) :=
  ⟨fun x => per L f ((b.ofZLatticeBasis ℝ L).equivFun.symm x),
    (continuous_tsum_comp_add L f).comp (LinearMap.continuous_of_finiteDimensional _)⟩

omit [DecidableEq ι] in
theorem perCoord_factorsThrough (f : 𝓢(E, ℂ)) :
    Function.FactorsThrough (perCoord b f) (toTorus (ι := ι)) := by
  intro x y hxy
  have hk : ∀ i, ∃ k : ℤ, y i = x i + k := by
    intro i
    have hi : ((x i : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) := congrFun hxy i
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hi)
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using hk
  have hy : y = x + fun i => (k i : ℝ) := funext fun i => by simp [hk]
  have hmem : (b.ofZLatticeBasis ℝ L).equivFun.symm (fun i => (k i : ℝ)) ∈ L := by
    rw [Basis.equivFun_symm_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem (basis_mem b i) _
  change per L f ((b.ofZLatticeBasis ℝ L).equivFun.symm x) =
    per L f ((b.ofZLatticeBasis ℝ L).equivFun.symm y)
  rw [hy, (b.ofZLatticeBasis ℝ L).equivFun.symm.map_add]
  exact (per_add f _ hmem).symm

def perTorus (f : 𝓢(E, ℂ)) : C(UnitAddTorus ι, ℂ) :=
  isQuotientMap_toTorus.lift (perCoord b f) (perCoord_factorsThrough b f)

omit [DecidableEq ι] in
theorem perTorus_toTorus (f : 𝓢(E, ℂ)) (x : ι → ℝ) :
    perTorus b f (toTorus x) = per L f ((b.ofZLatticeBasis ℝ L).equivFun.symm x) :=
  DFunLike.congr_fun (isQuotientMap_toTorus.lift_comp (perCoord b f)
    (perCoord_factorsThrough b f)) x

variable [MeasurableSpace E] [BorelSpace E]

omit [DecidableEq ι] in
theorem integral_fundamentalDomain (f : 𝓢(E, ℂ)) {μ : E} (hμ : μ ∈ dualLattice L) :
    ∫ y in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L),
      (𝐞 (-⟪y, μ⟫) : ℂ) * ∑' ℓ : L, f (y + ℓ) = 𝓕 (f : E → ℂ) μ := by
  have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
  have hD := ZLattice.isAddFundamentalDomain b (volume : Measure E)
  set D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  have hphase : ∀ (ℓ : L) (y : E), (𝐞 (-⟪(ℓ : E) + y, μ⟫) : ℂ) = 𝐞 (-⟪y, μ⟫) := by
    intro ℓ y
    obtain ⟨k, hk⟩ := (mem_dualLattice.mp hμ) ℓ ℓ.2
    rw [inner_add_left, real_inner_comm, hk, neg_add, add_comm, ← Int.cast_neg,
      fourierChar_add_intCast]
  have hint : Integrable (fun y => (𝐞 (-⟪y, μ⟫) : ℂ) * f y) := by
    have := (Real.fourierIntegral_convergent_iff (μ := volume) μ).mpr f.integrable
    simpa [Circle.smul_def] using this
  have hce : Continuous fun y : E => (𝐞 (-⟪y, μ⟫) : ℂ) := by fun_prop
  have hmeas : ∀ ℓ : L, AEStronglyMeasurable (fun y => (𝐞 (-⟪y, μ⟫) : ℂ) * f (ℓ + y))
      (volume.restrict D) := fun ℓ =>
    (hce.mul (f.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have hfin : ∑' ℓ : L, ∫⁻ y in D, ‖(𝐞 (-⟪y, μ⟫) : ℂ) * f (ℓ + y)‖ₑ ≠ ⊤ := by
    have h1 : ∀ (ℓ : L) (y : E), ‖(𝐞 (-⟪y, μ⟫) : ℂ) * f (ℓ + y)‖ₑ = ‖f (ℓ + y)‖ₑ := by
      intro ℓ y
      rw [enorm_mul, ← ofReal_norm (𝐞 _ : ℂ), Circle.norm_coe, ENNReal.ofReal_one, one_mul]
    simp_rw [h1]
    have h2 := hD.lintegral_eq_tsum' (fun y => ‖f y‖ₑ)
    rw [← (Equiv.neg L).tsum_eq] at h2
    simp only [Equiv.neg_apply, neg_neg, Submodule.vadd_def, vadd_eq_add] at h2
    rw [← h2]
    exact f.integrable.2.ne
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, smul_eq_mul]
  rw [hD.integral_eq_tsum'' _ hint]
  simp only [Submodule.vadd_def, vadd_eq_add, hphase]
  rw [← integral_tsum hmeas hfin]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← tsum_mul_left]
  exact tsum_congr fun ℓ => by rw [add_comm y]

omit [DecidableEq ι] in
theorem setIntegral_cube (φ : E → ℂ) :
    ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1}, φ ((b.ofZLatticeBasis ℝ L).equivFun.symm x) =
      (ZLattice.covolume L)⁻¹ • ∫ y in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L), φ y := by
  set b₀ := b.ofZLatticeBasis ℝ L
  set D := ZSpan.fundamentalDomain b₀
  let T : (ι → ℝ) ≃L[ℝ] E := b₀.equivFun.symm.toContinuousLinearEquiv
  have hT : ∀ x, T x = b₀.equivFun.symm x := fun _ => rfl
  set ν := Measure.map T (volume : Measure (ι → ℝ))
  have : ν.IsAddHaarMeasure := T.isAddHaarMeasure_map volume
  have hpre : T ⁻¹' D = {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} := by
    ext x
    have : ∀ i, b₀.repr (b₀.equivFun.symm x) i = x i := fun i => by
      rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp only [Set.mem_preimage, D, ZSpan.mem_fundamentalDomain, hT, this, Set.mem_ofPred_eq]
  have hDm : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet b₀
  have hνD : ν D = 1 := by
    rw [Measure.map_apply T.continuous.measurable hDm, hpre]
    have : {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} =
        Set.pi univ (fun i => Ico ((0 : ι → ℝ) i) ((1 : ι → ℝ) i)) := by ext; simp
    rw [this, Real.volume_pi_Ico]
    simp
  have hcv : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hvolD : volume D = ENNReal.ofReal (ZLattice.covolume L) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (ZLattice.isAddFundamentalDomain b volume), measureReal_def, ENNReal.ofReal_toReal]
    exact (ZSpan.fundamentalDomain_isBounded b₀).measure_lt_top.ne
  set c := ν.addHaarScalarFactor volume
  have hν : ν = c • volume := Measure.isAddLeftInvariant_eq_smul ν volume
  have hc : (c : ℝ) = (ZLattice.covolume L)⁻¹ := by
    have h1 := hνD
    rw [hν, Measure.smul_apply, hvolD, ENNReal.smul_def, smul_eq_mul] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hcv.le,
      ENNReal.toReal_one] at h2
    exact eq_inv_of_mul_eq_one_left h2
  calc ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1}, φ (b₀.equivFun.symm x)
      = ∫ x in T ⁻¹' D, φ (T x) := by rw [hpre]; rfl
    _ = ∫ y in D, φ y ∂ν := (T.continuous.measurable.measurePreserving volume).setIntegral_preimage_emb
          T.toHomeomorph.measurableEmbedding φ D
    _ = (ZLattice.covolume L)⁻¹ • ∫ y in D, φ y := by
          rw [hν, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, hc]
  rfl

theorem mFourierCoeff_perTorus (f : 𝓢(E, ℂ)) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (perTorus b f) m =
      (ZLattice.covolume L)⁻¹ • 𝓕 (f : E → ℂ) (dualPt b m) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ m 0]
  have h1 : ∀ x : ι → ℝ, UnitAddTorus.mFourier (-m) (fun i => (x i : UnitAddCircle)) •
      perTorus b f (fun i => (x i : UnitAddCircle)) =
      (𝐞 (-⟪(b.ofZLatticeBasis ℝ L).equivFun.symm x, dualPt b m⟫) : ℂ) *
        ∑' ℓ : L, f ((b.ofZLatticeBasis ℝ L).equivFun.symm x + ℓ) := by
    intro x
    rw [show (fun i => (x i : UnitAddCircle)) = toTorus x from rfl, mFourier_toTorus,
      perTorus_toTorus, smul_eq_mul, inner_equivFun_symm_dualPt]
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, per]
  simp_rw [h1]
  have e1 : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
      Set.pi univ (fun i => Ioc ((0 : ι → ℝ) i) ((1 : ι → ℝ) i)) := by ext; simp
  have e2 : {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} =
      Set.pi univ (fun i => Ico ((0 : ι → ℝ) i) ((1 : ι → ℝ) i)) := by ext; simp
  have hae : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume]
      {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} := by
    rw [e1, e2]
    exact Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  rw [setIntegral_congr_set hae,
    setIntegral_cube b (fun y => (𝐞 (-⟪y, dualPt b m⟫) : ℂ) * ∑' ℓ : L, f (y + ℓ)),
    integral_fundamentalDomain b f (dualPt_mem b m)]

theorem summable_norm_fourier (f : 𝓢(E, ℂ)) :
    Summable fun μ : dualLattice L => ‖𝓕 (f : E → ℂ) μ‖ := by
  simpa [SchwartzMap.fourier_coe] using summable_norm_comp_add (dualLattice L) (𝓕 f) 0

omit [DecidableEq ι] in
theorem summable_mFourierCoeff_perTorus (f : 𝓢(E, ℂ)) :
    Summable (UnitAddTorus.mFourierCoeff (perTorus b f)) := by
  classical
  have h : Summable fun μ : dualLattice L => 𝓕 (f : E → ℂ) μ := (summable_norm_fourier f).of_norm
  refine (((dualEquiv b).summable_iff.mpr h).const_smul (ZLattice.covolume L)⁻¹).congr
    fun m => ?_
  rw [mFourierCoeff_perTorus]
  rfl

theorem hasSum_smul_fourier (f : 𝓢(E, ℂ)) (a : E) :
    HasSum (fun μ : dualLattice L => (ZLattice.covolume L)⁻¹ • (𝓕 (f : E → ℂ) μ * 𝐞 ⟪(μ : E), a⟫))
      (per L f a) := by
  classical
  let b := Free.chooseBasis ℤ L
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (summable_mFourierCoeff_perTorus b f) (toTorus ((b.ofZLatticeBasis ℝ L).equivFun a))
  rw [perTorus_toTorus, LinearEquiv.symm_apply_apply] at h
  rw [← (dualEquiv b).hasSum_iff]
  convert h using 1
  funext m
  have hin : ⟪dualPt b m, a⟫ = ∑ i, (m i : ℝ) * (b.ofZLatticeBasis ℝ L).equivFun a i := by
    rw [real_inner_comm, ← inner_equivFun_symm_dualPt b, LinearEquiv.symm_apply_apply]
  simp only [Function.comp_apply, coe_dualEquiv, mFourierCoeff_perTorus, mFourier_toTorus, hin,
    smul_eq_mul, smul_mul_assoc]

end LatticePoisson

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem lattice_poisson_summation (f : 𝓢(E, ℂ)) (a : E) :
    ∑' ℓ : L, f (ℓ + a) =
      (ZLattice.covolume L)⁻¹ • ∑' μ : dualLattice L, 𝓕 (f : E → ℂ) μ * 𝐞 ⟪(μ : E), a⟫ := by
  rw [← tsum_const_smul'', (LatticePoisson.hasSum_smul_fourier (L := L) f a).tsum_eq,
    LatticePoisson.per]
  exact tsum_congr fun ℓ => by rw [add_comm]

end Main

end

end OMAPoisson

-- Adapted from https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/889f4624b950124dab9523ecdc195ba4b8fe76d6/src/Lib/TateThesis/TracePairing.lean (Apache-2.0).
namespace OMAPoisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical ComplexConjugate Real

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def mixedTrace : mixedSpace K →ₗ[ℝ] ℝ where
  toFun x := ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_re, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.re_ofReal_mul, RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem mixedTrace_apply (x : mixedSpace K) :
    mixedTrace K x = ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re := rfl

theorem mixedTrace_mixedEmbedding (x : K) :
    mixedTrace K (mixedEmbedding K x) = (Algebra.trace ℚ K x : ℝ) := by
  have h1 : ((Algebra.trace ℚ K x : ℚ) : ℝ) = ∑ φ : K →+* ℂ, (φ x).re := by
    have h := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (L := K) (x := x))
    rw [Complex.re_sum] at h
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ => (φ x).re)
      (fun σ => (σ x).re) (fun _ => rfl)]
    simpa using h
  have h2 : ∀ φ : K →+* ℂ, (φ x).re = ((mk φ).embedding x).re := by
    intro φ
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [ComplexEmbedding.conjugate_coe_eq]
  have h3 : ∀ w : InfinitePlace K,
      ∑ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => mk φ = w), (φ x).re =
        mult w * (w.embedding x).re := by
    intro w
    rw [Finset.sum_congr rfl (fun φ hφ => by rw [h2, (Finset.mem_filter.mp hφ).2]),
      Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]
  rw [h1, ← Finset.sum_fiberwise Finset.univ (fun φ : K →+* ℂ => mk φ) (fun φ => (φ x).re)]
  simp_rw [h3]
  rw [sum_eq_sum_add_sum, mixedTrace_apply]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mult_isReal, Nat.cast_one, one_mul, mixedEmbedding_apply_isReal,
      ← embedding_of_isReal_apply w.2, Complex.ofReal_re]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mult_isComplex, mixedEmbedding_apply_isComplex]
    norm_num

def mixedTraceForm : LinearMap.BilinForm ℝ (mixedSpace K) :=
  (LinearMap.mul ℝ (mixedSpace K)).compr₂ (mixedTrace K)

theorem mixedTraceForm_apply (x y : mixedSpace K) :
    mixedTraceForm K x y = mixedTrace K (x * y) := rfl

theorem mixedTraceForm_apply' (x y : mixedSpace K) :
    mixedTraceForm K x y = ∑ w, x.1 w * y.1 w + ∑ w, 2 * (x.2 w * y.2 w).re := rfl

theorem mixedTraceForm_comm (x y : mixedSpace K) :
    mixedTraceForm K x y = mixedTraceForm K y x := by
  rw [mixedTraceForm_apply, mixedTraceForm_apply, mul_comm]

theorem mixedTraceForm_mixedEmbedding (a b : K) :
    mixedTraceForm K (mixedEmbedding K a) (mixedEmbedding K b) = (Algebra.trace ℚ K (a * b) : ℝ) := by
  rw [mixedTraceForm_apply, ← map_mul, mixedTrace_mixedEmbedding]

theorem mixedTraceForm_separatingLeft : (mixedTraceForm K).SeparatingLeft := by
  intro x hx
  have h := hx (x.1, fun w => conj (x.2 w))
  rw [mixedTraceForm_apply'] at h
  simp only [Complex.mul_conj, Complex.ofReal_re] at h
  obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun w _ => mul_self_nonneg _)
    (Finset.sum_nonneg fun w _ => mul_nonneg zero_le_two (Complex.normSq_nonneg _))).1 h
  rw [Finset.sum_mul_self_eq_zero_iff] at e1
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun w _ => mul_nonneg zero_le_two (Complex.normSq_nonneg _))] at e2
  refine Prod.ext (funext fun w => e1 w (Finset.mem_univ _)) (funext fun w => ?_)
  simpa using e2 w (Finset.mem_univ _)

theorem mixedTraceForm_nondegenerate : (mixedTraceForm K).Nondegenerate :=
  ⟨mixedTraceForm_separatingLeft K, fun y hy =>
    mixedTraceForm_separatingLeft K y fun x => by rw [mixedTraceForm_comm]; exact hy x⟩

end

end OMAPoisson

-- Adapted from https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/889f4624b950124dab9523ecdc195ba4b8fe76d6/src/Lib/TateThesis/TraceFourier.lean (Apache-2.0).
namespace OMAPoisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped Classical ComplexConjugate RealInnerProductSpace FourierTransform Real ENNReal SchwartzMap

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def selfDualMeasure : Measure (mixedSpace K) := (2 ^ nrComplexPlaces K : ℝ≥0∞) • volume

instance : (selfDualMeasure K).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _ (by simp) (by simp)

def mapComplexCoord (a : ℂ ≃L[ℝ] ℂ) : mixedSpace K ≃L[ℝ] mixedSpace K :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.piCongrRight fun _ => a)

omit [NumberField K] in
theorem mapComplexCoord_apply (a : ℂ ≃L[ℝ] ℂ) (x : mixedSpace K) :
    mapComplexCoord K a x = (x.1, fun w => a (x.2 w)) := rfl

theorem det_mapComplexCoord (a : ℂ ≃L[ℝ] ℂ) :
    LinearMap.det (mapComplexCoord K a : mixedSpace K →ₗ[ℝ] mixedSpace K) =
      LinearMap.det (a : ℂ →ₗ[ℝ] ℂ) ^ nrComplexPlaces K := by
  have : (mapComplexCoord K a : mixedSpace K →ₗ[ℝ] mixedSpace K) =
      LinearMap.prodMap LinearMap.id
        (LinearMap.pi fun w => (a : ℂ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.proj w) :=
    LinearMap.ext fun _ => rfl
  rw [this, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_pi,
    Finset.prod_const, Finset.card_univ]

theorem measurePreserving_mapComplexCoord (a : ℂ ≃L[ℝ] ℂ)
    (ha : |LinearMap.det (a : ℂ →ₗ[ℝ] ℂ)| = 2) :
    MeasurePreserving (mapComplexCoord K a) (selfDualMeasure K) volume := by
  refine ⟨(mapComplexCoord K a).continuous.measurable, ?_⟩
  have hd := det_mapComplexCoord K a
  have hne : LinearMap.det (mapComplexCoord K a : mixedSpace K →ₗ[ℝ] mixedSpace K) ≠ 0 := by
    rw [hd]
    refine pow_ne_zero _ fun h => ?_
    rw [h, abs_zero] at ha
    norm_num at ha
  have hmap : Measure.map (mapComplexCoord K a) (volume : Measure (mixedSpace K)) =
      ENNReal.ofReal |(LinearMap.det (mapComplexCoord K a : mixedSpace K →ₗ[ℝ] mixedSpace K))⁻¹| •
        (volume : Measure (mixedSpace K)) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne
  rw [selfDualMeasure, Measure.map_smul,
    hmap, smul_smul, hd, abs_inv, abs_pow, ha,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp), one_smul]

def sqrtTwoSMulComplex : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.smulOfNeZero ℝ ℂ (√2) (by positivity)).toContinuousLinearEquiv

theorem sqrtTwoSMulComplex_apply (z : ℂ) : sqrtTwoSMulComplex z = (√2 : ℝ) • z := rfl

theorem det_sqrtTwoSMulComplex : LinearMap.det (sqrtTwoSMulComplex : ℂ →ₗ[ℝ] ℂ) = 2 := by
  have : (sqrtTwoSMulComplex : ℂ →ₗ[ℝ] ℂ) = (√2 : ℝ) • LinearMap.id := LinearMap.ext fun _ => rfl
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, Complex.finrank_real_complex,
    Real.sq_sqrt (by norm_num)]

def sqrtTwoSMulConj : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans sqrtTwoSMulComplex

theorem sqrtTwoSMulConj_apply (z : ℂ) : sqrtTwoSMulConj z = (√2 : ℝ) • conj z := rfl

theorem det_sqrtTwoSMulConj : LinearMap.det (sqrtTwoSMulConj : ℂ →ₗ[ℝ] ℂ) = -2 := by
  have : (sqrtTwoSMulConj : ℂ →ₗ[ℝ] ℂ) =
      (sqrtTwoSMulComplex : ℂ →ₗ[ℝ] ℂ) ∘ₗ Complex.conjAe.toLinearEquiv.toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [this, LinearMap.det_comp, det_sqrtTwoSMulComplex, Complex.det_conjAe]
  norm_num

def mixedToEuclidean : mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  (mapComplexCoord K sqrtTwoSMulComplex).trans (euclidean.toMixed K).symm

def mixedToEuclideanConj : mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  (mapComplexCoord K sqrtTwoSMulConj).trans (euclidean.toMixed K).symm

theorem measurePreserving_mixedToEuclidean :
    MeasurePreserving (mixedToEuclidean K) (selfDualMeasure K) volume :=
  (euclidean.volumePreserving_toMixed_symm K).comp
    (measurePreserving_mapComplexCoord K _ (by rw [det_sqrtTwoSMulComplex]; norm_num))

theorem measurePreserving_mixedToEuclideanConj :
    MeasurePreserving (mixedToEuclideanConj K) (selfDualMeasure K) volume :=
  (euclidean.volumePreserving_toMixed_symm K).comp
    (measurePreserving_mapComplexCoord K _ (by rw [det_sqrtTwoSMulConj]; norm_num))

theorem inner_toMixed_symm (x y : mixedSpace K) :
    ⟪(euclidean.toMixed K).symm x, (euclidean.toMixed K).symm y⟫ =
      ∑ w, x.1 w * y.1 w + ∑ w, (conj (x.2 w) * y.2 w).re := by
  simp [euclidean.toMixed, PiLp.inner_apply, real_inner_eq_re_inner]
  congr 1 <;> exact Finset.sum_congr rfl fun w _ => by ring

theorem mixedTraceForm_eq_inner (x y : mixedSpace K) :
    mixedTraceForm K x y = ⟪mixedToEuclidean K x, mixedToEuclideanConj K y⟫ := by
  rw [mixedTraceForm_apply', mixedToEuclidean, mixedToEuclideanConj,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, inner_toMixed_symm]
  simp only [mapComplexCoord_apply, sqrtTwoSMulComplex_apply, sqrtTwoSMulConj_apply]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hs : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have : conj ((√2 : ℝ) • x.2 w) * ((√2 : ℝ) • conj (y.2 w)) =
      ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) * conj (x.2 w * y.2 w) := by
    rw [Complex.real_smul, Complex.real_smul, map_mul, map_mul, Complex.conj_ofReal]
    ring
  rw [this, hs]
  simp


end

end OMAPoisson

-- Adapted from https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/889f4624b950124dab9523ecdc195ba4b8fe76d6/src/Lib/TateThesis/TraceDualLattice.lean (Apache-2.0).
namespace OMAPoisson

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped Classical ENNReal nonZeroDivisors

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero)

theorem coe_traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := rfl

theorem coeToSubmodule_traceDualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) =
      Submodule.traceDual ℤ ℚ (I : Submodule (𝓞 K) K) :=
  FractionalIdeal.coe_dual ℤ ℚ I.ne_zero

theorem traceDualIdeal_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) =
      ((I : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
  rw [coe_traceDualIdeal, FractionalIdeal.dual_eq_mul_inv,
    coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), mul_inv, inv_inv, mul_comm]

theorem dualSubmodule_idealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (mixedTraceForm K).dualSubmodule (idealLattice K I) = idealLattice K (traceDualIdeal K I) := by
  set b := basisOfFractionalIdeal K I
  have hdual : (mixedTraceForm K).dualBasis (mixedTraceForm_nondegenerate K)
      (fractionalIdealLatticeBasis K I) = fun i => mixedEmbedding K (b.traceDual i) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [fractionalIdealLatticeBasis_apply, mixedTraceForm_mixedEmbedding,
      Module.Basis.trace_traceDual_mul]
    split_ifs <;> simp
  have hspan : (Submodule.traceDual ℤ ℚ (I : Submodule (𝓞 K) K)).restrictScalars ℤ =
      Submodule.span ℤ (Set.range b.traceDual) :=
    Submodule.traceDual_span_of_basis ℤ (I : Submodule (𝓞 K) K) b (by
      ext x
      rw [Submodule.restrictScalars_mem, mem_span_basisOfFractionalIdeal]
      rfl)
  ext y
  rw [← span_idealLatticeBasis, LinearMap.BilinForm.dualSubmodule_span_of_basis _
    (mixedTraceForm_nondegenerate K), hdual, mem_idealLattice,
    show Set.range (fun i => mixedEmbedding K (b.traceDual i)) =
      (mixedEmbedding K).toIntAlgHom.toLinearMap '' Set.range b.traceDual by
        rw [← Set.range_comp]; rfl,
    ← Submodule.map_span, Submodule.mem_map, ← hspan]
  simp only [Submodule.restrictScalars_mem, ← coeToSubmodule_traceDualIdeal]
  rfl

theorem mem_idealLattice_traceDualIdeal_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : mixedSpace K) :
    y ∈ idealLattice K (traceDualIdeal K I) ↔
      ∀ x ∈ idealLattice K I, ∃ n : ℤ, mixedTraceForm K y x = n := by
  rw [← dualSubmodule_idealLattice, LinearMap.BilinForm.mem_dualSubmodule]
  simp only [Submodule.mem_one, algebraMap_int_eq, eq_intCast]
  exact forall₂_congr fun _ _ => exists_congr fun _ => eq_comm

theorem covolume_idealLattice_selfDualMeasure (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (idealLattice K I) (selfDualMeasure K) =
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) * √|(discr K : ℝ)| := by
  have h := covolume_idealLattice K I
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K I)]
    at h
  have hF : IsAddFundamentalDomain (idealLattice K I)
      (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K I)) (selfDualMeasure K) :=
    (fundamentalDomain_idealLattice K I).mono Measure.smul_absolutelyContinuous
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hF, selfDualMeasure, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ← measureReal_def, h, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]
  field_simp

end

end OMAPoisson

-- Adapted from https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/889f4624b950124dab9523ecdc195ba4b8fe76d6/src/Lib/TateThesis/GaussianSchwartz.lean (Apache-2.0).
open Real Function
open scoped ContDiff Nat SchwartzMap

namespace OMAPoisson

noncomputable section

theorem one_add_pow_mul_exp_neg_pi_mul_sq_le {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N * Real.exp (-π * r ^ 2) ≤ Real.exp (N ^ 2 / (4 * π)) := by
  have h1 : (1 + r) ^ N ≤ Real.exp (N * r) := by
    calc (1 + r) ^ N ≤ Real.exp r ^ N :=
          pow_le_pow_left₀ (add_nonneg zero_le_one hr)
            ((add_comm 1 r).le.trans (Real.add_one_le_exp r)) N
      _ = Real.exp (N * r) := by rw [← Real.exp_nat_mul]
  calc (1 + r) ^ N * Real.exp (-π * r ^ 2) ≤ Real.exp (N * r) * Real.exp (-π * r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (N * r - π * r ^ 2) := by rw [← Real.exp_add, neg_mul, ← sub_eq_add_neg]
    _ ≤ Real.exp (N ^ 2 / (4 * π)) := by
      apply Real.exp_le_exp.2
      rw [le_div_iff₀ (by positivity)]
      linear_combination sq_nonneg ((N : ℝ) - 2 * π * r)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianFun (x : E) : ℂ := ((Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ)

theorem contDiff_gaussianFun : ContDiff ℝ ∞ (gaussianFun (E := E)) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

theorem norm_iteratedFDeriv_exp (i : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ i Real.exp y‖ = Real.exp y := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]

theorem norm_iteratedFDeriv_gaussian_le (n : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : E, ‖iteratedFDeriv ℝ n (gaussianFun (E := E)) x‖ ≤
      C * (1 + ‖x‖) ^ k * Real.exp (-π * ‖x‖ ^ 2) := by
  set q : E → ℝ := fun x ↦ -π * ‖x‖ ^ 2 with hq_def
  have hq : q.HasTemperateGrowth := (HasTemperateGrowth.const (-π)).mul (hasTemperateGrowth_norm_sq E)
  have hqs : ContDiff ℝ ∞ q := contDiff_const.mul (contDiff_norm_sq ℝ)
  obtain ⟨k, C, hC, hb⟩ := hq.norm_iteratedFDeriv_le_uniform n
  refine ⟨n ! * max C 1 ^ n, k * n, by positivity, fun x ↦ ?_⟩
  have hx1 : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  set D := max C 1 * (1 + ‖x‖) ^ k
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_right _ _) hx1
  have hcomp : ‖iteratedFDeriv ℝ n (Real.exp ∘ q) x‖ ≤ n ! * Real.exp (q x) * D ^ n := by
    refine norm_iteratedFDeriv_comp_le Real.contDiff_exp hqs (by exact_mod_cast le_top) x
      (fun i _ ↦ (norm_iteratedFDeriv_exp i (q x)).le) fun i hi1 hin ↦ ?_
    calc ‖iteratedFDeriv ℝ i q x‖ ≤ C * (1 + ‖x‖) ^ k := hb i hin x
      _ ≤ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ D ^ i := le_self_pow₀ hD1 (Nat.ne_of_gt hi1)
  have hG : gaussianFun (E := E) = (Complex.ofRealLI : ℝ →ₗᵢ[ℝ] ℂ) ∘ (Real.exp ∘ q) := rfl
  rw [hG, LinearIsometry.norm_iteratedFDeriv_comp_left _
    (Real.contDiff_exp.comp hqs).contDiffAt (by exact_mod_cast le_top)]
  refine hcomp.trans (le_of_eq ?_)
  simp only [D, mul_pow, ← pow_mul, hq_def]
  ring

def gaussianSchwartz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : 𝓢(E, ℂ) where
  toFun := gaussianFun
  smooth' := contDiff_gaussianFun
  decay' k n := by
    obtain ⟨C, j, hC, hb⟩ := norm_iteratedFDeriv_gaussian_le (E := E) n
    refine ⟨C * Real.exp ((k + j : ℕ) ^ 2 / (4 * π)), fun x ↦ ?_⟩
    have hk : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n gaussianFun x‖
        ≤ (1 + ‖x‖) ^ k * (C * (1 + ‖x‖) ^ j * Real.exp (-π * ‖x‖ ^ 2)) :=
          mul_le_mul hk (hb x) (norm_nonneg _) (by positivity)
      _ = C * ((1 + ‖x‖) ^ (k + j) * Real.exp (-π * ‖x‖ ^ 2)) := by rw [pow_add]; ring
      _ ≤ C * Real.exp ((k + j : ℕ) ^ 2 / (4 * π)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_pi_mul_sq_le (norm_nonneg x) _) hC

@[simp]
theorem gaussianSchwartz_apply (x : E) :
    gaussianSchwartz E x = ((Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) :=
  rfl

end

end OMAPoisson

namespace OMAPoisson

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical ComplexConjugate ENNReal FourierTransform nonZeroDivisors Real
  RealInnerProductSpace SchwartzMap

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

abbrev FractionalUnit := (FractionalIdeal (𝓞 K)⁰ K)ˣ

private def mulCoord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E r hr).toContinuousLinearEquiv

private theorem mulCoord_symm_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℝ) (hr : r ≠ 0) (x : E) :
    (mulCoord E r hr).symm x = r⁻¹ • x := rfl

private def scaleArch (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) :
    mixedSpace K ≃L[ℝ] mixedSpace K :=
  (ContinuousLinearEquiv.piCongrRight fun w : {w : InfinitePlace K // IsReal w} =>
    mulCoord ℝ (s w) (hs w).ne').prodCongr
  (ContinuousLinearEquiv.piCongrRight fun w : {w : InfinitePlace K // IsComplex w} =>
    mulCoord ℂ (√(s w)) (Real.sqrt_pos.2 (hs w)).ne')

private theorem det_scaleArch (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) :
    LinearMap.det (scaleArch K s hs : mixedSpace K →ₗ[ℝ] mixedSpace K) = ∏ w, s w := by
  let R := fun w : {w : InfinitePlace K // IsReal w} =>
    (s w : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  let C := fun w : {w : InfinitePlace K // IsComplex w} =>
    (√(s w) : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  change LinearMap.det (LinearMap.prodMap (LinearMap.pi fun w => R w ∘ₗ LinearMap.proj w)
    (LinearMap.pi fun w => C w ∘ₗ LinearMap.proj w)) = _
  rw [LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  simp only [R, C, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self,
    pow_one, Complex.finrank_real_complex, Real.sq_sqrt (hs _).le]
  let e : ({w : InfinitePlace K // IsReal w} ⊕ {w : InfinitePlace K // IsComplex w}) ≃
      InfinitePlace K :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ => not_isReal_iff_isComplex.symm)).trans
      (Equiv.sumCompl IsReal)
  rw [← Fintype.prod_equiv e (s ∘ e) s (fun _ => rfl), Fintype.prod_sum_type]
  rfl

private def scaleEuclidean (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) :
    mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  (scaleArch K s hs).trans (mixedToEuclidean K)

private def scaleEuclideanDual (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) :
    mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  (scaleArch K s hs).symm.trans (mixedToEuclideanConj K)

private theorem inner_scale (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w)
    (a b : mixedSpace K) :
    ⟪scaleEuclidean K s hs a, scaleEuclideanDual K s hs b⟫ = mixedTraceForm K a b := by
  rw [scaleEuclidean, scaleEuclideanDual, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, ← mixedTraceForm_eq_inner]
  rw [mixedTraceForm_apply', mixedTraceForm_apply']
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    change (s w * a.1 w) * ((s w)⁻¹ * b.1 w) = a.1 w * b.1 w
    field_simp [(hs w).ne']
  · refine Finset.sum_congr rfl fun w _ => ?_
    change 2 * ((√(s w) • a.2 w) * ((√(s w))⁻¹ • b.2 w)).re = _
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (hs w)).ne', one_smul]

private theorem gaussian_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) :
    𝓕 (gaussianSchwartz E : E → ℂ) x = gaussianSchwartz E x := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h : (gaussianSchwartz E : E → ℂ) =
      fun x : E => Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2) := by
    ext y
    simp [← Complex.ofReal_pow]
  rw [h, fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos : 0 < (Real.pi : ℂ).re),
    div_self hπ, Complex.one_cpow, one_mul]
  congr 1
  field_simp [hπ]

private def archLattice (I : FractionalUnit K) (s : InfinitePlace K → ℝ)
    (hs : ∀ w, 0 < s w) : Submodule ℤ (euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (idealLattice K I) (scaleEuclidean K s hs).symm.toLinearMap

private instance (I : FractionalUnit K) (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) :
    DiscreteTopology (archLattice K I s hs) := by
  unfold archLattice
  infer_instance

private instance (I : FractionalUnit K) (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) :
    IsZLattice ℝ (archLattice K I s hs) := by
  unfold archLattice
  infer_instance

private theorem covolume_archLattice (I : FractionalUnit K) (s : InfinitePlace K → ℝ)
    (hs : ∀ w, 0 < s w) :
    ZLattice.covolume (archLattice K I s hs) =
      (∏ w, s w) * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
        √|(discr K : ℝ)|) := by
  let p := ∏ w, s w
  have hp : 0 < p := Finset.prod_pos fun w _ => hs w
  let μ := ENNReal.ofReal p • selfDualMeasure K
  have : μ.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ (by simpa using hp) (by simp)
  have hm : MeasurePreserving (scaleArch K s hs).symm (selfDualMeasure K) μ := by
    refine ⟨(scaleArch K s hs).symm.continuous.measurable, ?_⟩
    have hd : LinearMap.det ((scaleArch K s hs).symm : mixedSpace K →ₗ[ℝ] mixedSpace K) =
        p⁻¹ := by
      change LinearMap.det ((scaleArch K s hs).toLinearEquiv.symm :
        mixedSpace K →ₗ[ℝ] mixedSpace K) = _
      rw [LinearEquiv.det_coe_symm]
      exact congrArg Inv.inv (det_scaleArch K s hs)
    have hdet : LinearMap.det ((scaleArch K s hs).symm : mixedSpace K →ₗ[ℝ] mixedSpace K)
        ≠ 0 := hd.trans_ne (inv_ne_zero hp.ne')
    rw [show (⇑(scaleArch K s hs).symm : mixedSpace K → mixedSpace K) =
          ⇑((scaleArch K s hs).symm : mixedSpace K →ₗ[ℝ] mixedSpace K) by rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, hd, inv_inv, abs_of_pos hp]
  have he : MeasurePreserving (scaleEuclidean K s hs).symm volume μ :=
    hm.comp ((measurePreserving_mixedToEuclidean K).symm
      (mixedToEuclidean K).toHomeomorph.toMeasurableEquiv)
  have hF := (fundamentalDomain_idealLattice K I).mono
    (ν := selfDualMeasure K) Measure.smul_absolutelyContinuous
  have hF' := hF.mono (ν := μ) Measure.smul_absolutelyContinuous
  rw [archLattice, ZLattice.covolume_comap _ μ volume he,
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ hF',
    measureReal_def, show μ = ENNReal.ofReal p • selfDualMeasure K by rfl, Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, ← measureReal_def,
    ← ZLattice.covolume_eq_measure_fundamentalDomain _ _ hF, covolume_idealLattice_selfDualMeasure]


private theorem mem_archLattice (I : FractionalUnit K) (s : InfinitePlace K → ℝ)
    (hs : ∀ w, 0 < s w) (v : euclidean.mixedSpace K) :
    v ∈ archLattice K I s hs ↔ (scaleEuclidean K s hs).symm v ∈ idealLattice K I := Iff.rfl

private def dualArchEquiv (I : FractionalUnit K) (s : InfinitePlace K → ℝ)
    (hs : ∀ w, 0 < s w) : idealLattice K (traceDualIdeal K I) ≃
      dualLattice (archLattice K I s hs) :=
  (scaleEuclideanDual K s hs).toEquiv.subtypeEquiv fun y => by
    change y ∈ idealLattice K (traceDualIdeal K I) ↔
      scaleEuclideanDual K s hs y ∈ dualLattice (archLattice K I s hs)
    rw [mem_idealLattice_traceDualIdeal_iff, mem_dualLattice]
    constructor
    · intro h a ha
      rw [real_inner_comm, ← (scaleEuclidean K s hs).apply_symm_apply a, inner_scale,
        mixedTraceForm_comm]
      exact h _ ((mem_archLattice K I s hs a).mp ha)
    · intro h a ha
      have hh := h (scaleEuclidean K s hs a) ((mem_archLattice K I s hs _).mpr
        (by rwa [ContinuousLinearEquiv.symm_apply_apply]))
      rw [real_inner_comm, inner_scale, mixedTraceForm_comm] at hh
      exact hh

private def idealLatticeEquiv (I : FractionalUnit K) :
    (I : FractionalIdeal (𝓞 K)⁰ K) ≃ idealLattice K I :=
  Equiv.ofBijective
    (fun a => ⟨mixedEmbedding K a, (mem_idealLattice K _).mpr ⟨a, a.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext ((mixedEmbedding K).injective (congrArg Subtype.val h)),
      fun v => by
        obtain ⟨a, ha, hv⟩ := (mem_idealLattice K _).mp v.2
        exact ⟨⟨a, ha⟩, Subtype.ext hv⟩⟩

private def archGauss (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) (a : K) : ℝ :=
  Real.exp (-Real.pi * ‖scaleEuclidean K s hs (mixedEmbedding K a)‖ ^ 2)

private def normSqArch (s : InfinitePlace K → ℝ) (z : mixedSpace K) : ℝ :=
  (∑ w : {w : InfinitePlace K // IsReal w}, (s w * z.1 w) ^ 2) +
    ∑ w : {w : InfinitePlace K // IsComplex w}, 2 * s w * ‖z.2 w‖ ^ 2

private theorem normSq_scaleEuclidean (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w)
    (z : mixedSpace K) :
    ‖scaleEuclidean K s hs z‖ ^ 2 = normSqArch K s z := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(euclidean.toMixed K).symm (mapComplexCoord K sqrtTwoSMulComplex (scaleArch K s hs z)),
    (euclidean.toMixed K).symm (mapComplexCoord K sqrtTwoSMulComplex (scaleArch K s hs z))⟫ = _
  rw [inner_toMixed_symm]
  unfold normSqArch
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
  · refine Finset.sum_congr rfl fun w _ => ?_
    change (conj ((√2 : ℝ) • ((√(s w) : ℝ) • z.2 w)) *
      ((√2 : ℝ) • ((√(s w) : ℝ) • z.2 w))).re = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, ← Complex.sq_norm, _root_.norm_smul, _root_.norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (hs _).le, Real.sq_sqrt (by norm_num)]
    ring

private theorem normSq_scaleEuclideanDual (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w)
    (z : mixedSpace K) :
    ‖scaleEuclideanDual K s hs z‖ ^ 2 = normSqArch K (fun w => (s w)⁻¹) z := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(euclidean.toMixed K).symm (mapComplexCoord K sqrtTwoSMulConj ((scaleArch K s hs).symm z)),
    (euclidean.toMixed K).symm (mapComplexCoord K sqrtTwoSMulConj ((scaleArch K s hs).symm z))⟫ = _
  rw [inner_toMixed_symm]
  unfold normSqArch
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
  · refine Finset.sum_congr rfl fun w _ => ?_
    change (conj ((√2 : ℝ) • conj ((√(s w))⁻¹ • z.2 w)) *
        ((√2 : ℝ) • conj ((√(s w))⁻¹ • z.2 w))).re = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, ← Complex.sq_norm, _root_.norm_smul, Complex.norm_conj,
      _root_.norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt (hs _).le, Real.sq_sqrt (by norm_num)]
    ring

private theorem arch_poisson (I : FractionalUnit K) (s : InfinitePlace K → ℝ)
    (hs : ∀ w, 0 < s w) :
    (∑' a : (I : FractionalIdeal (𝓞 K)⁰ K), archGauss K s hs a) =
      ((∏ w, s w) * ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        √|(discr K : ℝ)|))⁻¹ *
        ∑' a : (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K),
          archGauss K (fun w => (s w)⁻¹) (fun w => inv_pos.mpr (hs w)) a := by
  let E := euclidean.mixedSpace K
  let L := archLattice K I s hs
  let G := gaussianSchwartz E
  let e : (I : FractionalIdeal (𝓞 K)⁰ K) ≃ L := (idealLatticeEquiv K I).trans
    (ZLattice.comap_equiv ℝ (idealLattice K I) (scaleEuclidean K s hs).symm.toLinearEquiv).toEquiv
  let e' : (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) ≃ dualLattice L :=
    (idealLatticeEquiv K (traceDualIdeal K I)).trans (dualArchEquiv K I s hs)
  have hG (z : E) : 𝓕 (G : E → ℂ) z = G z := gaussian_fourier z
  have h : (∑' a : L, G a) = (ZLattice.covolume L)⁻¹ • ∑' a : dualLattice L, G a := by
    simpa only [add_zero, inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
      hG] using lattice_poisson_summation L G 0
  have hsL : Summable (fun a : L => G a) := by
    simpa only [zero_add] using (summable_norm_comp_add L G 0).of_norm
  have hsDual : Summable (fun a : dualLattice L => G a) := by
    simpa only [hG] using (LatticePoisson.summable_norm_fourier (L := L) G).of_norm
  have hreal : (∑' a : L, (G a).re) =
      (ZLattice.covolume L)⁻¹ * ∑' a : dualLattice L, (G a).re := by
    change (∑' a : L, Complex.reCLM (G a)) =
      _ * ∑' a : dualLattice L, Complex.reCLM (G a)
    rw [← Complex.reCLM.map_tsum hsL, ← Complex.reCLM.map_tsum hsDual, h]
    simp only [map_smul, smul_eq_mul]
  calc
    (∑' a : (I : FractionalIdeal (𝓞 K)⁰ K), archGauss K s hs a) =
        ∑' a : L, (G a).re := e.tsum_eq fun a : L => (G a).re
    _ = (ZLattice.covolume L)⁻¹ * ∑' a : dualLattice L, (G a).re := hreal
    _ = _ := by
      have h' := e'.tsum_eq fun a : dualLattice L => (G a).re
      change (ZLattice.covolume (archLattice K I s hs))⁻¹ * _ = _
      rw [covolume_archLattice, ← h']
      congr 1
      apply tsum_congr
      intro a
      change Real.exp (-Real.pi * ‖scaleEuclideanDual K s hs (mixedEmbedding K a)‖ ^ 2) = _
      rw [archGauss, normSq_scaleEuclideanDual, normSq_scaleEuclidean]

open OMA.S_mo_314747 NumberField.Units NumberField.Units.dirichletUnitTheorem

theorem completedResidue_eq (K : Type*) [Field K] [NumberField K] :
    completedResidue K = 2 ^ (nrRealPlaces K + nrComplexPlaces K) *
      regulator K * classNumber K / torsionOrder K := by
  have hd : Real.sqrt |(discr K : ℝ)| ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hp : Real.pi ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have ht : (torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_pos K).ne'
  rw [completedResidue, dedekindZeta_residue_def, mul_pow, pow_add]
  field_simp [hd, hp, ht]


private def discrRoot : ℝ := √|(discr K : ℝ)|

private theorem discrRoot_pos : 0 < discrRoot K :=
  Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private def idealVolume (I : FractionalUnit K) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * discrRoot K

private theorem idealVolume_pos (I : FractionalUnit K) : 0 < idealVolume K I :=
  mul_pos (Rat.cast_pos.mpr ((FractionalIdeal.absNorm_nonneg _).lt_of_ne
    (fun h => I.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h.symm)))) (discrRoot_pos K)

private theorem idealVolume_traceDual (I : FractionalUnit K) :
    idealVolume K (traceDualIdeal K I) = (idealVolume K I)⁻¹ := by
  rw [idealVolume, traceDualIdeal_eq, map_inv₀, map_mul, FractionalIdeal.coeIdeal_absNorm,
    absNorm_differentIdeal K (𝓞 K), Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  have hd0 := (discrRoot_pos K).ne'
  have hd : discrRoot K ^ 2 = |(discr K : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hI : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (mt FractionalIdeal.absNorm_eq_zero_iff.mp I.ne_zero)
  rw [← hd, idealVolume]
  field_simp

private def logChartCoord (t : ℝ) (u : logSpace K) (w : InfinitePlace K) : ℝ :=
  if h : w = w₀ then t - ∑ i, u i else u ⟨w, h⟩

private theorem logChartCoord_sum (t : ℝ) (u : logSpace K) :
    ∑ w, logChartCoord K t u w = t := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have hu (i : {w : InfinitePlace K // w ≠ w₀}) : logChartCoord K t u i = u i := by
    simp [logChartCoord, i.2]
  rw [show logChartCoord K t u w₀ = t - ∑ i, u i by simp [logChartCoord]]
  simp only [hu, sub_add_cancel]

private theorem logChartCoord_neg (t : ℝ) (u : logSpace K) (w : InfinitePlace K) :
    logChartCoord K (-t) (-u) w = -logChartCoord K t u w := by
  by_cases h : w = w₀
  · simp [logChartCoord, h, Finset.sum_neg_distrib]; ring
  · simp [logChartCoord, h]

private def thetaWeight (I : FractionalUnit K) (x : ℝ) (u : logSpace K) (w : InfinitePlace K) :
    ℝ := Real.exp (logChartCoord K (Real.log (x / idealVolume K I)) u w)

private theorem thetaWeight_prod (I : FractionalUnit K) {x : ℝ} (hx : 0 < x) (u : logSpace K) :
    ∏ w, thetaWeight K I x u w = x / idealVolume K I := by
  simp only [thetaWeight]
  rw [← Real.exp_sum, logChartCoord_sum, Real.exp_log (div_pos hx (idealVolume_pos K I))]

private theorem thetaWeight_dual (I : FractionalUnit K) (x : ℝ) (u : logSpace K)
    (w : InfinitePlace K) :
    thetaWeight K (traceDualIdeal K I) x⁻¹ (-u) w = (thetaWeight K I x u w)⁻¹ := by
  have h : x⁻¹ / (idealVolume K I)⁻¹ = (x / idealVolume K I)⁻¹ := by simp [div_eq_mul_inv, mul_comm]
  rw [thetaWeight, idealVolume_traceDual, h, Real.log_inv, logChartCoord_neg,
    Real.exp_neg, thetaWeight]

private theorem thetaWeight_pos (I : FractionalUnit K) (x : ℝ) (u : logSpace K)
    (w : InfinitePlace K) : 0 < thetaWeight K I x u w := Real.exp_pos _

private def archTheta (I : FractionalUnit K) (x : ℝ) (u : logSpace K) : ℝ :=
  ∑' a : (I : FractionalIdeal (𝓞 K)⁰ K), archGauss K (thetaWeight K I x u)
    (thetaWeight_pos K I x u) a

theorem archTheta_reciprocal (I : FractionalUnit K) {x : ℝ} (hx : 0 < x) (u : logSpace K) :
    archTheta K I x u = x⁻¹ * archTheta K (traceDualIdeal K I) x⁻¹ (-u) := by
  unfold archTheta
  rw [arch_poisson K I _ (thetaWeight_pos K I x u), thetaWeight_prod _ _ hx]
  have h : ((x / idealVolume K I) * ((FractionalIdeal.absNorm
      (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * √|(discr K : ℝ)|))⁻¹ = x⁻¹ := by
    change ((x / idealVolume K I) * idealVolume K I)⁻¹ = _
    rw [div_mul_cancel₀ _ (idealVolume_pos K I).ne']
  rw [h]
  congr 1
  apply tsum_congr
  intro a
  have he := funext (thetaWeight_dual K I x u)
  simp only [archGauss, normSq_scaleEuclidean, he]

private theorem logChartCoord_unit (t : ℝ) (u : logSpace K) (v : (𝓞 K)ˣ)
    (w : InfinitePlace K) :
    logChartCoord K t (u + logEmbedding K (Additive.ofMul v)) w =
      logChartCoord K t u w + (mult w : ℝ) * Real.log (w (v : K)) := by
  by_cases h : w = w₀
  · subst w
    simp only [logChartCoord, ↓reduceDIte, Pi.add_apply, Finset.sum_add_distrib,
      sum_logEmbedding_component, neg_mul]
    ring
  · simp [logChartCoord, h]

private theorem thetaWeight_unit (I : FractionalUnit K) (x : ℝ) (u : logSpace K)
    (v : (𝓞 K)ˣ) (w : InfinitePlace K) :
    thetaWeight K I x (u + logEmbedding K (Additive.ofMul v)) w =
      thetaWeight K I x u w * w (v : K) ^ mult w := by
  unfold thetaWeight
  rw [logChartCoord_unit, Real.exp_add, Real.exp_nat_mul, Real.exp_log]
  exact InfinitePlace.pos_iff.mpr ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne v.ne_zero)

end

end OMAPoisson


namespace OMAPoisson

open OMA.S_mo_314747 MeasureTheory NumberField Filter Set Asymptotics Topology
open scoped nonZeroDivisors

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/proofs/Erdos92.erdos_92.variants.weak.R2.H3.lean#L1387-L1464 (via LTS Wiki)
private lemma summable_ideal_absNorm_rpow (E : Type*) [Field E] [NumberField E] {s : ℝ} (hs : 1 < s) :
    Summable (fun I : (Ideal (𝓞 E))⁰ => (Ideal.absNorm (I : Ideal (𝓞 E)) : ℝ) ^ (-s)) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = k} : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have htend : Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
        atTop (𝓝 (dedekindZeta_residue E)) := by
      refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ E).comp
        tendsto_natCast_atTop_atTop).congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
      congr
      rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
        show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
        show 1 = Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
        Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
        ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
      simp [Set.coe_eq_subtype]
    have h1 := (htend.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
    refine h1.congr' ?_ (Eventually.of_forall fun n => by simp)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [div_mul_cancel₀ _ hnR]
  have hLS : LSeriesSummable
      (fun n : ℕ => (Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = n} : ℂ)) (s : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ => Nat.cast_nonneg _) zero_le_one ?_
    simpa using hs
  have hnat : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 E) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s)) := by
    have hnorm := hLS.norm
    refine hnorm.congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, if_neg hn, div_eq_mul_inv, norm_mul, Complex.norm_natCast,
        norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
        Real.rpow_neg (Nat.cast_nonneg n)]
  -- Group ideals by absNorm
  rw [← Equiv.summable_iff (Equiv.sigmaFiberEquiv (fun I : (Ideal (𝓞 E))⁰ => Ideal.absNorm I.1))]
  change Summable (fun c : (n : ℕ) × {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm I.1 = n} =>
    (Ideal.absNorm c.2.1.1 : ℝ) ^ (-s))
  refine (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr ?_
  constructor
  · intro n
    have : Finite {I : Ideal (𝓞 E) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 E) n).to_subtype
    have : Finite {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm I.1 = n} :=
      Finite.of_injective
        (fun x : {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm I.1 = n} =>
          (⟨x.1.1, x.2⟩ : {I : Ideal (𝓞 E) // Ideal.absNorm I = n}))
        (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    exact Summable.of_finite
  · refine hnat.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn
      have : IsEmpty {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm I.1 = 0} :=
        ⟨fun x => Ideal.absNorm_ne_zero_of_nonZeroDivisors x.1 x.2⟩
      simp
    · simp only [if_neg hn]
      have : Finite {I : Ideal (𝓞 E) // Ideal.absNorm I = n} :=
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 E) n).to_subtype
      have : Finite {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm I.1 = n} :=
        Finite.of_injective
          (fun x : {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm I.1 = n} =>
            (⟨x.1.1, x.2⟩ : {I : Ideal (𝓞 E) // Ideal.absNorm I = n}))
          (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      let _ : Fintype {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm I.1 = n} := Fintype.ofFinite _
      rw [tsum_fintype, Finset.sum_congr rfl (fun x _ => by rw [x.2]),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      have heq : {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm I.1 = n} ≃
          {I : Ideal (𝓞 E) // Ideal.absNorm I = n} :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, mem_nonZeroDivisors_iff_ne_zero.mpr (by
            intro hbot; exact hn (by rw [← x.2, hbot, Ideal.zero_eq_bot, Ideal.absNorm_bot]))⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr heq]

theorem convolve_nonneg (fs : List (ℝ → ℝ))
    (hfs : ∀ f ∈ fs, ∀ x > 0, 0 ≤ f x) (x : ℝ) (hx : 0 < x) :
    0 ≤ convolve fs x := by
  induction fs generalizing x with
  | nil => simp [convolve]
  | cons f fs ih =>
    cases fs with
    | nil => exact hfs f (by simp) x hx
    | cons g gs =>
      rw [convolve, multiplicativeConvolution]
      refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
      have hy' : 0 < y := hy
      exact div_nonneg (mul_nonneg (hfs f (by simp) y hy')
        (ih (fun h hh => hfs h (List.mem_cons_of_mem _ hh)) (x / y) (div_pos hx hy'))) hy'.le

theorem convolve_decay (fs : List (ℝ → ℝ))
    (hfs : ∀ f ∈ fs, (∀ x > 0, 0 ≤ f x) ∧ (∃ C, 0 ≤ C ∧ ∀ x > 0, f x ≤ C / x ^ 2) ∧
      IntegrableOn (fun x => f x * x) (Ioi 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, convolve fs x ≤ C / x ^ 2 := by
  induction fs with
  | nil => exact ⟨0, le_rfl, by simp [convolve]⟩
  | cons f fs ih =>
    obtain ⟨hf, hfB, hfI⟩ := hfs f (by simp)
    cases fs with
    | nil => exact hfB
    | cons g gs =>
      obtain ⟨C, hC, hB⟩ := ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      let M := ∫ y in Ioi 0, f y * y
      have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun y hy => mul_nonneg (hf y hy) hy.le
      refine ⟨C * M, mul_nonneg hC hM, fun x hx => ?_⟩
      rw [convolve, multiplicativeConvolution, mul_div_right_comm, ← integral_const_mul]
      refine integral_mono_of_nonneg ?_ (hfI.const_mul (C / x ^ 2)) ?_
      · apply (ae_restrict_iff' measurableSet_Ioi).mpr
        exact ae_of_all _ fun y (hy : 0 < y) => div_nonneg (mul_nonneg (hf y hy)
          (convolve_nonneg (g :: gs) (fun g hg => (hfs g (List.mem_cons_of_mem _ hg)).1)
            (x / y) (div_pos hx hy))) hy.le
      · apply (ae_restrict_iff' measurableSet_Ioi).mpr
        refine ae_of_all _ fun y (hy : 0 < y) => ?_
        calc
          f y * convolve (g :: gs) (x / y) / y ≤ f y * (C / (x / y) ^ 2) / y :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _ (div_pos hx hy))
              (hf y hy)) hy.le
          _ = C / x ^ 2 * (f y * y) := by field_simp

theorem exp_kernel_properties (b : ℝ) (hb : 0 < b) (p : ℕ) (hp : p = 1 ∨ p = 2) :
    (∀ x : ℝ, 0 < x → 0 ≤ 2 * Real.exp (-b * x ^ p)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → 2 * Real.exp (-b * x ^ p) ≤ C / x ^ 2) ∧
    IntegrableOn (fun x : ℝ => (2 * Real.exp (-b * x ^ p)) * x) (Ioi 0) := by
  refine ⟨fun _ _ => by positivity, ⟨max 2 (4 / b ^ 2), le_trans zero_le_two (le_max_left _ _),
    fun x hx => ?_⟩, ?_⟩
  · rw [le_div_iff₀ (sq_pos_of_pos hx)]
    by_cases h : x ≤ 1
    · have he := Real.exp_le_one_iff.mpr (show -b * x ^ p ≤ 0 by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (by positivity))
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      calc
        2 * Real.exp (-b * x ^ p) * x ^ 2 ≤ 2 * 1 * 1 := by gcongr
        _ ≤ max 2 (4 / b ^ 2) := by simpa only [mul_one] using le_max_left 2 (4 / b ^ 2)
    · have hxp : x ≤ x ^ p := by
        rcases hp with rfl | rfl
        · simp
        · nlinarith [not_le.mp h]
      have hle : Real.exp (-b * x ^ p) ≤ Real.exp (-(b * x)) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hxp hb.le])
      have he := Real.pow_div_factorial_le_exp (b * x) (mul_nonneg hb.le hx.le) 2
      norm_num at he
      have hbound : 2 * Real.exp (-(b*x)) * x ^ 2 ≤ 4 / b ^ 2 := by
        rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hb)]
        calc
          2 * (Real.exp (b * x))⁻¹ * x ^ 2 * b ^ 2 =
              4 * ((b * x) ^ 2 / 2) * (Real.exp (b * x))⁻¹ := by ring
          _ ≤ 4 * Real.exp (b * x) * (Real.exp (b * x))⁻¹ := by gcongr
          _ = 4 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two)
        (sq_nonneg x)).trans (hbound.trans (le_max_right _ _))
  · have hp' : 0 < (p : ℝ) := by rcases hp with rfl | rfl <;> norm_num
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (by norm_num) hp' hb).const_mul 2
    simpa only [IntegrableOn, Real.rpow_one, Real.rpow_natCast, mul_left_comm, mul_comm,
      neg_mul] using h

theorem idealTerm_summable (K : Type*) [Field K] [NumberField K] (x : ℝ) (hx : 0 < x) :
    Summable (idealTerm K x) := by
  unfold idealTerm archKernel
  set fs := List.replicate (InfinitePlace.nrRealPlaces K) realKernel ++
      List.replicate (InfinitePlace.nrComplexPlaces K) complexKernel with hfs
  have hprops : ∀ f ∈ fs, (∀ x > 0, 0 ≤ f x) ∧ (∃ C, 0 ≤ C ∧ ∀ x > 0, f x ≤ C / x ^ 2) ∧
      IntegrableOn (fun x => f x * x) (Ioi 0) := by
    intro f hf
    rw [hfs, List.mem_append] at hf
    rcases hf with hf | hf
    · have h := (List.mem_replicate.mp hf).2
      subst f
      exact exp_kernel_properties Real.pi Real.pi_pos 2 (Or.inr rfl)
    · have h := (List.mem_replicate.mp hf).2
      subst f
      simpa [complexKernel] using exp_kernel_properties (2 * Real.pi) (by positivity) 1 (Or.inl rfl)
  obtain ⟨C, hC, hB⟩ := convolve_decay fs hprops
  let d := Real.sqrt |(discr K : ℝ)|
  have hd : 0 < d := Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  let e : {I : Ideal (𝓞 K) // I ≠ ⊥} ≃ (Ideal (𝓞 K))⁰ :=
    Equiv.subtypeEquivRight fun _ => mem_nonZeroDivisors_iff_ne_zero.symm
  have h := ((e.summable_iff.mpr (summable_ideal_absNorm_rpow K (s := 2) (by norm_num))).mul_left
    (C * (d / x) ^ 2))
  refine h.of_nonneg_of_le (fun I => ?_) (fun I => ?_)
  · exact convolve_nonneg fs (fun f hf => (hprops f hf).1) _ (by
      have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2)
      positivity)
  · have hN : 0 < (Ideal.absNorm I.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2))
    refine (hB _ (div_pos (mul_pos hN hx) hd)).trans_eq ?_
    change _ = C * (d / x) ^ 2 * (Ideal.absNorm I.1 : ℝ) ^ (-(2 : ℝ))
    rw [Real.rpow_neg hN.le, Real.rpow_two]
    field_simp [hN.ne']

end OMAPoisson


namespace OMAPoisson

open OMA.S_mo_314747 MeasureTheory NumberField Filter Set
open scoped Classical ENNReal

noncomputable section

private theorem convolve_measurable (fs : List (ℝ → ℝ))
    (hfs : ∀ f ∈ fs, Measurable f) : Measurable (convolve fs) := by
  induction fs with
  | nil => exact measurable_const
  | cons f fs ih =>
    cases fs with
    | nil => exact hfs f (by simp)
    | cons g gs =>
      change Measurable (fun x => ∫ y in Ioi (0 : ℝ), f y * convolve (g :: gs) (x / y) / y)
      refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun p : ℝ × ℝ => f p.2 * convolve (g :: gs) (p.1 / p.2) / p.2) ?_)
      exact (((hfs f (by simp)).comp measurable_snd |>.mul
        ((ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)).comp
          (measurable_fst.div measurable_snd))).div measurable_snd).stronglyMeasurable

private def GoodKernel (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ y > 0, 0 ≤ f y) ∧
    (∃ C, 0 ≤ C ∧ ∀ y > 0, f y ≤ C / y ^ 2) ∧
    IntegrableOn (fun y => f y * y) (Ioi 0)

private theorem ofReal_mulConvolution_exp {f g : ℝ → ℝ} (hf : GoodKernel f)
    (hgM : Measurable g) (hgN : ∀ y > 0, 0 ≤ g y)
    (hgB : ∃ C, 0 ≤ C ∧ ∀ y > 0, g y ≤ C / y ^ 2) (t : ℝ) :
    ENNReal.ofReal (multiplicativeConvolution f g (Real.exp t)) =
      ∫⁻ u : ℝ, ENNReal.ofReal (f (Real.exp u)) * ENNReal.ofReal (g (Real.exp (t - u))) := by
  obtain ⟨C, hC, hgB⟩ := hgB
  let z := Real.exp t
  have hz : 0 < z := Real.exp_pos _
  let h : ℝ → ℝ := fun y => f y * g (z / y) / y
  have hn (y : ℝ) (hy : 0 < y) : 0 ≤ h y :=
    div_nonneg (mul_nonneg (hf.2.1 _ hy) (hgN _ (div_pos hz hy))) hy.le
  have hI : IntegrableOn h (Ioi 0) := by
    refine (hf.2.2.2.const_mul (C / z ^ 2)).mono' ?_ ?_
    · exact (((hf.1.mul (hgM.comp (measurable_const.div measurable_id))).div
        measurable_id).aestronglyMeasurable :
        AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun y (hy : 0 < y) => ?_
      rw [Real.norm_of_nonneg (hn y hy)]
      calc
        h y ≤ f y * (C / (z / y) ^ 2) / y :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hgB _ (div_pos hz hy))
            (hf.2.1 _ hy)) hy.le
        _ = C / z ^ 2 * (f y * y) := by field_simp
  rw [show multiplicativeConvolution f g (Real.exp t) = ∫ y in Ioi 0, h y by rfl,
    ofReal_integral_eq_lintegral_ofReal hI ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ hn)), ← Real.range_exp, ← Set.image_univ,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
      Real.exp_injective.injOn, Measure.restrict_univ]
  refine lintegral_congr fun u => ?_
  rw [abs_of_pos (Real.exp_pos u), ← ENNReal.ofReal_mul (Real.exp_pos u).le,
    ← ENNReal.ofReal_mul (hf.2.1 _ (Real.exp_pos u))]
  congr 1
  dsimp [h, z]
  rw [Real.exp_sub]
  field_simp [(Real.exp_pos u).ne']

private def chart (fs : List (ℝ → ℝ)) (g : ℝ → ℝ) (t : ℝ)
    (u : Fin fs.length → ℝ) : ℝ≥0∞ :=
  (∏ i : Fin fs.length, ENNReal.ofReal (fs[i] (Real.exp (u i)))) *
    ENNReal.ofReal (g (Real.exp (t - ∑ i, u i)))

private theorem measurable_chart {X : Type*} [MeasurableSpace X]
    (fs : List (ℝ → ℝ)) (g : ℝ → ℝ)
    (hf : ∀ f ∈ fs, GoodKernel f) (hg : GoodKernel g)
    (t : X → ℝ) (u : X → Fin fs.length → ℝ) (ht : Measurable t) (hu : Measurable u) :
    Measurable (fun p => chart fs g (t p) (u p)) := by
  unfold chart
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    exact ((hf fs[i] (List.getElem_mem _)).1.comp (Real.measurable_exp.comp
      ((measurable_pi_apply i).comp hu))).ennreal_ofReal
  · exact (hg.1.comp (Real.measurable_exp.comp (by fun_prop))).ennreal_ofReal

set_option maxHeartbeats 900000 in
theorem convolve_eq_logChart (fs : List (ℝ → ℝ)) (g : ℝ → ℝ)
    (hf : ∀ f ∈ fs, GoodKernel f) (hg : GoodKernel g) (t : ℝ) :
    ENNReal.ofReal (convolve (fs ++ [g]) (Real.exp t)) =
      ∫⁻ u : Fin fs.length → ℝ, chart fs g t u := by
  induction fs generalizing t with
  | nil =>
    have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := Measure.pi_empty_univ _
    simp [convolve, chart, hv]
  | cons f fs ih =>
    have hft : ∀ f ∈ fs, GoodKernel f := fun h hh => hf h (List.mem_cons_of_mem _ hh)
    have hG : ∀ f ∈ fs ++ [g], GoodKernel f := by
      intro h hh
      rcases List.mem_append.mp hh with hh | hh
      · exact hft h hh
      · simpa using (List.mem_singleton.mp hh ▸ hg : GoodKernel h)
    have he : convolve ((f :: fs) ++ [g]) =
        multiplicativeConvolution f (convolve (fs ++ [g])) := by
      cases fs <;> rfl
    rw [he, ofReal_mulConvolution_exp (hf f (by simp))
      (convolve_measurable _ fun h hh => (hG h hh).1)
      (convolve_nonneg _ fun h hh => (hG h hh).2.1)
      (convolve_decay _ fun h hh => (hG h hh).2)]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (fs.length + 1) => ℝ) 0
    have hpres := (volume_preserving_piFinSuccAbove (fun _ : Fin (fs.length + 1) => ℝ) 0).symm e
    have hr := hpres.lintegral_comp_emb e.symm.measurableEmbedding (chart (f :: fs) g t)
    change _ = ∫⁻ u : Fin (fs.length + 1) → ℝ, chart (f :: fs) g t u
    rw [← hr]
    let F := fun p : ℝ × (Fin fs.length → ℝ) => chart (f :: fs) g t (e.symm p)
    change _ = ∫⁻ p, F p ∂volume.prod volume
    have hme : Measurable F :=
      measurable_chart (f :: fs) g hf hg (fun _ => t) e.symm measurable_const e.symm.measurable
    rw [lintegral_prod F hme.aemeasurable]
    refine lintegral_congr fun u => ?_
    have hm : Measurable (chart fs g (t - u)) :=
      measurable_chart fs g hft hg (fun _ => t - u) id measurable_const measurable_id
    rw [ih hft (t - u), ← lintegral_const_mul _ hm]
    refine lintegral_congr fun v => ?_
    simp only [F, chart, List.length_cons, Fin.prod_univ_succ, Fin.sum_univ_succ, e]
    change _ = (ENNReal.ofReal (f (Real.exp u)) *
      ∏ i : Fin fs.length, ENNReal.ofReal (fs[i] (Real.exp (v i)))) *
      ENNReal.ofReal (g (Real.exp (t - (u + ∑ i, v i))))
    rw [mul_assoc, sub_sub]


private def fiberIntegrand {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞) (a : ι) (t : ℝ)
    (v : {i // i ≠ a} → ℝ) : ℝ≥0∞ :=
  (∏ i : {i // i ≠ a}, f i (v i)) * f a (t - ∑ i, v i)

private theorem measurable_fiberIntegrand {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (a : ι) (t : ℝ) :
    Measurable (fiberIntegrand f a t) := by
  unfold fiberIntegrand
  have h : Measurable (fun v : {i : ι // i ≠ a} → ℝ => t - ∑ i, v i) := by fun_prop
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    exact (hf i).comp (measurable_pi_apply i)
  · exact (hf a).comp h

private def omitTwoEquiv {ι : Type*} (a b : ι) (h : b ≠ a) :
    Option {i : ι // i ≠ a ∧ i ≠ b} ≃ {i : ι // i ≠ a} :=
  let E : {i : ι // i ≠ a ∧ i ≠ b} ≃ {i : {i : ι // i ≠ a} // i ≠ ⟨b, h⟩} :=
    { toFun := fun i => ⟨⟨i.1, i.2.1⟩, fun H => i.2.2 (congrArg Subtype.val H)⟩
      invFun := fun i => ⟨i.1.1, i.1.2, fun H => i.2 (Subtype.ext H)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (Equiv.optionCongr E).trans (Equiv.optionSubtypeNe (⟨b, h⟩ : {i : ι // i ≠ a}))

private theorem lintegral_fiberIntegrand_split {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (a b : ι) (h : b ≠ a) (t : ℝ) :
    (∫⁻ v, fiberIntegrand f a t v) =
      ∫⁻ u : {i : ι // i ≠ a ∧ i ≠ b} → ℝ, ∫⁻ y : ℝ,
        ((∏ i : {i : ι // i ≠ a ∧ i ≠ b}, f i (u i)) * f b y) * f a (t - ((∑ i, u i) + y)) := by
  let V := {i : ι // i ≠ a ∧ i ≠ b} → ℝ
  let e := omitTwoEquiv a b h
  let P := MeasurableEquiv.piOptionEquivProd (fun _ : Option {i : ι // i ≠ a ∧ i ≠ b} => ℝ)
  let R := MeasurableEquiv.piCongrLeft (fun _ : {i : ι // i ≠ a} => ℝ) e
  have hP : MeasurePreserving P.symm (volume.prod volume : Measure (V × ℝ)) volume :=
    ⟨P.symm.measurable, Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
  have hR : MeasurePreserving R volume volume := volume_measurePreserving_piCongrLeft _ e
  let F := fun p : V × ℝ => fiberIntegrand f a t (R (P.symm p))
  have hF : Measurable F := (measurable_fiberIntegrand f hf a t).comp
    (R.measurable.comp P.symm.measurable)
  rw [← (hR.comp hP).lintegral_comp (measurable_fiberIntegrand f hf a t)]
  change (∫⁻ p, F p ∂volume.prod volume) = _
  rw [lintegral_prod F hF.aemeasurable]
  refine lintegral_congr fun u => lintegral_congr fun y => ?_
  unfold F fiberIntegrand
  rw [← Fintype.prod_equiv e _ _ (fun _ => rfl),
    ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.prod_option, Fintype.sum_option]
  simp only [R, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  change f b y * (∏ i : {i : ι // i ≠ a ∧ i ≠ b}, f i (u i)) *
    f a (t - (y + ∑ i, u i)) = _
  rw [add_comm y, mul_comm (f b y)]

private theorem lintegral_fiberIntegrand_omit {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (a b : ι) (t : ℝ) :
    (∫⁻ v, fiberIntegrand f a t v) = ∫⁻ v, fiberIntegrand f b t v := by
  by_cases h : a = b
  · subst b
    rfl
  rw [lintegral_fiberIntegrand_split f hf a b (Ne.symm h),
    lintegral_fiberIntegrand_split f hf b a h]
  let e : {i : ι // i ≠ a ∧ i ≠ b} ≃ {i : ι // i ≠ b ∧ i ≠ a} :=
    Equiv.subtypeEquivRight fun _ => and_comm
  rw [← (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).measurableEmbedding]
  refine lintegral_congr fun u => ?_
  have hsum : ∑ i, (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) u i = ∑ i, u i := by
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  have hprod : (∏ i : {i : ι // i ≠ b ∧ i ≠ a}, f i ((MeasurableEquiv.piCongrLeft
      (fun _ => ℝ) e) u i)) = ∏ i : {i : ι // i ≠ a ∧ i ≠ b}, f i (u i) := by
    exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  simp only [hsum, hprod]
  let c := t - ∑ i, u i
  have hm : Measurable (fun y : ℝ => ((∏ i : {i : ι // i ≠ a ∧ i ≠ b}, f i (u i)) * f a y) * f b (c - y)) :=
    (measurable_const.mul (hf a)).mul ((hf b).comp (measurable_const.sub measurable_id))
  simp_rw [← sub_sub]
  change _ = ∫⁻ y, ((∏ i : {i : ι // i ≠ a ∧ i ≠ b}, f i (u i)) * f a y) * f b (c - y)
  rw [← (volume.measurePreserving_sub_left c).lintegral_comp hm]
  refine lintegral_congr fun y => ?_
  change ((∏ i : {i : ι // i ≠ a ∧ i ≠ b}, f i (u i)) * f b y) * f a (c - y) =
    ((∏ i : {i : ι // i ≠ a ∧ i ≠ b}, f i (u i)) * f a (c - y)) * f b (c - (c - y))
  rw [sub_sub_cancel]
  ac_rfl


private theorem convolve_ofFn_eq_fiber {ι : Type*} [Fintype ι] {n : ℕ}
    (e : Fin (n + 1) ≃ ι) (f : ι → ℝ → ℝ) (hf : ∀ i, GoodKernel (f i)) (a : ι) (t : ℝ) :
    ENNReal.ofReal (convolve (List.ofFn (f ∘ e)) (Real.exp t)) =
      ∫⁻ u, fiberIntegrand (fun i v => ENNReal.ofReal (f i (Real.exp v))) a t u := by
  let q := e (Fin.last n)
  let E : Fin n ≃ {i : ι // i ≠ q} := (finSuccAboveEquiv (Fin.last n)).trans
    (e.subtypeEquiv fun _ => e.injective.ne_iff.symm)
  have hE (i : Fin n) : (E i : ι) = e i.castSucc := by
    simp [E, finSuccAboveEquiv_apply, Fin.succAbove_last]
  let fs := List.ofFn (fun i : Fin n => f (e i.castSucc))
  let g := f q
  have hfs : ∀ h ∈ fs, GoodKernel h := by
    intro h hh
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hh
    exact hf _
  rw [List.ofFn_succ', List.concat_eq_append]
  change ENNReal.ofReal (convolve (fs ++ [g]) (Real.exp t)) = _
  let k := fun (i : ι) (v : ℝ) => ENNReal.ofReal (f i (Real.exp v))
  have hk (i : ι) : Measurable (k i) := ((hf i).1.comp Real.measurable_exp).ennreal_ofReal
  change _ = ∫⁻ u, fiberIntegrand k a t u
  rw [convolve_eq_logChart fs g hfs (hf q), ← lintegral_fiberIntegrand_omit k hk q a t]
  have hchart : ∀ u : Fin fs.length → ℝ, chart fs g t u =
      fiberIntegrand (fun i v => ENNReal.ofReal (f i (Real.exp v))) q t
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
          ((finCongr (List.length_ofFn)).trans E) u) := by
    intro u
    let D : Fin fs.length ≃ {i : ι // i ≠ q} := (finCongr List.length_ofFn).trans E
    unfold chart fiberIntegrand
    rw [← Fintype.prod_equiv D _ _ (fun _ => rfl), ← Fintype.sum_equiv D _ _ (fun _ => rfl)]
    have hD (i : Fin fs.length) :
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) D) u (D i) = u i := by
      simp [MeasurableEquiv.coe_piCongrLeft]
    change _ = (∏ i, k (D i) ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) D) u (D i))) *
      k q (t - ∑ i, (MeasurableEquiv.piCongrLeft (fun _ => ℝ) D) u (D i))
    simp only [hD]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      simp [D, fs, hE, List.getElem_ofFn, k]
      rfl
  simp_rw [hchart]
  exact (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).lintegral_comp
    (measurable_fiberIntegrand _
      (fun i => ((hf i).1.comp Real.measurable_exp).ennreal_ofReal) q t)

open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

private def localKernel {K : Type*} [Field K] (w : InfinitePlace K) : ℝ → ℝ :=
  if IsReal w then realKernel else complexKernel

private theorem good_localKernel {K : Type*} [Field K] (w : InfinitePlace K) :
    GoodKernel (localKernel w) := by
  by_cases hw : IsReal w
  · rw [localKernel, if_pos hw]
    exact ⟨by unfold realKernel; fun_prop, exp_kernel_properties Real.pi Real.pi_pos 2 (Or.inr rfl)⟩
  · rw [localKernel, if_neg hw]
    exact ⟨by unfold complexKernel; fun_prop, by
      simpa only [complexKernel, pow_one] using
        exp_kernel_properties (2 * Real.pi) (by positivity) 1 (Or.inl rfl)⟩

private theorem archKernel_eq_fiber (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    ENNReal.ofReal (archKernel K (Real.exp t)) =
      ∫⁻ u : logSpace K,
        fiberIntegrand (fun w v => ENNReal.ofReal (localKernel w (Real.exp v))) w₀ t u := by
  let r := nrRealPlaces K
  let c := nrComplexPlaces K
  let S := {w : InfinitePlace K // IsReal w}
  let T := {w : InfinitePlace K // IsComplex w}
  let q : Fin r ⊕ Fin c ≃ InfinitePlace K :=
    (Equiv.sumCongr (Fintype.equivFin S).symm
      ((Fintype.equivFin T).symm.trans
        (Equiv.subtypeEquivRight fun _ => not_isReal_iff_isComplex.symm))).trans
      (Equiv.sumCompl IsReal)
  let e : Fin (r + c) ≃ InfinitePlace K := finSumFinEquiv.symm.trans q
  have he : localKernel ∘ e =
      Fin.append (fun _ : Fin r => realKernel) (fun _ : Fin c => complexKernel) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Function.comp_apply, Fin.append_left]
      have heq : e (Fin.castAdd c j) = ((Fintype.equivFin S).symm j : S) := by
        simp [e, q, finSumFinEquiv_symm_apply_castAdd]
        rfl
      rw [heq, localKernel, if_pos ((Fintype.equivFin S).symm j).2]
    · rw [Function.comp_apply, Fin.append_right]
      have heq : e (Fin.natAdd r j) = ((Fintype.equivFin T).symm j : T) := by
        simp [e, q, finSumFinEquiv_symm_apply_natAdd]
        rfl
      rw [heq, localKernel, if_neg (not_isReal_iff_isComplex.mpr ((Fintype.equivFin T).symm j).2)]
  have hl : List.ofFn (localKernel ∘ e) =
      List.replicate r realKernel ++ List.replicate c complexKernel := by
    rw [he, List.ofFn_fin_append, List.ofFn_const, List.ofFn_const]
  change ENNReal.ofReal (convolve _ (Real.exp t)) = _
  rw [← hl]
  obtain ⟨n, hn⟩ : ∃ n, r + c = n + 1 := by
    have hp := Fintype.card_pos (α := InfinitePlace K)
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at hp
    exact ⟨r + c - 1, by dsimp [r, c]; omega⟩
  rw [List.ofFn_congr hn]
  exact convolve_ofFn_eq_fiber ((finCongr hn.symm).trans e) localKernel
    good_localKernel w₀ t

end

end OMAPoisson


namespace OMAPoisson

open NumberField FractionalIdeal
open scoped Classical nonZeroDivisors

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private abbrev ClassIdeals (C : ClassGroup (𝓞 K)) :=
  {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 J = C}

private abbrev FracUnits := (FractionalIdeal (𝓞 K)⁰ K)ˣ

private abbrev NonzeroElements (I : FracUnits K) :=
  {a : (I : FractionalIdeal (𝓞 K)⁰ K) // (a : K) ≠ 0}

private abbrev InverseClass (I : FracUnits K) := (ClassGroup.mk K I)⁻¹

private theorem span_gen_exists (I : FracUnits K) (J : ClassIdeals K (InverseClass K I)) :
    ∃ a : K, spanSingleton (𝓞 K)⁰ a =
      ((FractionalIdeal.mk0 K J.1 * I : FracUnits K) : FractionalIdeal (𝓞 K)⁰ K) := by
  have h : ClassGroup.mk K (FractionalIdeal.mk0 K J.1 * I) = 1 := by
    rw [map_mul, ClassGroup.mk_mk0, J.2, inv_mul_cancel]
  have := ClassGroup.mk_eq_one_iff.mp h
  exact ⟨_, (eq_spanSingleton_of_principal _).symm⟩

private def idealGenerator (I : FracUnits K) (J : ClassIdeals K (InverseClass K I)) : K :=
  (span_gen_exists K I J).choose

private theorem idealGenerator_spec (I : FracUnits K) (J : ClassIdeals K (InverseClass K I)) :
    spanSingleton (𝓞 K)⁰ (idealGenerator K I J) =
      (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I :=
  (span_gen_exists K I J).choose_spec

private theorem idealGenerator_ne_zero (I : FracUnits K)
    (J : ClassIdeals K (InverseClass K I)) : idealGenerator K I J ≠ 0 :=
  spanSingleton_ne_zero_iff.mp ((idealGenerator_spec K I J).trans_ne
    (FractionalIdeal.mk0 K J.1 * I).ne_zero)

private theorem idealGenerator_mem (I : FracUnits K)
    (J : ClassIdeals K (InverseClass K I)) : idealGenerator K I J ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  apply spanSingleton_le_iff_mem.mp
  rw [idealGenerator_spec]
  simpa only [one_mul] using mul_le_mul_left (coeIdeal_le_one (I := J.1.1) (P := K) (S := (𝓞 K)⁰)) _

private def orbitPoint (I : FracUnits K)
    (p : ClassIdeals K (InverseClass K I) × (𝓞 K)ˣ) : NonzeroElements K I :=
  ⟨⟨(p.2 : 𝓞 K) • idealGenerator K I p.1,
    (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.smul_mem _
      (idealGenerator_mem K I p.1)⟩, by
    rw [Submodule.coe_mk, Algebra.smul_def]
    exact mul_ne_zero ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne (Units.ne_zero _))
      (idealGenerator_ne_zero K I p.1)⟩

private theorem orbitPoint_span (I : FracUnits K)
    (p : ClassIdeals K (InverseClass K I) × (𝓞 K)ˣ) :
    spanSingleton (𝓞 K)⁰ ((orbitPoint K I p).1 : K) =
      (p.1.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I := by
  rw [← idealGenerator_spec]
  exact spanSingleton_eq_spanSingleton.mpr ⟨p.2⁻¹, by
    change (p.2⁻¹ : (𝓞 K)ˣ) • (p.2 • idealGenerator K I p.1) = _
    simp⟩

private def idealOrbitEquiv (I : FracUnits K) :
    (ClassIdeals K (InverseClass K I) × (𝓞 K)ˣ) ≃ NonzeroElements K I := by
  refine Equiv.ofBijective (orbitPoint K I) ⟨?_, ?_⟩
  · rintro ⟨J, u⟩ ⟨J', u'⟩ h
    have h' := congrArg (fun a : NonzeroElements K I => spanSingleton (𝓞 K)⁰ (a.1 : K)) h
    rw [orbitPoint_span, orbitPoint_span] at h'
    have hj : J = J' := by
      apply Subtype.ext
      apply Subtype.ext
      exact coeIdeal_inj.mp (mul_right_cancel₀ I.ne_zero h')
    subst J'
    have h'' := congrArg (fun a : NonzeroElements K I => (a.1 : K)) h
    change (u : 𝓞 K) • idealGenerator K I J = (u' : 𝓞 K) • idealGenerator K I J at h''
    simp only [Algebra.smul_def] at h''
    refine Prod.ext ?_ ?_
    · rfl
    exact Units.ext ((FaithfulSMul.algebraMap_injective (𝓞 K) K)
      (mul_right_cancel₀ (idealGenerator_ne_zero K I J) h''))
  · intro a
    let S := spanSingleton (𝓞 K)⁰ (a.1 : K)
    have hs : S ≠ 0 := spanSingleton_ne_zero_iff.mpr a.2
    have hsI : S ≤ (I : FractionalIdeal (𝓞 K)⁰ K) := spanSingleton_le_iff_mem.mpr a.1.2
    obtain ⟨J, hj⟩ := le_one_iff_exists_coeIdeal.mp (calc
      S * (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ≤ I * (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ :=
        mul_le_mul_left hsI _
      _ = 1 := mul_inv_cancel₀ I.ne_zero)
    have hJ : J ≠ ⊥ := by
      intro h
      rw [h, coeIdeal_bot] at hj
      exact mul_ne_zero hs (inv_ne_zero I.ne_zero) hj.symm
    have hprod : (J : FractionalIdeal (𝓞 K)⁰ K) * I = S := by
      rw [hj, mul_assoc, inv_mul_cancel₀ I.ne_zero, mul_one]
    let J' : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩
    have hclass : ClassGroup.mk0 J' = InverseClass K I := by
      apply eq_inv_of_mul_eq_one_left
      rw [← ClassGroup.mk_mk0 K, ← map_mul, ClassGroup.mk_eq_one_iff]
      change Submodule.IsPrincipal (((J : FractionalIdeal (𝓞 K)⁰ K) * I : FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K)
      rw [hprod, coe_spanSingleton]
      exact ⟨⟨_, rfl⟩⟩
    let J'' : ClassIdeals K (InverseClass K I) := ⟨J', hclass⟩
    have hu : spanSingleton (𝓞 K)⁰ (idealGenerator K I J'') = S :=
      (idealGenerator_spec K I J'').trans hprod
    obtain ⟨u, hu⟩ := spanSingleton_eq_spanSingleton.mp hu
    exact ⟨⟨J'', u⟩, Subtype.ext (Subtype.ext hu)⟩

end

end OMAPoisson


namespace OMAPoisson

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped Classical ENNReal

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private def unitLog : Additive (𝓞 K)ˣ →+ unitLattice K :=
  (logEmbedding K).codRestrict (unitLattice K).toAddSubgroup fun v =>
    ⟨v, Submodule.mem_top, rfl⟩

private theorem unitLog_surjective : Function.Surjective (unitLog K) := by
  rintro ⟨l, ⟨v, _, rfl⟩⟩
  exact ⟨v, rfl⟩

private theorem unitLog_ker : (unitLog K).ker = (torsion K).toAddSubgroup := by
  rw [← logEmbedding_ker]
  ext v
  change unitLog K v = 0 ↔ logEmbedding K v = 0
  exact Subtype.ext_iff

private theorem tsum_unitLog (g : unitLattice K → ℝ≥0∞) :
    (∑' v : (𝓞 K)ˣ, g (unitLog K (Additive.ofMul v))) =
      torsionOrder K * ∑' l : unitLattice K, g l := by
  let e : Additive (𝓞 K)ˣ ≃ (𝓞 K)ˣ := Additive.toMul
  rw [← e.tsum_eq]
  let D := Equiv.sigmaFiberEquiv (unitLog K)
  have h (l : unitLattice K) : (∑' v : {v // unitLog K v = l}, g l) =
      torsionOrder K * g l := by
    let T : {v // unitLog K v = l} ≃ (torsion K).toAddSubgroup :=
      (AddMonoidHom.fiberEquivKerOfSurjective (unitLog_surjective K) l).trans
        (Equiv.setCongr (by rw [unitLog_ker]))
    let T' : (torsion K).toAddSubgroup ≃ torsion K :=
      ⟨fun v => ⟨v.1.toMul, v.2⟩, fun v => ⟨Additive.ofMul v.1, v.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    let _ := Fintype.ofFinite (torsion K)
    rw [← (T.trans T').symm.tsum_eq (fun _ => g l), tsum_fintype, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, torsionOrder, Nat.card_eq_fintype_card]
  change (∑' v : Additive (𝓞 K)ˣ, g (unitLog K v)) = _
  rw [← D.tsum_eq]
  calc
    _ = ∑' p : Σ l : unitLattice K, {v // unitLog K v = l}, g p.1 :=
      tsum_congr fun p => congrArg g p.2.2
    _ = _ := by
      rw [ENNReal.tsum_sigma (fun l (_ : {v // unitLog K v = l}) => g l),
        ← ENNReal.tsum_mul_left]
      exact tsum_congr h

theorem lintegral_unit_translates {F : Set (logSpace K)}
    (hF : IsAddFundamentalDomain (unitLattice K) F volume) (g : logSpace K → ℝ≥0∞) :
    (∑' v : (𝓞 K)ˣ, ∫⁻ u in F, g (u + logEmbedding K (Additive.ofMul v))) =
      torsionOrder K * ∫⁻ u, g u := by
  have h := tsum_unitLog K (fun l => ∫⁻ u in F, g (u + l))
  have : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    ⟨fun l _ hs => (measurePreserving_add_left (volume : Measure (logSpace K))
      (l : logSpace K)).measure_preimage hs.nullMeasurableSet⟩
  change (∑' v : (𝓞 K)ˣ, ∫⁻ u in F, g (u + ((unitLog K (Additive.ofMul v)) :
    logSpace K))) = _
  rw [h]
  congr 1
  have h' := (hF.lintegral_eq_tsum'' g).symm
  change (∑' l : unitLattice K, ∫⁻ u in F, g ((l : logSpace K) + u)) = _ at h'
  simpa only [add_comm] using h'

theorem lintegral_reflected_unit_translates {F : Set (logSpace K)}
    (hF : IsAddFundamentalDomain (unitLattice K) F volume) (g : logSpace K → ℝ≥0∞)
    (hg : Measurable g) :
    (∑' v : (𝓞 K)ˣ, ∫⁻ u in F, g (-u + logEmbedding K (Additive.ofMul v))) =
      torsionOrder K * ∫⁻ u, g u := by
  rw [← (Equiv.inv ((𝓞 K)ˣ)).tsum_eq]
  simp_rw [Equiv.inv_apply, ofMul_inv, map_neg, ← neg_add]
  change (∑' v : (𝓞 K)ˣ, ∫⁻ u in F, (fun z : logSpace K => g (-z))
    (u + logEmbedding K (Additive.ofMul v))) = _
  rw [lintegral_unit_translates K hF (fun z : logSpace K => g (-z))]
  exact congrArg (fun a : ℝ≥0∞ => (torsionOrder K : ℝ≥0∞) * a)
    ((Measure.measurePreserving_neg volume).lintegral_comp hg)

end

end OMAPoisson

namespace OMAPoisson

open OMA.S_mo_314747 NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped Classical ENNReal Real nonZeroDivisors

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private def placePower (a : K) (w : InfinitePlace K) : ℝ := w a ^ mult w

private def placeQuadratic {K : Type*} [Field K] (w : InfinitePlace K) (y : ℝ) : ℝ :=
  if IsReal w then y ^ 2 else 2 * y

omit [NumberField K] in
private theorem localKernel_eq (w : InfinitePlace K) (y : ℝ) :
    localKernel w y = 2 * Real.exp (-Real.pi * placeQuadratic w y) := by
  by_cases h : IsReal w <;> simp [localKernel, placeQuadratic, realKernel, complexKernel, h]
  ring

private theorem sum_placeQuadratic (s : InfinitePlace K → ℝ) (a : K) :
    ∑ w, placeQuadratic w (s w * placePower K a w) =
      normSqArch K s (mixedEmbedding K a) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := IsReal)]
  unfold normSqArch
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hw := normAtPlace_apply_of_isReal w.2 (mixedEmbedding K a)
    rw [normAtPlace_apply] at hw
    simp only [placeQuadratic, w.2, if_true, placePower, mult_isReal, pow_one, hw,
      mul_pow, sq_abs, Real.norm_eq_abs]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight
      (fun _ => not_isReal_iff_isComplex)) _ _ fun w => ?_
    have hwc := not_isReal_iff_isComplex.mp w.2
    have hw := normAtPlace_apply_of_isComplex hwc (mixedEmbedding K a)
    rw [normAtPlace_apply] at hw
    simp [placeQuadratic, w.2, placePower, hwc.mult_eq_two, hw, mul_assoc]

private theorem prod_localKernel (s : InfinitePlace K → ℝ) (hs : ∀ w, 0 < s w) (a : K) :
    ∏ w, localKernel w (s w * placePower K a w) =
      (2 : ℝ) ^ Fintype.card (InfinitePlace K) * archGauss K s hs a := by
  simp_rw [localKernel_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Finset.mul_sum, sum_placeQuadratic, archGauss, normSq_scaleEuclidean]

private theorem archGaussLog_eq_integral (I : FractionalUnit K)
    {x : ℝ} (hx : 0 < x) (a : K) (ha : a ≠ 0) :
    (2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) *
      (∫⁻ u : logSpace K, ENNReal.ofReal (archGauss K (thetaWeight K I x u)
        (thetaWeight_pos K I x u) a)) =
      ENNReal.ofReal (archKernel K ((x / idealVolume K I) * |(Algebra.norm ℚ a : ℝ)|)) := by
  let t := Real.log (x / idealVolume K I)
  let b := fun w => Real.log (placePower K a w)
  let T := t + ∑ w, b w
  let d : logSpace K := fun w => b w
  have hp (w : InfinitePlace K) : 0 < placePower K a w :=
    pow_pos (InfinitePlace.pos_iff.mpr ha) _
  have hT : Real.exp T = (x / idealVolume K I) * |(Algebra.norm ℚ a : ℝ)| := by
    change Real.exp (t + ∑ w, b w) = _
    rw [Real.exp_add, Real.exp_log (div_pos hx (idealVolume_pos K I)), Real.exp_sum]
    congr 1
    simp_rw [b, Real.exp_log (hp _), placePower, prod_eq_abs_norm, Rat.cast_abs]
  have hcoord (u : logSpace K) (w : InfinitePlace K) :
      logChartCoord K T (u + d) w = logChartCoord K t u w + b w := by
    by_cases h : w = w₀
    · subst w
      have hsum := Fintype.sum_eq_add_sum_subtype_ne b (w₀ : InfinitePlace K)
      simp only [logChartCoord, ↓reduceDIte, T, Pi.add_apply, Finset.sum_add_distrib, hsum, d]
      ring
    · simp [logChartCoord, h, d]
  let f := fun (w : InfinitePlace K) v => ENNReal.ofReal (localKernel w (Real.exp v))
  have hm : Measurable (fiberIntegrand f w₀ T) :=
    measurable_fiberIntegrand f (fun w => ((good_localKernel w).1.comp Real.measurable_exp).ennreal_ofReal)
      w₀ T
  rw [← hT, archKernel_eq_fiber K T, ← (measurePreserving_add_right (volume : Measure (logSpace K)) d).lintegral_comp hm]
  have he (u : logSpace K) :
      fiberIntegrand f w₀ T (u + d) =
        (2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) *
          ENNReal.ofReal (archGauss K (thetaWeight K I x u) (thetaWeight_pos K I x u) a) := by
    have hz (w : InfinitePlace K) :
        Real.exp (logChartCoord K T (u + d) w) = thetaWeight K I x u w * placePower K a w := by
      rw [hcoord, Real.exp_add, Real.exp_log (hp w)]
      rfl
    have hre : fiberIntegrand f w₀ T (u + d) =
        ∏ w, ENNReal.ofReal (localKernel w (Real.exp (logChartCoord K T (u + d) w))) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ w₀, mul_comm]
      unfold fiberIntegrand
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by simp [f, logChartCoord, i.2]
      · simp [f, logChartCoord]
    rw [hre]
    simp_rw [hz]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun w _ => (good_localKernel w).2.1 _
      (mul_pos (thetaWeight_pos K I x u w) (hp w))), prod_localKernel K _ (thetaWeight_pos K I x u),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  change _ = ∫⁻ u : logSpace K, fiberIntegrand f w₀ T (u + d)
  simp_rw [he]
  exact (lintegral_const_mul' _ _ (by simp)).symm

private theorem archGauss_unit (I : FractionalUnit K) (x : ℝ) (u : logSpace K)
    (a : K) (v : (𝓞 K)ˣ) :
    archGauss K (thetaWeight K I x u) (thetaWeight_pos K I x u) ((v : 𝓞 K) • a) =
      archGauss K (thetaWeight K I x (u + logEmbedding K (Additive.ofMul v)))
        (thetaWeight_pos K I x _) a := by
  simp only [archGauss, normSq_scaleEuclidean, ← sum_placeQuadratic]
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [thetaWeight_unit, placePower, placePower, Algebra.smul_def, map_mul, mul_pow, mul_assoc]

private theorem measurable_archGauss (I : FractionalUnit K) (x : ℝ) (a : K) :
    Measurable (fun u : logSpace K => ENNReal.ofReal
      (archGauss K (thetaWeight K I x u) (thetaWeight_pos K I x u) a)) := by
  have hw (w : InfinitePlace K) : Measurable (fun u : logSpace K => thetaWeight K I x u w) := by
    by_cases h : w = w₀ <;> simp only [thetaWeight, logChartCoord, h, dite_true, dite_false] <;> fun_prop
  simp only [archGauss, normSq_scaleEuclidean, normSqArch]
  fun_prop (disch := exact hw _)

end

end OMAPoisson

namespace OMAPoisson

open OMA.S_mo_314747 NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped Classical ENNReal Real nonZeroDivisors

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private def thetaTerm (I : FractionalUnit K) (x : ℝ) (u : logSpace K) (a : K) : ℝ≥0∞ :=
  ENNReal.ofReal (archGauss K (thetaWeight K I x u) (thetaWeight_pos K I x u) a)

private def thetaE (I : FractionalUnit K) (x : ℝ) (u : logSpace K) : ℝ≥0∞ :=
  ∑' a : (I : FractionalIdeal (𝓞 K)⁰ K), thetaTerm K I x u a

private theorem thetaE_eq (I : FractionalUnit K) (x : ℝ) (u : logSpace K) :
    thetaE K I x u = ENNReal.ofReal (archTheta K I x u) := by
  let L := archLattice K I (thetaWeight K I x u) (thetaWeight_pos K I x u)
  let e : (I : FractionalIdeal (𝓞 K)⁰ K) ≃ L :=
    (idealLatticeEquiv K I).trans (ZLattice.comap_equiv ℝ (mixedEmbedding.idealLattice K I)
      (scaleEuclidean K (thetaWeight K I x u) (thetaWeight_pos K I x u)).symm.toLinearEquiv).toEquiv
  have hs : Summable fun a : L => gaussianSchwartz (mixedEmbedding.euclidean.mixedSpace K) a := by
    simpa only [zero_add] using
      (summable_norm_comp_add L (gaussianSchwartz (mixedEmbedding.euclidean.mixedSpace K)) 0).of_norm
  have h := Complex.reCLM.summable (e.summable_iff.mpr hs)
  unfold thetaE thetaTerm archTheta
  symm
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) h

private theorem tsum_eq_add_complement {A : Type*} (f : A → ℝ≥0∞) (a : A) :
    (∑' b, f b) = f a + ∑' b : {b // b ≠ a}, f b := by
  rw [ENNReal.tsum_eq_add_tsum_ite (f := f) a]
  congr 1
  calc
    (∑' b : A, if b = a then 0 else f b) =
        ∑' b : A, ({b : A | b ≠ a} : Set A).indicator f b :=
      tsum_congr fun b => by
        by_cases h : b = a <;> simp [Set.indicator, h]
    _ = _ := (tsum_subtype {b : A | b ≠ a} f).symm

private theorem thetaE_split (I : FractionalUnit K) (x : ℝ) (u : logSpace K) :
    thetaE K I x u = 1 + ∑' a : NonzeroElements K I, thetaTerm K I x u a.1 := by
  let A := {a : K // a ∈ (I : FractionalIdeal (𝓞 K)⁰ K)}
  let b : A := ⟨0, (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.zero_mem⟩
  let f : A → ℝ≥0∞ := fun a => thetaTerm K I x u a.1
  let e : {a : A // a ≠ b} ≃ NonzeroElements K I := Equiv.subtypeEquivRight fun a =>
    not_congr (show a = b ↔ a.1 = 0 from
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
  have hz : f b = 1 := by
    change thetaTerm K I x u 0 = 1
    simp [thetaTerm, archGauss]
  calc
    thetaE K I x u = f b + ∑' a : {a // a ≠ b}, f a.1 := tsum_eq_add_complement f b
    _ = _ := by
      rw [hz]
      exact congrArg (fun v : ℝ≥0∞ => 1 + v) (e.tsum_eq
        (fun a : NonzeroElements K I => f a.1))

private def idealIndexEquiv :
    (Ideal (𝓞 K))⁰ ≃ {J : Ideal (𝓞 K) // J ≠ ⊥} :=
  Equiv.subtypeEquivRight fun _ => mem_nonZeroDivisors_iff_ne_zero

private def classTheta (C : ClassGroup (𝓞 K)) (x : ℝ) : ℝ :=
  ∑' J : ClassIdeals K C, idealTerm K x (idealIndexEquiv K J.1)

private theorem idealTerm_nonneg (x : ℝ) (hx : 0 < x)
    (J : {J : Ideal (𝓞 K) // J ≠ ⊥}) : 0 ≤ idealTerm K x J := by
  unfold idealTerm archKernel
  apply convolve_nonneg
  · intro f hf t _
    rcases List.mem_append.mp hf with hf | hf
    · rw [(List.mem_replicate.mp hf).2]
      unfold realKernel
      positivity
    · rw [(List.mem_replicate.mp hf).2]
      unfold complexKernel
      positivity
  · change 0 < (Ideal.absNorm J.1 : ℝ) * x / discrRoot K
    exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp J.2))) hx) (discrRoot_pos K)

private theorem classTheta_nonneg (C : ClassGroup (𝓞 K)) (x : ℝ) (hx : 0 < x) :
    0 ≤ classTheta K C x := tsum_nonneg fun _ => idealTerm_nonneg K x hx _

private theorem ofReal_classTheta (C : ClassGroup (𝓞 K)) (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal (classTheta K C x) =
      ∑' J : ClassIdeals K C, ENNReal.ofReal (idealTerm K x (idealIndexEquiv K J.1)) :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => idealTerm_nonneg K x hx _)
    ((idealTerm_summable K x hx).comp_injective ((idealIndexEquiv K).injective.comp Subtype.val_injective))

private theorem sum_classTheta (x : ℝ) (hx : 0 < x) :
    ∑ C, classTheta K C x = idealTheta K x := by
  let f : (Ideal (𝓞 K))⁰ → ℝ≥0∞ := fun J =>
    ENNReal.ofReal (idealTerm K x (idealIndexEquiv K J))
  let e : (Σ C : ClassGroup (𝓞 K), ClassIdeals K C) ≃ (Ideal (𝓞 K))⁰ :=
    Equiv.sigmaFiberEquiv ClassGroup.mk0
  have hl : 0 ≤ (∑ C, classTheta K C x) := Finset.sum_nonneg fun C _ => classTheta_nonneg K C x hx
  have hr : 0 ≤ idealTheta K x := tsum_nonneg (idealTerm_nonneg K x hx)
  apply (ENNReal.ofReal_eq_ofReal_iff hl hr).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun C _ => classTheta_nonneg K C x hx),
    show ENNReal.ofReal (idealTheta K x) = ∑' J, ENNReal.ofReal (idealTerm K x J) from
      ENNReal.ofReal_tsum_of_nonneg (idealTerm_nonneg K x hx) (idealTerm_summable K x hx)]
  simp_rw [ofReal_classTheta K _ x hx]
  calc
    _ = ∑' C : ClassGroup (𝓞 K), ∑' J : ClassIdeals K C, f J.1 := (tsum_fintype _).symm
    _ = ∑' J : Σ C : ClassGroup (𝓞 K), ClassIdeals K C, f (e J) :=
      (ENNReal.tsum_sigma (fun C (J : ClassIdeals K C) => f J.1)).symm
    _ = ∑' J : (Ideal (𝓞 K))⁰, f J := e.tsum_eq f
    _ = _ := (idealIndexEquiv K).tsum_eq
      (fun J : {J : Ideal (𝓞 K) // J ≠ ⊥} => ENNReal.ofReal (idealTerm K x J))

private theorem norm_idealGenerator (I : FractionalUnit K) (J : ClassIdeals K (InverseClass K I)) :
    |(Algebra.norm ℚ (idealGenerator K I J) : ℝ)| =
      Ideal.absNorm J.1.1 * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have h := congrArg (FractionalIdeal.absNorm (R := 𝓞 K) (K := K)) (idealGenerator_spec K I J)
  have h' := congrArg (fun r : ℚ => (r : ℝ)) h
  simpa only [FractionalIdeal.absNorm_span_singleton, map_mul, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_abs, Rat.cast_mul, Rat.cast_natCast] using h'

private theorem lintegral_generator (I : FractionalUnit K) {x : ℝ} (hx : 0 < x)
    (J : ClassIdeals K (InverseClass K I)) :
    (2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) *
      (∫⁻ u, thetaTerm K I x u (idealGenerator K I J)) =
      ENNReal.ofReal (idealTerm K x (idealIndexEquiv K J.1)) := by
  simp only [thetaTerm]
  rw [archGaussLog_eq_integral K I hx _ (idealGenerator_ne_zero K I J),
    norm_idealGenerator]
  unfold idealTerm
  congr 2
  change x / idealVolume K I *
    ((Ideal.absNorm J.1.1 : ℝ) * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) =
    (Ideal.absNorm J.1.1 : ℝ) * x / discrRoot K
  have hd := (discrRoot_pos K).ne'
  have hI : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (mt FractionalIdeal.absNorm_eq_zero_iff.mp I.ne_zero)
  unfold idealVolume
  field_simp

set_option maxHeartbeats 600000 in
private theorem average_thetaE (I : FractionalUnit K) {x : ℝ} (hx : 0 < x)
    {F : Set (logSpace K)} (hF : IsAddFundamentalDomain (unitLattice K) F volume)
    (hFin : volume F ≠ ⊤) (flip : Bool) :
    (2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) *
      (∫⁻ u in F, thetaE K I x (if flip then -u else u)) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (InfinitePlace K) * regulator K +
        torsionOrder K * classTheta K (InverseClass K I) x) := by
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K)
  let P : ℝ≥0∞ := 2 ^ Fintype.card (InfinitePlace K)
  let W := fun u : logSpace K => if flip then -u else u
  have hW : Measurable W := by cases flip <;> first | exact measurable_neg | exact measurable_id
  let f : NonzeroElements K I → logSpace K → ℝ≥0∞ :=
    fun a u => thetaTerm K I x (W u) a.1
  have hmf (a : NonzeroElements K I) : Measurable (f a) := by
    change Measurable ((fun z : logSpace K => thetaTerm K I x z a.1) ∘ W)
    exact (measurable_archGauss K I x (a.1 : K)).comp hW
  have hvol : volume F = ENNReal.ofReal (regulator K) := by
    rw [regulator, ZLattice.covolume_eq_measure_fundamentalDomain _ _ hF, measureReal_def,
      ENNReal.ofReal_toReal hFin]
  have hθ (u : logSpace K) : thetaE K I x (W u) = 1 + ∑' a, f a u :=
    thetaE_split K I x (W u)
  have hL : (∫⁻ u in F, thetaE K I x (W u)) =
      ENNReal.ofReal (regulator K) + ∑' a : NonzeroElements K I, ∫⁻ u in F, f a u := by
    simp_rw [hθ]
    rw [lintegral_add_left measurable_const, lintegral_one,
      lintegral_tsum (f := f) (fun a => (hmf a).aemeasurable), Measure.restrict_apply_univ, hvol]
  let C := InverseClass K I
  let Q : ClassIdeals K C → ℝ≥0∞ := fun J => ENNReal.ofReal
    (idealTerm K x (idealIndexEquiv K J.1))
  have hR : ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (InfinitePlace K) * regulator K +
      torsionOrder K * classTheta K C x) = P * ENNReal.ofReal (regulator K) +
      (torsionOrder K : ℝ≥0∞) * ∑' J : ClassIdeals K C, Q J := by
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (regulator_pos K).le)
      (mul_nonneg (Nat.cast_nonneg _) (classTheta_nonneg K C x hx)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ofReal_classTheta K C x hx]
  change P * (∫⁻ u in F, thetaE K I x (W u)) =
    ENNReal.ofReal ((2 : ℝ) ^ Fintype.card (InfinitePlace K) * regulator K +
      torsionOrder K * classTheta K C x)
  rw [hL, hR, mul_add]
  apply congrArg (fun y : ℝ≥0∞ => P * ENNReal.ofReal (regulator K) + y)
  let g : NonzeroElements K I → ℝ≥0∞ := fun a => ∫⁻ u in F, f a u
  let E := idealOrbitEquiv K I
  have hE : (∑' a, g a) = ∑' J : ClassIdeals K C, ∑' v : (𝓞 K)ˣ, g (E (J,v)) :=
    (E.tsum_eq g).symm.trans (ENNReal.tsum_prod (f := fun J v => g (E (J,v))))
  change P * (∑' a, g a) = _
  rw [hE, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun J => ?_
  change P * (∑' v : (𝓞 K)ˣ, ∫⁻ u in F, thetaTerm K I x (W u) ((idealOrbitEquiv K I (J, v)).1 : K)) = _
  have hl (v : (𝓞 K)ˣ) (u : logSpace K) :
      thetaTerm K I x (W u) ((idealOrbitEquiv K I (J, v)).1 : K) =
        thetaTerm K I x (W u + logEmbedding K (Additive.ofMul v))
          (idealGenerator K I J) := by
    unfold thetaTerm
    exact congrArg ENNReal.ofReal (archGauss_unit K I x (W u) (idealGenerator K I J) v)
  simp_rw [hl]
  have hU : (∑' v : (𝓞 K)ˣ, ∫⁻ u in F, thetaTerm K I x (W u +
      logEmbedding K (Additive.ofMul v)) (idealGenerator K I J)) =
      torsionOrder K * ∫⁻ u, thetaTerm K I x u (idealGenerator K I J) := by
    cases flip with
    | false =>
      exact lintegral_unit_translates K hF (fun u : logSpace K =>
        thetaTerm K I x u (idealGenerator K I J))
    | true =>
      exact lintegral_reflected_unit_translates K hF (fun u : logSpace K =>
        thetaTerm K I x u (idealGenerator K I J))
        (measurable_archGauss K I x (idealGenerator K I J))
  rw [hU, mul_left_comm P, lintegral_generator K I hx]

private theorem class_reciprocal (I : FractionalUnit K) {x : ℝ} (hx : 0 < x)
    {F : Set (logSpace K)} (hF : IsAddFundamentalDomain (unitLattice K) F volume)
    (hFin : volume F ≠ ⊤) :
    (2 : ℝ) ^ Fintype.card (InfinitePlace K) * regulator K +
      torsionOrder K * classTheta K (InverseClass K I) x =
    x⁻¹ * ((2 : ℝ) ^ Fintype.card (InfinitePlace K) * regulator K +
      torsionOrder K * classTheta K (InverseClass K (traceDualIdeal K I)) x⁻¹) := by
  have ht (u : logSpace K) :
      thetaE K I x u = ENNReal.ofReal x⁻¹ * thetaE K (traceDualIdeal K I) x⁻¹ (-u) := by
    rw [thetaE_eq, thetaE_eq, archTheta_reciprocal K I hx,
      ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
  have h := average_thetaE K I hx hF hFin false
  change _ * (∫⁻ u in F, thetaE K I x u) = _ at h
  simp_rw [ht] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm,
    show (∫⁻ u in F, thetaE K (traceDualIdeal K I) x⁻¹ (-u)) =
      ∫⁻ u in F, thetaE K (traceDualIdeal K I) x⁻¹ (if true then -u else u) by rfl,
    average_thetaE K _ (inv_pos.mpr hx) hF hFin true,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg (mul_nonneg (by positivity) (regulator_pos K).le) (mul_nonneg (Nat.cast_nonneg _) (classTheta_nonneg K _ _ hx)))
    (mul_nonneg (inv_nonneg.mpr hx.le) (add_nonneg (mul_nonneg (by positivity) (regulator_pos K).le)
      (mul_nonneg (Nat.cast_nonneg _) (classTheta_nonneg K _ _ (inv_pos.mpr hx)))))).mp h.symm

private theorem inverseClass_dual (I : FractionalUnit K) :
    InverseClass K (traceDualIdeal K I) =
      InverseClass K (traceDualIdeal K 1) * (InverseClass K I)⁻¹ := by
  have h : traceDualIdeal K I = traceDualIdeal K 1 * I⁻¹ := by
    apply Units.ext
    rw [traceDualIdeal_eq, Units.val_mul, traceDualIdeal_eq, Units.val_one, one_mul,
      Units.val_inv_eq_inv_val, mul_inv, mul_comm]
  simp [InverseClass, h, mul_comm]

end

end OMAPoisson

open OMAPoisson OMA.S_mo_314747 NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem MeasureTheory Module
open scoped Classical ENNReal nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_314747.main := by
  intro K _ _ x hx
  refine ⟨idealTerm_summable K x hx, ?_⟩
  let b := basisUnitLattice K
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain (unitLattice K) F volume := by
    have h := ZSpan.isAddFundamentalDomain (b.ofZLatticeBasis ℝ) (volume : Measure (logSpace K))
    rwa [b.ofZLatticeBasis_span ℝ] at h
  have hFin : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  let pick : ClassGroup (𝓞 K) → FractionalUnit K := fun C =>
    FractionalIdeal.mk0 K ((ClassGroup.mk0_surjective (R := 𝓞 K)) C⁻¹).choose
  have hpick (C : ClassGroup (𝓞 K)) : InverseClass K (pick C) = C := by
    simp only [InverseClass, pick, ClassGroup.mk_mk0,
      ((ClassGroup.mk0_surjective (R := 𝓞 K)) C⁻¹).choose_spec, inv_inv]
  let e : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
    (Equiv.inv _).trans (Equiv.mulLeft (InverseClass K (traceDualIdeal K 1)))
  have he (C : ClassGroup (𝓞 K)) : InverseClass K (traceDualIdeal K (pick C)) = e C := by
    rw [inverseClass_dual, hpick]
    rfl
  let A : ℝ := (2 : ℝ) ^ Fintype.card (InfinitePlace K) * regulator K
  let T : ℝ := torsionOrder K
  have h : (∑ C : ClassGroup (𝓞 K), (A + T * classTheta K C x)) =
      (∑ C : ClassGroup (𝓞 K), (x⁻¹ * (A + T * classTheta K (e C) x⁻¹))) := by
    refine Finset.sum_congr rfl fun C _ => ?_
    simpa only [hpick, he] using class_reciprocal K (pick C) hx hF hFin
  have hs : (∑ C, classTheta K (e C) x⁻¹) = idealTheta K x⁻¹ :=
    ((Fintype.sum_equiv e _ (fun C => classTheta K C x⁻¹) (fun _ => rfl))).trans
      (sum_classTheta K x⁻¹ (inv_pos.mpr hx))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simp_rw [← Finset.mul_sum (a := T)] at h
  rw [sum_classTheta K x hx, hs, Finset.sum_const, Finset.card_univ,
    ← classNumber, nsmul_eq_mul] at h
  have ht : T ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hb : completedResidue K = A * classNumber K / T := by
    rw [completedResidue_eq, ← card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [hb]
  apply mul_right_cancel₀ ht
  rw [add_mul, mul_assoc (x⁻¹), mul_right_comm (A * classNumber K / T),
    div_mul_cancel₀ _ ht]
  linear_combination h
