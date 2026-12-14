import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R3
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Real.Basic
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Uniform
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.UniformSpace.OfCompactT2

/-! The p-adic Littlewood exceptional set has Hausdorff dimension zero. -/

/- BugeaudCommutingMeasures -/
section

/- Compact averaging for two commuting maps, as in the invariant-measure
step of Einsiedler and Kleinbock's p-adic Littlewood argument. -/

namespace Bugeaud

open Filter Finset Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

variable {X : Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

noncomputable def orbitMeasure (f : C(X,X)) (ν : ProbabilityMeasure X) (k : ℕ) :
    ProbabilityMeasure X :=
  ν.map (f.continuous.iterate k).measurable.aemeasurable

/-- Average the first `n+1` push-forwards of a probability measure. -/
noncomputable def orbitCesaro (f : C(X,X)) (ν : ProbabilityMeasure X) (n : ℕ) :
    ProbabilityMeasure X :=
  ⟨((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ range (n+1), (orbitMeasure f ν k : Measure X),
    ⟨by
      rw [Measure.smul_apply,Measure.finsetSum_apply]
      simp only [measure_univ, sum_const, card_range, nsmul_eq_mul,smul_eq_mul,mul_one]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩⟩

private theorem orbitMeasure_map_eq_succ (f : C(X,X)) (ν : ProbabilityMeasure X) (k : ℕ) :
    (orbitMeasure f ν k : Measure X).map f = (orbitMeasure f ν (k+1) : Measure X) := by
  change ((ν : Measure X).map (f : X → X)^[k]).map f =
    (ν : Measure X).map (f : X → X)^[k+1]
  rw [Measure.map_map f.continuous.measurable (f.continuous.iterate k).measurable]
  congr 1
  funext x
  exact (iterate_succ_apply' (f : X → X) k x).symm

private theorem map_orbitCesaro_eq (g f : C(X,X)) (ν : ProbabilityMeasure X) (n : ℕ) :
    (orbitCesaro f ν n : Measure X).map g =
      ((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ range (n+1), (orbitMeasure f ν k : Measure X).map g := by
  change ((((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ range (n+1),
    (orbitMeasure f ν k : Measure X)) : Measure X).map g = _
  rw [Measure.map_smul,Measure.map_finset_sum]
  exact g.continuous.measurable.aemeasurable

private theorem orbitCesaro_fixed_of_commute (g f : C(X,X)) (ν : ProbabilityMeasure X)
    (hgf : Function.Commute (g : X → X) (f : X → X))
    (hν : ν.map g.continuous.measurable.aemeasurable = ν) (n : ℕ) :
    (orbitCesaro f ν n).map g.continuous.measurable.aemeasurable = orbitCesaro f ν n := by
  apply Subtype.ext
  change (orbitCesaro f ν n : Measure X).map g = _
  have νg : (ν : Measure X).map g = (ν : Measure X) := congrArg Subtype.val hν
  have he (k : ℕ) : (orbitMeasure f ν k : Measure X).map g = (orbitMeasure f ν k : Measure X) := by
    change ((ν : Measure X).map (f : X → X)^[k]).map g =
      (ν : Measure X).map (f : X → X)^[k]
    rw [Measure.map_map g.continuous.measurable (f.continuous.iterate k).measurable,
      show (g : X → X) ∘ (f : X → X)^[k] = (f : X → X)^[k] ∘ g from
        funext (hgf.iterate_right k),
      ← Measure.map_map (f.continuous.iterate k).measurable g.continuous.measurable,νg]
  simp only [map_orbitCesaro_eq,he]
  rfl

private theorem orbitCesaro_integral_difference (f : C(X,X)) (ν : ProbabilityMeasure X)
    (u : X →ᵇ ℝ) (n : ℕ) :
    (∫ x, u x ∂((orbitCesaro f ν n).map f.continuous.measurable.aemeasurable : Measure X)) -
      (∫ x, u x ∂(orbitCesaro f ν n : Measure X)) =
      ((n+1 : ℕ) : ℝ)⁻¹ *
        ((∫ x, u x ∂(orbitMeasure f ν (n+1) : Measure X)) -
          (∫ x, u x ∂(orbitMeasure f ν 0 : Measure X))) := by
  have hu (k : ℕ) : Integrable u (orbitMeasure f ν k : Measure X) :=
    Integrable.of_bound u.continuous.aestronglyMeasurable ‖u‖
      (Eventually.of_forall u.norm_coe_le_norm)
  change (∫ x, u x ∂(orbitCesaro f ν n : Measure X).map f) -
    (∫ x, u x ∂(orbitCesaro f ν n : Measure X)) = _
  rw [map_orbitCesaro_eq]
  simp_rw [orbitMeasure_map_eq_succ]
  change (∫ x, u x ∂((n+1 : ℕ) : ℝ≥0∞)⁻¹ •
      (∑ k ∈ range (n+1), (orbitMeasure f ν (k+1) : Measure X))) -
    (∫ x, u x ∂((n+1 : ℕ) : ℝ≥0∞)⁻¹ •
      (∑ k ∈ range (n+1), (orbitMeasure f ν k : Measure X))) = _
  simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_finsetSum_measure (fun k _ => hu (k+1)),
    integral_finsetSum_measure (fun k _ => hu k),← mul_sub]
  congr 1
  let A (k : ℕ) := ∫ x, u x ∂(orbitMeasure f ν k : Measure X)
  change (∑ k ∈ range (n+1), A (k+1)) - (∑ k ∈ range (n+1), A k) = A (n+1)-A 0
  have hfirst := sum_range_succ' A (n+1)
  have hlast := sum_range_succ A (n+1)
  linarith

/-- Every weak limit along unbounded times of orbit averages is invariant,
including when the starting probability depends on the averaging time. -/
theorem orbitCesaro_limit_map_eq [T2Space X] [HasOuterApproxClosed X]
    (f : C(X,X)) (ν : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    {L : Filter ℕ} [NeBot L] (hL : L ≤ atTop)
    (hlim : Tendsto (fun n => orbitCesaro f (ν n) n) L (𝓝 μ)) :
    μ.map f.continuous.measurable.aemeasurable = μ := by
  let μs (n : ℕ) := orbitCesaro f (ν n) n
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hlim f.continuous
  refine tendsto_nhds_unique hf (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_)
  intro u
  let A (n : ℕ) := ∫ x, u x ∂(μs n : Measure X)
  let B (n : ℕ) := ∫ x, u x ∂((μs n).map f.continuous.measurable.aemeasurable : Measure X)
  have hbound (n k : ℕ) : ‖∫ x, u x ∂(orbitMeasure f (ν n) k : Measure X)‖ ≤ ‖u‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := (orbitMeasure f (ν n) k : Measure X))
      (Eventually.of_forall u.norm_coe_le_norm)
  have hrate : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹)*(2*‖u‖)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply,zero_mul] using (tendsto_inv_atTop_zero.comp hh).mul_const (2*‖u‖)
  have herror : Tendsto (fun n => B n-A n) L (𝓝 0) := by
    refine (squeeze_zero_norm (fun n => ?_) hrate).mono_left hL
    change ‖B n-A n‖ ≤ _
    rw [show B n-A n = _ from orbitCesaro_integral_difference f (ν n) u n,
      norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans ((add_le_add (hbound n (n+1)) (hbound n 0)).trans_eq (by ring)))
      (by positivity)
  have hA : Tendsto A L (𝓝 (∫ x, u x ∂(μ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim u
  have h := herror.add hA
  simpa only [zero_add,A,B,sub_add_cancel] using h

/-- A closed condition satisfied by all the Cesàro averages survives at a
common invariant probability measure. -/
theorem exists_commuting_invariant_probability_of_closed_averages
    [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    (g f : C(X,X)) (ν : ProbabilityMeasure X)
    (hgf : Function.Commute (g : X → X) (f : X → X))
    (hν : ν.map g.continuous.measurable.aemeasurable = ν)
    (K : Set (ProbabilityMeasure X)) (hK : IsClosed K)
    (havg : ∀ n : ℕ, orbitCesaro f ν n ∈ K) :
    ∃ μ ∈ K, μ.map g.continuous.measurable.aemeasurable = μ ∧
      μ.map f.continuous.measurable.aemeasurable = μ := by
  let μs := orbitCesaro f ν
  obtain ⟨μ,hμK,hcluster⟩ := hK.isCompact.exists_mapClusterPt
    (u := μs) (f := atTop) (by
      rw [Filter.le_principal_iff]
      change ∀ᶠ n : ℕ in atTop, μs n ∈ K
      exact Filter.Eventually.of_forall havg)
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  refine ⟨μ,hμK,?_,?_⟩
  · have hg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hlim g.continuous
    have he : (fun n => (μs n).map g.continuous.measurable.aemeasurable) = μs :=
      funext (orbitCesaro_fixed_of_commute g f ν hgf hν)
    rw [he] at hg
    exact tendsto_nhds_unique hg hlim
  · exact orbitCesaro_limit_map_eq f (fun _ => ν) μ hU hlim


/-- A commuting family has a common invariant probability measure in a
nonempty closed set preserved by its Cesàro averages. -/
theorem exists_invariant_probability_of_commuting_family
    [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    {ι : Type*} (f : ι → C(X,X))
    (hf : ∀ i j, Function.Commute (f i : X → X) (f j : X → X))
    (K : Set (ProbabilityMeasure X)) (hK : IsClosed K) (hKne : K.Nonempty)
    (havg : ∀ (i : ι) (ν : ProbabilityMeasure X), ν ∈ K →
      ∀ n : ℕ, orbitCesaro (f i) ν n ∈ K) :
    ∃ μ ∈ K, ∀ i : ι, μ.map (f i).continuous.measurable.aemeasurable = μ := by
  classical
  let fixed (i : ι) : Set (ProbabilityMeasure X) :=
    {μ | μ.map (f i).continuous.measurable.aemeasurable = μ}
  let A (S : Finset ι) := K ∩ ⋂ i, ⋂ _ : i ∈ S, fixed i
  have hclosed (S : Finset ι) : IsClosed (A S) :=
    hK.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (ProbabilityMeasure.continuous_map (f i).continuous) continuous_id)
  have incl (S T : Finset ι) (hST : S ⊆ T) : A T ⊆ A S := by
    intro μ hμ
    refine ⟨hμ.1,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    exact mem_iInter.mp (mem_iInter.mp hμ.2 i) (hST hi)
  have hne (S : Finset ι) : (A S).Nonempty := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨ν,hν⟩ := hKne
      exact ⟨ν,hν,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i T hi hT =>
      obtain ⟨ν,hν⟩ := hT
      have hid : ν.map (ContinuousMap.id X).continuous.measurable.aemeasurable = ν := by
        apply Subtype.ext
        exact Measure.map_id
      have hkeep (n : ℕ) : orbitCesaro (f i) ν n ∈ A T := by
        refine ⟨havg i ν hν.1 n,mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
        exact orbitCesaro_fixed_of_commute (f j) (f i) ν (hf j i)
          (mem_iInter.mp (mem_iInter.mp hν.2 j) hj) n
      obtain ⟨μ,hμ,_,hfix⟩ := exists_commuting_invariant_probability_of_closed_averages
        (ContinuousMap.id X) (f i) ν (fun _ => rfl) hid (A T) (hclosed T) hkeep
      refine ⟨μ,hμ.1,mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · exact hfix
      · exact mem_iInter.mp (mem_iInter.mp hμ.2 j) hjT
  have hdir : Directed (· ⊇ ·) A :=
    fun S T => ⟨S ∪ T,incl S _ Finset.subset_union_left,incl T _ Finset.subset_union_right⟩
  obtain ⟨μ,hμ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hdir hne (fun S => (hclosed S).isCompact) hclosed
  refine ⟨μ,(mem_iInter.mp hμ ∅).1,fun i => ?_⟩
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hμ {i}).2 i) (Finset.mem_singleton_self i)

end Bugeaud

end

/- BugeaudStrongApproximation -/
section

/-
Strong approximation at `p` for `SL₂`, as used in the proof of Mahler's
criterion in Einsiedler and Kleinbock, §2.1.

The diagonal lattice in `SL₂(ℝ) × SL₂(ℚ_p)` is the image of
`SL₂(ℤ[1/p])`. Each left coset has a representative in
`SL₂(ℝ) × SL₂(ℤ_p)`. The real compactness input is separate.
https://doi.org/10.1112/S0010437X07002801
-/

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

namespace BugeaudStrongApproximation

abbrev LocalizedIntegers (p : ℕ) := Localization.Away (p : ℤ)

noncomputable def toPadics (p : ℕ) [hp : Fact p.Prime] :
    LocalizedIntegers p →+* ℚ_[p] :=
  Localization.awayLift (Int.castRingHom ℚ_[p]) (p : ℤ) (by
    apply isUnit_iff_ne_zero.mpr
    simpa using (show (p : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))

noncomputable def toReals (p : ℕ) [hp : Fact p.Prime] :
    LocalizedIntegers p →+* ℝ :=
  Localization.awayLift (Int.castRingHom ℝ) (p : ℤ) (by
    apply isUnit_iff_ne_zero.mpr
    simpa using (show (p : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))

private theorem toPadics_fraction (p : ℕ) [hp : Fact p.Prime] (a : ℤ) (m : ℕ) :
    toPadics p (Localization.mk a ⟨(p : ℤ) ^ m, m, rfl⟩) =
      (a : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹ := by
  have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hunit : (Int.castRingHom ℚ_[p]) (p : ℤ) * (p : ℚ_[p])⁻¹ = 1 := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using mul_inv_cancel₀ hp₀
  simpa only [toPadics, Int.coe_castRingHom, inv_pow] using
    Localization.awayLift_mk (Int.castRingHom ℚ_[p]) (p : ℤ) a ((p : ℚ_[p])⁻¹) hunit m

private theorem toPadics_of_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    toPadics p (algebraMap ℤ (LocalizedIntegers p) a) = (a : ℚ_[p]) := by
  unfold toPadics
  rw [IsLocalization.Away.lift_eq, Int.coe_castRingHom]

private theorem toReals_of_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    toReals p (algebraMap ℤ (LocalizedIntegers p) a) = (a : ℝ) := by
  unfold toReals
  rw [IsLocalization.Away.lift_eq, Int.coe_castRingHom]

/-- A localized integer integral at `p` comes from an integer. -/
theorem localized_integral_iff (p : ℕ) [hp : Fact p.Prime] (z : LocalizedIntegers p) :
    ‖toPadics p z‖ ≤ 1 ↔ ∃ a : ℤ, algebraMap ℤ (LocalizedIntegers p) a = z := by
  constructor
  · intro hz
    obtain ⟨a, y, rfl⟩ :=
      IsLocalization.exists_mk'_eq (S := LocalizedIntegers p) (Submonoid.powers (p : ℤ)) z
    rcases y with ⟨y, m, hm⟩
    subst y
    have hpower : (p : ℚ_[p]) ^ m ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [← Localization.mk_eq_mk'_apply, toPadics_fraction, norm_mul, norm_inv,
      mul_inv_le_iff₀ (norm_pos_iff.mpr hpower), one_mul, norm_pow, Padic.norm_p,
      inv_pow, ← zpow_natCast, ← zpow_neg] at hz
    obtain ⟨b, hb⟩ := (Padic.norm_int_le_pow_iff_dvd a m).mp hz
    refine ⟨b, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
    rw [hb, map_mul, mul_comm]
  · rintro ⟨a, rfl⟩
    rw [toPadics_of_int]
    exact Padic.norm_int_le_one a

/-- The localized determinant-one matrices with integral `p`-adic entries
are exactly the images of the integer determinant-one matrices. -/
theorem localized_integral_sl2_iff (p : ℕ) [Fact p.Prime]
    (γ : SL(2, LocalizedIntegers p)) :
    (∀ i j, ‖(map (toPadics p) γ) i j‖ ≤ 1) ↔
      ∃ g : SL(2, ℤ), map (algebraMap ℤ (LocalizedIntegers p)) g = γ := by
  classical
  let e := algebraMap ℤ (LocalizedIntegers p)
  constructor
  · intro hγ
    have hentry (i j : Fin 2) : ∃ a : ℤ, e a = γ i j :=
      (localized_integral_iff p (γ i j)).1 (hγ i j)
    choose a ha using hentry
    let A : Matrix (Fin 2) (Fin 2) ℤ := a
    have hA : e.mapMatrix A = γ.val := by ext i j; exact ha i j
    have he : Function.Injective e := by
      intro a b h
      apply Int.cast_injective (α := ℝ)
      simpa only [e, toReals_of_int] using congrArg (toReals p) h
    have hdet : A.det = 1 := by
      apply he
      rw [map_one, RingHom.map_det, hA]
      exact γ.prop
    exact ⟨⟨A, hdet⟩, Subtype.ext hA⟩
  · rintro ⟨g, rfl⟩ i j
    change ‖toPadics p (e (g i j))‖ ≤ 1
    rw [toPadics_of_int]
    exact Padic.norm_int_le_one _

/-- Density of the `p`-local integers in `ℚ_p`. -/
theorem denseRange_toPadics (p : ℕ) [hp : Fact p.Prime] : DenseRange (toPadics p) := by
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p
    (show 0 < (‖x‖ + 1)⁻¹ by positivity)
  let power : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpower : power ≠ 0 := pow_ne_zero m hp₀
  have hnorm_pos : 0 < ‖power‖ := norm_pos_iff.mpr hpower
  have hnorm_power : ‖power‖ = (p : ℝ) ^ (-(m : ℤ)) := by
    rw [show power = (p : ℚ_[p]) ^ m from rfl, norm_pow, Padic.norm_p,
      inv_pow, zpow_neg, zpow_natCast]
  have hsmall : ‖x * power‖ ≤ 1 := by
    rw [norm_mul, hnorm_power]
    calc
      _ ≤ ‖x‖ * (‖x‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)
      _ ≤ 1 := (mul_inv_le_iff₀ (by positivity)).2 (by linarith)
  let y : ℤ_[p] := ⟨x * power, hsmall⟩
  obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp (PadicInt.denseRange_intCast y)
    (ε * ‖power‖) (mul_pos hε hnorm_pos)
  have ha' : ‖x * power - (a : ℚ_[p])‖ < ε * ‖power‖ := by
    rw [dist_eq_norm_sub, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast] at ha
    exact ha
  refine ⟨Localization.mk a ⟨(p : ℤ) ^ m, m, rfl⟩, ?_⟩
  rw [toPadics_fraction, dist_eq_norm]
  change ‖x - (a : ℚ_[p]) * power⁻¹‖ < ε
  have hcancel : x - (a : ℚ_[p]) * power⁻¹ =
      (x * power - (a : ℚ_[p])) * power⁻¹ := by
    rw [sub_mul, mul_assoc x, mul_inv_cancel₀ hpower, mul_one]
  rw [hcancel, norm_mul, norm_inv, mul_inv_lt_iff₀ hnorm_pos]
  exact ha'

private theorem map_transvection {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {i j : Fin 2} (h : i ≠ j) (c : R) :
    map f (transvection h c) = transvection h (f c) := by
  apply Subtype.ext
  change f.mapMatrix (1 + Matrix.single i j c) = 1 + Matrix.single i j (f c)
  rw [map_add, map_one]
  congr 1
  ext a b
  by_cases he : i = a ∧ j = b <;> simp [Matrix.single, he]

private theorem continuous_transvection {F : Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] {i j : Fin 2} (h : i ≠ j) :
    Continuous (transvection h : F → SL(2, F)) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  refine continuous_matrix fun a b => ?_
  change Continuous fun c : F => (Matrix.transvection i j c) a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [Matrix.transvection, Matrix.single, ha, hb] <;> fun_prop

/-- Density of the localized determinant-one matrices in `SL₂(ℚ_p)`. -/
theorem denseRange_sl2_toPadics (p : ℕ) [Fact p.Prime] :
    DenseRange (map (n := Fin 2) (toPadics p)) := by
  intro g
  let f := map (n := Fin 2) (toPadics p)
  change g ∈ closure (Set.range f)
  apply Matrix.SL2.transvection_induction (fun g => g ∈ closure (Set.range f)) _ _ g
  · intro i j h c
    apply map_mem_closure (continuous_transvection h) (denseRange_toPadics p c)
    rintro _ ⟨a, rfl⟩
    exact ⟨transvection h a, map_transvection (toPadics p) h a⟩
  · intro A B hA hB
    apply map_mem_closure₂ continuous_mul hA hB
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, map_mul f a b⟩

private theorem lift_integral_sl2 (p : ℕ) [Fact p.Prime] (g : SL(2, ℚ_[p]))
    (hg : ∀ i j, ‖g i j‖ ≤ 1) :
    ∃ k : SL(2, ℤ_[p]), map PadicInt.Coe.ringHom k = g := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j => ⟨g i j, hg i j⟩
  have hA : PadicInt.Coe.ringHom.mapMatrix A = g.val := by ext i j; rfl
  have hdet : A.det = 1 := by
    apply Subtype.coe_injective (p := (PadicInt.subring p).carrier)
    change (PadicInt.Coe.ringHom) A.det = (PadicInt.Coe.ringHom) 1
    rw [map_one, RingHom.map_det, hA]
    exact g.prop
  exact ⟨⟨A, hdet⟩, Subtype.ext hA⟩

/-- The `p`-adic factor decomposes into an integral matrix and a localized matrix. -/
theorem factor_sl2_padic (p : ℕ) [Fact p.Prime] (g : SL(2, ℚ_[p])) :
    ∃ (k : SL(2, ℤ_[p])) (γ : SL(2, LocalizedIntegers p)),
      map PadicInt.Coe.ringHom k * map (toPadics p) γ = g := by
  let U : Set (SL(2, ℚ_[p])) := {h | ∀ i j, ‖(g * h) i j‖ ≤ 1}
  have hU : IsOpen U := by
    have hset : U = ⋂ (i : Fin 2) (j : Fin 2),
        (fun h : SL(2, ℚ_[p]) => (g * h) i j) ⁻¹' Metric.closedBall 0 1 := by
      ext h
      simp [U, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    apply (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage
    exact (_root_.continuous_apply j).comp
      (Matrix.SpecialLinearGroup.continuous_apply _ (continuous_const.mul continuous_id) i)
  have hnonempty : U.Nonempty := by
    refine ⟨g⁻¹, fun i j => ?_⟩
    rw [mul_inv_cancel]
    by_cases h : i = j <;> simp [h]
  obtain ⟨a, ha⟩ := (denseRange_sl2_toPadics p).exists_mem_open hU hnonempty
  obtain ⟨k, hk⟩ := lift_integral_sl2 p (g * map (toPadics p) a) ha
  refine ⟨k, a⁻¹, ?_⟩
  rw [hk, map_inv, mul_inv_cancel_right]

abbrev Ambient (p : ℕ) [Fact p.Prime] := SL(2, ℝ) × SL(2, ℚ_[p])

noncomputable def diagonal (p : ℕ) [Fact p.Prime] : SL(2, LocalizedIntegers p) →* Ambient p :=
  (map (toReals p)).prod (map (toPadics p))

/-- Every coset of the diagonal lattice has an integral `p`-adic representative. -/
theorem exists_integral_representative (p : ℕ) [Fact p.Prime]
    (g : Ambient p) : ∃ (s : SL(2, ℝ)) (k : SL(2, ℤ_[p])),
    QuotientGroup.mk (s := (diagonal p).range) (s, map PadicInt.Coe.ringHom k) =
      QuotientGroup.mk (s := (diagonal p).range) g := by
  obtain ⟨k, γ, hγ⟩ := factor_sl2_padic p g.2
  let s := g.1 * (map (toReals p) γ)⁻¹
  refine ⟨s, k, QuotientGroup.eq.mpr ?_⟩
  refine ⟨γ, ?_⟩
  apply Prod.ext
  · change map (toReals p) γ = s⁻¹ * g.1
    simp [s, mul_assoc]
  · change map (toPadics p) γ = (map PadicInt.Coe.ringHom k)⁻¹ * g.2
    rw [← hγ, inv_mul_cancel_left]

/-- Compactness of `SL₂(ℤ_p)`, using its closed determinant-one embedding. -/
theorem compactSpace_integral_sl2 (p : ℕ) [Fact p.Prime] : CompactSpace SL(2, ℤ_[p]) := by
  let _ : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℤ_[p])).compactSpace

/-- A compact real matrix family and arbitrary integral `p`-adic factors
have compact image in the diagonal quotient. -/
theorem isCompact_integral_cosets (p : ℕ) [Fact p.Prime] (C : Set SL(2, ℝ)) (hC : IsCompact C) :
    IsCompact ((fun x : SL(2, ℝ) × SL(2, ℤ_[p]) =>
      QuotientGroup.mk (s := (diagonal p).range) (x.1, map PadicInt.Coe.ringHom x.2)) ''
      (C ×ˢ (Set.univ : Set SL(2, ℤ_[p])))) := by
  let _ : CompactSpace SL(2, ℤ_[p]) := compactSpace_integral_sl2 p
  apply (hC.prod isCompact_univ).image
  apply QuotientGroup.continuous_mk.comp
  apply continuous_fst.prodMk
  have hcoe : Continuous (PadicInt.Coe.ringHom : ℤ_[p] → ℚ_[p]) := continuous_subtype_val
  exact hcoe.specialLinearGroup_map.comp continuous_snd

open scoped Matrix

/-- The two components of a localized lattice vector after applying an ambient matrix. -/
noncomputable def pairedVector (p : ℕ) [Fact p.Prime] (g : Ambient p) (z : Fin 2 → LocalizedIntegers p) :
    (Fin 2 → ℝ) × (Fin 2 → ℚ_[p]) :=
  (g.1.val *ᵥ (toReals p ∘ z), g.2.val *ᵥ (toPadics p ∘ z))

/-- A lower bound on the nonzero lattice vectors in the product maximum norm. -/
def NoShortPairedVector (p : ℕ) [Fact p.Prime] (δ : ℝ) (g : Ambient p) : Prop :=
  ∀ z : Fin 2 → LocalizedIntegers p, z ≠ 0 →
    ¬ ((∀ i, ‖(pairedVector p g z).1 i‖ < δ) ∧
       (∀ i, ‖(pairedVector p g z).2 i‖ < δ))

private theorem pairedVector_mul_diagonal (p : ℕ) [Fact p.Prime] (g : Ambient p)
    (γ : SL(2, LocalizedIntegers p)) (z : Fin 2 → LocalizedIntegers p) :
    pairedVector p (g * diagonal p γ) z = pairedVector p g (γ.val *ᵥ z) := by
  have hmap {F : Type} [CommRing F] (e : LocalizedIntegers p →+* F) :
      (map e γ).val *ᵥ (e ∘ z) = e ∘ (γ.val *ᵥ z) := by
    funext i
    exact (RingHom.map_mulVec e γ.val z i).symm
  apply Prod.ext
  · change (g.1 * map (toReals p) γ).val *ᵥ (toReals p ∘ z) = _
    rw [show (g.1 * map (toReals p) γ).val = g.1.val * (map (toReals p) γ).val from rfl,
      ← Matrix.mulVec_mulVec, hmap]
    rfl
  · change (g.2 * map (toPadics p) γ).val *ᵥ (toPadics p ∘ z) = _
    rw [show (g.2 * map (toPadics p) γ).val = g.2.val * (map (toPadics p) γ).val from rfl,
      ← Matrix.mulVec_mulVec, hmap]
    rfl

/-- The lower bound is invariant under the change of localized basis. -/
theorem noShortPairedVector_mul_diagonal_iff (p : ℕ) [Fact p.Prime] (δ : ℝ) (g : Ambient p)
    (γ : SL(2, LocalizedIntegers p)) :
    NoShortPairedVector p δ (g * diagonal p γ) ↔ NoShortPairedVector p δ g := by
  have hinv (A : SL(2, LocalizedIntegers p)) (z : Fin 2 → LocalizedIntegers p) :
      A⁻¹.val *ᵥ (A.val *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, ← show (A⁻¹ * A).val = A⁻¹.val * A.val from rfl,
      inv_mul_cancel]
    exact Matrix.one_mulVec z
  have hsurj : Function.Surjective (fun z => γ.val *ᵥ z) := by
    intro z
    exact ⟨γ⁻¹.val *ᵥ z, by simpa only [inv_inv] using hinv γ⁻¹ z⟩
  constructor
  · intro h z hz hzshort
    obtain ⟨w, rfl⟩ := hsurj z
    have hw : w ≠ 0 := by
      rintro rfl
      exact hz (Matrix.mulVec_zero _)
    apply h w hw
    rwa [pairedVector_mul_diagonal]
  · intro h z hz hzshort
    have hne : γ.val *ᵥ z ≠ 0 := by
      intro hz0
      apply hz
      simpa only [hz0, Matrix.mulVec_zero] using (hinv γ z).symm
    apply h _ hne
    rwa [pairedVector_mul_diagonal] at hzshort

/-- The ordinary real two-dimensional lattice has no nonzero vector in the open box. -/
def NoShortRealVector (δ : ℝ) (g : SL(2, ℝ)) : Prop :=
  ∀ z : Fin 2 → ℤ, z ≠ 0 → ¬ ∀ i, ‖(g.val *ᵥ fun j => (z j : ℝ)) i‖ < δ

/-- Once the `p`-adic factor is integral, scaling an integer vector by
`p^m` makes that factor small. A real short vector at the adjusted radius
would then give a short paired vector. -/
theorem noShortRealVector_of_integral_padic (p : ℕ) [hp : Fact p.Prime] (δ : ℝ) (m : ℕ)
    (hm : ‖(p : ℚ_[p]) ^ m‖ < δ) (g : SL(2, ℝ)) (k : SL(2, ℤ_[p]))
    (h : NoShortPairedVector p δ (g, map PadicInt.Coe.ringHom k)) :
    NoShortRealVector (δ / (p : ℝ) ^ m) g := by
  intro z hz hsmall
  let w : Fin 2 → LocalizedIntegers p :=
    fun i => algebraMap ℤ (LocalizedIntegers p) ((p : ℤ) ^ m * z i)
  have hwℝ : toReals p ∘ w = (p : ℝ) ^ m • (fun i => (z i : ℝ)) := by
    funext i
    simp [w, smul_eq_mul]
  have hwℚ : toPadics p ∘ w = (p : ℚ_[p]) ^ m • (fun i => (z i : ℚ_[p])) := by
    funext i
    simp [w, smul_eq_mul]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpm := pow_pos hp_pos m
  have hwne : w ≠ 0 := by
    intro hw
    apply hz
    funext i
    have hi := congrFun hwℝ i
    rw [hw] at hi
    simp only [Function.comp_apply, Pi.zero_apply, map_zero, Pi.smul_apply, smul_eq_mul] at hi
    have hi' : (z i : ℝ) = 0 := (mul_eq_zero.mp hi.symm).resolve_left hpm.ne'
    exact_mod_cast hi'
  apply h w hwne
  constructor
  · intro i
    change ‖(g.val *ᵥ (toReals p ∘ w)) i‖ < δ
    rw [hwℝ, Matrix.mulVec_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hpm.le]
    rw [mul_comm]
    exact (lt_div_iff₀ hpm).mp (hsmall i)
  · intro i
    let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
    let zInt : Fin 2 → ℤ_[p] := fun j => z j
    have hmap : ((map e k).val *ᵥ (fun j => (z j : ℚ_[p]))) i = e ((k.val *ᵥ zInt) i) :=
      (RingHom.map_mulVec e k.val zInt i).symm
    have hbound : ‖((map e k).val *ᵥ (fun j => (z j : ℚ_[p]))) i‖ ≤ 1 :=
      hmap ▸ PadicInt.norm_le_one _
    change ‖((map e k).val *ᵥ (toPadics p ∘ w)) i‖ < δ
    rw [hwℚ, Matrix.mulVec_smul, Pi.smul_apply, norm_smul]
    exact ((mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq (mul_one _)).trans_lt hm

/-- The real compactness input, phrased as a compact set of matrix representatives. -/
def RealMahlerRepresentatives : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : Set SL(2, ℝ), IsCompact C ∧
    ∀ g : SL(2, ℝ), NoShortRealVector δ g →
      ∃ γ : SL(2, ℤ), g * map (Int.castRingHom ℝ) γ ∈ C

/-- The real compactness criterion implies the compact-cover direction of
the corresponding `S`-arithmetic criterion. -/
theorem paired_compact_cover_of_real_mahler (hReal : RealMahlerRepresentatives)
    (p : ℕ) [hp : Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set (Ambient p ⧸ (diagonal p).range), IsCompact K ∧
      ∀ g : Ambient p, NoShortPairedVector p δ g → QuotientGroup.mk g ∈ K := by
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hδ
  have hmNorm : ‖(p : ℚ_[p]) ^ m‖ < δ := by
    rwa [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨C, hC, hc⟩ := hReal (δ / (p : ℝ) ^ m) (div_pos hδ (pow_pos hp_pos m))
  let compactImage := fun x : SL(2, ℝ) × SL(2, ℤ_[p]) =>
    QuotientGroup.mk (s := (diagonal p).range) (x.1, map PadicInt.Coe.ringHom x.2)
  refine ⟨compactImage '' (C ×ˢ Set.univ), isCompact_integral_cosets p C hC, ?_⟩
  intro g hg
  obtain ⟨k, γ, hγ⟩ := factor_sl2_padic p g.2
  let s := g.1 * (map (toReals p) γ)⁻¹
  let base : Ambient p := (s, map PadicInt.Coe.ringHom k)
  have hg_eq : base * diagonal p γ = g := by
    apply Prod.ext
    · change s * map (toReals p) γ = g.1
      exact inv_mul_cancel_right _ _
    · exact hγ
  have hbase : NoShortPairedVector p δ base :=
    (noShortPairedVector_mul_diagonal_iff p δ base γ).1 (hg_eq ▸ hg)
  obtain ⟨η, hη⟩ := hc s (noShortRealVector_of_integral_padic p δ m hmNorm s k hbase)
  let s' := s * map (Int.castRingHom ℝ) η
  let k' := k * map (Int.castRingHom ℤ_[p]) η
  let ηLoc := map (algebraMap ℤ (LocalizedIntegers p)) η
  have hreal : map (toReals p) ηLoc = map (Int.castRingHom ℝ) η := by
    ext i j
    exact toReals_of_int p (η i j)
  have hpadic : map (toPadics p) ηLoc = map PadicInt.Coe.ringHom (map (Int.castRingHom ℤ_[p]) η) := by
    ext i j
    exact toPadics_of_int p (η i j)
  have hrep : ((s', map PadicInt.Coe.ringHom k') : Ambient p) = base * diagonal p ηLoc := by
    apply Prod.ext
    · change s * map (Int.castRingHom ℝ) η = s * map (toReals p) ηLoc
      rw [hreal]
    · change map PadicInt.Coe.ringHom k' = map PadicInt.Coe.ringHom k * map (toPadics p) ηLoc
      rw [hpadic, ← map_mul]
  have hquot (ζ : SL(2, LocalizedIntegers p)) :
      QuotientGroup.mk (s := (diagonal p).range) base = QuotientGroup.mk (base * diagonal p ζ) := by
    exact QuotientGroup.eq.mpr ⟨ζ, (inv_mul_cancel_left _ _).symm⟩
  refine ⟨(s', k'), ⟨hη, Set.mem_univ _⟩, ?_⟩
  change QuotientGroup.mk ((s', map PadicInt.Coe.ringHom k') : Ambient p) = QuotientGroup.mk g
  rw [hrep, ← hg_eq, ← hquot ηLoc, ← hquot γ]

private theorem noShortRealVector_mul_int (δ : ℝ) (g : SL(2, ℝ)) (γ : SL(2, ℤ))
    (hg : NoShortRealVector δ g) : NoShortRealVector δ (g * map (Int.castRingHom ℝ) γ) := by
  intro z hz hsmall
  let w := γ.val *ᵥ z
  have hw : w ≠ 0 := by
    intro hw
    apply hz
    have h := congrArg (fun v => γ⁻¹.val *ᵥ v) hw
    dsimp only [w] at h
    rw [Matrix.mulVec_mulVec, ← show (γ⁻¹ * γ).val = γ⁻¹.val * γ.val from rfl, inv_mul_cancel,
      coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  apply hg w hw
  intro i
  have hmap : (fun j => (w j : ℝ)) = (map (Int.castRingHom ℝ) γ).val *ᵥ (fun j => (z j : ℝ)) := by
    funext j
    exact RingHom.map_mulVec (Int.castRingHom ℝ) γ.val z j
  rw [hmap, Matrix.mulVec_mulVec]
  exact hsmall i

private theorem inverse_moebius_I (g : SL(2, ℝ)) :
    let a := g 0 0
    let b := g 0 1
    let c := g 1 0
    let d := g 1 1
    let u := g⁻¹ • UpperHalfPlane.I
    u.im = 1 / (a ^ 2 + c ^ 2) ∧ u.re = -(a * b + c * d) / (a ^ 2 + c ^ 2) := by
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.prop
  have hInv : g⁻¹.val = !![g 1 1, -(g 0 1); -(g 1 0), g 0 0] := by
    change Matrix.adjugate g.val = _
    rw [g.val.eta_fin_two, Matrix.adjugate_fin_two]
  have hu : ((g⁻¹ • UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
      ((g 1 1 : ℂ) * Complex.I - (g 0 1 : ℂ)) /
        (-(g 1 0 : ℂ) * Complex.I + (g 0 0 : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((g⁻¹.val 0 0 : ℂ) * Complex.I + (g⁻¹.val 0 1 : ℂ)) /
        ((g⁻¹.val 1 0 : ℂ) * Complex.I + (g⁻¹.val 1 1 : ℂ)) = _
    rw [hInv]
    simp [sub_eq_add_neg]
  have him := congrArg Complex.im hu
  have hre := congrArg Complex.re hu
  simp only [Complex.div_im, Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
    mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero] at him hre
  dsimp only
  constructor
  · change ((g⁻¹ • UpperHalfPlane.I : UpperHalfPlane) : ℂ).im = _
    rw [him, ← sub_div]
    congr 1 <;> nlinarith
  · change ((g⁻¹ • UpperHalfPlane.I : UpperHalfPlane) : ℂ).re = _
    rw [hre]
    ring

/-- Real rank-two Mahler compactness, using the modular fundamental domain
to choose a uniformly bounded determinant-one basis. -/
theorem real_mahler_representatives : RealMahlerRepresentatives := by
  intro δ hδ
  let B : ℝ := 3 + 2 / δ ^ 2
  let D : Set (Matrix (Fin 2) (Fin 2) ℝ) := (Set.Icc (-B) B).matrix
  have hD : IsCompact D := isCompact_Icc.matrix
  let C := (fun g : SL(2, ℝ) => g.val) ⁻¹' D
  refine ⟨C, (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).isCompact_preimage hD, ?_⟩
  intro g hshort
  obtain ⟨η, hη⟩ := ModularGroup.exists_smul_mem_fd (g⁻¹ • UpperHalfPlane.I)
  let e := map (Int.castRingHom ℝ) (n := Fin 2)
  let s := g * e η⁻¹
  let u := s⁻¹ • UpperHalfPlane.I
  have hu : u ∈ ModularGroup.fd := by
    change (g * e η⁻¹)⁻¹ • UpperHalfPlane.I ∈ ModularGroup.fd
    rw [mul_inv_rev, map_inv, inv_inv, mul_smul]
    have hact (z : UpperHalfPlane) : e η • z = η • z := by
      apply UpperHalfPlane.coe_injective
      rw [UpperHalfPlane.coe_specialLinearGroup_apply (e η), UpperHalfPlane.coe_specialLinearGroup_apply η]
      simp [e]
    rw [hact]
    exact hη
  let a := s 0 0
  let b := s 0 1
  let c := s 1 0
  let d := s 1 1
  let S := a ^ 2 + c ^ 2
  let T := b ^ 2 + d ^ 2
  let Q := a * b + c * d
  have hdet : a * d - b * c = 1 := by
    simpa only [a, b, c, d, Matrix.det_fin_two] using s.prop
  have him : u.im = 1 / S := (inverse_moebius_I s).1
  have hre : u.re = -Q / S := (inverse_moebius_I s).2
  have hFirst : δ ^ 2 ≤ S := by
    by_contra! hsmall
    have haa : |a| < δ := by
      have hqa : |a| ^ 2 < δ ^ 2 := by
        rw [sq_abs]
        exact (le_add_of_nonneg_right (sq_nonneg c)).trans_lt hsmall
      exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hδ.le (by norm_num : (2 : ℕ) ≠ 0)).mp hqa
    have hcc : |c| < δ := by
      have hqc : |c| ^ 2 < δ ^ 2 := by
        rw [sq_abs]
        exact (le_add_of_nonneg_left (sq_nonneg a)).trans_lt hsmall
      exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hδ.le (by norm_num : (2 : ℕ) ≠ 0)).mp hqc
    let w : Fin 2 → ℤ := Pi.single 0 1
    have hw : w ≠ 0 := by
      intro hw
      have h := congrFun hw 0
      simp [w] at h
    apply noShortRealVector_mul_int δ g η⁻¹ hshort w hw
    intro i
    have hwmap : (fun j => (w j : ℝ)) = Pi.single (0 : Fin 2) 1 := by
      funext j
      fin_cases j <;> simp [w]
    change ‖(s.val *ᵥ (fun j => (w j : ℝ))) i‖ < δ
    rw [hwmap, Matrix.mulVec_single_one, Real.norm_eq_abs]
    fin_cases i
    · exact haa
    · exact hcc
  have hSpos : 0 < S := (pow_pos hδ 2).trans_le hFirst
  have himlo : (1 / 2 : ℝ) ≤ u.im := by
    have huSq := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hu
    nlinarith [u.im_pos]
  rw [him, le_div_iff₀ hSpos] at himlo
  have hSle : S ≤ 2 := by linarith
  have hQ : |Q| ≤ 1 := by
    have h := hu.2
    rw [hre, abs_div, abs_neg, abs_of_pos hSpos, div_le_iff₀ hSpos] at h
    linarith
  have hQsq : Q ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg Q) hQ 2
    simpa using h
  have heq : S * T = Q ^ 2 + 1 := by
    calc
      S * T = Q ^ 2 + (a * d - b * c) ^ 2 := by dsimp only [S, T, Q]; ring
      _ = Q ^ 2 + 1 := by rw [hdet, one_pow]
  have hTnonneg : 0 ≤ T := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hT : T ≤ 2 / δ ^ 2 := by
    apply (le_div_iff₀ (pow_pos hδ 2)).mpr
    calc
      T * δ ^ 2 ≤ S * T := by simpa only [mul_comm T] using mul_le_mul_of_nonneg_right hFirst hTnonneg
      _ = Q ^ 2 + 1 := heq
      _ ≤ 2 := by linarith
  have hBound (x : ℝ) (hx : x ^ 2 ≤ 2 + 2 / δ ^ 2) : x ∈ Set.Icc (-B) B := by
    apply abs_le.mp
    have habs : |x| ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    dsimp only [B]
    linarith
  have hδ₂ : (0 : ℝ) ≤ 2 / δ ^ 2 := by positivity
  refine ⟨η⁻¹, ?_⟩
  change s.val ∈ D
  intro i j
  apply hBound
  fin_cases i <;> fin_cases j
  · change a ^ 2 ≤ _
    exact ((le_add_of_nonneg_right (sq_nonneg c)).trans hSle).trans (le_add_of_nonneg_right hδ₂)
  · change b ^ 2 ≤ _
    exact ((le_add_of_nonneg_right (sq_nonneg d)).trans hT).trans (le_add_of_nonneg_left (by norm_num))
  · change c ^ 2 ≤ _
    exact ((le_add_of_nonneg_left (sq_nonneg a)).trans hSle).trans (le_add_of_nonneg_right hδ₂)
  · change d ^ 2 ≤ _
    exact ((le_add_of_nonneg_left (sq_nonneg b)).trans hT).trans (le_add_of_nonneg_left (by norm_num))

/-- Unconditional compact-cover direction of Mahler's criterion for the paired lattice. -/
theorem paired_compact_cover (p : ℕ) [Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set (Ambient p ⧸ (diagonal p).range), IsCompact K ∧
      ∀ g : Ambient p, NoShortPairedVector p δ g → QuotientGroup.mk g ∈ K :=
  paired_compact_cover_of_real_mahler real_mahler_representatives p δ hδ

private theorem toReals_fraction (p : ℕ) [hp : Fact p.Prime] (a : ℤ) (m : ℕ) :
    toReals p (Localization.mk a ⟨(p : ℤ) ^ m, m, rfl⟩) =
      (a : ℝ) * ((p : ℝ) ^ m)⁻¹ := by
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hunit : (Int.castRingHom ℝ) (p : ℤ) * (p : ℝ)⁻¹ = 1 := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using mul_inv_cancel₀ hp₀
  simpa only [toReals, Int.coe_castRingHom, inv_pow] using
    Localization.awayLift_mk (Int.castRingHom ℝ) (p : ℤ) a ((p : ℝ)⁻¹) hunit m

/-- Rational presentation of the coefficients in `ℤ[1/p]`. -/
def IsLocalizedInteger (p : ℕ) (x : ℚ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), x = (a : ℚ) / (p : ℚ) ^ d

private theorem localized_coordinates (p : ℕ) [hp : Fact p.Prime] (z : LocalizedIntegers p) :
    ∃ q : ℚ, IsLocalizedInteger p q ∧ (q : ℝ) = toReals p z ∧
      (q : ℚ_[p]) = toPadics p z ∧ (q = 0 → z = 0) := by
  obtain ⟨a, y, rfl⟩ :=
    IsLocalization.exists_mk'_eq (S := LocalizedIntegers p) (Submonoid.powers (p : ℤ)) z
  rcases y with ⟨y, m, hm⟩
  subst y
  refine ⟨(a : ℚ) / (p : ℚ) ^ m, ⟨a, m, rfl⟩, ?_, ?_, ?_⟩
  · rw [← Localization.mk_eq_mk'_apply, toReals_fraction]
    push_cast
    rfl
  · rw [← Localization.mk_eq_mk'_apply, toPadics_fraction]
    push_cast
    rfl
  · intro h
    have hp₀ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have ha : (a : ℚ) = 0 := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hp₀)
    have ha₀ : a = 0 := by exact_mod_cast ha
    subst a
    simp

/-- The four short-vector conditions in the normalized cone coordinates. -/
def HasShortLocalizedVector (p : ℕ) (δ ξ : ℝ) : Prop :=
  ∃ (m : ℕ) (q b : ℚ) (r : ℝ), (q ≠ 0 ∨ b ≠ 0) ∧
    IsLocalizedInteger p q ∧ IsLocalizedInteger p b ∧ 1 ≤ r ∧
    |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ ∧
    r * |(q : ℝ) * ξ - (b : ℝ)| < δ ∧
    (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ ∧
    (padicNorm p b : ℝ) < δ

/-- The orbit matrix with paper parameters `n = -m` and `exp(t) = r * p^m`. -/
noncomputable def coneElement (p : ℕ) [hp : Fact p.Prime] (ξ : ℝ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) : Ambient p := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hpℝ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpℚ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let tScale : ℝ := r * (p : ℝ) ^ m
  have htScale : tScale ≠ 0 := mul_ne_zero hr₀ (pow_ne_zero _ hpℝ)
  let padicScale : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hPadicScale : padicScale ≠ 0 := pow_ne_zero _ hpℚ
  let u : SL(2, ℝ) := transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero ξ
  exact (diag2 tScale⁻¹ (inv_ne_zero htScale) * u, diag2 padicScale⁻¹ (inv_ne_zero hPadicScale))

private theorem short_coordinates_of_cone_pair (p : ℕ) [hp : Fact p.Prime] (δ ξ : ℝ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) (z : Fin 2 → LocalizedIntegers p) (hz : z ≠ 0)
    (hreal : ∀ i, ‖(pairedVector p (coneElement p ξ m r hr) z).1 i‖ < δ)
    (hpadic : ∀ i, ‖(pairedVector p (coneElement p ξ m r hr) z).2 i‖ < δ) :
    HasShortLocalizedVector p δ ξ := by
  let w : LocalizedIntegers p := (p : LocalizedIntegers p) ^ m
  obtain ⟨q, hqLoc, hqℝ, hqℚp, hqZero⟩ := localized_coordinates p (w * z 0)
  obtain ⟨b, hbLoc, hbℝ, hbℚp, hbZero⟩ := localized_coordinates p (-(w * z 1))
  simp only [w, map_mul, map_neg, map_pow, map_natCast] at hqℝ hqℚp hbℝ hbℚp
  have hwp : IsUnit w := by
    have hunit : IsUnit (p : LocalizedIntegers p) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := LocalizedIntegers p) (p : ℤ)
    exact IsUnit.pow m hunit
  have hnonzero : q ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    obtain ⟨hq, hb⟩ := h
    have hz0 : z 0 = 0 := hwp.mul_left_cancel (by rw [hqZero hq, mul_zero])
    have hz1 : z 1 = 0 := hwp.mul_left_cancel (by
      rw [mul_zero]
      exact neg_eq_zero.mp (hbZero hb))
    apply hz
    funext i
    fin_cases i
    · exact hz0
    · exact hz1
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpower : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hppos _
  have hpowerPadic : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hrealZero : (pairedVector p (coneElement p ξ m r hr) z).1 0 =
      (r * (p : ℝ) ^ m)⁻¹ * toReals p (z 0) := by
    dsimp only [pairedVector, coneElement]
    rw [coe_mul, ← Matrix.mulVec_mulVec, diag2_coe']
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transvection_coe, Matrix.single]
  have hrealOne : (pairedVector p (coneElement p ξ m r hr) z).1 1 =
      (r * (p : ℝ) ^ m) * (ξ * toReals p (z 0) + toReals p (z 1)) := by
    dsimp only [pairedVector, coneElement]
    rw [coe_mul, ← Matrix.mulVec_mulVec, diag2_coe']
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transvection_coe, Matrix.single]
  have hpadicZero : (pairedVector p (coneElement p ξ m r hr) z).2 0 =
      ((p : ℚ_[p]) ^ m)⁻¹ * toPadics p (z 0) := by
    dsimp only [pairedVector, coneElement]
    rw [diag2_coe']
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpadicOne : (pairedVector p (coneElement p ξ m r hr) z).2 1 =
      (p : ℚ_[p]) ^ m * toPadics p (z 1) := by
    dsimp only [pairedVector, coneElement]
    rw [diag2_coe']
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨m, q, b, r, hnonzero, hqLoc, hbLoc, hr, ?_, ?_, ?_, ?_⟩
  · have h := hreal 0
    rw [hrealZero, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (mul_pos hrpos hpower)] at h
    rw [hqℝ, abs_mul, abs_of_pos hpower, mul_comm 2 m, pow_mul]
    convert h using 1
    field_simp [hrpos.ne', hpower.ne']
  · have h := hreal 1
    rw [hrealOne] at h
    have heq : r * (p : ℝ) ^ m * (ξ * toReals p (z 0) + toReals p (z 1)) =
        r * ((q : ℝ) * ξ - (b : ℝ)) := by rw [hqℝ, hbℝ]; ring
    rwa [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hrpos] at h
  · have h := hpadic 0
    rw [hpadicZero] at h
    have heq : ((p : ℚ_[p]) ^ m)⁻¹ * toPadics p (z 0) =
        (q : ℚ_[p]) * (((p : ℚ_[p]) ^ m)⁻¹) ^ 2 := by
      rw [hqℚp]
      field_simp [hpowerPadic]
    rw [heq, norm_mul, norm_pow, norm_inv, norm_pow, Padic.eq_padicNorm, Padic.norm_p,
      ← inv_pow, inv_inv, ← pow_mul, mul_comm m 2, mul_comm] at h
    exact h
  · have h := hpadic 1
    rw [hpadicOne] at h
    have heq : (p : ℚ_[p]) ^ m * toPadics p (z 1) = -(b : ℚ_[p]) := by rw [hbℚp, neg_neg]
    rwa [heq, norm_neg, Padic.eq_padicNorm] at h

/-- Mahler compactness for the exact cone parameters and localized rational coordinates. -/
theorem cone_compact_cover (p : ℕ) [Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set (Ambient p ⧸ (diagonal p).range), IsCompact K ∧
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ¬ HasShortLocalizedVector p δ ξ →
        ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), QuotientGroup.mk (coneElement p ξ m r hr) ∈ K := by
  obtain ⟨K, hK, hcover⟩ := paired_compact_cover p δ hδ
  refine ⟨K, hK, fun ξ _ hξ m r hr => hcover _ ?_⟩
  rintro z hz ⟨hreal, hpadic⟩
  exact hξ (short_coordinates_of_cone_pair p δ ξ m r hr z hz hreal hpadic)

end BugeaudStrongApproximation

end

/- BugeaudCompactTrapping -/
section

/-
Local separation for the diagonal homogeneous space of the `p`-adic
Littlewood argument. A compact family of cosets admits one identity
neighborhood that contains no nontrivial element of any stabilizer in
the family.
-/

open scoped MatrixGroups Topology MeasureTheory NNReal ENNReal BigOperators
open Matrix.SpecialLinearGroup Set Filter Topology

namespace BugeaudCompactTrapping

open BugeaudStrongApproximation

private theorem continuous_entry {F : Type*} [CommRing F] [TopologicalSpace F]
    (i j : Fin 2) : Continuous (fun g : SL(2, F) => g i j) :=
  (_root_.continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id i)

/-- A real coordinate box and the integral `p`-adic subgroup isolate the
identity in the diagonal arithmetic subgroup. -/
theorem diagonal_identity_neighborhood (p : ℕ) [Fact p.Prime] :
    ∃ V : Set (Ambient p), IsOpen V ∧ 1 ∈ V ∧
      ∀ g ∈ V, g ∈ (diagonal p).range → g = 1 := by
  let R : Set SL(2, ℝ) := {g | ∀ i j, g i j ∈ Ioo ((1 : SL(2, ℝ)) i j - 1) ((1 : SL(2, ℝ)) i j + 1)}
  let P : Set SL(2, ℚ_[p]) := {g | ∀ i j, ‖g i j‖ ≤ 1}
  have hR : IsOpen R := by
    have hset : R = ⋂ (i : Fin 2) (j : Fin 2),
        (fun g : SL(2, ℝ) => g i j) ⁻¹' Ioo ((1 : SL(2, ℝ)) i j - 1) ((1 : SL(2, ℝ)) i j + 1) := by
      ext g
      simp [R]
    rw [hset]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_Ioo.preimage (continuous_entry i j)
  have hP : IsOpen P := by
    have hset : P = ⋂ (i : Fin 2) (j : Fin 2),
        (fun g : SL(2, ℚ_[p]) => g i j) ⁻¹' Metric.closedBall 0 1 := by
      ext g
      simp [P, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage (continuous_entry i j)
  refine ⟨R ×ˢ P, hR.prod hP, ?_, ?_⟩
  · constructor
    · intro i j
      change (1 : SL(2, ℝ)) i j ∈ Ioo ((1 : SL(2, ℝ)) i j - 1) ((1 : SL(2, ℝ)) i j + 1)
      constructor <;> linarith
    · intro i j
      by_cases h : i = j <;> simp [h]
  · rintro _ hg ⟨γ, rfl⟩
    obtain ⟨η, rfl⟩ := (localized_integral_sl2_iff p γ).1 hg.2
    have hre : (diagonal p (map (algebraMap ℤ (LocalizedIntegers p)) η)).1 = map (Int.castRingHom ℝ) η := by
      ext i j
      change toReals p (algebraMap ℤ (LocalizedIntegers p) (η i j)) = _
      unfold toReals
      rw [IsLocalization.Away.lift_eq]
      rfl
    have hη : η = 1 := by
      ext i j
      have h := hg.1 i j
      change (diagonal p (map (algebraMap ℤ (LocalizedIntegers p)) η)).1 i j ∈ _ at h
      rw [hre] at h
      have hi : ((1 : SL(2, ℤ)) i j : ℝ) = (1 : SL(2, ℝ)) i j := by
        change (map (Int.castRingHom ℝ) (1 : SL(2, ℤ))) i j = _
        rw [map_one]
      change ((η i j : ℤ) : ℝ) ∈ Ioo ((1 : SL(2, ℝ)) i j - 1) ((1 : SL(2, ℝ)) i j + 1) at h
      have h' : (((1 : SL(2, ℤ)) i j : ℝ) - 1 < (η i j : ℝ)) ∧
          ((η i j : ℝ) < ((1 : SL(2, ℤ)) i j : ℝ) + 1) := by
        simpa only [hi, Set.mem_Ioo] using h
      have hlo : (1 : SL(2, ℤ)) i j - 1 < η i j := by exact_mod_cast h'.1
      have hhi : η i j < (1 : SL(2, ℤ)) i j + 1 := by exact_mod_cast h'.2
      omega
    rw [hη, map_one, map_one]

/-- The diagonal arithmetic subgroup has the discrete subspace topology. -/
theorem discrete_diagonal (p : ℕ) [Fact p.Prime] : DiscreteTopology ((diagonal p).range) := by
  obtain ⟨V, hV, hOne, h⟩ := diagonal_identity_neighborhood p
  apply discreteTopology_of_isOpen_singleton_one
  have heq : (fun x : (diagonal p).range => (x : Ambient p)) ⁻¹' V = {1} := by
    ext a
    constructor
    · intro ha
      exact Set.mem_singleton_iff.mpr (Subtype.ext (h a ha a.property))
    · rintro ha
      rw [Set.mem_singleton_iff.mp ha]
      exact hOne
  exact heq ▸ hV.preimage continuous_subtype_val

/-- A compact family of cosets has a common small neighborhood on which
all stabilizers are trivial. -/
theorem compact_uniform_stabilizer {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) {K : Set (G ⧸ Γ)} (hK : IsCompact K)
    {U : Set G} (hU : IsOpen U) (hOne : 1 ∈ U) (hΓ : ∀ a ∈ U, a ∈ Γ → a = 1) :
    ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧
      ∀ x ∈ K, ∀ v ∈ V, v • x = x → v = 1 := by
  classical
  let q : G → G ⧸ Γ := QuotientGroup.mk
  have localBox (a : G) : ∃ O V : Set G, IsOpen O ∧ a ∈ O ∧ V ∈ 𝓝 (1 : G) ∧
      ∀ b ∈ O, ∀ v ∈ V, b⁻¹ * (v * b) ∈ U := by
    have hc : Continuous (fun w : G × G => w.1⁻¹ * (w.2 * w.1)) :=
      continuous_fst.inv.mul (continuous_snd.mul continuous_fst)
    have ha : (fun w : G × G => w.1⁻¹ * (w.2 * w.1)) (a, 1) ∈ U := by simpa using hOne
    have hmem := hc.continuousAt.preimage_mem_nhds (hU.mem_nhds ha)
    obtain ⟨O, hO, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hmem
    obtain ⟨O', hO'sub, hO'open, haO'⟩ := mem_nhds_iff.mp hO
    refine ⟨O', V, hO'open, haO', hV, ?_⟩
    intro b hb v hv
    have hpair : (b, v) ∈ O ×ˢ V := ⟨hO'sub hb, hv⟩
    exact hsub hpair
  choose O V hOpen hMem hV hBox using localBox
  let Q : G → Set (G ⧸ Γ) := fun a => q '' O a
  have hQopen (a : G) : IsOpen (Q a) := QuotientGroup.isOpenMap_coe _ (hOpen a)
  have hCover : K ⊆ ⋃ a, Q a := by
    intro x _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact mem_iUnion.mpr ⟨a, a, hMem a, rfl⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover Q hQopen hCover
  refine ⟨⋂ a ∈ s, V a, ?_, ?_⟩
  · exact (Filter.biInter_finset_mem s).mpr (fun a _ => hV a)
  · intro x hx v hv hfix
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_iUnion₂.mp (hs hx)
    have hv' : v ∈ V a := mem_iInter₂.mp hv a ha
    change q (v * b) = q b at hfix
    have hstab : b⁻¹ * (v * b) ∈ Γ := QuotientGroup.eq.mp hfix.symm
    have hEq := hΓ _ (hBox a b hb v hv') hstab
    calc
      v = b * (b⁻¹ * (v * b)) * b⁻¹ := by group
      _ = 1 := by rw [hEq, mul_one, mul_inv_cancel]

/-- The relation defined by movement by an open group neighborhood is
open in the product of two copies of the quotient. -/
theorem isOpen_quotient_action_relation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) {V : Set G} (hV : IsOpen V) :
    IsOpen {z : (G ⧸ Γ) × (G ⧸ Γ) | ∃ v ∈ V, v • z.1 = z.2} := by
  let q : G → G ⧸ Γ := QuotientGroup.mk
  let A : Set (G × G) := (fun z : G × G => z.2 * z.1⁻¹) ⁻¹' V
  have hA : IsOpen A := hV.preimage (continuous_snd.mul continuous_fst.inv)
  have hOpen : IsOpenMap (Prod.map q q) :=
    QuotientGroup.isOpenMap_coe.prodMap QuotientGroup.isOpenMap_coe
  have heq : Prod.map q q '' A = {z : (G ⧸ Γ) × (G ⧸ Γ) | ∃ v ∈ V, v • z.1 = z.2} := by
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨b * a⁻¹, hab, ?_⟩
      change q ((b * a⁻¹) * a) = q b
      rw [inv_mul_cancel_right]
    · rintro ⟨v, hv, hvg⟩
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective z.1
      refine ⟨(a, v * a), ?_, Prod.ext ha ?_⟩
      · change (v * a) * a⁻¹ ∈ V
        rwa [mul_inv_cancel_right]
      · change v • q a = z.2
        rw [show q a = z.1 from ha]
        exact hvg
  exact heq ▸ hOpen _ hA

/-- The real lower unipotent, with the `p`-adic component fixed. -/
noncomputable def lowerUnipotent (p : ℕ) [Fact p.Prime] (s : ℝ) : Ambient p :=
  (transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero s, 1)

private theorem lowerUnipotent_zero (p : ℕ) [Fact p.Prime] : lowerUnipotent p 0 = 1 := by
  simp [lowerUnipotent]

private theorem lowerUnipotent_entry (p : ℕ) [Fact p.Prime] (s : ℝ) :
    (lowerUnipotent p s).1 1 0 = s := by
  simp [lowerUnipotent, transvection_coe, Matrix.single]

private theorem lowerUnipotent_add (p : ℕ) [Fact p.Prime] (a b : ℝ) :
    lowerUnipotent p (a + b) = lowerUnipotent p a * lowerUnipotent p b := by
  apply Prod.ext
  · exact transvection_add one_ne_zero a b
  · exact (mul_one 1).symm

private theorem continuous_lowerUnipotent (p : ℕ) [Fact p.Prime] :
    Continuous (lowerUnipotent p) := by
  apply Continuous.prodMk _ continuous_const
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  refine continuous_matrix fun a b => ?_
  change Continuous fun c : ℝ => (Matrix.transvection (1 : Fin 2) 0 c) a b
  by_cases ha : (1 : Fin 2) = a <;> by_cases hb : (0 : Fin 2) = b <;>
    simp [Matrix.transvection, Matrix.single, ha, hb] <;> fun_prop

/-- The time `n` element in the real diagonal direction. -/
noncomputable def realTime (p : ℕ) [Fact p.Prime] (n : ℕ) : Ambient p :=
  (diag2 (Real.exp (n : ℝ))⁻¹ (inv_ne_zero (Real.exp_ne_zero _)), 1)

private theorem realTime_mul_unipotent (p : ℕ) [Fact p.Prime] (n : ℕ) (s : ℝ) :
    realTime p n * lowerUnipotent p s =
      lowerUnipotent p (Real.exp (2 * (n : ℝ)) * s) * realTime p n := by
  apply Prod.ext
  · have hExp : Real.exp (2 * (n : ℝ)) = (Real.exp n) ^ 2 := by
      rw [two_mul, Real.exp_add, pow_two]
    have hne : (Real.exp (n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.exp_ne_zero _)
    apply Subtype.ext
    change (diag2 (Real.exp (n : ℝ))⁻¹ hne * transvection one_ne_zero s).val =
      (transvection one_ne_zero (Real.exp (2 * (n : ℝ)) * s) * diag2 (Real.exp (n : ℝ))⁻¹ hne).val
    rw [hExp, coe_mul, coe_mul, diag2_coe']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transvection_coe, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [Real.exp_ne_zero]
  · rfl

/-- The unipotent slice at real time `n`, at the diagonal arithmetic quotient. -/
noncomputable def realSliceOrbit (p : ℕ) [Fact p.Prime] (ξ : ℝ) (n : ℕ) :
    Ambient p ⧸ (diagonal p).range :=
  QuotientGroup.mk (realTime p n * lowerUnipotent p ξ)

theorem realSliceOrbit_eq_cone (p : ℕ) [Fact p.Prime] (ξ : ℝ) (n : ℕ) :
    realSliceOrbit p ξ n = QuotientGroup.mk (coneElement p ξ 0 (Real.exp n)
      (Real.one_le_exp_iff.mpr (Nat.cast_nonneg n))) := by
  have hOne : diag2 (1 : ℚ_[p]) one_ne_zero = 1 := by
    apply Subtype.ext
    rw [diag2_coe', coe_one, inv_one, Matrix.one_fin_two]
  unfold realSliceOrbit
  congr 1
  apply Prod.ext
  · simp [realTime, lowerUnipotent, coneElement]
  · simpa only [realTime, lowerUnipotent, coneElement, Prod.snd_mul, pow_zero, inv_one, mul_one]
      using hOne.symm

private theorem sliceOrbit_relative (p : ℕ) [Fact p.Prime] (n : ℕ) (ξ η : ℝ) :
    lowerUnipotent p (Real.exp (2 * (n : ℝ)) * (η - ξ)) • realSliceOrbit p ξ n =
      realSliceOrbit p η n := by
  change QuotientGroup.mk (s := (diagonal p).range)
      (lowerUnipotent p (Real.exp (2 * (n : ℝ)) * (η - ξ)) * (realTime p n * lowerUnipotent p ξ)) =
    QuotientGroup.mk (realTime p n * lowerUnipotent p η)
  rw [← mul_assoc, ← realTime_mul_unipotent, mul_assoc, ← lowerUnipotent_add, sub_add_cancel]

/-- On a compact trapping set, two initially close real parameters that
are still close through time `n` are within an exponentially smaller
interval. Closeness in the quotient is tested by a fixed small identity
neighborhood acting on the points. -/
theorem close_orbits_contract_parameters (p : ℕ) [Fact p.Prime]
    {K : Set (Ambient p ⧸ (diagonal p).range)} (hK : IsCompact K) :
    ∃ (ε : ℝ) (V : Set (Ambient p)), 0 < ε ∧ V ∈ 𝓝 (1 : Ambient p) ∧
      ∀ (ξ η : ℝ) (n : ℕ), |η - ξ| < ε →
        (∀ j ≤ n, realSliceOrbit p ξ j ∈ K) →
        (∀ j ≤ n, ∃ v ∈ V, v • realSliceOrbit p ξ j = realSliceOrbit p η j) →
        |η - ξ| < ε / Real.exp (2 * (n : ℝ)) := by
  obtain ⟨U, hU, hOneU, hΓ⟩ := diagonal_identity_neighborhood p
  obtain ⟨W, hW, hstab⟩ := compact_uniform_stabilizer (diagonal p).range hK hU hOneU hΓ
  have hcont : Continuous fun z : Ambient p × Ambient p => z.1⁻¹ * z.2 :=
    continuous_fst.inv.mul continuous_snd
  have hW' : W ∈ 𝓝 ((1 : Ambient p)⁻¹ * 1) := by simpa using hW
  have hmem : (fun z : Ambient p × Ambient p => z.1⁻¹ * z.2) ⁻¹' W ∈
      𝓝 ((1 : Ambient p), (1 : Ambient p)) := hcont.continuousAt.preimage_mem_nhds hW'
  obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := mem_nhds_prod_iff.mp hmem
  have hWmul (a b : Ambient p) (ha : a ∈ W₁) (hb : b ∈ W₂) : a⁻¹ * b ∈ W := by
    have h := @hWsub (a, b) ⟨ha, hb⟩
    exact h
  let W₀ := W₁ ∩ W₂
  have hW₀ : W₀ ∈ 𝓝 (1 : Ambient p) := inter_mem hW₁ hW₂
  have hnear : (lowerUnipotent p) ⁻¹' W₀ ∈ 𝓝 (0 : ℝ) := by
    apply (continuous_lowerUnipotent p).continuousAt.preimage_mem_nhds
    rwa [lowerUnipotent_zero]
  obtain ⟨a, ha, haNear⟩ := Metric.mem_nhds_iff.mp hnear
  have hsmallUnipotent {t : ℝ} (ht : |t| < a) : lowerUnipotent p t ∈ W₀ :=
    haNear (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  let E := Real.exp 2
  have hE : 0 < E := Real.exp_pos _
  let ε := a / (2 * E)
  have hε : 0 < ε := div_pos ha (by positivity)
  let J : Set (Ambient p) := (fun g : Ambient p => g.1 1 0) ⁻¹' Ioo (-ε) ε
  have hJ : J ∈ 𝓝 (1 : Ambient p) := by
    have hcont' : Continuous fun g : Ambient p => g.1 1 0 := (continuous_entry 1 0).comp continuous_fst
    apply (isOpen_Ioo.preimage hcont').mem_nhds
    change (1 : SL(2, ℝ)) 1 0 ∈ Ioo (-ε) ε
    simpa using (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε, hε⟩)
  let V := W₀ ∩ J
  refine ⟨ε, V, hε, inter_mem hW₀ hJ, ?_⟩
  intro ξ η n hstart htrapped hclose
  have hparam (j : ℕ) (hj : j ≤ n) :
      |Real.exp (2 * (j : ℝ)) * (η - ξ)| < ε := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
      let t := Real.exp (2 * ((j + 1 : ℕ) : ℝ)) * (η - ξ)
      have ht : |t| < a := by
        have hScale : Real.exp (2 * ((j + 1 : ℕ) : ℝ)) = E * Real.exp (2 * (j : ℝ)) := by
          rw [Nat.cast_succ, show 2 * ((j : ℝ) + 1) = 2 + 2 * (j : ℝ) by ring, Real.exp_add]
        have hEq : E * ε = a / 2 := by dsimp only [ε]; field_simp [hE.ne']
        have hsmall := mul_lt_mul_of_pos_left (ih (Nat.le_of_succ_le hj)) hE
        rw [hEq] at hsmall
        have heq : |t| = E * |Real.exp (2 * (j : ℝ)) * (η - ξ)| := by
          dsimp only [t]
          rw [hScale, mul_assoc, abs_mul, abs_of_pos hE]
        rw [heq]
        exact hsmall.trans (by linarith)
      obtain ⟨v, hv, hvg⟩ := hclose (j + 1) hj
      have hrel := sliceOrbit_relative p (j + 1) ξ η
      have hfix : (v⁻¹ * lowerUnipotent p t) • realSliceOrbit p ξ (j + 1) = realSliceOrbit p ξ (j + 1) := by
        rw [mul_smul, hrel, ← hvg, inv_smul_smul]
      have hw : v⁻¹ * lowerUnipotent p t ∈ W := hWmul v (lowerUnipotent p t) hv.1.1 (hsmallUnipotent ht).2
      have heq := hstab _ (htrapped (j + 1) hj) _ hw hfix
      have hvEq : lowerUnipotent p t = v := by
        calc
          lowerUnipotent p t = v * (v⁻¹ * lowerUnipotent p t) := (mul_inv_cancel_left v _).symm
          _ = v := by rw [heq, mul_one]
      have hvJ : v.1 1 0 ∈ Ioo (-ε) ε := hv.2
      rw [← hvEq, lowerUnipotent_entry] at hvJ
      exact abs_lt.mpr hvJ
  have hlast := hparam n le_rfl
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm] at hlast
  exact (lt_div_iff₀ (Real.exp_pos _)).mpr hlast

private theorem dimH_zero_of_exponential_ball_covers (S : Set ℝ) (ε : ℝ) (hε : 0 < ε)
    (hcover : ∀ d : ℝ, 0 < d → ∃ M : ℝ≥0, ∀ n : ℕ, ∃ B : Finset ℝ,
      (B.card : ℝ) ≤ (M : ℝ) * Real.exp (d * (n : ℝ)) ∧
      S ⊆ ⋃ b ∈ B, Metric.ball b (ε / Real.exp (2 * (n : ℝ)))) : dimH S = 0 := by
  classical
  apply le_antisymm (dimH_le ?_) zero_le
  intro d hTop
  by_contra! hNonzero
  have hd : (0 : ℝ) < d := by exact_mod_cast hNonzero
  obtain ⟨M, hM⟩ := hcover d hd
  choose B hB hCover using hM
  let radius (n : ℕ) := ε / Real.exp (2 * (n : ℝ))
  have hRadius (n : ℕ) : 0 < radius n := div_pos hε (Real.exp_pos _)
  have hScale (n : ℕ) : 2 * radius n = (2 * ε) * Real.exp (-(2 * (n : ℝ))) := by
    dsimp only [radius]
    rw [Real.exp_neg, div_eq_mul_inv, mul_assoc]
  have h2n : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun n : ℕ => Real.exp (-(2 * (n : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp h2n
  have hScaled : Tendsto (fun n : ℕ => 2 * ε * Real.exp (-(2 * (n : ℝ)))) atTop (𝓝 (2 * ε * 0)) :=
    tendsto_const_nhds.mul hExp
  have hRadiusLimit : Tendsto (fun n => 2 * radius n) atTop (𝓝 0) := by
    simpa only [hScale, mul_zero] using hScaled
  have hDiamLimit : Tendsto (fun n => ENNReal.ofReal (2 * radius n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRadiusLimit
  let t (n : ℕ) (b : B n) := Metric.ball (b : ℝ) (radius n)
  have hDiam (n : ℕ) (b : B n) : Metric.ediam (t n b) ≤ ENNReal.ofReal (2 * radius n) := by
    apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    exact (dist_triangle_right x y (b : ℝ)).trans (by
      exact (add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).le.trans_eq (two_mul _).symm)
  have hFamily : ∀ n, S ⊆ ⋃ i, t n i := by
    intro n x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hCover n hx)
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb⟩
  let total (n : ℕ) : ℝ≥0∞ := ∑ b : B n, (Metric.ediam (t n b)) ^ (d : ℝ)
  have hMeasure : μH[(d : ℝ)] S ≤ liminf total atTop :=
    MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum _ _ _ hDiamLimit t
      (Eventually.of_forall hDiam) (Eventually.of_forall hFamily)
  let bound := ENNReal.ofReal ((M : ℝ) * (2 * ε) ^ (d : ℝ))
  have hTotal (n : ℕ) : total n ≤ bound := by
    calc
      total n ≤ ∑ _b : B n, (ENNReal.ofReal (2 * radius n)) ^ (d : ℝ) :=
        Finset.sum_le_sum fun b _ => ENNReal.rpow_le_rpow (hDiam n b) hd.le
      _ = (B n).card * (ENNReal.ofReal (2 * radius n)) ^ (d : ℝ) := by
        simp [nsmul_eq_mul]
      _ = ENNReal.ofReal ((B n).card * (2 * radius n) ^ (d : ℝ)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_pos (mul_pos zero_lt_two (hRadius n))]
      _ ≤ bound := by
        apply ENNReal.ofReal_le_ofReal
        calc
          (B n).card * (2 * radius n) ^ (d : ℝ) ≤
              ((M : ℝ) * Real.exp (d * (n : ℝ))) * (2 * radius n) ^ (d : ℝ) :=
            mul_le_mul_of_nonneg_right (hB n) (by positivity)
          _ = (M : ℝ) * (2 * ε) ^ (d : ℝ) * Real.exp (-((d : ℝ) * (n : ℝ))) := by
            rw [hScale, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
            rw [mul_mul_mul_comm, ← Real.exp_add]
            have heq : (d : ℝ) * (n : ℝ) + -(2 * (n : ℝ)) * (d : ℝ) = -((d : ℝ) * (n : ℝ)) := by ring
            rw [heq]
          _ ≤ (M : ℝ) * (2 * ε) ^ (d : ℝ) := by
            have hExpLe : Real.exp (-((d : ℝ) * (n : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            exact (mul_le_mul_of_nonneg_left hExpLe (by positivity)).trans_eq (mul_one _)
  have hLim : liminf total atTop ≤ bound := liminf_le_of_frequently_le'
    (Eventually.of_forall hTotal).frequently
  have hContr := hMeasure.trans hLim
  rw [hTop] at hContr
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hContr)

/-- Subexponential counts for finite covers by orbit segments. Each
center is within `ε` in the initial slice parameter. -/
def HasSubexponentialOrbitCovers (p : ℕ) [Fact p.Prime] (S : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ V : Set (Ambient p), V ∈ 𝓝 (1 : Ambient p) →
    ∀ d : ℝ, 0 < d → ∃ M : ℝ≥0, ∀ n : ℕ, ∃ B : Finset ℝ,
      (B.card : ℝ) ≤ (M : ℝ) * Real.exp (d * (n : ℝ)) ∧
      ∀ ξ ∈ S, ∃ η ∈ B, |η - ξ| < ε ∧
        ∀ j ≤ n, ∃ v ∈ V, v • realSliceOrbit p ξ j = realSliceOrbit p η j

theorem dimH_zero_of_subexponential_orbit_covers (p : ℕ) [Fact p.Prime]
    (K : Set (Ambient p ⧸ (diagonal p).range)) (hK : IsCompact K)
    (S : Set ℝ) (hTrapped : ∀ ξ ∈ S, ∀ n, realSliceOrbit p ξ n ∈ K)
    (hCount : HasSubexponentialOrbitCovers p S) : dimH S = 0 := by
  obtain ⟨ε, V, hε, hV, hClose⟩ := close_orbits_contract_parameters p hK
  apply dimH_zero_of_exponential_ball_covers S ε hε
  intro d hd
  obtain ⟨M, hM⟩ := hCount ε hε V hV d hd
  refine ⟨M, fun n => ?_⟩
  obtain ⟨B, hB, hCov⟩ := hM n
  refine ⟨B, hB, ?_⟩
  intro ξ hξ
  obtain ⟨η, hη, hInitial, hRelated⟩ := hCov ξ hξ
  have hSmall := hClose ξ η n hInitial (fun j _ => hTrapped ξ hξ j) hRelated
  apply mem_iUnion₂.mpr
  refine ⟨η, hη, ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hSmall

/-- The trapped parameters in the unit slice of the full cone. -/
def ConeTrappedSlice (p : ℕ) [Fact p.Prime]
    (K : Set (Ambient p ⧸ (diagonal p).range)) : Set ℝ :=
  {ξ | ξ ∈ Set.Icc 0 1 ∧ ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r),
    QuotientGroup.mk (coneElement p ξ m r hr) ∈ K}

/-- The exact zero-dimensional cone-slice conclusion follows from the
subexponential dynamical cover estimate. -/
theorem cone_trapped_dimH_zero_of_subexponential (p : ℕ) [Fact p.Prime]
    (K : Set (Ambient p ⧸ (diagonal p).range)) (hK : IsCompact K)
    (hCount : HasSubexponentialOrbitCovers p (ConeTrappedSlice p K)) :
    dimH (ConeTrappedSlice p K) = 0 := by
  apply dimH_zero_of_subexponential_orbit_covers p K hK _ _ hCount
  intro ξ hξ n
  rw [realSliceOrbit_eq_cone]
  exact hξ.2 _ _ _

end BugeaudCompactTrapping

end

/- BugeaudEntropyCovers -/
section

/-
Vanishing cover entropy gives subexponentially many orbit covers of the
real slice, with centers in the slice and initially close in the parameter.
This is the finite-cover part of Einsiedler–Kleinbock, Proposition 4.1.
-/

namespace BugeaudEntropyCovers

open Set Filter Topology UniformSpace Dynamics
open scoped MatrixGroups NNReal ENNReal SetRel Uniformity

/-- Turn zero cover entropy into exponential bounds with arbitrarily
small exponent and a single constant valid at every time. -/
theorem exists_card_le_exp_of_coverEntropy_le_zero {X : Type*} [UniformSpace X]
    (T : X → X) (F : Set X) (hF : IsCompact F) (hInv : MapsTo T F F)
    (hEntropy : coverEntropy T F ≤ 0) {U : SetRel X X} (hU : U ∈ 𝓤 X)
    {d : ℝ} (hd : 0 < d) :
    ∃ M : ℝ≥0, ∀ n : ℕ, ∃ C : Finset X, IsDynCoverOf T F U n C ∧
      (C.card : ℝ) ≤ (M : ℝ) * Real.exp (d * (n : ℝ)) := by
  classical
  have hex (n : ℕ) := (coverMincard_finite_iff T F U n).mp
    (coverMincard_finite_of_isCompact_invariant hF hInv hU n)
  choose C hC hcard using hex
  have hg : coverEntropyEntourage T F U < (d : EReal) :=
    ((coverEntropyEntourage_le_coverEntropy T F hU).trans hEntropy).trans_lt
      (by exact_mod_cast hd)
  have he := ExpGrowth.eventually_le_exp hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let M : ℝ≥0 := max ((C N).card : ℝ≥0) 1
  refine ⟨M, fun n => ⟨C n, hC n, ?_⟩⟩
  have hM : (1 : ℝ) ≤ M := NNReal.one_le_coe.mpr (le_max_right ((C N).card : ℝ≥0) 1)
  have hCN : ((C N).card : ℝ) ≤ M := by
    simpa only [NNReal.coe_natCast] using
      (NNReal.coe_le_coe.mpr (le_max_left ((C N).card : ℝ≥0) 1))
  have he₁ : 1 ≤ Real.exp (d * (n : ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  by_cases hn : N ≤ n
  · have hb := hN n hn
    change (coverMincard T F U n : ℝ≥0∞) ≤ EReal.exp ((d : EReal) * (n : EReal)) at hb
    rw [← hcard n, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at hb
    exact ((ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hb).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) hM)
  · have hsmall : (C n).card ≤ (C N).card := by
      have h : coverMincard T F U n ≤ coverMincard T F U N :=
        coverMincard_monotone_time T F U (Nat.le_of_not_ge hn)
      rw [← hcard n, ← hcard N] at h
      exact_mod_cast h
    exact ((show ((C n).card : ℝ) ≤ (C N).card by exact_mod_cast hsmall).trans hCN).trans
      (le_mul_of_one_le_right (by positivity) he₁)

/-- Recenter a dynamical cover on a bounded real parameter set. A fixed
finite family of small parameter balls bounds the additional covering cost. -/
theorem exists_parameter_covers_of_coverEntropy_le_zero {X : Type*} [UniformSpace X]
    (T : X → X) (F : Set X) (hF : IsCompact F) (hInv : MapsTo T F F)
    (hEntropy : coverEntropy T F ≤ 0) {S D : Set ℝ} (hD : IsCompact D) (hSD : S ⊆ D)
    (φ : S → X) (hφ : ∀ x, φ x ∈ F) {U : SetRel X X} (hU : U ∈ 𝓤 X)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    ∃ M : ℝ≥0, ∀ n : ℕ, ∃ B : Finset ℝ,
      (B.card : ℝ) ≤ (M : ℝ) * Real.exp (d * (n : ℝ)) ∧ (↑B : Set ℝ) ⊆ S ∧
      ∀ ξ : S, ∃ η : S, (η : ℝ) ∈ B ∧ |(η : ℝ) - ξ| < ε ∧
        ∀ j ≤ n, (T^[j] (φ ξ), T^[j] (φ η)) ∈ U := by
  classical
  obtain ⟨W, hW, hWs, hWU⟩ := comp_symm_of_uniformity hU
  obtain ⟨L, hL⟩ := exists_card_le_exp_of_coverEntropy_le_zero T F hF hInv hEntropy hW hd
  obtain ⟨A, -, hFinite, hCover⟩ := hD.finite_cover_balls (half_pos hε)
  let A₀ := hFinite.toFinset
  let e : ℝ≥0 := ⟨Real.exp d, Real.exp_nonneg d⟩
  refine ⟨(A₀.card : ℝ≥0) * L * e, fun n => ?_⟩
  obtain ⟨C, hC, hCcard⟩ := hL (n + 1)
  let fits (b : X × ℝ) (x : S) : Prop :=
    dist (x : ℝ) b.2 < ε / 2 ∧ (φ x, b.1) ∈ dynEntourage T W (n + 1)
  let I := (C ×ˢ A₀).filter fun b => ∃ x : S, fits b x
  have hex (b : I) : ∃ x : S, fits b.val x := (Finset.mem_filter.mp b.property).2
  choose select hselect using hex
  let B := I.attach.image fun b => ((select b : S) : ℝ)
  have hBcard : B.card ≤ C.card * A₀.card := by
    calc
      _ ≤ I.attach.card := Finset.card_image_le
      _ = I.card := Finset.card_attach
      _ ≤ (C ×ˢ A₀).card := Finset.card_filter_le _ _
      _ = _ := Finset.card_product _ _
  refine ⟨B, ?_, ?_, ?_⟩
  · calc
      (B.card : ℝ) ≤ (C.card : ℝ) * A₀.card := by exact_mod_cast hBcard
      _ ≤ ((L : ℝ) * Real.exp (d * ((n + 1 : ℕ) : ℝ))) * A₀.card :=
        mul_le_mul_of_nonneg_right hCcard (by positivity)
      _ = _ := by
        push_cast
        rw [mul_add, mul_one, Real.exp_add]
        change (L : ℝ) * (Real.exp (d * (n : ℝ)) * Real.exp d) * A₀.card =
          (A₀.card : ℝ) * L * Real.exp d * Real.exp (d * (n : ℝ))
        ring
  · intro y hy
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (select b).property
  · intro ξ
    obtain ⟨c, hc, hξc⟩ := hC (hφ ξ)
    obtain ⟨a, ha, hξa⟩ := mem_iUnion₂.mp (hCover (hSD ξ.property))
    have ha₀ : a ∈ A₀ := hFinite.mem_toFinset.mpr ha
    let i : I := ⟨(c, a), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_coe.mp hc, ha₀⟩, ξ, hξa, hξc⟩⟩
    let η := select i
    have hη := hselect i
    refine ⟨η, Finset.mem_image_of_mem _ (Finset.mem_attach _ i), ?_, ?_⟩
    · have hηa : dist (η : ℝ) a < ε / 2 := hη.1
      have hξa' : dist (ξ : ℝ) a < ε / 2 := hξa
      rw [← Real.dist_eq]
      exact (dist_triangle_right (η : ℝ) (ξ : ℝ) a).trans_lt (by linarith)
    · intro j hj
      have hx := mem_dynEntourage.mp hξc j (Nat.lt_succ_of_le hj)
      have hy := mem_dynEntourage.mp hη.2 j (Nat.lt_succ_of_le hj)
      exact hWU (SetRel.prodMk_mem_comp hx (hWs hy))

open BugeaudStrongApproximation BugeaudCompactTrapping

/-- The uniformity of a compact coset family contains the relation
defined by movement by an arbitrary identity neighborhood. -/
theorem compact_action_relation_mem_uniformity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) [T2Space (G ⧸ Γ)]
    {K : Set (G ⧸ Γ)} (hK : IsCompact K) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    letI : UniformSpace K := uniformSpaceOfCompactR1
    {z : K × K | ∃ v ∈ V, v • (z.1 : G ⧸ Γ) = z.2} ∈ 𝓤 K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : UniformSpace K := uniformSpaceOfCompactR1
  obtain ⟨U, hUV, hUO, hU₁⟩ := mem_nhds_iff.mp hV
  let R : SetRel K K := {z | ∃ u ∈ U, u • (z.1 : G ⧸ Γ) = z.2}
  have hO : IsOpen R :=
    (isOpen_quotient_action_relation Γ hUO).preimage
      (continuous_subtype_val.prodMap continuous_subtype_val)
  have hR : R ∈ 𝓤 K := by
    rw [← nhdsSet_diagonal_eq_uniformity, mem_nhdsSet_iff_forall]
    rintro ⟨x, y⟩ (hxy : x = y)
    subst y
    exact hO.mem_nhds ⟨1, hU₁, one_smul G _⟩
  exact mem_of_superset hR fun _ ⟨u, hu, he⟩ => ⟨u, hUV hu, he⟩

open Matrix.SpecialLinearGroup

private theorem diag2_product {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    diag2 a ha * diag2 b hb = diag2 (a * b) (mul_ne_zero ha hb) := by
  apply Subtype.ext
  rw [coe_mul, diag2_coe, diag2_coe, diag2_coe, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [mul_comm]

private theorem diag2_identity {F : Type*} [Field F] :
    diag2 (1 : F) one_ne_zero = 1 := by
  apply Subtype.ext
  rw [diag2_coe', coe_one, inv_one, Matrix.one_fin_two]

theorem realTime_zero (p : ℕ) [Fact p.Prime] : realTime p 0 = 1 := by
  apply Prod.ext
  · simp [realTime, diag2_identity]
  · rfl

theorem realTime_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    realTime p (n + 1) = realTime p 1 * realTime p n := by
  apply Prod.ext
  · have h (t : ℝ) : (Real.exp t)⁻¹ ≠ 0 := inv_ne_zero (Real.exp_ne_zero t)
    change diag2 (Real.exp ((n + 1 : ℕ) : ℝ))⁻¹ (h _) =
      diag2 (Real.exp (1 : ℕ))⁻¹ (h _) * diag2 (Real.exp (n : ℝ))⁻¹ (h _)
    rw [diag2_product]
    congr 1
    push_cast
    rw [Real.exp_add, mul_inv_rev]
  · simp [realTime]

/-- The arithmetic real/p-adic coset space. -/
abbrev SliceQuotient (p : ℕ) [Fact p.Prime] := Ambient p ⧸ (diagonal p).range

local instance sliceQuotient_t2Space (p : ℕ) [Fact p.Prime] : T2Space (SliceQuotient p) := by
  let : DiscreteTopology ((diagonal p).range) := discrete_diagonal p
  exact QuotientGroup.instT2Space

/-- Left translation by real time one restricted to a forward invariant set. -/
noncomputable def realTranslation (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (hInv : MapsTo (fun x => realTime p 1 • x) K K) (x : K) : K :=
  ⟨realTime p 1 • (x : SliceQuotient p), hInv x.property⟩

theorem continuous_realTranslation (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (hInv : MapsTo (fun x => realTime p 1 • x) K K) :
    Continuous (realTranslation p K hInv) :=
  ((continuous_const_smul (realTime p 1)).comp continuous_subtype_val).subtype_mk
    (fun x => hInv x.property)

private theorem realTranslation_iterate (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (hInv : MapsTo (fun x => realTime p 1 • x) K K) (ξ : ℝ)
    (hξ : realSliceOrbit p ξ 0 ∈ K) (n : ℕ) :
    (((realTranslation p K hInv)^[n]) ⟨realSliceOrbit p ξ 0, hξ⟩ : SliceQuotient p) =
      realSliceOrbit p ξ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change realTime p 1 • ((realTranslation p K hInv)^[n]
      ⟨realSliceOrbit p ξ 0, hξ⟩ : SliceQuotient p) = realSliceOrbit p ξ (n + 1)
    rw [ih]
    change QuotientGroup.mk (s := (diagonal p).range)
        (realTime p 1 * (realTime p n * lowerUnipotent p ξ)) =
      QuotientGroup.mk (realTime p (n + 1) * lowerUnipotent p ξ)
    rw [realTime_succ p n, mul_assoc]

/-- Cover entropy of the real time-one translation in the canonical
uniformity of a compact forward invariant coset set. -/
noncomputable def compactRealEntropy (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (hK : IsCompact K) (hInv : MapsTo (fun x => realTime p 1 • x) K K) : EReal :=
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : UniformSpace K := uniformSpaceOfCompactR1
  coverEntropy (realTranslation p K hInv) univ

/-- A compact invariant set with zero cover entropy gives precisely the
subexponential orbit cover estimate used by the real-slice exit argument. -/
theorem hasSubexponentialOrbitCovers_of_coverEntropy_le_zero (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    (hInv : MapsTo (fun x => realTime p 1 • x) K K)
    (hEntropy : compactRealEntropy p K hK hInv ≤ 0)
    (S : Set ℝ) (hS : S ⊆ Icc 0 1)
    (hSlice : ∀ ξ ∈ S, realSliceOrbit p ξ 0 ∈ K) :
    HasSubexponentialOrbitCovers p S := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : UniformSpace K := uniformSpaceOfCompactR1
  intro ε hε V hV d hd
  let φ : S → K := fun ξ => ⟨realSliceOrbit p ξ 0, hSlice ξ ξ.property⟩
  let U : SetRel K K := {z | ∃ v ∈ V, v • (z.1 : SliceQuotient p) = z.2}
  have hU : U ∈ 𝓤 K := compact_action_relation_mem_uniformity (diagonal p).range hK hV
  obtain ⟨M, hM⟩ := exists_parameter_covers_of_coverEntropy_le_zero
    (realTranslation p K hInv) univ isCompact_univ (fun _ _ => mem_univ _) hEntropy
    isCompact_Icc hS φ (fun _ => mem_univ _) hU hε hd
  refine ⟨M, fun n => ?_⟩
  obtain ⟨B, hB, -, hCov⟩ := hM n
  refine ⟨B, hB, fun ξ hξ => ?_⟩
  obtain ⟨η, hηB, hε', hOrbit⟩ := hCov ⟨ξ, hξ⟩
  refine ⟨η, hηB, hε', fun j hj => ?_⟩
  obtain ⟨v, hv, hEq⟩ := hOrbit j hj
  refine ⟨v, hv, ?_⟩
  change v • (((realTranslation p K hInv)^[j]) (φ ⟨ξ, hξ⟩) : SliceQuotient p) =
    (((realTranslation p K hInv)^[j]) (φ η) : SliceQuotient p) at hEq
  simpa only [φ, realTranslation_iterate] using hEq

/-- The diagonal cone action, separated from the initial real unipotent. -/
noncomputable def coneTime (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (r : ℝ) (hr : 1 ≤ r) : Ambient p :=
  (diag2 (r * (p : ℝ) ^ m)⁻¹ (inv_ne_zero (mul_ne_zero
      (zero_lt_one.trans_le hr).ne' (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))),
    diag2 ((p : ℚ_[p]) ^ m)⁻¹
      (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))))

theorem coneElement_eq_coneTime (p : ℕ) [Fact p.Prime] (ξ : ℝ) (m : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    coneElement p ξ m r hr = coneTime p m r hr * lowerUnipotent p ξ := by
  apply Prod.ext
  · rfl
  · simp [coneElement, coneTime, lowerUnipotent]

theorem coneTime_mul (p : ℕ) [hp : Fact p.Prime] (m k : ℕ) (r s : ℝ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) :
    coneTime p m r hr * coneTime p k s hs =
      coneTime p (m + k) (r * s) (one_le_mul_of_one_le_of_one_le hr hs) := by
  apply Prod.ext
  · simp only [coneTime, Prod.fst_mul, diag2_product]
    congr 1
    rw [← mul_inv_rev, pow_add]
    congr 1
    ring
  · simp only [coneTime, Prod.snd_mul, diag2_product]
    congr 1
    rw [pow_add, mul_inv_rev, mul_comm]

theorem coneTime_realTime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    coneTime p 0 (Real.exp n) (Real.one_le_exp_iff.mpr (Nat.cast_nonneg n)) = realTime p n := by
  apply Prod.ext <;> simp [coneTime, realTime, diag2_identity]

private theorem coneTime_zero_one (p : ℕ) [Fact p.Prime] :
    coneTime p 0 1 le_rfl = 1 := by
  apply Prod.ext <;> simp [coneTime, diag2_identity]

/-- Points in the quotient whose full forward cone stays in the compact
trapping region. This is the invariant compact set used in the entropy input. -/
def ConeTrappingCore (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p)) : Set (SliceQuotient p) :=
  {x | ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), coneTime p m r hr • x ∈ K}

theorem isCompact_coneTrappingCore (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (hK : IsCompact K) : IsCompact (ConeTrappingCore p K) := by
  have hClosed : IsClosed (ConeTrappingCore p K) := by
    have heq : ConeTrappingCore p K =
        ⋂ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), (fun x => coneTime p m r hr • x) ⁻¹' K := by
      ext x
      simp [ConeTrappingCore]
    rw [heq]
    exact isClosed_iInter fun m => isClosed_iInter fun r => isClosed_iInter fun hr =>
      hK.isClosed.preimage (continuous_const_smul _)
  apply hK.of_isClosed_subset hClosed
  intro x hx
  have h := hx 0 1 le_rfl
  simpa only [coneTime_zero_one p, one_smul] using h

/-- The full cone acts forward on the trapped core. -/
theorem coneTrappingCore_invariant (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (k : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    MapsTo (fun x => coneTime p k s hs • x) (ConeTrappingCore p K) (ConeTrappingCore p K) := by
  intro x hx m r hr
  rw [← mul_smul, coneTime_mul]
  exact hx _ _ _

theorem coneTrappingCore_real_invariant (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p)) :
    MapsTo (fun x => realTime p 1 • x) (ConeTrappingCore p K) (ConeTrappingCore p K) := by
  rw [← coneTime_realTime p 1]
  exact coneTrappingCore_invariant p K 0 (Real.exp ((1 : ℕ) : ℝ)) _

theorem realSliceOrbit_zero_mem_core (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    {ξ : ℝ} (hξ : ξ ∈ ConeTrappedSlice p K) :
    realSliceOrbit p ξ 0 ∈ ConeTrappingCore p K := by
  intro m r hr
  rw [realSliceOrbit, realTime_zero, one_mul]
  change QuotientGroup.mk (s := (diagonal p).range)
    (coneTime p m r hr * lowerUnipotent p ξ) ∈ K
  rw [← coneElement_eq_coneTime]
  exact hξ.2 m r hr

/-- The Hausdorff dimension conclusion for each trapped slice follows
from zero cover entropy of the full forward trapped core. -/
theorem cone_trapped_dimH_zero_of_coverEntropy_le_zero (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    (hEntropy : compactRealEntropy p (ConeTrappingCore p K)
      (isCompact_coneTrappingCore p K hK) (coneTrappingCore_real_invariant p K) ≤ 0) :
    dimH (ConeTrappedSlice p K) = 0 := by
  apply cone_trapped_dimH_zero_of_subexponential p K hK
  exact hasSubexponentialOrbitCovers_of_coverEntropy_le_zero p (ConeTrappingCore p K)
    (isCompact_coneTrappingCore p K hK) (coneTrappingCore_real_invariant p K) hEntropy
    _ (fun _ hx => hx.1) (fun _ hx => realSliceOrbit_zero_mem_core p K hx)

end BugeaudEntropyCovers

end

/- BugeaudConeMeasureAveraging -/
section

/- Compact averaging for the concrete real and p-adic diagonal cone. -/

namespace Bugeaud

open Set MeasureTheory Topology TopologicalSpace
open BugeaudStrongApproximation BugeaudCompactTrapping BugeaudEntropyCovers

local instance (p : ℕ) [Fact p.Prime] : T2Space (SliceQuotient p) :=
  sliceQuotient_t2Space p

/-- A nonnegative p-adic index and a real scaling factor at least one. -/
abbrev ConeParameter := ℕ × {r : ℝ // 1 ≤ r}

/-- The diagonal cone acts by continuous maps on the trapped core. -/
noncomputable def compactConeAction (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (a : ConeParameter) : C(ConeTrappingCore p K, ConeTrappingCore p K) where
  toFun x := ⟨coneTime p a.1 a.2 a.2.property • x.val,
    coneTrappingCore_invariant p K a.1 a.2 a.2.property x.property⟩
  continuous_toFun := ((continuous_const_smul _).comp continuous_subtype_val).subtype_mk _

theorem compactConeAction_commute (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (a b : ConeParameter) :
    Function.Commute (compactConeAction p K a) (compactConeAction p K b) := by
  intro x
  apply Subtype.ext
  change coneTime p a.1 a.2 a.2.property • (coneTime p b.1 b.2 b.2.property • x.val) =
    coneTime p b.1 b.2 b.2.property • (coneTime p a.1 a.2 a.2.property • x.val)
  simp only [← mul_smul,coneTime_mul]
  congr 1
  simp only [Nat.add_comm a.1 b.1,mul_comm (a.2 : ℝ) (b.2 : ℝ)]

theorem coneCoreMetrizable (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (hK : IsCompact K) : MetrizableSpace (ConeTrappingCore p K) := by
  let : SeparableSpace ℚ_[p] := SeparableSpace.of_denseRange (fun q : ℚ => (q : ℚ_[p]))
    (Padic.denseRange_ratCast p)
  let : SecondCountableTopology ℚ_[p] := inferInstance
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℚ_[p]))
  let : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℚ_[p])).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (SliceQuotient p) :=
    (QuotientGroup.isQuotientMap_mk (diagonal p).range).secondCountableTopology
      QuotientGroup.isOpenMap_coe
  let : CompactSpace (ConeTrappingCore p K) :=
    isCompact_iff_compactSpace.mp (isCompact_coneTrappingCore p K hK)
  infer_instance

/-- Closed Cesàro-stable families of probabilities on a compact trapped
core contain a probability invariant under the entire forward cone. -/
theorem exists_invariant_probability_of_closed_cone_family (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    [MeasurableSpace (ConeTrappingCore p K)] [BorelSpace (ConeTrappingCore p K)]
    (P : Set (ProbabilityMeasure (ConeTrappingCore p K))) (hP : IsClosed P) (hPne : P.Nonempty)
    (havg : ∀ (a : ConeParameter) (ν : ProbabilityMeasure (ConeTrappingCore p K)), ν ∈ P →
      ∀ n : ℕ, orbitCesaro (compactConeAction p K a) ν n ∈ P) :
    ∃ μ ∈ P, ∀ a : ConeParameter,
      μ.map (compactConeAction p K a).continuous.measurable.aemeasurable = μ := by
  let : CompactSpace (ConeTrappingCore p K) :=
    isCompact_iff_compactSpace.mp (isCompact_coneTrappingCore p K hK)
  let : MetrizableSpace (ConeTrappingCore p K) := coneCoreMetrizable p K hK
  exact exists_invariant_probability_of_commuting_family (compactConeAction p K)
    (compactConeAction_commute p K) P hP hPne havg

/-- An abstract form of the entropy contradiction on a compact trapped
core. The positive-entropy compactness and rigidity inputs are explicit. -/
theorem cone_trapped_dimH_zero_of_entropy_and_rigidity (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    [MeasurableSpace (ConeTrappingCore p K)] [BorelSpace (ConeTrappingCore p K)]
    (P : Set (ProbabilityMeasure (ConeTrappingCore p K))) (hP : IsClosed P)
    (hvar : 0 < compactRealEntropy p (ConeTrappingCore p K)
      (isCompact_coneTrappingCore p K hK) (coneTrappingCore_real_invariant p K) → P.Nonempty)
    (havg : ∀ (a : ConeParameter) (ν : ProbabilityMeasure (ConeTrappingCore p K)), ν ∈ P →
      ∀ n : ℕ, orbitCesaro (compactConeAction p K a) ν n ∈ P)
    (hno : ∀ μ ∈ P, ∃ a : ConeParameter,
      μ.map (compactConeAction p K a).continuous.measurable.aemeasurable ≠ μ) :
    dimH (ConeTrappedSlice p K) = 0 := by
  apply cone_trapped_dimH_zero_of_coverEntropy_le_zero p K hK
  by_contra! hpos
  obtain ⟨μ,hμ,hfix⟩ := exists_invariant_probability_of_closed_cone_family
    p K hK P hP (hvar hpos) havg
  obtain ⟨a,ha⟩ := hno μ hμ
  exact ha (hfix a)


/-- A probability invariant on the core gives an invariant probability on
the quotient that assigns full mass to the compact core. -/
theorem push_cone_invariant_probability_to_quotient (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    [MeasurableSpace (ConeTrappingCore p K)] [BorelSpace (ConeTrappingCore p K)]
    (μ : ProbabilityMeasure (ConeTrappingCore p K))
    (hμ : ∀ a : ConeParameter,
      μ.map (compactConeAction p K a).continuous.measurable.aemeasurable = μ) :
    ∃ ν : ProbabilityMeasure (SliceQuotient p),
      (ν : Measure (SliceQuotient p)) (ConeTrappingCore p K) = 1 ∧
      ∀ a : ConeParameter, MeasurePreserving
        (fun x : SliceQuotient p => coneTime p a.1 a.2 a.2.property • x)
        (ν : Measure (SliceQuotient p)) (ν : Measure (SliceQuotient p)) := by
  let j : ConeTrappingCore p K → SliceQuotient p := Subtype.val
  have hj : Measurable j := continuous_subtype_val.measurable
  let ν := μ.map hj.aemeasurable
  refine ⟨ν,?_,?_⟩
  · have hset : j ⁻¹' ConeTrappingCore p K = univ :=
      eq_univ_of_forall fun x => x.property
    rw [ProbabilityMeasure.map_apply' _ _ (isCompact_coneTrappingCore p K hK).isClosed.measurableSet,
      hset,measure_univ]
  · intro a
    let f : SliceQuotient p → SliceQuotient p := fun x => coneTime p a.1 a.2 a.2.property • x
    have hf : Measurable f := (continuous_const_smul _).measurable
    refine ⟨hf,?_⟩
    change ((μ : Measure (ConeTrappingCore p K)).map j).map f =
      (μ : Measure (ConeTrappingCore p K)).map j
    rw [Measure.map_map hf hj,
      show f ∘ j = j ∘ (compactConeAction p K a : ConeTrappingCore p K → ConeTrappingCore p K) from rfl,
      ← Measure.map_map hj (compactConeAction p K a).continuous.measurable]
    exact congrArg (Measure.map j) (congrArg Subtype.val (hμ a))


private def quotientMeasureStabilizer (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : Measure (SliceQuotient p)) : Subgroup (Ambient p) where
  carrier := {g | MeasurePreserving (fun x : SliceQuotient p => g • x) ν ν}
  one_mem' := by
    change MeasurePreserving (fun x : SliceQuotient p => (1 : Ambient p) • x) ν ν
    simp only [one_smul]
    exact MeasurePreserving.id ν
  mul_mem' := by
    intro g h hg hh
    change MeasurePreserving (fun x : SliceQuotient p => (g*h) • x) ν ν
    rw [show (fun x : SliceQuotient p => (g*h) • x) =
      (fun x : SliceQuotient p => g • x) ∘ (fun x : SliceQuotient p => h • x) from
        funext fun x => mul_smul g h x]
    exact hg.comp hh
  inv_mem' := by
    intro g hg
    let a : SliceQuotient p → SliceQuotient p := fun x => g • x
    let b : SliceQuotient p → SliceQuotient p := fun x => g⁻¹ • x
    have hma : Measurable a := (continuous_const_smul g).measurable
    have hmb : Measurable b := (continuous_const_smul g⁻¹).measurable
    have hba : b ∘ a = id := funext fun x => by
      change g⁻¹ • (g • x) = x
      rw [← mul_smul,inv_mul_cancel,one_smul]
    change MeasurePreserving b ν ν
    refine ⟨hmb,?_⟩
    calc
      ν.map b = (ν.map a).map b := by rw [hg.map_eq]
      _ = ν := by rw [Measure.map_map hmb hma,hba,Measure.map_id]

/-- A cone-invariant measure is invariant under the real scaling group
and every integral power of the p-adic generator. -/
theorem measurePreserving_diagonal_of_cone_invariant (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : Measure (SliceQuotient p))
    (hν : ∀ a : ConeParameter, MeasurePreserving
      (fun x : SliceQuotient p => coneTime p a.1 a.2 a.2.property • x) ν ν)
    (r : ℝ) (hr : 0 < r) (m : ℤ) :
    MeasurePreserving
      (fun x : SliceQuotient p =>
        (((Matrix.SpecialLinearGroup.diag2 r⁻¹ (inv_ne_zero hr.ne'),1) : Ambient p) *
          coneTime p 1 1 le_rfl ^ m) • x) ν ν := by
  let G := quotientMeasureStabilizer p ν
  have up : ∀ a : ConeParameter, coneTime p a.1 a.2 a.2.property ∈ G := hν
  have hg : coneTime p 1 1 le_rfl ∈ G := up (1,⟨1,le_rfl⟩)
  have hc : ∀ s : ℝ, (hs : 1 ≤ s) →
      ((Matrix.SpecialLinearGroup.diag2 s⁻¹ (inv_ne_zero (zero_lt_one.trans_le hs).ne'),1) :
        Ambient p) ∈ G := by
    intro s hs
    have H := up (0,⟨s,hs⟩)
    have he : coneTime p 0 s hs =
        ((Matrix.SpecialLinearGroup.diag2 s⁻¹ (inv_ne_zero (zero_lt_one.trans_le hs).ne'),1) :
          Ambient p) := by
      apply Prod.ext
      · simp [coneTime]
      · apply Subtype.ext
        simp [coneTime,Matrix.SpecialLinearGroup.diag2_coe']
        ext i j
        fin_cases i <;> fin_cases j <;> simp
    rwa [he] at H
  have hrG : (((Matrix.SpecialLinearGroup.diag2 r⁻¹ (inv_ne_zero hr.ne'),1) : Ambient p)) ∈ G := by
    by_cases h : 1 ≤ r
    · exact hc r h
    · have hInv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (le_of_not_ge h)
      have hh := G.inv_mem (hc r⁻¹ hInv)
      simpa only [Prod.inv_mk,Matrix.SpecialLinearGroup.diag2_inv,inv_one,inv_inv] using hh
  exact G.mul_mem hrG (G.zpow_mem hg m)

end Bugeaud

end

/- BugeaudEntropyBlocking -/
section

/- Blocking a subadditive array of orbit entropies at every possible
offset gives the sliding-window estimate in the variational principle. -/

namespace Bugeaud

open Finset

/-- The arithmetic block inequality used in the variational principle.
The two partial blocks cost at most twice the block width. -/
theorem sliding_window_entropy_bound (H : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h₀ : ∀ s n, 0 ≤ H s n)
    (hsub : ∀ s m n, H s (m+n) ≤ H s m + H (s+m) n)
    (hCbound : ∀ s n, H s n ≤ C*(n : ℝ))
    {n q : ℕ} (hq : 0 < q) (hqn : q ≤ n) :
    (q : ℝ)*H 0 n ≤ (∑ t ∈ range n, H t q) + 2*C*(q : ℝ)^2 := by
  classical
  have full (s k : ℕ) :
      H s (k*q) ≤ ∑ j ∈ range k, H (s+j*q) q := by
    induction k with
    | zero =>
      simpa using hCbound s 0
    | succ k ih =>
      rw [Nat.succ_mul,Finset.sum_range_succ]
      exact (hsub s (k*q) q).trans (add_le_add ih le_rfl)
  let K (s : ℕ) := (n-s)/q
  have hper (s : ℕ) (hs : s < q) :
      H 0 n ≤ (∑ j ∈ range (K s), H (s+j*q) q) + 2*C*(q : ℝ) := by
    let r := (n-s)%q
    have hr : r < q := Nat.mod_lt _ hq
    have hsplit : s + (K s*q+r) = n := by
      have hh := Nat.div_add_mod (n-s) q
      dsimp [K,r]
      rw [Nat.mul_comm ((n-s)/q) q,hh,Nat.add_sub_of_le (hs.le.trans hqn)]
    have hhead := hsub 0 s (K s*q+r)
    rw [hsplit,zero_add] at hhead
    have htail := hsub s (K s*q) r
    have hsR : (s : ℝ) ≤ q := by exact_mod_cast hs.le
    have hrR : (r : ℝ) ≤ q := by exact_mod_cast hr.le
    have hpart : C*(s : ℝ)+C*(r : ℝ) ≤ 2*C*(q : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hsR hrR) hC
      linarith only [h]
    linarith only [hhead,htail,hCbound 0 s,hCbound (s+K s*q) r,full s (K s),hpart]
  let T : Finset (Σ _ : ℕ, ℕ) := (range q).sigma fun s => range (K s)
  let F (a : Σ _ : ℕ, ℕ) := a.1+a.2*q
  have hm (a : Σ _ : ℕ, ℕ) (ha : a ∈ T) : F a ∈ range n := by
    obtain ⟨hs,hj⟩ := Finset.mem_sigma.mp ha
    have hs' := Finset.mem_range.mp hs
    have hj' := Finset.mem_range.mp hj
    have hjq := Nat.mul_lt_mul_of_pos_right hj' hq
    have hdiv : K a.1*q ≤ n-a.1 := Nat.div_mul_le_self _ _
    dsimp [F]
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn F ↑T := by
    intro a ha b hb he
    have hsA : a.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp ha).1
    have hsB : b.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hb).1
    have hmod (u : Σ _ : ℕ, ℕ) (h : u.1 < q) : F u % q = u.1 := by
      dsimp [F]
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
    have hfst : a.1 = b.1 := by
      simpa only [hmod a hsA,hmod b hsB] using congrArg (· % q) he
    have hsnd : a.2 = b.2 := by
      have hh : a.2*q = b.2*q := by dsimp [F] at he; omega
      exact Nat.eq_of_mul_eq_mul_right hq hh
    exact Sigma.ext hfst (heq_of_eq hsnd)
  have hcap :
      (∑ s ∈ range q, ∑ j ∈ range (K s), H (s+j*q) q) ≤ ∑ t ∈ range n, H t q := by
    have hEq : (∑ s ∈ range q, ∑ j ∈ range (K s), H (s+j*q) q) =
        ∑ a ∈ T, H (F a) q := by
      rw [Finset.sum_sigma']
    rw [hEq,← Finset.sum_image (f := fun t => H t q) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => by obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht; exact hm a ha)
      (fun t _ _ => h₀ t q)
  calc
    _ = ∑ _s ∈ range q, H 0 n := by simp
    _ ≤ ∑ s ∈ range q, ((∑ j ∈ range (K s), H (s+j*q) q) + 2*C*(q : ℝ)) :=
      sum_le_sum fun s hs => hper s (mem_range.mp hs)
    _ = (∑ s ∈ range q, ∑ j ∈ range (K s), H (s+j*q) q) + 2*C*(q : ℝ)^2 := by
      rw [sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add hcap le_rfl

end Bugeaud

end

/- BugeaudFiniteEntropy -/
section

/- Continuity of finite itinerary entropies at probabilities with
null partition boundaries, and upper semicontinuity of the resulting infimum. -/

namespace Bugeaud

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Shannon entropy of the specified finite family of cells. -/
noncomputable def finiteCellEntropy [Fintype ι] (cells : ι → Set X) (ν : ProbabilityMeasure X) : ℝ :=
  ∑ i : ι, Real.negMulLog (((ν : Measure X) (cells i)).toReal)

theorem continuousAt_finiteCellEntropy_of_null_frontiers [Fintype ι]
    [HasOuterApproxClosed X] (cells : ι → Set X) (ν : ProbabilityMeasure X)
    (hν : ∀ i, (ν : Measure X) (frontier (cells i)) = 0) :
    ContinuousAt (finiteCellEntropy cells) ν := by
  change Tendsto (fun μ : ProbabilityMeasure X => ∑ i : ι,
      Real.negMulLog (((μ : Measure X) (cells i)).toReal)) (𝓝 ν) (𝓝 (finiteCellEntropy cells ν))
  unfold finiteCellEntropy
  apply tendsto_finsetSum
  intro i _
  have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (L := 𝓝 ν) tendsto_id (hν i)
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top (ν : Measure X) (cells i))).tendsto.comp hmass
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp hreal

/-- The cell specified by a finite sequence of visits. -/
def itineraryCell (f : X → X) (cells : ι → Set X) {n : ℕ} (word : Fin n → ι) : Set X :=
  ⋂ t : Fin n, (f^[t.val]) ⁻¹' cells (word t)

theorem null_frontier_itineraryCell (f : X → X) (hf : Continuous f) (cells : ι → Set X)
    (ν : ProbabilityMeasure X) (hν : MeasurePreserving f (ν : Measure X) (ν : Measure X))
    (hcell : ∀ i, (ν : Measure X) (frontier (cells i)) = 0) {n : ℕ} (word : Fin n → ι) :
    (ν : Measure X) (frontier (itineraryCell f cells word)) = 0 := by
  let C (t : Fin n) : Set X := (f^[t.val]) ⁻¹' cells (word t)
  have hC (t : Fin n) : (ν : Measure X) (frontier (C t)) = 0 := by
    refine measure_mono_null ((hf.iterate t.val).frontier_preimage_subset _) ?_
    have h := hν.iterate t.val
    rw [← Measure.map_apply h.measurable isClosed_frontier.measurableSet,h.map_eq]
    exact hcell (word t)
  have hAll (S : Finset (Fin n)) :
      (ν : Measure X) (frontier (⋂ t ∈ S, C t)) = 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [← Finset.set_biInter_coe, Finset.coe_insert, Set.biInter_insert]
      exact null_frontier_inter (hC a) (by simpa only [Finset.set_biInter_coe] using ih)
  simpa only [itineraryCell,C,Finset.mem_univ,Set.iInter_true] using hAll Finset.univ

/-- The entropy rate of the given cells, expressed as the infimum of
normalized block entropies. -/
noncomputable def itineraryEntropyRate [Fintype ι] (f : X → X) (cells : ι → Set X)
    (ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨅ n : ℕ, ENNReal.ofReal (finiteCellEntropy
    (itineraryCell f cells (n := n+1)) ν / (n+1 : ℝ))

theorem upperSemicontinuousAt_itineraryEntropyRate [Fintype ι]
    [HasOuterApproxClosed X] (f : X → X) (hf : Continuous f) (cells : ι → Set X)
    (ν : ProbabilityMeasure X) (hν : MeasurePreserving f (ν : Measure X) (ν : Measure X))
    (hcell : ∀ i, (ν : Measure X) (frontier (cells i)) = 0) :
    UpperSemicontinuousAt (itineraryEntropyRate f cells) ν := by
  unfold itineraryEntropyRate
  apply upperSemicontinuousAt_iInf
  intro n
  exact (ENNReal.continuous_ofReal.continuousAt.comp
    ((continuousAt_finiteCellEntropy_of_null_frontiers (itineraryCell f cells) ν
      (null_frontier_itineraryCell f hf cells ν hν hcell)).div_const _)).upperSemicontinuousAt


private theorem negMulLog_le_crossEntropy (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    Real.negMulLog p ≤ -p * Real.log q + (q-p) := by
  by_cases h : p = 0
  · subst p
    simpa [Real.negMulLog] using hq
  · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm h)
    have hq' := hs hp'
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq' hp')
    rw [Real.log_div hq'.ne' hp'.ne'] at hlog
    have hh := mul_le_mul_of_nonneg_left hlog hp
    have hcancel : p*(q/p-1) = q-p := by field_simp [hp'.ne']
    rw [hcancel] at hh
    unfold Real.negMulLog
    linarith

/-- Subadditivity of Shannon entropy for the row and column marginals
of a finite joint distribution. -/
theorem sum_negMulLog_joint_le_marginals {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j) (hmass : ∑ i, ∑ j, p i j = 1) :
    (∑ i, ∑ j, Real.negMulLog (p i j)) ≤
      (∑ i, Real.negMulLog (∑ j, p i j)) + ∑ j, Real.negMulLog (∑ i, p i j) := by
  let R (i : α) := ∑ j, p i j
  let C (j : β) := ∑ i, p i j
  have hR : ∑ i, R i = 1 := hmass
  have hC : ∑ j, C j = 1 := by rw [← hmass, Finset.sum_comm]
  have hR₀ (i : α) : 0 ≤ R i := sum_nonneg fun j _ => hp i j
  have hC₀ (j : β) : 0 ≤ C j := sum_nonneg fun i _ => hp i j
  have hprod (i : α) (j : β) (h : 0 < p i j) : 0 < R i ∧ 0 < C j := by
    refine ⟨h.trans_le ?_,h.trans_le ?_⟩
    · exact Finset.single_le_sum (fun j _ => hp i j) (Finset.mem_univ j)
    · exact Finset.single_le_sum (fun i _ => hp i j) (Finset.mem_univ i)
  have he (i : α) (j : β) :
      -p i j*Real.log (R i*C j) = -(p i j)*Real.log (R i) + -(p i j)*Real.log (C j) := by
    by_cases h : p i j = 0
    · simp [h]
    · obtain ⟨hr,hc⟩ := hprod i j (lt_of_le_of_ne (hp i j) (Ne.symm h))
      rw [Real.log_mul hr.ne' hc.ne']
      ring
  have hmassProd : ∑ i, ∑ j, (R i*C j) = 1 := by
    simp only [← mul_sum,hC,mul_one,hR]
  have hrow :
      (∑ i, ∑ j, -(p i j)*Real.log (R i)) = ∑ i, Real.negMulLog (R i) := by
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,Finset.sum_neg_distrib]
    rfl
  have hcol :
      (∑ i, ∑ j, -(p i j)*Real.log (C j)) = ∑ j, Real.negMulLog (C j) := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,Finset.sum_neg_distrib]
    rfl
  calc
    _ ≤ ∑ i, ∑ j, (-p i j*Real.log (R i*C j)+(R i*C j-p i j)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        negMulLog_le_crossEntropy _ _ (hp i j) (mul_nonneg (hR₀ i) (hC₀ j))
          (fun h => let H := hprod i j h; mul_pos H.1 H.2)
    _ = _ := by
      simp only [he, sum_add_distrib, sum_sub_distrib, hrow,hcol,hmassProd,hmass,sub_self,add_zero]
      rfl

/-- Shannon entropy is concave under finite probability mixtures. -/
theorem sum_negMulLog_mixture_ge {α β : Type*} [Fintype β] (T : Finset α)
    (w : α → ℝ) (p : α → β → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (hws : ∑ i ∈ T, w i = 1) (hp : ∀ i ∈ T, ∀ j, 0 ≤ p i j) :
    (∑ i ∈ T, w i * ∑ j, Real.negMulLog (p i j)) ≤
      ∑ j, Real.negMulLog (∑ i ∈ T, w i*p i j) := by
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro j _
  exact Real.concaveOn_negMulLog.le_map_sum hw hws (fun i hi => hp i hi j)


/-- A compact metric probability space has finite Borel partitions of
arbitrarily small diameter whose cell boundaries all have measure zero. -/
theorem exists_small_null_frontier_partition {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (P : Fin n → Set Y),
      (∀ x : Y, ∃! i : Fin n, x ∈ P i) ∧
      (∀ i, MeasurableSet (P i)) ∧
      (∀ i, (ν : Measure Y) (frontier (P i)) = 0) ∧
      ∀ i x y, x ∈ P i → y ∈ P i → dist x y < ε := by
  classical
  have H (x : Y) : ∃ r : ℝ, 0 < r ∧ r < ε/3 ∧
      (ν : Measure Y) (frontier (Metric.ball x r)) = 0 := by
    obtain ⟨r,hr,hnull⟩ := exists_null_frontier_thickening (ν : Measure Y) {x}
      (a := 0) (b := ε/3) (by positivity)
    rw [Metric.thickening_singleton] at hnull
    exact ⟨r,hr.1,hr.2,hnull⟩
  choose r hrpos hrsmall hrnull using H
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun x => Metric.ball x (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (hrpos x)⟩)
  let n := Fintype.card ↥S
  let e : ↥S ≃ Fin n := Fintype.equivFin _
  let center (i : Fin n) : Y := (e.symm i).val
  let B (i : Fin n) : Set Y := Metric.ball (center i) (r (center i))
  have allB (x : Y) : ∃ i : Fin n, x ∈ B i := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hS (Set.mem_univ x))
    obtain ⟨hyS,hyx⟩ := mem_iUnion.mp hy
    refine ⟨e ⟨y,hyS⟩,?_⟩
    simpa [B,center] using hyx
  let earlier (i : Fin n) : Set Y := ⋃ j : Fin n, ⋃ _ : j < i, B j
  let P (i : Fin n) : Set Y := B i \ earlier i
  have inEarlier (i : Fin n) (x : Y) : x ∈ earlier i ↔ ∃ j : Fin n, j < i ∧ x ∈ B j := by
    simp [earlier]
  have finiteNull (T : Finset (Fin n)) :
      (ν : Measure Y) (frontier (⋃ j ∈ T, B j)) = 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [← Finset.set_biUnion_coe, Finset.coe_insert, Set.biUnion_insert]
      apply measure_mono_null ((frontier_union_subset _ _).trans
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
      have hh := measure_union_le (μ := (ν : Measure Y)) (frontier (B j))
        (frontier (⋃ t ∈ (T : Set (Fin n)), B t))
      rw [show (ν : Measure Y) (frontier (B j)) = 0 from hrnull _,
        show (ν : Measure Y) (frontier (⋃ t ∈ (T : Set (Fin n)), B t)) = 0 by
          simpa only [Finset.set_biUnion_coe] using ih,add_zero] at hh
      exact le_antisymm hh zero_le
  refine ⟨n,P,?_,?_,?_,?_⟩
  · intro x
    let T := Finset.univ.filter (fun j : Fin n => x ∈ B j)
    obtain ⟨j,hj⟩ := allB x
    have hT : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    let i := T.min' hT
    have hi : x ∈ B i := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have hmin (j : Fin n) (hj : x ∈ B j) : i ≤ j :=
      Finset.min'_le T j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    refine ⟨i,⟨hi,?_⟩,?_⟩
    · intro h
      obtain ⟨k,hki,hkx⟩ := (inEarlier i x).mp h
      exact hki.not_ge (hmin k hkx)
    · intro j hj
      have h := hmin j hj.1
      by_contra hji
      have hij : i < j := lt_of_le_of_ne h (Ne.symm hji)
      exact hj.2 ((inEarlier j x).mpr ⟨i,hij,hi⟩)
  · intro i
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet)
  · intro i
    have hEq : earlier i = ⋃ j ∈ Finset.univ.filter (fun j : Fin n => j < i), B j := by
      ext x
      simp only [inEarlier,Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    change (ν : Measure Y) (frontier (B i \ earlier i)) = 0
    rw [Set.sdiff_eq]
    exact null_frontier_inter (hrnull _) (by rw [frontier_compl,hEq]; exact finiteNull _)
  · intro i x y hx hy
    have hxB : dist x (center i) < r (center i) := hx.1
    have hyB : dist y (center i) < r (center i) := hy.1
    have hd := dist_triangle x (center i) y
    rw [dist_comm (center i) y] at hd
    linarith [hrsmall (center i)]


/-- Uniform empirical probability of a nonempty finite set. -/
noncomputable def empiricalProbability (E : Finset X) (hE : E.Nonempty) :
    ProbabilityMeasure X :=
  ⟨(PMF.uniformOfFinset E hE).toMeasure,inferInstance⟩

omit [TopologicalSpace X] [BorelSpace X] in
/-- Injective labels retain the entire entropy of the uniform empirical
probability on a finite sample. -/
theorem finiteCellEntropy_empirical_of_injective_labels [Fintype ι]
    (E : Finset X) (hE : E.Nonempty) (cells : ι → Set X) (label : X → ι)
    (hlabel : ∀ i, cells i = label ⁻¹' {i}) (hm : ∀ i, MeasurableSet (cells i))
    (hinj : Set.InjOn label ↑E) :
    finiteCellEntropy cells (empiricalProbability E hE) = Real.log (E.card : ℝ) := by
  classical
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have mass (i : ι) :
      (((empiricalProbability E hE : ProbabilityMeasure X) : Measure X) (cells i)).toReal =
        if i ∈ E.image label then (E.card : ℝ)⁻¹ else 0 := by
    change ((PMF.uniformOfFinset E hE).toMeasure (cells i)).toReal = _
    rw [PMF.toMeasure_uniformOfFinset_apply hE (cells i) (hm i),ENNReal.toReal_div,ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    by_cases hi : i ∈ E.image label
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      have hset : E.filter (fun y => y ∈ cells (label x)) = {x} := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_singleton,hlabel,Set.mem_preimage,
          Set.mem_singleton_iff]
        constructor
        · intro hy
          exact hinj hy.1 hx hy.2
        · intro hy
          subst y
          exact ⟨hx,rfl⟩
      simp [hi,hset,one_div]
    · have hset : E.filter (fun y => y ∈ cells i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hyE,hyC⟩ := Finset.mem_filter.mp hy
        rw [hlabel] at hyC
        exact hi (Finset.mem_image.mpr ⟨y,hyE,hyC⟩)
      simp [hi,hset]
  simp only [finiteCellEntropy,mass,apply_ite Real.negMulLog,Real.negMulLog_zero]
  rw [← Finset.sum_filter,show Finset.univ.filter (fun i : ι => i ∈ E.image label) =
    E.image label by ext i; simp,Finset.sum_const,Finset.card_image_of_injOn hinj,nsmul_eq_mul]
  rw [Real.negMulLog,Real.log_inv]
  field_simp [hc.ne']

/-- Separated points have distinct finite itineraries in a partition
whose cells have smaller diameter than the separation scale. -/
theorem finiteCellEntropy_empirical_itineraries [Fintype ι]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : Y → Y) (hf : Measurable f) (cells : ι → Set Y)
    (hcell : ∀ x : Y, ∃! i : ι, x ∈ cells i) (hm : ∀ i, MeasurableSet (cells i))
    {ε : ℝ} (hd : ∀ i x y, x ∈ cells i → y ∈ cells i → dist x y < ε)
    (n : ℕ) (E : Finset Y) (hE : E.Nonempty)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
      ∃ t : Fin n, ε ≤ dist ((f^[t.val]) x) ((f^[t.val]) y)) :
    finiteCellEntropy (itineraryCell f cells (n := n)) (empiricalProbability E hE) =
      Real.log (E.card : ℝ) := by
  classical
  let label (x : Y) : ι := Classical.choose (hcell x)
  have hl (x : Y) : x ∈ cells (label x) := (Classical.choose_spec (hcell x)).1
  let name (x : Y) (t : Fin n) : ι := label ((f^[t.val]) x)
  apply finiteCellEntropy_empirical_of_injective_labels E hE (itineraryCell f cells) name
  · intro w
    ext x
    simp only [itineraryCell,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro hx
      funext t
      exact ((Classical.choose_spec (hcell ((f^[t.val]) x))).2 _ (hx t)).symm
    · rintro rfl
      exact fun t => hl _
  · intro w
    exact MeasurableSet.iInter fun t => (hf.iterate t.val) (hm (w t))
  · intro x hx y hy he
    by_contra hne
    obtain ⟨t,ht⟩ := hsep x hx y hy hne
    have hy' : (f^[t.val]) y ∈ cells (name y t) := hl ((f^[t.val]) y)
    rw [← congrFun he t] at hy'
    have H := hd (name x t) _ _ (hl ((f^[t.val]) x)) hy'
    exact H.not_ge ht


omit [TopologicalSpace X] [BorelSpace X] in
private theorem sum_measure_inter_cells {β : Type*} [Fintype β]
    (μ : Measure X) (Q : β → Set X) (hQ : ∀ x : X, ∃! j : β, x ∈ Q j)
    (hQm : ∀ j, MeasurableSet (Q j)) (A : Set X) (hA : MeasurableSet A) :
    ∑ j : β, μ (A ∩ Q j) = μ A := by
  have hdis : Pairwise (Disjoint on (fun j => A ∩ Q j)) := by
    intro i j hne
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    exact hne ((hQ x).unique hi.2 hj.2)
  have he : (⋃ j : β, A ∩ Q j) = A := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · rintro ⟨_,hx,_⟩
      exact hx
    · intro hx
      obtain ⟨j,hj,_⟩ := hQ x
      exact ⟨j,hx,hj⟩
  calc
    ∑ j : β, μ (A ∩ Q j) = ∑' j : β, μ (A ∩ Q j) := (tsum_fintype _).symm
    _ = μ (⋃ j : β, A ∩ Q j) := (measure_iUnion hdis fun j => hA.inter (hQm j)).symm
    _ = μ A := congrArg μ he

omit [TopologicalSpace X] [BorelSpace X] in
/-- Refining two finite partitions together has entropy at most the sum
of their individual entropies. -/
theorem finiteCellEntropy_joint_le {α β : Type*} [Fintype α] [Fintype β]
    (ν : ProbabilityMeasure X) (P : α → Set X) (Q : β → Set X)
    (hP : ∀ x : X, ∃! i : α, x ∈ P i) (hQ : ∀ x : X, ∃! j : β, x ∈ Q j)
    (hPm : ∀ i, MeasurableSet (P i)) (hQm : ∀ j, MeasurableSet (Q j)) :
    finiteCellEntropy (fun a : α × β => P a.1 ∩ Q a.2) ν ≤
      finiteCellEntropy P ν + finiteCellEntropy Q ν := by
  let μ : Measure X := ν
  let p (i : α) (j : β) := (μ (P i ∩ Q j)).toReal
  have hr (i : α) : ∑ j, p i j = (μ (P i)).toReal := by
    dsimp [p]
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top μ (P i ∩ Q j))]
    rw [sum_measure_inter_cells μ Q hQ hQm (P i) (hPm i)]
  have hc (j : β) : ∑ i, p i j = (μ (Q j)).toReal := by
    simp only [p, Set.inter_comm (P _) (Q j)]
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ (Q j ∩ P i))]
    rw [sum_measure_inter_cells μ P hP hPm (Q j) (hQm j)]
  have hmass : ∑ i, ∑ j, p i j = 1 := by
    simp_rw [hr]
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ (P i))]
    have h := sum_measure_inter_cells μ P hP hPm univ MeasurableSet.univ
    simp only [Set.univ_inter,measure_univ] at h
    rw [h,ENNReal.toReal_one]
  simpa only [finiteCellEntropy,Fintype.sum_prod_type,hr,hc,p,μ] using
    sum_negMulLog_joint_le_marginals p (fun _ _ => ENNReal.toReal_nonneg) hmass

omit [TopologicalSpace X] [BorelSpace X] in
theorem finiteCellEntropy_nonneg [Fintype ι] (ν : ProbabilityMeasure X)
    (P : ι → Set X) : 0 ≤ finiteCellEntropy P ν := by
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg ENNReal.toReal_nonneg
  have h : (ν : Measure X) (P i) ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := (ν : Measure X)))
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h

omit [TopologicalSpace X] [BorelSpace X] in
theorem finiteCellEntropy_le_log_card [Fintype ι] [Nonempty ι]
    (ν : ProbabilityMeasure X) (P : ι → Set X)
    (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (hm : ∀ i, MeasurableSet (P i)) :
    finiteCellEntropy P ν ≤ Real.log (Fintype.card ι : ℝ) := by
  let k := (Fintype.card ι : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  let μ : Measure X := ν
  let p (i : ι) := (μ (P i)).toReal
  have hmass : ∑ i, p i = 1 := by
    have h := sum_measure_inter_cells μ P hP hm univ MeasurableSet.univ
    simp only [Set.univ_inter, measure_univ] at h
    dsimp [p]
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ (P i)),h,ENNReal.toReal_one]
  have h := Real.concaveOn_negMulLog.le_map_sum
    (t := (Finset.univ : Finset ι)) (w := fun _ => k⁻¹) (p := p)
    (fun _ _ => inv_nonneg.mpr hk.le)
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ hk.ne')
    (fun i _ => ENNReal.toReal_nonneg (a := μ (P i)))
  simp only [smul_eq_mul, ← Finset.mul_sum, hmass, mul_one] at h
  have hlog : Real.negMulLog (k⁻¹) = k⁻¹ * Real.log k := by
    rw [Real.negMulLog, Real.log_inv, neg_mul_neg]
  rw [hlog] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr hk)

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem itineraryCell_partition (f : X → X) (P : ι → Set X)
    (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (n : ℕ) (x : X) :
    ∃! w : Fin n → ι, x ∈ itineraryCell f P w := by
  classical
  let label (t : Fin n) := Classical.choose (hP ((f^[t.val]) x))
  exact ⟨label, Set.mem_iInter.mpr fun t => (Classical.choose_spec (hP _)).1,
    fun w hw => funext fun t => (Classical.choose_spec (hP _)).2 (w t) (Set.mem_iInter.mp hw t)⟩

omit [TopologicalSpace X] [BorelSpace X] in
theorem itineraryCell_measurable (f : X → X) (hf : Measurable f) (P : ι → Set X)
    (hm : ∀ i, MeasurableSet (P i)) {n : ℕ} (w : Fin n → ι) :
    MeasurableSet (itineraryCell f P w) :=
  MeasurableSet.iInter fun t => (hf.iterate t.val) (hm (w t))

omit [TopologicalSpace X] [BorelSpace X] in
theorem itineraryEntropy_append_le [Fintype ι]
    (ν : ProbabilityMeasure X) (f : X → X) (hf : Measurable f) (P : ι → Set X)
    (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (hm : ∀ i, MeasurableSet (P i)) (m n : ℕ) :
    finiteCellEntropy (itineraryCell f P (n := m+n)) ν ≤
      finiteCellEntropy (itineraryCell f P (n := m)) ν +
        finiteCellEntropy (itineraryCell f P (n := n)) (ν.map (hf.iterate m).aemeasurable) := by
  classical
  let A := itineraryCell f P (n := m)
  let B (w : Fin n → ι) := f^[m] ⁻¹' itineraryCell f P w
  have hA := itineraryCell_partition f P hP m
  have hB (x : X) : ∃! w, x ∈ B w := itineraryCell_partition f P hP n ((f^[m]) x)
  have hmA := itineraryCell_measurable f hf P hm (n := m)
  have hmB (w : Fin n → ι) : MeasurableSet (B w) :=
    (hf.iterate m) (itineraryCell_measurable f hf P hm w)
  have hjoint := finiteCellEntropy_joint_le ν A B hA hB hmA hmB
  have hsplit (a : (Fin m → ι) × (Fin n → ι)) :
      itineraryCell f P (Fin.appendEquiv m n a) = A a.1 ∩ B a.2 := by
    ext x
    simp only [A, B, Set.mem_inter_iff, itineraryCell, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simpa only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.val_castAdd] using
          h (Fin.castAdd n i)
      · simpa only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_right, Fin.val_natAdd,
          Nat.add_comm m, Function.iterate_add_apply] using h (Fin.natAdd m j)
    · rintro ⟨hl, hr⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · simpa only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.val_castAdd] using hl i
      · simpa only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_right, Fin.val_natAdd,
          Nat.add_comm m, Function.iterate_add_apply] using hr j
  have hsum : finiteCellEntropy (fun a : (Fin m → ι) × (Fin n → ι) => A a.1 ∩ B a.2) ν =
      finiteCellEntropy (itineraryCell f P (n := m+n)) ν := by
    unfold finiteCellEntropy
    simp_rw [← hsplit]
    exact Equiv.sum_comp (Fin.appendEquiv m n)
      (fun w => Real.negMulLog (((ν : Measure X) (itineraryCell f P w)).toReal))
  have hmap : finiteCellEntropy B ν =
      finiteCellEntropy (itineraryCell f P (n := n)) (ν.map (hf.iterate m).aemeasurable) := by
    unfold finiteCellEntropy
    congr with w
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hf.iterate m)
      (itineraryCell_measurable f hf P hm w)]
  rwa [hsum,hmap] at hjoint

end Bugeaud

end

/- BugeaudEntropyVariational -/
section

/- The finite-partition variational argument for a continuous map of a
compact metric space. -/

namespace Bugeaud

open Filter Finset Function MeasureTheory Set
open scoped ENNReal SetRel Topology Uniformity

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem entropy_orbitCesaro_ge [Fintype ι] (f : C(X,X))
    (ν : ProbabilityMeasure X) (n : ℕ) (Q : ι → Set X) :
    ((n+1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ range (n+1), finiteCellEntropy Q (orbitMeasure f ν t) ≤
      finiteCellEntropy Q (orbitCesaro f ν n) := by
  let k := ((n+1 : ℕ) : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr (Nat.succ_pos n)
  let p (t : ℕ) (i : ι) := ((orbitMeasure f ν t : Measure X) (Q i)).toReal
  have hmass (i : ι) : ((orbitCesaro f ν n : Measure X) (Q i)).toReal =
      ∑ t ∈ range (n+1), k⁻¹ * p t i := by
    change ((((n+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ t ∈ range (n+1),
      (orbitMeasure f ν t : Measure X)) (Q i)).toReal = _
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [ENNReal.toReal_sum (fun t _ => measure_ne_top (orbitMeasure f ν t : Measure X) (Q i)),
      Finset.mul_sum]
  have h := sum_negMulLog_mixture_ge (range (n+1)) (fun _ => k⁻¹) p
    (fun _ _ => inv_nonneg.mpr hk.le)
    (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; exact mul_inv_cancel₀ hk.ne')
    (fun _ _ _ => ENNReal.toReal_nonneg)
  simpa only [← hmass, ← Finset.mul_sum, finiteCellEntropy, k, p] using h

private theorem orbitMeasure_add (f : C(X,X)) (ν : ProbabilityMeasure X) (s m : ℕ) :
    (orbitMeasure f ν s).map (f.continuous.iterate m).measurable.aemeasurable =
      orbitMeasure f ν (s+m) := by
  apply Subtype.ext
  change (((ν : Measure X).map (f : X → X)^[s]).map (f : X → X)^[m]) =
    (ν : Measure X).map (f : X → X)^[s+m]
  rw [Measure.map_map (f.continuous.iterate m).measurable (f.continuous.iterate s).measurable,
    Nat.add_comm s m, Function.iterate_add]

private theorem orbit_partition_entropy_estimate [Fintype ι] [Nonempty ι]
    (f : C(X,X)) (ν : ProbabilityMeasure X) (P : ι → Set X)
    (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (hm : ∀ i, MeasurableSet (P i))
    (n q : ℕ) (hq : 0 < q) (hqn : q ≤ n+1) :
    (q : ℝ) * finiteCellEntropy (itineraryCell f P (n := n+1)) ν ≤
      ((n+1 : ℕ) : ℝ) * finiteCellEntropy (itineraryCell f P (n := q)) (orbitCesaro f ν n) +
        2 * Real.log (Fintype.card ι : ℝ) * (q : ℝ)^2 := by
  classical
  let H (s j : ℕ) := finiteCellEntropy (itineraryCell f P (n := j)) (orbitMeasure f ν s)
  let C := Real.log (Fintype.card ι : ℝ)
  have hC : 0 ≤ C := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h₀ (s j : ℕ) : 0 ≤ H s j := finiteCellEntropy_nonneg _ _
  have hsub (s m j : ℕ) : H s (m+j) ≤ H s m + H (s+m) j := by
    simpa only [H, orbitMeasure_add] using
      itineraryEntropy_append_le (orbitMeasure f ν s) f f.continuous.measurable P hP hm m j
  have hbound (s j : ℕ) : H s j ≤ C * (j : ℝ) := by
    have h := finiteCellEntropy_le_log_card (orbitMeasure f ν s) (itineraryCell f P (n := j))
      (itineraryCell_partition f P hP j) (itineraryCell_measurable f f.continuous.measurable P hm)
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, mul_comm] at h
    exact h
  have hc := entropy_orbitCesaro_ge f ν n (itineraryCell f P (n := q))
  have hpos : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hs : (∑ t ∈ range (n+1), H t q) ≤
      ((n+1 : ℕ) : ℝ) * finiteCellEntropy (itineraryCell f P (n := q)) (orbitCesaro f ν n) := by
    have h := mul_le_mul_of_nonneg_left hc hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h
    exact h
  have hstart : orbitMeasure f ν 0 = ν := by
    apply Subtype.ext
    simp [orbitMeasure]
  have h := (sliding_window_entropy_bound H C hC h₀ hsub hbound hq hqn).trans
    (add_le_add hs le_rfl)
  simpa only [H,hstart,C] using h

/-- Exponential growth of separated orbit samples yields an invariant
probability and a finite Borel partition with at least the same entropy rate. -/
theorem exists_invariant_entropy_of_separated_samples
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : C(Y,Y)) (ε c : ℝ) (hε : 0 < ε) (E : ℕ → Finset Y)
    (hne : ∀ n : ℕ, (E n).Nonempty)
    (hgrowth : ∃ᶠ n in atTop,
      c * ((n+1 : ℕ) : ℝ) ≤ Real.log ((E n).card : ℝ) ∧
        ∀ x ∈ E n, ∀ y ∈ E n, x ≠ y →
          ∃ t : Fin (n+1), ε ≤ dist (((f : Y → Y)^[t.val]) x) (((f : Y → Y)^[t.val]) y)) :
    ∃ (μ : ProbabilityMeasure Y) (k : ℕ) (P : Fin k → Set Y),
      MeasurePreserving f (μ : Measure Y) (μ : Measure Y) ∧
      (∀ x : Y, ∃! i : Fin k, x ∈ P i) ∧ (∀ i, MeasurableSet (P i)) ∧
      (∀ i, (μ : Measure Y) (frontier (P i)) = 0) ∧
      ENNReal.ofReal c ≤ itineraryEntropyRate f P μ := by
  classical
  let ν (n : ℕ) := empiricalProbability (E n) (hne n)
  let μs (n : ℕ) := orbitCesaro f (ν n) n
  let G := {n : ℕ | c * ((n+1 : ℕ) : ℝ) ≤ Real.log ((E n).card : ℝ) ∧
    ∀ x ∈ E n, ∀ y ∈ E n, x ≠ y →
      ∃ t : Fin (n+1), ε ≤ dist (((f : Y → Y)^[t.val]) x) (((f : Y → Y)^[t.val]) y)}
  let L : Filter ℕ := atTop ⊓ 𝓟 G
  let _ : NeBot L := frequently_mem_iff_neBot.mp hgrowth
  obtain ⟨μ,_,hcluster⟩ := (isCompact_univ (X := ProbabilityMeasure Y)).exists_mapClusterPt
    (u := μs) (f := L) (by simp)
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hUtop : (U : Filter ℕ) ≤ atTop := hU.trans inf_le_left
  have hUgood : ∀ᶠ n in U, n ∈ G :=
    (Filter.le_principal_iff.mp (hU.trans inf_le_right))
  have hinv := orbitCesaro_limit_map_eq f ν μ hUtop hlim
  have hmp : MeasurePreserving f (μ : Measure Y) (μ : Measure Y) :=
    ⟨f.continuous.measurable, congrArg Subtype.val hinv⟩
  obtain ⟨k,P,hP,hm,hnull,hdiam⟩ := exists_small_null_frontier_partition μ ε hε
  have : Nonempty (Fin k) := by
    obtain ⟨x,hx⟩ := hne 0
    obtain ⟨i,hi,hu⟩ := hP x
    exact ⟨i⟩
  refine ⟨μ,k,P,hmp,hP,hm,hnull,?_⟩
  unfold itineraryEntropyRate
  apply le_iInf
  intro j
  let q := j+1
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hqcast : (q : ℝ) = (j : ℝ) + 1 := by simp [q]
  apply ENNReal.ofReal_le_ofReal
  rw [← hqcast]
  apply (le_div_iff₀ hq).2
  let C := 2 * Real.log (Fintype.card (Fin k) : ℝ) * (q : ℝ)^2
  let H := finiteCellEntropy (itineraryCell f P (n := q))
  have hcont : Tendsto (H ∘ μs) U (𝓝 (H μ)) :=
    (continuousAt_finiteCellEntropy_of_null_frontiers (itineraryCell f P) μ
      (null_frontier_itineraryCell f f.continuous P μ hmp hnull)).tendsto.comp hlim
  have hrate : Tendsto (fun n : ℕ => C * (((n+1 : ℕ) : ℝ)⁻¹)) U (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_inv_atTop_zero.comp hNat).const_mul C).mono_left hUtop
  have hlimFinal : Tendsto (fun n => H (μs n) + C * (((n+1 : ℕ) : ℝ)⁻¹)) U (𝓝 (H μ)) := by
    simpa only [add_zero,Function.comp_apply] using hcont.add hrate
  apply ge_of_tendsto hlimFinal
  have hlarge : ∀ᶠ n : ℕ in U, q ≤ n+1 :=
    (eventually_ge_atTop q).mono (by intro n hn; omega) |>.filter_mono hUtop
  filter_upwards [hUgood,hlarge] with n hn hqn
  change c * ((n+1 : ℕ) : ℝ) ≤ Real.log ((E n).card : ℝ) ∧ _ at hn
  have he := finiteCellEntropy_empirical_itineraries f f.continuous.measurable P
    hP hm hdiam (n+1) (E n) (hne n) hn.2
  have h := orbit_partition_entropy_estimate f (ν n) P hP hm n q (Nat.succ_pos j) hqn
  change finiteCellEntropy (itineraryCell f P (n := n+1)) (ν n) = _ at he
  rw [he] at h
  have hk : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  apply le_of_mul_le_mul_right _ hk
  calc
    (c * (q : ℝ)) * ((n+1 : ℕ) : ℝ) = (q : ℝ) * (c * ((n+1 : ℕ) : ℝ)) := by ring
    _ ≤ (q : ℝ) * Real.log ((E n).card : ℝ) := mul_le_mul_of_nonneg_left hn.1 hq.le
    _ ≤ ((n+1 : ℕ) : ℝ) * H (μs n) + C := h
    _ = (H (μs n) + C * (((n+1 : ℕ) : ℝ)⁻¹)) * ((n+1 : ℕ) : ℝ) := by
      field_simp [hk.ne']

/-- Positive topological entropy bounds the entropy of some invariant
probability from below at every smaller positive rate. -/
theorem exists_invariant_entropy_of_coverEntropy
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (f : C(Y,Y)) (c : ℝ)
    (hcover : (c : EReal) < Dynamics.coverEntropy f (univ : Set Y)) :
    ∃ (μ : ProbabilityMeasure Y) (k : ℕ) (P : Fin k → Set Y),
      MeasurePreserving f (μ : Measure Y) (μ : Measure Y) ∧
      (∀ x : Y, ∃! i : Fin k, x ∈ P i) ∧ (∀ i, MeasurableSet (P i)) ∧
      (∀ i, (μ : Measure Y) (frontier (P i)) = 0) ∧
      ENNReal.ofReal c ≤ itineraryEntropyRate f P μ := by
  classical
  open Dynamics in
  rw [coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist] at hcover
  obtain ⟨ε,hε⟩ := lt_iSup_iff.mp hcover
  obtain ⟨hpos,hposentropy⟩ := lt_iSup_iff.mp hε
  let W : SetRel Y Y := {z | dist z.1 z.2 < ε}
  have hW : W ∈ 𝓤 Y := Metric.dist_mem_uniformity hpos
  have hnet (n : ℕ) := (Dynamics.netMaxcard_finite_iff f univ W n).mp
    ((Dynamics.netMaxcard_le_coverMincard (U := W) f univ n).trans_lt
      (Dynamics.coverMincard_finite_of_isCompact_invariant isCompact_univ
        (fun _ _ => mem_univ _) hW n))
  choose E hE hcE using hnet
  have hne (n : ℕ) : (E n).Nonempty := by
    rw [← Finset.card_pos]
    have h := (Dynamics.one_le_netMaxcard_iff f univ W n).mpr univ_nonempty
    rw [← hcE n] at h
    exact_mod_cast h
  have hsep (n : ℕ) : ∀ x ∈ E n, ∀ y ∈ E n, x ≠ y →
      ∃ t : Fin n, ε ≤ dist (((f : Y → Y)^[t.val]) x) (((f : Y → Y)^[t.val]) y) := by
    intro x hx y hy hxy
    by_contra! hclose
    refine (Set.disjoint_left.mp ((hE n).2 hx hy hxy)) (a := y) ?_ ?_
    · exact Dynamics.mem_dynEntourage.mpr fun j hj => hclose ⟨j,hj⟩
    · exact Dynamics.mem_dynEntourage.mpr fun _ _ => by simpa [W] using hpos
  have hgrow : ∃ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤ ((E n).card : ℝ) := by
    have h := ExpGrowth.frequently_exp_le (show (c : EReal) < Dynamics.netEntropyEntourage f univ W
      from hposentropy)
    refine h.mono fun n hn => ?_
    change EReal.exp ((c : EReal) * (n : EReal)) ≤
      (Dynamics.netMaxcard f univ W n : ℝ≥0∞) at hn
    rw [← hcE n, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← EReal.coe_natCast,
      ← EReal.coe_mul, EReal.exp_coe] at hn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn
  apply exists_invariant_entropy_of_separated_samples f ε c hpos (fun n => E (n+1)) (fun n => hne (n+1))
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hN,hn⟩ := frequently_atTop.mp hgrow (N+1)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  have heq : 1 + j = j + 1 := Nat.add_comm _ _
  rw [heq] at hN hn
  refine ⟨j, by omega, ?_, hsep (j+1)⟩
  have h := (Real.log_le_log_iff (Real.exp_pos _) (Nat.cast_pos.mpr (Finset.card_pos.mpr (hne _)))).mpr hn
  rwa [Real.log_exp] at h

end Bugeaud

end

/- BugeaudCoreVariational -/
section

/- The variational construction on the actual compact time-one subsystem
of the S-arithmetic quotient. -/

namespace Bugeaud

open Set MeasureTheory TopologicalSpace
open BugeaudStrongApproximation BugeaudCompactTrapping BugeaudEntropyCovers
open scoped ENNReal

local instance (p : ℕ) [Fact p.Prime] : T2Space (SliceQuotient p) := sliceQuotient_t2Space p

noncomputable def realTimeOneParameter : ConeParameter :=
  ⟨0, Real.exp 1, Real.one_le_exp_iff.mpr zero_le_one⟩

theorem compactConeAction_timeOne (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p)) :
    (compactConeAction p K realTimeOneParameter : ConeTrappingCore p K → ConeTrappingCore p K) =
      realTranslation p (ConeTrappingCore p K) (coneTrappingCore_real_invariant p K) := by
  funext x
  apply Subtype.ext
  change coneTime p 0 (Real.exp 1) _ • x.val = realTime p 1 • x.val
  have h := coneTime_realTime p 1
  push_cast at h
  rw [h]

theorem positive_compactRealEntropy_gives_invariant_partition (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    [MeasurableSpace (ConeTrappingCore p K)] [BorelSpace (ConeTrappingCore p K)]
    (hpos : 0 < compactRealEntropy p (ConeTrappingCore p K)
      (isCompact_coneTrappingCore p K hK) (coneTrappingCore_real_invariant p K)) :
    ∃ (μ : ProbabilityMeasure (ConeTrappingCore p K)) (k : ℕ) (P : Fin k → Set (ConeTrappingCore p K)),
      MeasurePreserving (compactConeAction p K realTimeOneParameter) (μ : Measure _) (μ : Measure _) ∧
      (∀ x : ConeTrappingCore p K, ∃! i : Fin k, x ∈ P i) ∧ (∀ i, MeasurableSet (P i)) ∧
      (∀ i, (μ : Measure _) (frontier (P i)) = 0) ∧
      0 < itineraryEntropyRate (compactConeAction p K realTimeOneParameter) P μ := by
  let Y := ConeTrappingCore p K
  let hC : IsCompact (ConeTrappingCore p K) := isCompact_coneTrappingCore p K hK
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hC
  let : MetrizableSpace Y := coneCoreMetrizable p K hK
  let D : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let : MetricSpace Y := D
  let f := compactConeAction p K realTimeOneParameter
  have hmatch : compactRealEntropy p (ConeTrappingCore p K) hC (coneTrappingCore_real_invariant p K) =
      Dynamics.coverEntropy f (univ : Set Y) := by
    unfold compactRealEntropy
    rw [← compactConeAction_timeOne p K]
    have hU : (uniformSpaceOfCompactR1 : UniformSpace Y) = D.toUniformSpace :=
      unique_uniformity_of_compact rfl rfl
    exact congrArg (fun U : UniformSpace Y => @Dynamics.coverEntropy Y U f univ) hU
  rw [hmatch] at hpos
  have : Nonempty Y := by
    by_contra! h
    have hu : (univ : Set Y) = ∅ := by
      ext y
      exact (h.false y).elim
    rw [hu,Dynamics.coverEntropy_empty] at hpos
    exact not_lt_bot hpos
  obtain ⟨c,hc,hcover⟩ := EReal.exists_between_coe_real hpos
  obtain ⟨μ,k,P,hμ,hP,hm,hnull,hent⟩ := exists_invariant_entropy_of_coverEntropy f c hcover
  refine ⟨μ,k,P,hμ,hP,hm,hnull,?_⟩
  exact (ENNReal.ofReal_pos.mpr (EReal.coe_pos.mp hc)).trans_le hent

end Bugeaud

end

/- BugeaudEntropyMixtures -/
section

/-
The entropy of a finite mixture of invariant probabilities. The binary
case suffices for splitting an invariant probability by an invariant set.
-/

namespace Bugeaud

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x+y) ≤ Real.negMulLog x + Real.negMulLog y := by
  obtain rfl | hx' := hx.eq_or_lt
  · simp
  obtain rfl | hy' := hy.eq_or_lt
  · simp
  unfold Real.negMulLog
  rw [neg_add,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonpos_left (Real.log_le_log hx' (le_add_of_nonneg_right hy)) (by linarith))
    (mul_le_mul_of_nonpos_left (Real.log_le_log hy' (le_add_of_nonneg_left hx)) (by linarith))

private theorem shannon_binary_mixture_bounds {ι : Type*} [Fintype ι]
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) :
    a*(∑ i, Real.negMulLog (p i)) + b*(∑ i, Real.negMulLog (q i)) ≤
      (∑ i, Real.negMulLog (a*p i + b*q i)) ∧
    (∑ i, Real.negMulLog (a*p i + b*q i)) ≤
      a*(∑ i, Real.negMulLog (p i)) + b*(∑ i, Real.negMulLog (q i)) +
        (Real.negMulLog a + Real.negMulLog b) := by
  constructor
  · rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      Real.concaveOn_negMulLog.2 (hp i) (hq i) ha hb hab
  · calc
      (∑ i, Real.negMulLog (a*p i + b*q i)) ≤
          ∑ i, (Real.negMulLog (a*p i) + Real.negMulLog (b*q i)) :=
        Finset.sum_le_sum fun i _ => negMulLog_add_le (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))
      _ = _ := by
        simp only [Real.negMulLog_mul,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,
          hps,hqs,one_mul]
        ring

variable {X ι : Type*} [MeasurableSpace X]

/-- Binary mixture of probabilities with nonnegative real weights summing to one. -/
noncomputable def probabilityMixture (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (μ ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X), ⟨by
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩⟩

theorem measurePreserving_probabilityMixture
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    {μ ν : ProbabilityMeasure X} {f : X → X}
    (hμ : MeasurePreserving f (μ : Measure X) μ) (hν : MeasurePreserving f (ν : Measure X) ν) :
    MeasurePreserving f (probabilityMixture a b ha hb hab μ ν : Measure X)
      (probabilityMixture a b ha hb hab μ ν : Measure X) :=
  (hμ.smul_measure _).add_measure (hν.smul_measure _)

private theorem sum_partition_mass [Fintype ι] (ν : ProbabilityMeasure X) (P : ι → Set X)
    (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (hm : ∀ i, MeasurableSet (P i)) :
    ∑ i, (((ν : Measure X) (P i)).toReal) = 1 := by
  have hdis : Pairwise (Disjoint on P) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij ((hP x).unique hi hj)
  have hall : (⋃ i, P i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨(hP x).choose,(hP x).choose_spec.1⟩
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top (ν : Measure X) (P i))]
  have h := measure_iUnion (μ := (ν : Measure X)) hdis hm
  rw [hall,measure_univ,tsum_fintype] at h
  rw [← h, ENNReal.toReal_one]

/-- The excess in the entropy of a mixture is bounded by the entropy of
its two weights, independently of the size of the partition. -/
theorem finiteCellEntropy_probabilityMixture_bounds [Fintype ι]
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (μ ν : ProbabilityMeasure X) (P : ι → Set X)
    (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (hm : ∀ i, MeasurableSet (P i)) :
    a*finiteCellEntropy P μ + b*finiteCellEntropy P ν ≤
      finiteCellEntropy P (probabilityMixture a b ha hb hab μ ν) ∧
    finiteCellEntropy P (probabilityMixture a b ha hb hab μ ν) ≤
      a*finiteCellEntropy P μ + b*finiteCellEntropy P ν + (Real.negMulLog a + Real.negMulLog b) := by
  let p (i : ι) := ((μ : Measure X) (P i)).toReal
  let q (i : ι) := ((ν : Measure X) (P i)).toReal
  have hmass (i : ι) : (((probabilityMixture a b ha hb hab μ ν : ProbabilityMeasure X) :
        Measure X) (P i)).toReal = a*p i + b*q i := by
    change ( (ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)) (P i)).toReal = _
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,p,q]
  simpa only [finiteCellEntropy,hmass,p,q] using shannon_binary_mixture_bounds a b ha hb hab p q
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (sum_partition_mass μ P hP hm) (sum_partition_mass ν P hP hm)

theorem itineraryEntropy_real_limit [Fintype ι]
    (f : X → X) (P : ι → Set X) (ν : ProbabilityMeasure X)
    (hν : MeasurePreserving f (ν : Measure X) ν)
    (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (hm : ∀ i, MeasurableSet (P i)) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ itineraryEntropyRate f P ν = ENNReal.ofReal ℓ ∧
      Tendsto (fun n : ℕ => finiteCellEntropy (itineraryCell f P (n := n+1)) ν /
        ((n+1 : ℕ) : ℝ)) atTop (𝓝 ℓ) := by
  let u (n : ℕ) := finiteCellEntropy (itineraryCell f P (n := n)) ν
  have hsub : Subadditive u := by
    intro m n
    have h := itineraryEntropy_append_le ν f hν.measurable P hP hm m n
    have he : ν.map (hν.measurable.iterate m).aemeasurable = ν := by
      apply Subtype.ext
      exact (hν.iterate m).map_eq
    rwa [he] at h
  have hbdd : BddBelow (range fun n : ℕ => u n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (finiteCellEntropy_nonneg ν _) (Nat.cast_nonneg n)
  have hlim : Tendsto (fun n : ℕ => u (n+1) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 hsub.lim) :=
    (hsub.tendsto_lim hbdd).comp (tendsto_add_atTop_nat 1)
  have hlim_nonneg : 0 ≤ hsub.lim :=
    ge_of_tendsto' hlim (fun n => div_nonneg (finiteCellEntropy_nonneg ν _) (Nat.cast_nonneg (n+1)))
  refine ⟨hsub.lim,hlim_nonneg,?_,hlim⟩
  have hlimE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  unfold itineraryEntropyRate
  apply le_antisymm
  · apply ge_of_tendsto' hlimE
    intro n
    simpa only [u, Function.comp_apply,Nat.cast_add,Nat.cast_one] using
      (iInf_le (fun n : ℕ => ENNReal.ofReal (u (n+1) / (n+1 : ℝ))) n)
  · apply le_iInf
    intro n
    have h := hsub.lim_le_div hbdd (n := n+1) (Nat.succ_ne_zero n)
    exact ENNReal.ofReal_le_ofReal (by simpa only [u,Nat.cast_add,Nat.cast_one] using h)

theorem itineraryEntropyRate_ne_top [Fintype ι]
    (f : X → X) (P : ι → Set X) (ν : ProbabilityMeasure X)
    (hν : MeasurePreserving f (ν : Measure X) ν)
    (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (hm : ∀ i, MeasurableSet (P i)) :
    itineraryEntropyRate f P ν ≠ ∞ := by
  obtain ⟨_,_,h,_⟩ := itineraryEntropy_real_limit f P ν hν hP hm
  rw [h]
  exact ENNReal.ofReal_ne_top

/-- The entropy rate of any fixed finite partition is affine on invariant
probabilities. The bounded entropy of the mixture weights vanishes after normalization. -/
theorem itineraryEntropyRate_probabilityMixture [Fintype ι] (f : X → X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (μ ν : ProbabilityMeasure X)
    (hμ : MeasurePreserving f (μ : Measure X) μ) (hν : MeasurePreserving f (ν : Measure X) ν)
    (P : ι → Set X) (hP : ∀ x : X, ∃! i : ι, x ∈ P i) (hm : ∀ i, MeasurableSet (P i)) :
    itineraryEntropyRate f P (probabilityMixture a b ha hb hab μ ν) =
      ENNReal.ofReal (a*(itineraryEntropyRate f P μ).toReal + b*(itineraryEntropyRate f P ν).toReal) := by
  let M := probabilityMixture a b ha hb hab μ ν
  have hM : MeasurePreserving f (M : Measure X) M :=
    measurePreserving_probabilityMixture a b ha hb hab hμ hν
  obtain ⟨u,hu₀,hu,huLim⟩ := itineraryEntropy_real_limit f P μ hμ hP hm
  obtain ⟨v,hv₀,hv,hvLim⟩ := itineraryEntropy_real_limit f P ν hν hP hm
  obtain ⟨w,_,hw,hwLim⟩ := itineraryEntropy_real_limit f P M hM hP hm
  let W := (Real.negMulLog a + Real.negMulLog b)
  let R (ρ : ProbabilityMeasure X) (n : ℕ) :=
    finiteCellEntropy (itineraryCell f P (n := n+1)) ρ / ((n+1 : ℕ) : ℝ)
  have hnorm (n : ℕ) :
      a*R μ n + b*R ν n ≤ R M n ∧
      R M n ≤ a*R μ n + b*R ν n + W/((n+1 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨hl,hh⟩ := finiteCellEntropy_probabilityMixture_bounds a b ha hb hab μ ν
      (itineraryCell f P) (itineraryCell_partition f P hP (n+1))
      (itineraryCell_measurable f hμ.measurable P hm)
    constructor
    · simpa only [add_div,mul_div_assoc,M,R] using div_le_div_of_nonneg_right hl hp.le
    · simpa only [add_div,mul_div_assoc,M,R,W] using div_le_div_of_nonneg_right hh hp.le
  have havg := (huLim.const_mul a).add (hvLim.const_mul b)
  have hdenom : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have htail : Tendsto (fun n : ℕ => W/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenom
  have hright : Tendsto (fun n : ℕ => a*R μ n + b*R ν n + W/((n+1 : ℕ) : ℝ))
      atTop (𝓝 (a*u + b*v)) := by
    simpa only [add_zero] using havg.add htail
  have he : w = a*u + b*v := le_antisymm
    (le_of_tendsto_of_tendsto' hwLim hright (fun n => (hnorm n).2))
    (le_of_tendsto_of_tendsto' havg hwLim (fun n => (hnorm n).1))
  change itineraryEntropyRate f P M = _
  rw [hw,hu,hv,ENNReal.toReal_ofReal hu₀,ENNReal.toReal_ofReal hv₀,he]

/-- The supremum of entropy rates over finite measurable partitions. -/
noncomputable def measureEntropy (f : X → X) (ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (P : Fin k → Set X) (_ : ∀ x : X, ∃! i, x ∈ P i)
    (_ : ∀ i, MeasurableSet (P i)), itineraryEntropyRate f P ν

theorem itineraryEntropyRate_le_measureEntropy (f : X → X) (ν : ProbabilityMeasure X)
    (k : ℕ) (P : Fin k → Set X) (hP : ∀ x : X, ∃! i, x ∈ P i)
    (hm : ∀ i, MeasurableSet (P i)) : itineraryEntropyRate f P ν ≤ measureEntropy f ν := by
  unfold measureEntropy
  exact le_iSup_of_le k (le_iSup_of_le P (by rw [iSup_pos hP,iSup_pos hm]))

theorem measureEntropy_pos_iff (f : X → X) (ν : ProbabilityMeasure X) :
    0 < measureEntropy f ν ↔ ∃ (k : ℕ) (P : Fin k → Set X),
      (∀ x : X, ∃! i, x ∈ P i) ∧ (∀ i, MeasurableSet (P i)) ∧
      0 < itineraryEntropyRate f P ν := by
  simp only [measureEntropy,lt_iSup_iff,exists_prop]

/-- Convexity of the entropy functional on invariant probabilities. -/
theorem measureEntropy_probabilityMixture_le (f : X → X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (μ ν : ProbabilityMeasure X)
    (hμ : MeasurePreserving f (μ : Measure X) μ) (hν : MeasurePreserving f (ν : Measure X) ν) :
    measureEntropy f (probabilityMixture a b ha hb hab μ ν) ≤
      ENNReal.ofReal a * measureEntropy f μ + ENNReal.ofReal b * measureEntropy f ν := by
  unfold measureEntropy at *
  refine iSup_le fun k => iSup_le fun P => iSup_le fun hP => iSup_le fun hm => ?_
  rw [itineraryEntropyRate_probabilityMixture f a b ha hb hab μ ν hμ hν P hP hm,
    ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
      (mul_nonneg hb ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  gcongr
  · exact ENNReal.ofReal_toReal_le.trans (itineraryEntropyRate_le_measureEntropy f μ k P hP hm)
  · exact ENNReal.ofReal_toReal_le.trans (itineraryEntropyRate_le_measureEntropy f ν k P hP hm)

theorem measureEntropy_toReal_probabilityMixture_le (f : X → X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (μ ν : ProbabilityMeasure X) (hμfin : measureEntropy f μ ≠ ∞)
    (hνfin : measureEntropy f ν ≠ ∞)
    (hμ : MeasurePreserving f (μ : Measure X) μ) (hν : MeasurePreserving f (ν : Measure X) ν) :
    (measureEntropy f (probabilityMixture a b ha hb hab μ ν)).toReal ≤
      a*(measureEntropy f μ).toReal + b*(measureEntropy f ν).toReal := by
  have hA := ENNReal.mul_ne_top (a := ENNReal.ofReal a) (b := measureEntropy f μ)
    ENNReal.ofReal_ne_top hμfin
  have hB := ENNReal.mul_ne_top (a := ENNReal.ofReal b) (b := measureEntropy f ν)
    ENNReal.ofReal_ne_top hνfin
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)
    (measureEntropy_probabilityMixture_le f a b ha hb hab μ ν hμ hν)
  simpa only [ENNReal.toReal_add hA hB,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] using h

end Bugeaud

end

/- BugeaudEntropyEmbedding -/
section

/-
The finite-partition entropy of a probability is preserved by a measurable
embedding intertwining the two transformations.
-/

namespace Bugeaud

open Filter Function MeasureTheory Set
open scoped ENNReal

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem itineraryCell_preimage_of_semiconj (j : X → Y) (f : X → X) (g : Y → Y)
    (h : Semiconj j f g) (P : ι → Set Y) {n : ℕ} (w : Fin n → ι) :
    j ⁻¹' itineraryCell g P w = itineraryCell f (fun i => j ⁻¹' P i) w := by
  ext x
  simp only [itineraryCell,mem_preimage,mem_iInter]
  exact forall_congr' fun t => by rw [(h.iterate_right t.val) x]

private theorem finiteCellEntropy_itinerary_map [Fintype ι] (ν : ProbabilityMeasure X)
    (j : X → Y) (hj : Measurable j) (f : X → X) (g : Y → Y) (hg : Measurable g)
    (h : Semiconj j f g) (P : ι → Set Y) (hm : ∀ i, MeasurableSet (P i)) (n : ℕ) :
    finiteCellEntropy (itineraryCell g P (n := n)) (ν.map hj.aemeasurable) =
      finiteCellEntropy (itineraryCell f (fun i => j ⁻¹' P i) (n := n)) ν := by
  unfold finiteCellEntropy
  apply Finset.sum_congr rfl
  intro w _
  rw [ProbabilityMeasure.map_apply' _ _ (itineraryCell_measurable g hg P hm w),
    itineraryCell_preimage_of_semiconj j f g h]

private theorem itineraryEntropyRate_map [Fintype ι] (ν : ProbabilityMeasure X)
    (j : X → Y) (hj : Measurable j) (f : X → X) (g : Y → Y) (hg : Measurable g)
    (h : Semiconj j f g) (P : ι → Set Y) (hm : ∀ i, MeasurableSet (P i)) :
    itineraryEntropyRate g P (ν.map hj.aemeasurable) =
      itineraryEntropyRate f (fun i => j ⁻¹' P i) ν := by
  unfold itineraryEntropyRate
  simp only [finiteCellEntropy_itinerary_map ν j hj f g hg h P hm]

/-- A factor map can only decrease finite-partition entropy. -/
theorem measureEntropy_map_le (ν : ProbabilityMeasure X)
    (j : X → Y) (hj : Measurable j) (f : X → X) (g : Y → Y) (hg : Measurable g)
    (h : Semiconj j f g) : measureEntropy g (ν.map hj.aemeasurable) ≤ measureEntropy f ν := by
  unfold measureEntropy at ⊢
  refine iSup_le fun k => iSup_le fun P => iSup_le fun hP => iSup_le fun hm => ?_
  rw [itineraryEntropyRate_map ν j hj f g hg h P hm]
  exact itineraryEntropyRate_le_measureEntropy f ν k (fun i => j ⁻¹' P i)
    (fun x => hP (j x)) (fun i => hj (hm i))

private theorem extends_partition_of_measurableEmbedding (j : X → Y) (hj : MeasurableEmbedding j)
    (P : ι → Set X) (hP : ∀ x : X, ∃! i : ι, x ∈ P i)
    (hm : ∀ i, MeasurableSet (P i)) (i₀ : ι) :
    ∃ Q : ι → Set Y, (∀ y : Y, ∃! i : ι, y ∈ Q i) ∧ (∀ i, MeasurableSet (Q i)) ∧
      ∀ i, j ⁻¹' Q i = P i := by
  classical
  let Q (i : ι) := j '' P i ∪ (if i = i₀ then (range j)ᶜ else ∅)
  have hpre (i : ι) : j ⁻¹' Q i = P i := by
    simp only [Q,preimage_union,hj.injective.preimage_image]
    split_ifs with h
    · rw [preimage_compl, preimage_range, compl_univ, union_empty]
    · rw [preimage_empty, union_empty]
  refine ⟨Q,?_,?_,hpre⟩
  · intro y
    by_cases hy : y ∈ range j
    · rcases hy with ⟨x,rfl⟩
      change ∃! i, x ∈ j ⁻¹' Q i
      simpa only [hpre] using hP x
    · have hmem (i : ι) : y ∈ Q i ↔ i = i₀ := by
        have hno : y ∉ j '' P i := fun ⟨x,_,hx⟩ => hy ⟨x,hx⟩
        by_cases hi : i = i₀ <;> simp [Q,hi,hy,hno]
      exact ⟨i₀,(hmem _).mpr rfl,fun i hi => (hmem i).mp hi⟩
  · intro i
    apply (hj.measurableSet_image' (hm i)).union
    by_cases hi : i = i₀ <;> simp [hi,hj.measurableSet_range.compl]

/-- A measurable embedding intertwining two transformations preserves
the entropy of every pushed probability. -/
theorem measureEntropy_map_eq_of_embedding (ν : ProbabilityMeasure X)
    (j : X → Y) (hj : MeasurableEmbedding j) (f : X → X) (g : Y → Y) (hg : Measurable g)
    (h : Semiconj j f g) : measureEntropy g (ν.map hj.measurable.aemeasurable) = measureEntropy f ν := by
  apply le_antisymm (measureEntropy_map_le ν j hj.measurable f g hg h)
  unfold measureEntropy
  refine iSup_le fun k => iSup_le fun P => iSup_le fun hP => iSup_le fun hm => ?_
  have hx : (univ : Set X).Nonempty :=
    nonempty_of_measure_ne_zero (show (ν : Measure X) univ ≠ 0 by simp)
  obtain ⟨x,_⟩ := hx
  obtain ⟨i₀,_,_⟩ := hP x
  obtain ⟨Q,hQ,hQm,hpre⟩ := extends_partition_of_measurableEmbedding j hj P hP hm i₀
  have hrate := itineraryEntropyRate_map ν j hj.measurable f g hg h Q hQm
  rw [show (fun i => j ⁻¹' Q i) = P from funext hpre] at hrate
  rw [← hrate]
  exact itineraryEntropyRate_le_measureEntropy g (ν.map hj.measurable.aemeasurable) k Q hQ hQm

end Bugeaud

end

/- BugeaudEntropyRefinement -/
section

/-
Monotonicity of finite-partition entropy under refinement and affinity of
the supremum of partition entropy rates for invariant measures.
-/

namespace Bugeaud

open Finset Function MeasureTheory Set
open scoped ENNReal

private theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    Real.negMulLog (∑ i ∈ s, p i) ≤ ∑ i ∈ s, Real.negMulLog (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht : ∀ j ∈ t, 0 ≤ p j := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (negMulLog_add_le (hp i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg ht)).trans (add_le_add_right (ih ht) _)

variable {X α β : Type*} [MeasurableSpace X]

/-- Refining a finite measurable partition can only increase entropy. -/
theorem finiteCellEntropy_le_of_refinement [Fintype α] [Fintype β]
    (ν : ProbabilityMeasure X) (P : α → Set X) (Q : β → Set X) (label : β → α)
    (hP : ∀ x : X, ∃! i : α, x ∈ P i) (hQ : ∀ x : X, ∃! j : β, x ∈ Q j)
    (hmQ : ∀ j, MeasurableSet (Q j)) (href : ∀ j, Q j ⊆ P (label j)) :
    finiteCellEntropy P ν ≤ finiteCellEntropy Q ν := by
  classical
  let F (i : α) := Finset.univ.filter fun j : β => label j = i
  let μ : Measure X := ν
  have hmass (i : α) : (μ (P i)).toReal = ∑ j ∈ F i, (μ (Q j)).toReal := by
    have hdis : Set.PairwiseDisjoint (↑(F i) : Set β) Q := by
      intro a _ b _ hab
      exact Set.disjoint_left.mpr fun x ha hb => hab ((hQ x).unique ha hb)
    have he : (⋃ j ∈ F i, Q j) = P i := by
      ext x
      simp only [Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and,F]
      constructor
      · rintro ⟨j,rfl,hj⟩
        exact href j hj
      · intro hx
        obtain ⟨j,hj,_⟩ := hQ x
        exact ⟨j,(hP x).unique (href j hj) hx,hj⟩
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top μ (Q j)),
      ← measure_biUnion_finset (μ := μ) hdis (fun j _ => hmQ j),he]
  unfold finiteCellEntropy
  change (∑ i, Real.negMulLog ((μ (P i)).toReal)) ≤ ∑ j, Real.negMulLog ((μ (Q j)).toReal)
  calc
    (∑ i, Real.negMulLog ((μ (P i)).toReal)) ≤
        ∑ i, ∑ j ∈ F i, Real.negMulLog ((μ (Q j)).toReal) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hmass i]
      exact negMulLog_sum_le _ _ fun _ _ => ENNReal.toReal_nonneg
    _ = _ := Finset.sum_fiberwise Finset.univ label _

/-- The entropy rate increases when each cell is refined by a finer partition. -/
theorem itineraryEntropyRate_le_of_refinement [Fintype α] [Fintype β]
    (f : X → X) (hf : Measurable f) (ν : ProbabilityMeasure X)
    (P : α → Set X) (Q : β → Set X) (label : β → α)
    (hP : ∀ x : X, ∃! i : α, x ∈ P i) (hQ : ∀ x : X, ∃! j : β, x ∈ Q j)
    (hmQ : ∀ j, MeasurableSet (Q j)) (href : ∀ j, Q j ⊆ P (label j)) :
    itineraryEntropyRate f P ν ≤ itineraryEntropyRate f Q ν := by
  unfold itineraryEntropyRate
  refine iInf_mono fun n => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  apply finiteCellEntropy_le_of_refinement ν (itineraryCell f P) (itineraryCell f Q)
    (fun w : Fin (n+1) → β => label ∘ w) (itineraryCell_partition f P hP (n+1))
    (itineraryCell_partition f Q hQ (n+1)) (itineraryCell_measurable f hf Q hmQ)
  intro w x hx
  exact mem_iInter.mpr fun t => href (w t) (mem_iInter.mp hx t)

private def ValidFinitePartition (X : Type*) [MeasurableSpace X] :=
  Σ k : ℕ, {P : Fin k → Set X // (∀ x : X, ∃! i : Fin k, x ∈ P i) ∧ (∀ i, MeasurableSet (P i))}

private instance : Nonempty (ValidFinitePartition X) :=
  ⟨⟨1,fun _ => univ,fun x => ⟨0,mem_univ x,fun _ _ => Subsingleton.elim _ _⟩,
    fun _ => MeasurableSet.univ⟩⟩

private theorem measureEntropy_eq_iSup_valid (f : X → X) (ν : ProbabilityMeasure X) :
    measureEntropy f ν = ⨆ P : ValidFinitePartition X, itineraryEntropyRate f P.2.val ν := by
  apply le_antisymm
  · unfold measureEntropy
    refine iSup_le fun k => iSup_le fun P => iSup_le fun hP => iSup_le fun hm => ?_
    exact le_iSup (fun Q : ValidFinitePartition X => itineraryEntropyRate f Q.2.val ν)
      ⟨k,P,hP,hm⟩
  · exact iSup_le fun P => itineraryEntropyRate_le_measureEntropy f ν
      P.1 P.2.val P.2.property.1 P.2.property.2

private noncomputable def commonRefinement (P Q : ValidFinitePartition X) :
    ValidFinitePartition X := by
  let e := (Fintype.equivFin (Fin P.1 × Fin Q.1)).symm
  let R (i : Fin (Fintype.card (Fin P.1 × Fin Q.1))) := P.2.val (e i).1 ∩ Q.2.val (e i).2
  refine ⟨_,R,?_,fun i => (P.2.property.2 (e i).1).inter (Q.2.property.2 (e i).2)⟩
  intro x
  obtain ⟨a,ha,huniqueA⟩ := P.2.property.1 x
  obtain ⟨b,hb,huniqueB⟩ := Q.2.property.1 x
  have he : e (e.symm (a,b)) = (a,b) := e.apply_symm_apply _
  refine ⟨e.symm (a,b),by simpa only [R,he,Set.mem_inter_iff] using And.intro ha hb,?_⟩
  intro i hi
  apply e.injective
  rw [he]
  exact Prod.ext (huniqueA _ hi.1) (huniqueB _ hi.2)

private theorem itineraryEntropyRate_probabilityMixture' (f : X → X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (μ ν : ProbabilityMeasure X)
    (hμ : MeasurePreserving f (μ : Measure X) μ) (hν : MeasurePreserving f (ν : Measure X) ν)
    (P : ValidFinitePartition X) :
    itineraryEntropyRate f P.2.val (probabilityMixture a b ha hb hab μ ν) =
      ENNReal.ofReal a * itineraryEntropyRate f P.2.val μ +
        ENNReal.ofReal b * itineraryEntropyRate f P.2.val ν := by
  have hμP := itineraryEntropyRate_ne_top f P.2.val μ hμ P.2.property.1 P.2.property.2
  have hνP := itineraryEntropyRate_ne_top f P.2.val ν hν P.2.property.1 P.2.property.2
  rw [itineraryEntropyRate_probabilityMixture f a b ha hb hab μ ν hμ hν
      P.2.val P.2.property.1 P.2.property.2,
    ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb,ENNReal.ofReal_toReal hμP,ENNReal.ofReal_toReal hνP]

/-- The supremum over all finite partitions is affine on invariant
probabilities, by taking a common refinement of two test partitions. -/
theorem measureEntropy_probabilityMixture (f : X → X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (μ ν : ProbabilityMeasure X)
    (hμ : MeasurePreserving f (μ : Measure X) μ) (hν : MeasurePreserving f (ν : Measure X) ν) :
    measureEntropy f (probabilityMixture a b ha hb hab μ ν) =
      ENNReal.ofReal a * measureEntropy f μ + ENNReal.ofReal b * measureEntropy f ν := by
  apply le_antisymm (measureEntropy_probabilityMixture_le f a b ha hb hab μ ν hμ hν)
  rw [measureEntropy_eq_iSup_valid f μ,measureEntropy_eq_iSup_valid f ν,
    ENNReal.mul_iSup,ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le ?_
  intro P Q
  let R := commonRefinement P Q
  let e := (Fintype.equivFin (Fin P.1 × Fin Q.1)).symm
  have hP : itineraryEntropyRate f P.2.val μ ≤ itineraryEntropyRate f R.2.val μ :=
    itineraryEntropyRate_le_of_refinement f hμ.measurable μ P.2.val R.2.val (fun i => (e i).1)
      P.2.property.1 R.2.property.1 R.2.property.2 (fun _ _ hx => hx.1)
  have hQ : itineraryEntropyRate f Q.2.val ν ≤ itineraryEntropyRate f R.2.val ν :=
    itineraryEntropyRate_le_of_refinement f hν.measurable ν Q.2.val R.2.val (fun i => (e i).2)
      Q.2.property.1 R.2.property.1 R.2.property.2 (fun _ _ hx => hx.2)
  calc
    _ ≤ ENNReal.ofReal a * itineraryEntropyRate f R.2.val μ +
        ENNReal.ofReal b * itineraryEntropyRate f R.2.val ν := by gcongr
    _ = itineraryEntropyRate f R.2.val (probabilityMixture a b ha hb hab μ ν) :=
      (itineraryEntropyRate_probabilityMixture' f a b ha hb hab μ ν hμ hν R).symm
    _ ≤ _ := itineraryEntropyRate_le_measureEntropy f _ R.1 R.2.val R.2.property.1 R.2.property.2

end Bugeaud

end

/- BugeaudEntropyAveraging -/
section

/-
Preservation of entropy under averaging commuting embeddings of a
probability invariant under the reference map.
-/

namespace Bugeaud

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem orbitCesaro_succ_mixture (g : C(X,X)) (ν : ProbabilityMeasure X) (n : ℕ) :
    ∃ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1),
      orbitCesaro g ν (n+1) =
        probabilityMixture a b ha hb hab (orbitCesaro g ν n) (orbitMeasure g ν (n+1)) := by
  let a := ((n+1 : ℕ) : ℝ) / ((n+2 : ℕ) : ℝ)
  let b := (1 : ℝ) / ((n+2 : ℕ) : ℝ)
  have hpos : (0 : ℝ) < ((n+2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hb : 0 ≤ b := div_nonneg zero_le_one hpos.le
  have hab : a+b = 1 := by
    change ((n+1 : ℕ) : ℝ) / ((n+2 : ℕ) : ℝ) + 1 / ((n+2 : ℕ) : ℝ) = 1
    have hnum : ((n+1 : ℕ) : ℝ) + 1 = ((n+2 : ℕ) : ℝ) := by push_cast; ring
    rw [← add_div,hnum,div_self hpos.ne']
  refine ⟨a,b,ha,hb,hab,?_⟩
  apply Subtype.ext
  let A (k : ℕ) : Measure X := orbitMeasure g ν k
  let t : ℝ≥0∞ := (n+1 : ℕ)
  let s : ℝ≥0∞ := (n+2 : ℕ)
  have heA : ENNReal.ofReal a = t / s := by
    rw [show a = ((n+1 : ℕ) : ℝ) / ((n+2 : ℕ) : ℝ) from rfl, ENNReal.ofReal_div_of_pos hpos]
    simp only [ENNReal.ofReal_natCast,t,s]
  have heB : ENNReal.ofReal b = s⁻¹ := by
    rw [show b = 1 / ((n+2 : ℕ) : ℝ) from rfl, ENNReal.ofReal_div_of_pos hpos]
    simp only [ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div,s]
  have ht : t ≠ 0 := by simp [t]
  have ht' : t ≠ ∞ := by simp [t]
  have hs : t / s * t⁻¹ = s⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel ht ht',one_mul]
  change s⁻¹ • (∑ k ∈ range ((n+1)+1), A k) =
    ENNReal.ofReal a • (t⁻¹ • (∑ k ∈ range (n+1), A k)) + ENNReal.ofReal b • A (n+1)
  rw [sum_range_succ,smul_add,smul_smul,heA,heB,hs]

private theorem preserves_orbitMeasure (f g : C(X,X))
    (hfg : Function.Commute (f : X → X) (g : X → X))
    (ν : ProbabilityMeasure X) (hν : MeasurePreserving f (ν : Measure X) ν) (k : ℕ) :
    MeasurePreserving f (orbitMeasure g ν k : Measure X) (orbitMeasure g ν k : Measure X) := by
  have hg := (g.continuous.iterate k).measurable
  refine ⟨hν.measurable,?_⟩
  change (((ν : Measure X).map (g : X → X)^[k]).map f) =
    (ν : Measure X).map (g : X → X)^[k]
  rw [Measure.map_map hν.measurable hg,(hfg.iterate_right k).comp_eq,
    ← Measure.map_map hg hν.measurable,hν.map_eq]

omit [TopologicalSpace X] [BorelSpace X] in
private theorem measurableEmbedding_iterates (g : X → X) (hg : MeasurableEmbedding g) (k : ℕ) :
    MeasurableEmbedding (g^[k]) := by
  induction k with
  | zero => exact MeasurableEmbedding.id
  | succ k ih =>
    rw [iterate_succ]
    exact ih.comp hg

/-- Every finite Cesàro average under a commuting measurable embedding
has the entropy of the original invariant probability. -/
theorem measureEntropy_orbitCesaro_eq (f g : C(X,X))
    (hfg : Function.Commute (f : X → X) (g : X → X)) (hg : MeasurableEmbedding (g : X → X))
    (ν : ProbabilityMeasure X) (hν : MeasurePreserving f (ν : Measure X) ν) (n : ℕ) :
    MeasurePreserving f (orbitCesaro g ν n : Measure X) (orbitCesaro g ν n : Measure X) ∧
      measureEntropy f (orbitCesaro g ν n) = measureEntropy f ν := by
  induction n with
  | zero =>
    have he : orbitCesaro g ν 0 = ν := by
      apply Subtype.ext
      simp [orbitCesaro,orbitMeasure]
    rw [he]
    exact ⟨hν,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,hab,hmix⟩ := orbitCesaro_succ_mixture g ν n
    have hmp := preserves_orbitMeasure f g hfg ν hν (n+1)
    have he : measureEntropy f (orbitMeasure g ν (n+1)) = measureEntropy f ν :=
      measureEntropy_map_eq_of_embedding ν _ (measurableEmbedding_iterates g hg (n+1))
        f f hν.measurable (hfg.iterate_right (n+1)).symm
    rw [hmix]
    refine ⟨measurePreserving_probabilityMixture a b ha hb hab ih.1 hmp,?_⟩
    rw [measureEntropy_probabilityMixture f a b ha hb hab _ _ ih.1 hmp,ih.2,he,
      ← add_mul,← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_mul]

end Bugeaud

end

/- BugeaudRigidityGeometry -/
section

/-
The recurrence and closed-support steps in the measure-rigidity argument
of Einsiedler and Kleinbock, Section 3.
-/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation Filter Function MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped ENNReal Matrix MatrixGroups Topology

/-- The (p)-adic diagonal generator used to deduce recurrence along the local factor. -/
noncomputable def padicDiagonal (p : ℕ) [hp : Fact p.Prime] : SL(2, ℚ_[p]) :=
  diag2 (p : ℚ_[p])⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))

private theorem padicDiagonal_pow_entry (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicDiagonal p ^ n) 0 0 = ((p : ℚ_[p])⁻¹) ^ n := by
  have hdiag : (↑(padicDiagonal p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      Matrix.diagonal ![(p : ℚ_[p])⁻¹, (p : ℚ_[p])] := by
    rw [padicDiagonal, diag2_coe', inv_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  change (((padicDiagonal p ^ n : SL(2, ℚ_[p])) :
    Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0) = _
  rw [coe_pow, hdiag, Matrix.diagonal_pow]
  simp

/-- The positive powers of the diagonal generator eventually escape every
compact subset of `SL₂(ℚ_p)`. -/
theorem padicDiagonal_pow_eventually_notMem (p : ℕ) [hp : Fact p.Prime]
    (C : Set SL(2, ℚ_[p])) (hC : IsCompact C) :
    ∀ᶠ n : ℕ in atTop, padicDiagonal p ^ n ∉ C := by
  have hcont : Continuous fun g : SL(2, ℚ_[p]) => ‖g 0 0‖ :=
    ((_root_.continuous_apply 0).comp (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id 0)).norm
  obtain ⟨M, hM⟩ := (hC.image hcont).bddAbove
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hpR).eventually_gt_atTop M] with n hn
  intro h
  have hle := hM (mem_image_of_mem (fun g : SL(2, ℚ_[p]) => ‖g 0 0‖) h)
  rw [padicDiagonal_pow_entry, norm_pow, norm_inv, Padic.norm_p, inv_inv] at hle
  exact hn.not_ge hle

/-- Invariance under the whole forward cone implies invariance under the
purely (p)-adic generator. -/
theorem measurePreserving_padicDiagonal_of_cone_invariant (p : ℕ) [hp : Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : Measure (SliceQuotient p))
    (hν : ∀ a : ConeParameter, MeasurePreserving
      (fun x : SliceQuotient p => coneTime p a.1 a.2 a.2.property • x) ν ν) :
    MeasurePreserving (fun x : SliceQuotient p => ((1, padicDiagonal p) : Ambient p) • x) ν ν := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := measurePreserving_diagonal_of_cone_invariant p ν hν (p : ℝ)⁻¹ (inv_pos.mpr hpR) 1
  have hdiag : (diag2 ((p : ℝ)⁻¹)⁻¹ (inv_ne_zero (inv_pos.mpr hpR).ne') : SL(2, ℝ)) *
      (coneTime p 1 1 le_rfl).1 = 1 := by
    simp only [coneTime, one_mul, pow_one]
    have h := (diag2_mul_inv (p : ℝ) hpR.ne')
    simpa only [inv_inv] using h
  have he : (((diag2 ((p : ℝ)⁻¹)⁻¹ (inv_ne_zero (inv_pos.mpr hpR).ne'), 1) : Ambient p) *
      coneTime p 1 1 le_rfl ^ (1 : ℤ)) = (1, padicDiagonal p) := by
    rw [zpow_one]
    exact Prod.ext hdiag (by simp [coneTime, padicDiagonal])
  rwa [he] at h

private theorem smul_iterate_eq_pow {G X : Type*} [Monoid G] [MulAction G X] (g : G) (n : ℕ)
    (x : X) : (fun y : X => g • y)^[n] x = g ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]

/-- Invariance under the cone implies recurrence along the (p)-adic
factor as required in the rigidity hypothesis of Theorem 3.1. -/
theorem padic_recurrence_of_cone_invariant (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : ProbabilityMeasure (SliceQuotient p))
    (hν : ∀ a : ConeParameter, MeasurePreserving
      (fun x : SliceQuotient p => coneTime p a.1 a.2 a.2.property • x)
      (ν : Measure (SliceQuotient p)) ν)
    (B : Set (SliceQuotient p)) (hB : MeasurableSet B) :
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), x ∈ B → ∀ C : Set SL(2, ℚ_[p]), IsCompact C →
      ∃ g ∉ C, ((1, g) : Ambient p) • x ∈ B := by
  have hf := measurePreserving_padicDiagonal_of_cone_invariant p ν hν
  filter_upwards [hf.conservative.ae_mem_imp_frequently_image_mem hB.nullMeasurableSet]
    with x hx hxB C hC
  obtain ⟨n, hnB, hnC⟩ := ((hx hxB).and_eventually
    (padicDiagonal_pow_eventually_notMem p C hC)).exists
  exact ⟨padicDiagonal p ^ n, hnC, by
    simpa only [smul_iterate_eq_pow, Prod.pow_mk, one_pow] using hnB⟩

/-- Every orbit of the real factor is dense in the diagonal arithmetic quotient. -/
theorem dense_real_factor_orbit (p : ℕ) [Fact p.Prime] (x : SliceQuotient p) :
    DenseRange fun h : SL(2, ℝ) => ((h, 1) : Ambient p) • x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hp : DenseRange (fun γ : SL(2, LocalizedIntegers p) => g.2 * map (toPadics p) γ) :=
    ((Equiv.mulLeft g.2).surjective.denseRange).comp (denseRange_sl2_toPadics p)
      (continuous_const.mul continuous_id)
  apply (QuotientGroup.dense_preimage_mk (N := (diagonal p).range)).mp
  refine (dense_univ.prod hp).mono ?_
  rintro ⟨a, b⟩ ⟨_, γ, rfl⟩
  let h := a * (g.1 * map (toReals p) γ)⁻¹
  refine ⟨h, ?_⟩
  change QuotientGroup.mk (((h, 1) : Ambient p) * g) =
    QuotientGroup.mk ((a, g.2 * map (toPadics p) γ) : Ambient p)
  apply QuotientGroup.eq.mpr
  refine ⟨γ, ?_⟩
  apply eq_inv_mul_iff_mul_eq.mpr
  apply Prod.ext
  · change h * g.1 * map (toReals p) γ = a
    rw [mul_assoc, show h = a * (g.1 * map (toReals p) γ)⁻¹ by rfl, inv_mul_cancel_right]
  · change 1 * g.2 * map (toPadics p) γ = g.2 * map (toPadics p) γ
    rw [one_mul]

/-- Real-factor invariance gives positive mass to every nonempty open
set whenever the probability assigns full mass to a compact set. -/
theorem open_pos_of_real_factor_invariant_of_compact (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : ProbabilityMeasure (SliceQuotient p))
    (hν : ∀ h : SL(2, ℝ), MeasurePreserving
      (fun x : SliceQuotient p => ((h, 1) : Ambient p) • x) (ν : Measure (SliceQuotient p)) ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    {U : Set (SliceQuotient p)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (ν : Measure (SliceQuotient p)) U := by
  by_contra! hzero
  have hzero' : (ν : Measure (SliceQuotient p)) U = 0 := le_antisymm hzero bot_le
  let V (h : SL(2, ℝ)) := (fun x : SliceQuotient p => ((h, 1) : Ambient p) • x) ⁻¹' U
  have hVopen (h : SL(2, ℝ)) : IsOpen (V h) := hU.preimage (continuous_const_smul _)
  have hcover : K ⊆ ⋃ h, V h := by
    intro x _
    obtain ⟨h,hh⟩ := (dense_real_factor_orbit p x).exists_mem_open hU hne
    exact mem_iUnion.mpr ⟨h,hh⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover V hVopen hcover
  have hnull : (ν : Measure (SliceQuotient p)) (⋃ h ∈ S, V h) = 0 :=
    (measure_biUnion_null_iff S.finite_toSet.countable).2
      fun h _ => ((hν h).measure_preimage hU.measurableSet.nullMeasurableSet).trans hzero'
  have hle := measure_mono (μ := (ν : Measure (SliceQuotient p))) hS
  rw [hνK,hnull] at hle
  exact one_ne_zero (le_antisymm hle bot_le)

private abbrev PairedSpace (p : ℕ) [Fact p.Prime] :=
  (Fin 2 → ℝ) × (Fin 2 → ℚ_[p])

private theorem toReals_image_integer (p : ℕ) [Fact p.Prime] (a : ℤ) :
    toReals p (algebraMap ℤ (LocalizedIntegers p) a) = (a : ℝ) := by
  rw [toReals, IsLocalization.Away.lift_eq, Int.coe_castRingHom]

private theorem localizedRealInjective (p : ℕ) [Fact p.Prime] :
    Function.Injective (toReals p) := by
  apply (injective_iff_map_eq_zero (toReals p)).2
  intro z hz
  obtain ⟨a,y,rfl⟩ :=
    IsLocalization.exists_mk'_eq (S := LocalizedIntegers p) (Submonoid.powers (p : ℤ)) z
  have h := congrArg (toReals p) (IsLocalization.mk'_spec (LocalizedIntegers p) a y)
  rw [map_mul,hz,zero_mul,toReals_image_integer] at h
  have ha : a = 0 := by exact_mod_cast h.symm
  simp [ha]

/-- The diagonal arithmetic subgroup intersects the local factor trivially. -/
theorem padic_factor_mem_diagonal_iff (p : ℕ) [Fact p.Prime] (g : SL(2, ℚ_[p])) :
    ((1,g) : Ambient p) ∈ (BugeaudStrongApproximation.diagonal p).range ↔ g = 1 := by
  constructor
  · rintro ⟨γ,hγ⟩
    have hreal : map (toReals p) γ = 1 := congrArg Prod.fst hγ
    have h_one : γ = 1 := by
      ext i j
      apply localizedRealInjective p
      exact congrArg (fun A : SL(2, ℝ) => A i j)
        (hreal.trans (map_one (Matrix.SpecialLinearGroup.map (toReals p))).symm)
    have hlocal : map (toPadics p) γ = g := congrArg Prod.snd hγ
    rw [h_one, map_one] at hlocal
    exact hlocal.symm
  · rintro rfl
    exact (BugeaudStrongApproximation.diagonal p).range.one_mem

private theorem separated_localized_vector (p : ℕ) [Fact p.Prime]
    (z : Fin 2 → LocalizedIntegers p)
    (hreal : ∀ i, ‖toReals p (z i)‖ < 1)
    (hpadic : ∀ i, ‖toPadics p (z i)‖ < 1) :
    z = 0 := by
  funext i
  obtain ⟨a, ha⟩ := (localized_integral_iff p (z i)).mp (hpadic i).le
  obtain ⟨haL, haU⟩ := abs_lt.mp
    (by simpa only [← ha, toReals_image_integer, Real.norm_eq_abs] using hreal i)
  have hl : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < (a : ℝ) from haL)
  have hu : a < (1 : ℤ) := by exact_mod_cast (show (a : ℝ) < 1 from haU)
  have ha0 : a = 0 := by omega
  rw [← ha, ha0, map_zero]
  rfl

private theorem locally_noShortPairedVector (p : ℕ) [Fact p.Prime] (g : Ambient p) :
    ∃ (U : Set (Ambient p)) (δ : ℝ), IsOpen U ∧ g ∈ U ∧ 0 < δ ∧
      ∀ u ∈ U, NoShortPairedVector p δ u := by
  let undo (x : Ambient p × PairedSpace p) : PairedSpace p :=
    ((x.1.1⁻¹).val *ᵥ x.2.1, (x.1.2⁻¹).val *ᵥ x.2.2)
  have contR : Continuous (fun h : SL(2, ℝ) => h.val) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).continuous
  have contP : Continuous (fun h : SL(2, ℚ_[p]) => h.val) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℚ_[p])).continuous
  have hcont : Continuous undo :=
    ((contR.comp (continuous_fst.comp continuous_fst).inv).matrix_mulVec
      (continuous_fst.comp continuous_snd)).prodMk
    ((contP.comp (continuous_snd.comp continuous_fst).inv).matrix_mulVec
      (continuous_snd.comp continuous_snd))
  let W := undo ⁻¹' Metric.ball 0 1
  have hW : IsOpen W := Metric.isOpen_ball.preimage hcont
  have hsub : {g} ×ˢ ({0} : Set (PairedSpace p)) ⊆ W := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u ∈ ({g} : Set (Ambient p)) at hu
    change v ∈ ({0} : Set (PairedSpace p)) at hv
    obtain rfl : u = g := hu
    obtain rfl : v = 0 := hv
    change undo (u,(0 : PairedSpace p)) ∈ Metric.ball 0 1
    have hUndo : undo (u,(0 : PairedSpace p)) = 0 := by
      apply Prod.ext
      · change (u.1⁻¹).val *ᵥ (0 : Fin 2 → ℝ) = 0
        exact Matrix.mulVec_zero _
      · change (u.2⁻¹).val *ᵥ (0 : Fin 2 → ℚ_[p]) = 0
        exact Matrix.mulVec_zero _
    rw [hUndo]
    exact Metric.mem_ball_self zero_lt_one
  obtain ⟨U,V,hU,hV,hUg,hV0,hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_singleton hW hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (hV0 (Set.mem_singleton (0 : PairedSpace p))))
  refine ⟨U,δ,hU,hUg (Set.mem_singleton g),hδ,fun u hu z hz ⟨hr,hp⟩ => hz ?_⟩
  have hpair : pairedVector p u z ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
      pi_norm_lt_iff hδ, pi_norm_lt_iff hδ]
    exact ⟨hr,hp⟩
  have hundo : undo (u,pairedVector p u z) = (toReals p ∘ z, toPadics p ∘ z) := by
    apply Prod.ext
    · change (u.1⁻¹).val *ᵥ (u.1.val *ᵥ (toReals p ∘ z)) = toReals p ∘ z
      rw [Matrix.mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mulVec]
    · change (u.2⁻¹).val *ᵥ (u.2.val *ᵥ (toPadics p ∘ z)) = toPadics p ∘ z
      rw [Matrix.mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mulVec]
  have hw : undo (u,pairedVector p u z) ∈ Metric.ball 0 1 := hUV ⟨hu,hball hpair⟩
  rw [hundo, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
    pi_norm_lt_iff zero_lt_one, pi_norm_lt_iff zero_lt_one] at hw
  exact separated_localized_vector p z hw.1 hw.2

/-- Every compact set in the quotient has a uniform positive lower bound
on its nonzero localized vectors. -/
theorem compact_noShortPairedVector (p : ℕ) [Fact p.Prime]
    {K : Set (SliceQuotient p)} (hK : IsCompact K) :
    ∃ δ > 0, ∀ g : Ambient p, QuotientGroup.mk g ∈ K → NoShortPairedVector p δ g := by
  classical
  choose U d hU hUg hd hshort using locally_noShortPairedVector p
  let π : Ambient p → SliceQuotient p := QuotientGroup.mk
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun a => π '' U a)
    (fun a => QuotientGroup.isOpenMap_coe _ (hU a)) (by
      intro x _
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      exact mem_iUnion.mpr ⟨g,mem_image_of_mem π (hUg g)⟩)
  have hmin (T : Finset (Ambient p)) : ∃ δ > 0, ∀ a ∈ T, δ ≤ d a := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert a T _ ih =>
      obtain ⟨δ,hδ,hδT⟩ := ih
      refine ⟨min (d a) δ,lt_min (hd a) hδ,fun b hb => ?_⟩
      obtain rfl | hb := Finset.mem_insert.mp hb
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hδT b hb)
  obtain ⟨δ,hδ,hbound⟩ := hmin S
  refine ⟨δ,hδ,fun g hg => ?_⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hS hg)
  obtain ⟨haS,u,hu,heu⟩ := mem_iUnion.mp ha
  obtain ⟨γ,hγ⟩ := QuotientGroup.eq.mp heu
  have he : u * BugeaudStrongApproximation.diagonal p γ = g := eq_inv_mul_iff_mul_eq.mp hγ
  rw [← he, noShortPairedVector_mul_diagonal_iff]
  rintro z hz ⟨hr,hp⟩
  exact hshort a u hu z hz ⟨fun i => (hr i).trans_le (hbound a haS),
    fun i => (hp i).trans_le (hbound a haS)⟩

private theorem exists_shortPairedVector (p : ℕ) [hp : Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : Ambient p, ¬ NoShortPairedVector p δ g := by
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hδ
  have hw : 0 < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
  let r := ((p : ℝ) ^ m)⁻¹
  have hr : r ≠ 0 := inv_ne_zero hw.ne'
  let g : Ambient p := (diag2 (r * r) (mul_ne_zero hr hr),1)
  let z : Fin 2 → LocalizedIntegers p := ![(p : LocalizedIntegers p) ^ m, 0]
  have hz : z ≠ 0 := by
    intro hz
    have h := congrArg (fun y : Fin 2 → LocalizedIntegers p => toReals p (y 0)) hz
    exact hw.ne' (by simpa [z] using h)
  refine ⟨g,fun h => h z hz ⟨?_,?_⟩⟩
  · have hre : (pairedVector p g z).1 = ![r,0] := by
      funext i
      fin_cases i <;>
        simp [pairedVector, g, z, diag2_coe', dotProduct, Fin.sum_univ_two]
      dsimp [r]
      field_simp [hw.ne']
    rw [hre]
    intro i
    fin_cases i
    · have hsmall : r < δ := by
        simpa only [r, zpow_neg, zpow_natCast] using hm
      have hrnonneg : 0 ≤ r := inv_nonneg.mpr hw.le
      change ‖r‖ < δ
      simpa only [Real.norm_eq_abs, abs_of_nonneg hrnonneg] using hsmall
    · change ‖(0 : ℝ)‖ < δ
      simpa only [norm_zero] using hδ
  · have hsmall : ‖(p : ℚ_[p]) ^ m‖ < δ := by rwa [Padic.norm_p_pow]
    intro i
    fin_cases i
    · simpa [pairedVector, g, z] using hsmall
    · simpa [pairedVector, g, z] using hδ

/-- Every compact subset of the diagonal arithmetic quotient is proper. -/
theorem compact_ne_univ_arithmetic_quotient (p : ℕ) [Fact p.Prime]
    {K : Set (SliceQuotient p)} (hK : IsCompact K) : K ≠ univ := by
  obtain ⟨δ,hδ,hshort⟩ := compact_noShortPairedVector p hK
  obtain ⟨g,hg⟩ := exists_shortPairedVector p δ hδ
  intro heq
  exact hg (hshort g (heq ▸ mem_univ _))

/-- No real-factor-invariant probability on the diagonal quotient assigns
full measure to a compact set. -/
theorem real_factor_invariant_compact_mass_lt_one (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : ProbabilityMeasure (SliceQuotient p))
    (hν : ∀ h : SL(2, ℝ), MeasurePreserving
      (fun x : SliceQuotient p => ((h, 1) : Ambient p) • x) (ν : Measure (SliceQuotient p)) ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) :
    (ν : Measure (SliceQuotient p)) K < 1 := by
  have hle : (ν : Measure (SliceQuotient p)) K ≤ 1 :=
    (measure_mono (subset_univ K)).trans_eq measure_univ
  refine lt_of_le_of_ne hle fun h => ?_
  let : DiscreteTopology ((BugeaudStrongApproximation.diagonal p).range) :=
    BugeaudCompactTrapping.discrete_diagonal p
  let : T2Space (SliceQuotient p) := QuotientGroup.instT2Space
  have hne : Kᶜ.Nonempty := by
    by_contra hne
    apply compact_ne_univ_arithmetic_quotient p hK
    exact eq_univ_of_forall (fun x => by
      by_contra hx
      exact hne ⟨x,hx⟩)
  have hpos := open_pos_of_real_factor_invariant_of_compact p ν hν hK h hK.isClosed.isOpen_compl
    hne
  rw [measure_compl hK.isClosed.measurableSet (measure_ne_top _ _), measure_univ, h, tsub_self]
    at hpos
  exact (lt_irrefl _ hpos)

end Bugeaud

end

/- BugeaudErgodicSelection -/
section

/-
Ergodic maximizers of upper semicontinuous convex functions on the
common invariant probabilities of a compact metric system.
-/

namespace Bugeaud

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

variable {X J : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Probabilities preserved by each map in the family. -/
def familyInvariantProbabilities (g : J → C(X,X)) : Set (ProbabilityMeasure X) :=
  {ν | ∀ i, MeasurePreserving (g i) (ν : Measure X) ν}

private theorem isClosed_familyInvariantProbabilities [T2Space X] [HasOuterApproxClosed X]
    (g : J → C(X,X)) : IsClosed (familyInvariantProbabilities g) := by
  have he : familyInvariantProbabilities g =
      ⋂ i, {ν : ProbabilityMeasure X | ν.map (g i).continuous.measurable.aemeasurable = ν} := by
    ext ν
    simp only [familyInvariantProbabilities,mem_ofPred_eq,mem_iInter]
    constructor
    · intro h i
      exact Subtype.ext (h i).map_eq
    · intro h i
      exact ⟨(g i).continuous.measurable,congrArg Subtype.val (h i)⟩
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq (ProbabilityMeasure.continuous_map (g i).continuous)
    continuous_id

omit [TopologicalSpace X] [BorelSpace X] in
private theorem conditional_preserves_of_ae_invariant {f : X → X} {μ : Measure X}
    (hμ : MeasurePreserving f μ μ) {B : Set X} (hB : MeasurableSet B)
    (hfB : f ⁻¹' B =ᵐ[μ] B) :
    MeasurePreserving f μ[|B] μ[|B] := by
  have h := hμ.restrict_preimage hB
  rw [Measure.restrict_congr_set hfB] at h
  exact h.smul_measure _

private noncomputable def moment (ν : ProbabilityMeasure X) (u : X →ᵇ ℝ) : ℝ :=
  ∫ x, u x ∂(ν : Measure X)

private theorem continuous_moment : Continuous (moment : ProbabilityMeasure X → (X →ᵇ ℝ) → ℝ) :=
  continuous_pi fun u => ProbabilityMeasure.continuous_integral_boundedContinuousFunction u

private theorem moment_injective [T2Space X] [HasOuterApproxClosed X] :
    Function.Injective (moment : ProbabilityMeasure X → (X →ᵇ ℝ) → ℝ) := by
  intro μ ν h
  have hlim : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro u
    have hu := congrFun h u
    change (∫ x, u x ∂(μ : Measure X)) = ∫ x, u x ∂(ν : Measure X) at hu
    rw [← hu]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private theorem moment_probabilityMixture
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (μ ν : ProbabilityMeasure X) :
    moment (probabilityMixture a b ha hb hab μ ν) = a • moment μ + b • moment ν := by
  funext u
  change (∫ x, u x ∂(ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X))) =
    a*(∫ x, u x ∂(μ : Measure X)) + b*(∫ x, u x ∂(ν : Measure X))
  rw [integral_add_measure,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,smul_eq_mul]
  · exact (u.integrable _).smul_measure ENNReal.ofReal_ne_top
  · exact (u.integrable _).smul_measure ENNReal.ofReal_ne_top

/-- An upper semicontinuous convex function on a nonempty compact family of
invariant probabilities has a maximizer ergodic under the joint action. -/
theorem exists_jointlyErgodic_maximizer [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    (g : J → C(X,X)) (F : ProbabilityMeasure X → ℝ)
    (hne : (familyInvariantProbabilities g).Nonempty)
    (hUSC : UpperSemicontinuousOn F (familyInvariantProbabilities g))
    (hConvex : ∀ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
      (μ : ProbabilityMeasure X), μ ∈ familyInvariantProbabilities g →
      ∀ ν ∈ familyInvariantProbabilities g,
        F (probabilityMixture a b ha hb hab μ ν) ≤ a*F μ + b*F ν) :
    ∃ μ ∈ familyInvariantProbabilities g, IsMaxOn F (familyInvariantProbabilities g) μ ∧
      ∀ B : Set X, MeasurableSet B →
        (∀ i, g i ⁻¹' B =ᵐ[(μ : Measure X)] B) →
        (μ : Measure X) B = 0 ∨ (μ : Measure X) B = 1 := by
  let I := familyInvariantProbabilities g
  have hIclosed := isClosed_familyInvariantProbabilities g
  obtain ⟨μ₀,hμ₀,hmax⟩ := hUSC.exists_isMaxOn hne hIclosed.isCompact
  let M := I ∩ F ⁻¹' Ici (F μ₀)
  have hM : IsClosed M := by
    obtain ⟨V,hV,he⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp hUSC (F μ₀)
    change IsClosed (I ∩ F ⁻¹' Ici (F μ₀))
    rw [he]
    exact hIclosed.inter hV
  have hMne : M.Nonempty := ⟨μ₀,hμ₀,show F μ₀ ≤ F μ₀ from le_rfl⟩
  obtain ⟨m,hm⟩ := (hM.isCompact.image continuous_moment).extremePoints_nonempty
    (hMne.image moment)
  rcases mem_extremePoints_iff_left.mp hm with ⟨⟨μ,hμ,rfl⟩,he⟩
  refine ⟨μ,hμ.1,?_,?_⟩
  · intro ν hν
    change F ν ≤ F μ
    exact (hmax hν).trans hμ.2
  intro B hB hinv
  let mμ : Measure X := μ
  change mμ B = 0 ∨ mμ B = 1
  by_contra! hBad
  have hB₀ := hBad.1
  have hBC₀ : mμ Bᶜ ≠ 0 := by
    intro h
    have hadd := measure_add_measure_compl (μ := mμ) hB
    rw [h,add_zero,measure_univ] at hadd
    exact hBad.2 hadd
  let a := (mμ B).toReal
  let b := (mμ Bᶜ).toReal
  have ha : 0 < a := ENNReal.toReal_pos hB₀ (measure_ne_top _ _)
  have hb : 0 < b := ENNReal.toReal_pos hBC₀ (measure_ne_top _ _)
  have hab : a+b = 1 := by
    change (mμ B).toReal + (mμ Bᶜ).toReal = 1
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hB,measure_univ,ENNReal.toReal_one]
  let ν : ProbabilityMeasure X := ⟨mμ[|B],cond_isProbabilityMeasure hB₀⟩
  let ξ : ProbabilityMeasure X := ⟨mμ[|Bᶜ],cond_isProbabilityMeasure hBC₀⟩
  have hν : ν ∈ I := fun i => conditional_preserves_of_ae_invariant (hμ.1 i) hB (hinv i)
  have hξ : ξ ∈ I := fun i => conditional_preserves_of_ae_invariant (hμ.1 i) hB.compl
    (by simpa only [preimage_compl] using (hinv i).compl)
  have hmix : probabilityMixture a b ha.le hb.le hab ν ξ = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    ext S hS
    change (ENNReal.ofReal a • mμ[|B] + ENNReal.ofReal b • mμ[|Bᶜ]) S = mμ S
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      show ENNReal.ofReal a = mμ B from ENNReal.ofReal_toReal (measure_ne_top _ _),
      show ENNReal.ofReal b = mμ Bᶜ from ENNReal.ofReal_toReal (measure_ne_top _ _),
      mul_comm (mμ B),mul_comm (mμ Bᶜ)]
    exact cond_add_cond_compl_eq hB mμ
  have hval := hConvex a b ha.le hb.le hab ν hν ξ hξ
  rw [hmix] at hval
  have hν₀ := hmax hν
  have hξ₀ := hmax hξ
  have hμ_ge_max : F μ₀ ≤ F μ := hμ.2
  have hloss (r s : ℝ) : r * (F μ₀ - F ν) + s * (F μ₀ - F ξ) =
      (r+s)*F μ₀ - (r*F ν + s*F ξ) := by ring
  have hsum : a * (F μ₀ - F ν) + b * (F μ₀ - F ξ) ≤ 0 := by
    rw [hloss,hab,one_mul,sub_nonpos]
    exact hμ_ge_max.trans hval
  have hνEq : a * (F μ₀ - F ν) = 0 := le_antisymm
    (by linarith [mul_nonneg hb.le (sub_nonneg.mpr hξ₀)])
    (mul_nonneg ha.le (sub_nonneg.mpr hν₀))
  have hξEq : b * (F μ₀ - F ξ) = 0 := le_antisymm
    (by linarith [mul_nonneg ha.le (sub_nonneg.mpr hν₀)])
    (mul_nonneg hb.le (sub_nonneg.mpr hξ₀))
  have hνM : ν ∈ M := ⟨hν, (sub_eq_zero.mp ((mul_eq_zero.mp hνEq).resolve_left ha.ne')).le⟩
  have hξM : ξ ∈ M := ⟨hξ, (sub_eq_zero.mp ((mul_eq_zero.mp hξEq).resolve_left hb.ne')).le⟩
  have hsegment : moment μ ∈ openSegment ℝ (moment ν) (moment ξ) :=
    ⟨a,b,ha,hb,hab,by rw [← moment_probabilityMixture a b ha.le hb.le hab,hmix]⟩
  have hsame : ν = μ := moment_injective (he _ ⟨ν,hνM,rfl⟩ _ ⟨ξ,hξM,rfl⟩ hsegment)
  have hνB : (ν : Measure X) B = 1 := by
    change mμ[B | B] = 1
    rw [cond_apply hB,mul_comm,inter_self,ENNReal.mul_inv_cancel hB₀ (measure_ne_top _ _)]
  rw [hsame] at hνB
  exact hBad.2 hνB

/-- A positive finite upper semicontinuous entropy on the common
invariant probabilities is positive at a jointly ergodic probability. -/
theorem exists_jointlyErgodic_pos_measureEntropy [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    (g : J → C(X,X)) (j : J)
    (hUSC : UpperSemicontinuousOn (measureEntropy (g j)) (familyInvariantProbabilities g))
    (hFin : ∀ ν ∈ familyInvariantProbabilities g, measureEntropy (g j) ν ≠ ∞)
    (hpos : ∃ ν ∈ familyInvariantProbabilities g, 0 < measureEntropy (g j) ν) :
    ∃ μ ∈ familyInvariantProbabilities g, 0 < measureEntropy (g j) μ ∧
      ∀ B : Set X, MeasurableSet B →
        (∀ i, g i ⁻¹' B =ᵐ[(μ : Measure X)] B) →
        (μ : Measure X) B = 0 ∨ (μ : Measure X) B = 1 := by
  obtain ⟨ν,hν,hνpos⟩ := hpos
  let F (μ : ProbabilityMeasure X) := (measureEntropy (g j) μ).toReal
  have hUSCReal : UpperSemicontinuousOn F (familyInvariantProbabilities g) := by
    intro μ hμ r hlt
    have hr : 0 < r := ENNReal.toReal_nonneg.trans_lt hlt
    have hlt' : measureEntropy (g j) μ < ENNReal.ofReal r := by
      apply (ENNReal.toReal_lt_toReal (hFin μ hμ) ENNReal.ofReal_ne_top).1
      rwa [ENNReal.toReal_ofReal hr.le]
    filter_upwards [hUSC μ hμ _ hlt'] with ν hν
    have hreal := (ENNReal.toReal_lt_toReal hν.ne_top ENNReal.ofReal_ne_top).2 hν
    simpa only [F,ENNReal.toReal_ofReal hr.le] using hreal
  have hConvex (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
      (μ : ProbabilityMeasure X) (hμ : μ ∈ familyInvariantProbabilities g)
      (ξ : ProbabilityMeasure X) (hξ : ξ ∈ familyInvariantProbabilities g) :
      F (probabilityMixture a b ha hb hab μ ξ) ≤ a*F μ + b*F ξ :=
    measureEntropy_toReal_probabilityMixture_le (g j) a b ha hb hab μ ξ (hFin μ hμ) (hFin ξ hξ)
      (hμ j) (hξ j)
  obtain ⟨μ,hμ,hmax,hErg⟩ := exists_jointlyErgodic_maximizer g F ⟨ν,hν⟩ hUSCReal hConvex
  have hμPos := (ENNReal.toReal_pos hνpos.ne' (hFin ν hν)).trans_le (hmax hν)
  exact ⟨μ,hμ,ENNReal.toReal_pos_iff.mp hμPos |>.1,hErg⟩

end Bugeaud

end

/- BugeaudRigidityApplication -/
section

/-
The hypotheses and the compact-support consequence of the
Einsiedler–Kleinbock application of Lindenstrauss's rigidity theorem.
https://doi.org/10.1112/S0010437X07002801
https://doi.org/10.4007/annals.2006.163.165
-/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups

/-- Every measurable set jointly preserved modulo null sets has measure
zero or one. -/
def IsJointlyErgodic {A X : Type*} [MeasurableSpace X] (g : A → X → X)
    (μ : ProbabilityMeasure X) : Prop :=
  ∀ B : Set X, MeasurableSet B → (∀ a, g a ⁻¹' B =ᵐ[(μ : Measure X)] B) →
    (μ : Measure X) B = 0 ∨ (μ : Measure X) B = 1

theorem IsJointlyErgodic.map {A X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : A → X → X} {h : A → Y → Y} {μ : ProbabilityMeasure X} (hμ : IsJointlyErgodic g μ)
    (j : X → Y) (hj : Measurable j) (hsemi : ∀ a, Semiconj j (g a) (h a)) :
    IsJointlyErgodic h (μ.map hj.aemeasurable) := by
  intro B hB hinv
  have hpre (a : A) : g a ⁻¹' (j ⁻¹' B) =ᵐ[(μ : Measure X)] j ⁻¹' B := by
    have H := ae_of_ae_map hj.aemeasurable (hinv a)
    filter_upwards [H] with x hx
    change (h a (j x) ∈ B) = (j x ∈ B) at hx
    change (j (g a x) ∈ B) = (j x ∈ B)
    rwa [hsemi a x]
  have hmass := hμ (j ⁻¹' B) (hj hB) hpre
  simpa only [ProbabilityMeasure.map_apply' _ _ hB] using hmass

/-- A jointly invariant nonnegative function with a nonzero integral is
positive almost everywhere under a jointly ergodic probability. -/
theorem ae_positive_of_joint_ergodicity {A X : Type*} [MeasurableSpace X]
    {g : A → X → X} {μ : ProbabilityMeasure X} (hμ : IsJointlyErgodic g μ)
    (e : X → ℝ≥0∞) (he : Measurable e)
    (hinv : ∀ a, e ∘ g a =ᵐ[(μ : Measure X)] e)
    (hpos : 0 < ∫⁻ x, e x ∂(μ : Measure X)) :
    ∀ᵐ x ∂(μ : Measure X), 0 < e x := by
  let B : Set X := {x | 0 < e x}
  have hB : MeasurableSet B := measurableSet_lt measurable_const he
  have hB_inv (a : A) : g a ⁻¹' B =ᵐ[(μ : Measure X)] B :=
    (hinv a).mono fun _ hv => congrArg (fun r : ℝ≥0∞ => 0 < r) hv
  rcases hμ B hB hB_inv with hzero | hone
  · have hzero_ae : e =ᵐ[(μ : Measure X)] 0 := by
      rw [Filter.EventuallyEq,ae_iff]
      simpa only [B,mem_ofPred_eq,Pi.zero_apply,pos_iff_ne_zero] using hzero
    exact (hpos.ne' ((lintegral_eq_zero_iff he).2 hzero_ae)).elim
  · rw [ae_iff]
    change (μ : Measure X) Bᶜ = 0
    rw [measure_compl hB (measure_ne_top _ _),measure_univ,hone,tsub_self]

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace (SliceQuotient p)]

noncomputable def realDiagonalAction (r : {s : ℝ // 0 < s}) (x : SliceQuotient p) :
    SliceQuotient p := ((diag2 r.val r.property.ne',1) : Ambient p) • x

noncomputable def fullConeAction (a : ConeParameter) (x : SliceQuotient p) : SliceQuotient p :=
  coneTime p a.1 a.2 a.2.property • x

noncomputable def realTimeOneAction (x : SliceQuotient p) : SliceQuotient p :=
  realTime p 1 • x

/-- Every sufficiently distant local factor orbit returns to a measurable
set from almost every point of that set. -/
def PadicRecurrent (ν : ProbabilityMeasure (SliceQuotient p)) : Prop :=
  ∀ B : Set (SliceQuotient p), MeasurableSet B →
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), x ∈ B →
      ∀ C : Set SL(2, ℚ_[p]), IsCompact C → ∃ g ∉ C, ((1,g) : Ambient p) • x ∈ B

def RealDiagonalInvariant (ν : ProbabilityMeasure (SliceQuotient p)) : Prop :=
  ∀ r, MeasurePreserving (realDiagonalAction p r) (ν : Measure (SliceQuotient p)) ν

def RealFactorInvariant (ν : ProbabilityMeasure (SliceQuotient p)) : Prop :=
  ∀ h : SL(2, ℝ), MeasurePreserving (fun x : SliceQuotient p => ((h,1) : Ambient p) • x)
    (ν : Measure (SliceQuotient p)) ν

def ConeInvariant (ν : ProbabilityMeasure (SliceQuotient p)) : Prop :=
  ∀ a, MeasurePreserving (fullConeAction p a) (ν : Measure (SliceQuotient p)) ν

/-- A measurable disintegration of a probability into probabilities
ergodic for the real diagonal flow. -/
structure RealErgodicComponents (ν : ProbabilityMeasure (SliceQuotient p)) where
  component : SliceQuotient p → ProbabilityMeasure (SliceQuotient p)
  measurable_eval : ∀ B : Set (SliceQuotient p), MeasurableSet B →
    Measurable (fun x => (component x : Measure (SliceQuotient p)) B)
  barycenter_eq : ∀ B : Set (SliceQuotient p), MeasurableSet B →
    (∫⁻ x, (component x : Measure (SliceQuotient p)) B ∂(ν : Measure (SliceQuotient p))) =
      (ν : Measure (SliceQuotient p)) B
  ergodic_ae : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)),
    RealDiagonalInvariant p (component x) ∧ IsJointlyErgodic (realDiagonalAction p) (component x)

/-- Entropy equivariance and the zero-entropy consequence of the
real-flow disintegration of a jointly invariant probability. -/
structure RealErgodicEntropyComponents (ν : ProbabilityMeasure (SliceQuotient p))
    extends RealErgodicComponents p ν where
  measurable_entropy : AEMeasurable (fun x => measureEntropy (realTimeOneAction p) (component x))
    (ν : Measure (SliceQuotient p))
  invariant_entropy : ∀ a,
    (fun x => measureEntropy (realTimeOneAction p) (component (fullConeAction p a x))) =ᵐ[
      (ν : Measure (SliceQuotient p))]
      (fun x => measureEntropy (realTimeOneAction p) (component x))
  zero_entropy_of_components_zero :
    (∀ᵐ x ∂(ν : Measure (SliceQuotient p)), measureEntropy (realTimeOneAction p) (component x) = 0) →
      measureEntropy (realTimeOneAction p) ν = 0

theorem real_components_positive_ae_of_joint_entropy_positive (ν : ProbabilityMeasure (SliceQuotient p))
    (hCone : ConeInvariant p ν) (hjoint : IsJointlyErgodic (fullConeAction p) ν)
    (D : RealErgodicEntropyComponents p ν)
    (hPos : 0 < measureEntropy (realTimeOneAction p) ν) :
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), 0 < measureEntropy (realTimeOneAction p) (D.component x) := by
  let e (x : SliceQuotient p) := measureEntropy (realTimeOneAction p) (D.component x)
  have he : AEMeasurable e (ν : Measure (SliceQuotient p)) := D.measurable_entropy
  let E := he.mk e
  have hEq : e =ᵐ[(ν : Measure (SliceQuotient p))] E := he.ae_eq_mk
  have hInv (a : ConeParameter) : (fun x => E (fullConeAction p a x)) =ᵐ[
      (ν : Measure (SliceQuotient p))] E := by
    have H := hEq.comp_tendsto (hCone a).quasiMeasurePreserving.tendsto_ae
    exact H.symm.trans ((D.invariant_entropy a).trans hEq)
  have hInt : 0 < ∫⁻ x, E x ∂(ν : Measure (SliceQuotient p)) := by
    by_contra! hInt
    have hZero := (lintegral_eq_zero_iff he.measurable_mk).1 (le_antisymm hInt bot_le)
    exact hPos.ne' (D.zero_entropy_of_components_zero (hEq.trans hZero))
  filter_upwards [ae_positive_of_joint_ergodicity hjoint E he.measurable_mk hInv hInt,hEq] with x hx hxe
  change 0 < e x
  rwa [hxe]

/-- The real-invariance conclusion of Lindenstrauss's Theorem 1.1
specialized to the diagonal arithmetic quotient and the trivial compact
subgroup of the local factor. -/
def RecurrentPositiveEntropyRigidity : Prop :=
  ∀ ν : ProbabilityMeasure (SliceQuotient p), RealDiagonalInvariant p ν → PadicRecurrent p ν →
    ∀ D : RealErgodicComponents p ν,
      (∀ᵐ x ∂(ν : Measure (SliceQuotient p)),
        0 < measureEntropy (realTimeOneAction p) (D.component x)) →
      RealFactorInvariant p ν

variable [BorelSpace (SliceQuotient p)]

theorem realDiagonalInvariant_of_coneInvariant (ν : ProbabilityMeasure (SliceQuotient p))
    (hν : ConeInvariant p ν) : RealDiagonalInvariant p ν := by
  intro r
  have H := measurePreserving_diagonal_of_cone_invariant p ν hν (r.val)⁻¹
    (inv_pos.mpr r.property) 0
  change MeasurePreserving
    (fun x : SliceQuotient p => ((diag2 r.val r.property.ne',1) : Ambient p) • x)
    (ν : Measure (SliceQuotient p)) ν
  simpa only [zpow_zero,mul_one,inv_inv] using H

theorem padicRecurrent_of_coneInvariant (ν : ProbabilityMeasure (SliceQuotient p))
    (hν : ConeInvariant p ν) : PadicRecurrent p ν := padic_recurrence_of_cone_invariant p ν hν

/-- The real ergodic decomposition and rigidity imply zero real entropy
on compact sets of full probability. -/
theorem no_compact_positive_entropy_of_rigidity (ν : ProbabilityMeasure (SliceQuotient p))
    (hν : ConeInvariant p ν) (hjoint : IsJointlyErgodic (fullConeAction p) ν)
    (D : RealErgodicEntropyComponents p ν) (hRigid : RecurrentPositiveEntropyRigidity p)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1) :
    measureEntropy (realTimeOneAction p) ν = 0 := by
  by_contra hPos
  have hPosAe := real_components_positive_ae_of_joint_entropy_positive p ν hν hjoint D
    (pos_iff_ne_zero.mpr hPos)
  have hReal := hRigid ν (realDiagonalInvariant_of_coneInvariant p ν hν)
    (padicRecurrent_of_coneInvariant p ν hν) D.toRealErgodicComponents hPosAe
  exact (real_factor_invariant_compact_mass_lt_one p ν hReal hK).ne hνK

end Bugeaud

end

/- BugeaudCompactRigidity -/
section

/-
The compact trapped-slice conclusion from entropy regularity, the
real-flow disintegration and the measure-rigidity implication.
-/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal

local instance (p : ℕ) [Fact p.Prime] : T2Space (SliceQuotient p) := sliceQuotient_t2Space p

/-- Upper semicontinuity and finiteness of real time-one entropy on the
invariant probabilities of each compact trapped core. -/
def CompactCoreEntropyRegular (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Set (SliceQuotient p)), IsCompact K →
    ∀ [MeasurableSpace (ConeTrappingCore p K)] [BorelSpace (ConeTrappingCore p K)],
      let f := compactConeAction p K realTimeOneParameter
      let I := {ν : ProbabilityMeasure (ConeTrappingCore p K) |
        MeasurePreserving f (ν : Measure _) (ν : Measure _)}
      UpperSemicontinuousOn (measureEntropy f) I ∧
        ∀ ν ∈ I, measureEntropy f ν ≠ ∞

/-- The real-flow disintegration and entropy identity for compactly
supported, jointly ergodic cone-invariant probabilities. -/
def CompactRealEntropyDecomposition (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] : Prop :=
  ∀ ν : ProbabilityMeasure (SliceQuotient p), ConeInvariant p ν →
    IsJointlyErgodic (fullConeAction p) ν →
    ∀ K : Set (SliceQuotient p), IsCompact K → (ν : Measure (SliceQuotient p)) K = 1 →
      Nonempty (RealErgodicEntropyComponents p ν)

private theorem compactConeAction_measurableEmbedding (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    [MeasurableSpace (ConeTrappingCore p K)] [BorelSpace (ConeTrappingCore p K)]
    (a : ConeParameter) : MeasurableEmbedding
      (compactConeAction p K a : ConeTrappingCore p K → ConeTrappingCore p K) := by
  let : CompactSpace (ConeTrappingCore p K) :=
    isCompact_iff_compactSpace.mp (isCompact_coneTrappingCore p K hK)
  apply ((compactConeAction p K a).continuous.isClosedEmbedding ?_).measurableEmbedding
  intro x y he
  apply Subtype.ext
  have hv := congrArg Subtype.val he
  let s := coneTime p a.1 a.2 a.2.property
  change s • x.val = s • y.val at hv
  have hh := congrArg (fun z : SliceQuotient p => s⁻¹ • z) hv
  simpa only [inv_smul_smul] using hh

/-- The trapped slice is zero-dimensional if the compactly supported
jointly ergodic probabilities have zero real entropy. -/
theorem cone_trapped_dimH_zero_of_entropy_obstruction (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    [MeasurableSpace (ConeTrappingCore p K)] [BorelSpace (ConeTrappingCore p K)]
    (hRegular : CompactCoreEntropyRegular p)
    (hNo : ∀ ν : ProbabilityMeasure (SliceQuotient p), ConeInvariant p ν →
      IsJointlyErgodic (fullConeAction p) ν →
      (ν : Measure (SliceQuotient p)) (ConeTrappingCore p K) = 1 →
      measureEntropy (realTimeOneAction p) ν = 0) : dimH (ConeTrappedSlice p K) = 0 := by
  apply cone_trapped_dimH_zero_of_coverEntropy_le_zero p K hK
  by_contra! hpos
  let X := ConeTrappingCore p K
  let g := compactConeAction p K
  let f := g realTimeOneParameter
  let I := {ν : ProbabilityMeasure X | MeasurePreserving f (ν : Measure X) ν}
  have hC : IsCompact (ConeTrappingCore p K) := isCompact_coneTrappingCore p K hK
  let : CompactSpace X := isCompact_iff_compactSpace.mp hC
  let : MetrizableSpace X := coneCoreMetrizable p K hK
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨hUSC,hfin⟩ := hRegular K hK
  obtain ⟨μ₀,k,P,hμ₀,hP,hPm,_,hent⟩ :=
    positive_compactRealEntropy_gives_invariant_partition p K hK hpos
  have hμ₀pos : 0 < measureEntropy f μ₀ :=
    hent.trans_le (itineraryEntropyRate_le_measureEntropy f μ₀ k P hP hPm)
  let c := measureEntropy f μ₀
  let E := I ∩ (measureEntropy f) ⁻¹' Ici c
  have hIclosed : IsClosed I := by
    have hI : I = {ν : ProbabilityMeasure X |
      ν.map f.continuous.measurable.aemeasurable = ν} := by
      ext ν
      constructor
      · intro hν
        exact Subtype.ext hν.map_eq
      · intro hν
        exact ⟨f.continuous.measurable,congrArg Subtype.val hν⟩
    rw [hI]
    exact isClosed_eq (ProbabilityMeasure.continuous_map f.continuous) continuous_id
  have hEclosed : IsClosed E := by
    obtain ⟨V,hV,hEq⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp hUSC c
    change IsClosed (I ∩ (measureEntropy f) ⁻¹' Ici c)
    rw [hEq]
    exact hIclosed.inter hV
  have hAvg (a : ConeParameter) (ν : ProbabilityMeasure X) (hν : ν ∈ E) (n : ℕ) :
      orbitCesaro (g a) ν n ∈ E := by
    have h := measureEntropy_orbitCesaro_eq f (g a)
      (compactConeAction_commute p K realTimeOneParameter a)
      (compactConeAction_measurableEmbedding p K hK a) ν hν.1 n
    refine ⟨h.1,?_⟩
    change c ≤ measureEntropy f (orbitCesaro (g a) ν n)
    rw [h.2]
    exact hν.2
  have hEne : E.Nonempty := ⟨μ₀,hμ₀,show c ≤ measureEntropy f μ₀ from le_rfl⟩
  obtain ⟨μ₁,hμ₁,hfix⟩ := exists_invariant_probability_of_closed_cone_family
    p K hK E hEclosed hEne hAvg
  have hμ₁inv : μ₁ ∈ familyInvariantProbabilities g :=
    fun a => ⟨(g a).continuous.measurable,congrArg Subtype.val (hfix a)⟩
  have hIncl : familyInvariantProbabilities g ⊆ I := fun _ h => h realTimeOneParameter
  obtain ⟨μ,hμ,hμpos,hμerg⟩ := exists_jointlyErgodic_pos_measureEntropy g realTimeOneParameter
    (hUSC.mono hIncl) (fun ν hν => hfin ν (hIncl hν))
    ⟨μ₁,hμ₁inv,hμ₀pos.trans_le hμ₁.2⟩
  let j : X → SliceQuotient p := Subtype.val
  have hj : MeasurableEmbedding j := hC.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  let ν := μ.map hj.measurable.aemeasurable
  have hSemi (a : ConeParameter) : Semiconj j (g a) (fullConeAction p a) := fun _ => rfl
  have hνinv : ConeInvariant p ν := by
    intro a
    have hA : Measurable (fullConeAction p a) := (continuous_const_smul _).measurable
    refine ⟨hA,?_⟩
    change ((μ : Measure X).map j).map (fullConeAction p a) = (μ : Measure X).map j
    rw [Measure.map_map hA hj.measurable,← (hSemi a).comp_eq,
      ← Measure.map_map hj.measurable (g a).continuous.measurable,(hμ a).map_eq]
  have hνerg : IsJointlyErgodic (fullConeAction p) ν :=
    IsJointlyErgodic.map hμerg j hj.measurable hSemi
  have hνmass : (ν : Measure (SliceQuotient p)) (ConeTrappingCore p K) = 1 := by
    rw [ProbabilityMeasure.map_apply' _ _ hC.isClosed.measurableSet,
      show j ⁻¹' ConeTrappingCore p K = univ from eq_univ_of_forall (fun x => x.property),measure_univ]
  have hSemiTime : Semiconj j f (realTimeOneAction p) := by
    intro x
    change j ((compactConeAction p K realTimeOneParameter) x) = _
    rw [compactConeAction_timeOne p K]
    rfl
  have hRealMeas : Measurable (realTimeOneAction p) := (continuous_const_smul _).measurable
  have hνpos : 0 < measureEntropy (realTimeOneAction p) ν := by
    rwa [measureEntropy_map_eq_of_embedding μ j hj f _ hRealMeas hSemiTime]
  exact hνpos.ne' (hNo ν hνinv hνerg hνmass)

/-- The compact trapped-slice conclusion with the three measure-theoretic
inputs specialized to the real-factor invariance formulation. -/
theorem cone_trapped_dimH_zero_of_measure_inputs (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K)
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    [MeasurableSpace (ConeTrappingCore p K)] [BorelSpace (ConeTrappingCore p K)]
    (hRegular : CompactCoreEntropyRegular p) (hDecomp : CompactRealEntropyDecomposition p)
    (hRigid : RecurrentPositiveEntropyRigidity p) : dimH (ConeTrappedSlice p K) = 0 := by
  apply cone_trapped_dimH_zero_of_entropy_obstruction p K hK hRegular
  intro ν hνinv hνerg hνmass
  have hC := isCompact_coneTrappingCore p K hK
  obtain ⟨D⟩ := hDecomp ν hνinv hνerg _ hC hνmass
  exact no_compact_positive_entropy_of_rigidity p ν hνinv hνerg D hRigid hC hνmass

end Bugeaud

end

/- BugeaudBowenLifts -/
section

/- On a compact set of a quotient by a discrete subgroup, a finite
sequence of close orbit pairs lifts to consecutive conjugates of one
small group element. -/

namespace Bugeaud

open Filter Set Topology
open BugeaudCompactTrapping

private theorem conjugate_pow_succ {G : Type*} [Group G] (a v : G) (j : ℕ) :
    a * (a ^ j * v * (a ^ j)⁻¹) * a⁻¹ = a ^ (j+1) * v * (a ^ (j+1))⁻¹ := by
  rw [pow_succ']
  group

theorem close_orbit_pairs_lift_to_conjugates {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) {K : Set (G ⧸ Γ)} (hK : IsCompact K)
    {U : Set G} (hU : IsOpen U) (hOne : 1 ∈ U) (hΓ : ∀ a ∈ U, a ∈ Γ → a = 1)
    (a : G) (O : Set G) (hO : O ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ O ∧
      ∀ (x y : G ⧸ Γ) (n : ℕ),
        (∀ j ≤ n, a^j • x ∈ K) →
        (∀ j ≤ n, ∃ v ∈ V, v • (a^j • x) = a^j • y) →
        ∃ v : G, ∀ j ≤ n, a^j * v * (a^j)⁻¹ ∈ V ∧
          (a^j * v * (a^j)⁻¹) • (a^j • x) = a^j • y := by
  obtain ⟨W,hW,hstab⟩ := compact_uniform_stabilizer Γ hK hU hOne hΓ
  let d (z : G × G) := z.1⁻¹ * z.2
  have hd : Continuous d := continuous_fst.inv.mul continuous_snd
  have hdW : d ⁻¹' W ∈ 𝓝 ((1 : G), (1 : G)) :=
    hd.continuousAt.preimage_mem_nhds (by simpa [d] using hW)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hdW
  let c (v : G) := a * v * a⁻¹
  have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  have hcB : c ⁻¹' B ∈ 𝓝 (1 : G) :=
    hc.continuousAt.preimage_mem_nhds (by simpa [c] using hB)
  obtain ⟨V,hVsub,hVopen,hVone⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hA hcB) hO)
  refine ⟨V,hVopen,hVone,fun _ hv => (hVsub hv).2,?_⟩
  intro x y n hKx hclose
  obtain ⟨v,hv,hvxy⟩ := hclose 0 (Nat.zero_le n)
  have hxy : v • x = y := by simpa using hvxy
  refine ⟨v,?_⟩
  have htranslate (j : ℕ) : (a^j * v * (a^j)⁻¹) • (a^j • x) = a^j • y := by
    calc
      (a^j * v * (a^j)⁻¹) • (a^j • x) = a^j • (v • x) := by
        rw [← mul_smul, inv_mul_cancel_right, mul_smul]
      _ = a^j • y := by rw [hxy]
  intro j hj
  refine ⟨?_,htranslate j⟩
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    obtain ⟨w,hw,hwy⟩ := hclose (j+1) hj
    have hvj := ih (Nat.le_of_succ_le hj)
    let b := a^(j+1) * v * (a^(j+1))⁻¹
    have hb : b ∈ B := by
      change a^(j+1) * v * (a^(j+1))⁻¹ ∈ B
      rw [← conjugate_pow_succ a v j]
      change c (a^j * v * (a^j)⁻¹) ∈ B
      exact (hVsub hvj).1.2
    have hwA : w ∈ A := (hVsub hw).1.1
    have hWb : w⁻¹ * b ∈ W := @hAB (w,b) ⟨hwA,hb⟩
    have hfix : (w⁻¹ * b) • (a^(j+1) • x) = a^(j+1) • x := by
      rw [mul_smul, show b • (a^(j+1) • x) = _ from htranslate (j+1), ← hwy,
        inv_smul_smul]
    have he := hstab _ (hKx (j+1) hj) _ hWb hfix
    have hbw : b = w := by
      calc
        b = w * (w⁻¹ * b) := (mul_inv_cancel_left w b).symm
        _ = w := by rw [he,mul_one]
    change b ∈ V
    rwa [hbw]

end Bugeaud

end

/- BugeaudBowenCoordinates -/
section

/- In real/p-adic diagonal dynamics, the orbit of a relative displacement
is determined by bounded initial coordinates and one bounded final coordinate. -/

namespace Bugeaud

open Set Matrix Matrix.SpecialLinearGroup Topology TopologicalSpace
open BugeaudStrongApproximation BugeaudCompactTrapping BugeaudEntropyCovers
open scoped MatrixGroups Matrix.Norms.Elementwise

local instance {R : Type*} [NormedAddCommGroup R] [ProperSpace R] :
    ProperSpace (Matrix (Fin 2) (Fin 2) R) :=
  inferInstanceAs (ProperSpace (Fin 2 → Fin 2 → R))

theorem realTime_one_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (realTime p 1)^n = realTime p n := by
  induction n with
  | zero => rw [pow_zero,realTime_zero]
  | succ n ih => rw [pow_succ',ih,realTime_succ p n]

/-- Matrix coordinates with a rescaled upper and lower off-diagonal entry. -/
def scaledOffDiagonal (a b : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 0 0, a * M 0 1; b * M 1 0, M 1 1]

theorem continuous_scaledOffDiagonal : Continuous
    (fun z : (ℝ × ℝ) × Matrix (Fin 2) (Fin 2) ℝ => scaledOffDiagonal z.1.1 z.1.2 z.2) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [scaledOffDiagonal] <;> fun_prop

theorem realConjugation_coordinates (p : ℕ) [Fact p.Prime] (n : ℕ) (g : Ambient p) :
    (↑((realTime p n * g * (realTime p n)⁻¹).1) : Matrix (Fin 2) (Fin 2) ℝ) =
      scaledOffDiagonal (Real.exp (-2*(n : ℝ))) (Real.exp (2*(n : ℝ))) g.1.val := by
  let e := Real.exp (n : ℝ)
  have he : e ≠ 0 := Real.exp_ne_zero _
  have hpos : Real.exp (2*(n : ℝ)) = e^2 := by rw [two_mul,Real.exp_add,pow_two]
  have hneg : Real.exp (-2*(n : ℝ)) = (e^2)⁻¹ := by
    rw [neg_mul,Real.exp_neg,hpos]
  change (diag2 e⁻¹ (inv_ne_zero he) * g.1 * (diag2 e⁻¹ (inv_ne_zero he))⁻¹).val = _
  simp only [diag2_inv,coe_mul,diag2_coe',inv_inv,hpos,hneg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaledOffDiagonal,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
    field_simp [he]

theorem padicConjugation_coordinates (p : ℕ) [Fact p.Prime] (n : ℕ) (g : Ambient p) :
    (realTime p n * g * (realTime p n)⁻¹).2 = g.2 := by
  simp [realTime]

theorem realConjugation_endpoint_coordinates (p : ℕ) [Fact p.Prime] {j n : ℕ}
    (hjn : j ≤ n) (g : Ambient p) :
    (↑((realTime p j * g * (realTime p j)⁻¹).1) : Matrix (Fin 2) (Fin 2) ℝ) =
      scaledOffDiagonal (Real.exp (-2 * (j : ℝ))) (Real.exp (-2 * ((n-j : ℕ) : ℝ)))
        (scaledOffDiagonal 1 (Real.exp (2*(n : ℝ))) g.1.val) := by
  rw [realConjugation_coordinates]
  have he : Real.exp (-(2 * ((n-j : ℕ) : ℝ))) * Real.exp (2*(n : ℝ)) = Real.exp (2*(j : ℝ)) := by
    rw [← Real.exp_add,Nat.cast_sub hjn]
    congr 1
    ring
  ext i k
  fin_cases i <;> fin_cases k <;> simp [scaledOffDiagonal, ← mul_assoc,he]

/-- Compactness makes closeness in the first variable uniform over all
auxiliary parameters in the second variable. -/
theorem exists_uniform_parameter_scale {A B C : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [TopologicalSpace C]
    {K : Set A} (hK : IsCompact K) {L : Set B} (hL : IsCompact L)
    (F : A × B → C) (hF : Continuous F) {R : Set (C × C)} (hR : IsOpen R)
    (hrefl : ∀ c : C, (c,c) ∈ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ K, ∀ b ∈ L, ∀ a' : A, dist a a' < δ →
      (F (a,b), F (a',b)) ∈ R := by
  let D := (fun z : A × B => (z,z)) '' (K ×ˢ L)
  have hD : IsCompact D := (hK.prod hL).image (continuous_id.prodMk continuous_id)
  let W := (Prod.map F F) ⁻¹' R
  have hW : IsOpen W := hR.preimage (hF.prodMap hF)
  have hDW : D ⊆ W := by
    rintro z ⟨u,hu,rfl⟩
    exact hrefl (F u)
  obtain ⟨U,hU,_,hUball⟩ := lebesgue_number_of_compact_open hD hW hDW
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_uniformity_dist.mp hU
  refine ⟨δ,hδ,fun a ha b hb a' hdist => ?_⟩
  have haD : ((a,b),(a,b)) ∈ D := ⟨(a,b),⟨ha,hb⟩,rfl⟩
  change ((a,b),(a',b)) ∈ W
  apply hUball _ haD
  apply hδU
  simpa [Prod.dist_eq, dist_nonneg] using hdist

abbrev AmbientMatrix (p : ℕ) [Fact p.Prime] :=
  Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℚ_[p]

def ambientMatrix (p : ℕ) [Fact p.Prime] (g : Ambient p) : AmbientMatrix p :=
  (g.1.val,g.2.val)

theorem isClosedEmbedding_ambientMatrix (p : ℕ) [Fact p.Prime] :
    IsClosedEmbedding (ambientMatrix p) :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).prodMap
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℚ_[p]))

noncomputable def conjugationParameter (p : ℕ) [Fact p.Prime] (n : ℕ) (g : Ambient p) : AmbientMatrix p :=
  (scaledOffDiagonal 1 (Real.exp (2*(n : ℝ))) g.1.val, g.2.val)

/-- Relative displacements whose initial and final conjugates are small
belong to one compact parameter set. Nearby parameters have small relative
displacement throughout the entire segment, uniformly in its length. -/
theorem compact_conjugation_parameters (p : ℕ) [Fact p.Prime] :
    ∃ (O : Set (Ambient p)) (K : Set (AmbientMatrix p)), O ∈ 𝓝 (1 : Ambient p) ∧ IsCompact K ∧
      (∀ n (g : Ambient p), g ∈ O → realTime p n * g * (realTime p n)⁻¹ ∈ O →
        conjugationParameter p n g ∈ K) ∧
      ∀ U : Set (Ambient p), IsOpen U → (1 : Ambient p) ∈ U →
        ∃ δ > 0, ∀ {n j : ℕ}, j ≤ n → ∀ g h : Ambient p,
          conjugationParameter p n g ∈ K →
          dist (conjugationParameter p n g) (conjugationParameter p n h) < δ →
          (realTime p j * h * (realTime p j)⁻¹) * (realTime p j * g * (realTime p j)⁻¹)⁻¹ ∈ U := by
  let e := ambientMatrix p
  have he := isClosedEmbedding_ambientMatrix p
  let O := e ⁻¹' Metric.ball (e 1) 1
  let K := Metric.closedBall (e 1).1 1 ×ˢ Metric.closedBall (e 1).2 1
  refine ⟨O,K,he.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one),
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _),?_,?_⟩
  · intro n g h0 hn
    change dist (e g) (e 1) < 1 at h0
    change dist (e (realTime p n * g * (realTime p n)⁻¹)) (e 1) < 1 at hn
    rw [Prod.dist_eq,max_lt_iff] at h0 hn
    refine ⟨?_,Metric.mem_closedBall.mpr h0.2.le⟩
    apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    apply (dist_pi_le_iff zero_le_one).mpr
    intro j
    have cell {M N : Matrix (Fin 2) (Fin 2) ℝ} (h : dist M N ≤ 1) (i j : Fin 2) :
        dist (M i j) (N i j) ≤ 1 :=
      (dist_pi_le_iff zero_le_one).mp ((dist_pi_le_iff zero_le_one).mp h i) j
    have h0cell := cell h0.1.le i j
    have hncell := cell hn.1.le i j
    change dist ((↑((realTime p n * g * (realTime p n)⁻¹).1) : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((e 1).1 i j) ≤ 1 at hncell
    rw [realConjugation_coordinates] at hncell
    fin_cases i <;> fin_cases j
    · simpa [conjugationParameter,scaledOffDiagonal,e,ambientMatrix] using h0cell
    · simpa [conjugationParameter,scaledOffDiagonal,e,ambientMatrix] using h0cell
    · simpa [conjugationParameter,scaledOffDiagonal,e,ambientMatrix] using hncell
    · simpa [conjugationParameter,scaledOffDiagonal,e,ambientMatrix] using h0cell
  · intro U hU hOne
    let R₀ : Set (Ambient p × Ambient p) := {z | z.2 * z.1⁻¹ ∈ U}
    have hR₀ : IsOpen R₀ := hU.preimage (continuous_snd.mul continuous_fst.inv)
    have hep := he.prodMap he
    obtain ⟨R,hR,heR⟩ := hep.isInducing.isOpen_iff.mp hR₀
    let R' := R ∪ (range (Prod.map e e))ᶜ
    have hR' : IsOpen R' := hR.union hep.isClosed_range.isOpen_compl
    have hrefl (x : AmbientMatrix p) : (x,x) ∈ R' := by
      by_cases hx : (x,x) ∈ range (Prod.map e e)
      · obtain ⟨⟨a,b⟩,hab⟩ := hx
        have heab : e a = e b := (congrArg Prod.fst hab).trans (congrArg Prod.snd hab).symm
        have hab' : a = b := he.injective heab
        subst b
        apply Or.inl
        rw [← hab]
        change (a,a) ∈ (Prod.map e e) ⁻¹' R
        rw [heR]
        simpa [R₀] using hOne
      · exact Or.inr hx
    let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
    let F (z : AmbientMatrix p × (ℝ × ℝ)) : AmbientMatrix p :=
      (scaledOffDiagonal z.2.1 z.2.2 z.1.1,z.1.2)
    have hF : Continuous F :=
      (continuous_scaledOffDiagonal.comp (continuous_snd.prodMk continuous_fst.fst)).prodMk
        continuous_fst.snd
    obtain ⟨δ,hδ,hparam⟩ := exists_uniform_parameter_scale
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      (isCompact_Icc.prod isCompact_Icc) F hF hR' hrefl
    refine ⟨δ,hδ,fun {n j} hj g h hg hdist => ?_⟩
    let τ := (Real.exp (-2*(j : ℝ)),Real.exp (-2*((n-j : ℕ) : ℝ)))
    have hτ : τ ∈ S := by
      constructor <;> exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))⟩
    let C (v : Ambient p) := realTime p j * v * (realTime p j)⁻¹
    have hFv (v : Ambient p) : F (conjugationParameter p n v,τ) = e (C v) := by
      apply Prod.ext
      · exact (realConjugation_endpoint_coordinates p hj v).symm
      · exact congrArg Subtype.val (padicConjugation_coordinates p j v).symm
    have hv := hparam _ hg τ hτ _ hdist
    rw [hFv,hFv] at hv
    have hr : (e (C g),e (C h)) ∈ R := hv.resolve_right (fun hbad => hbad ⟨(C g,C h),rfl⟩)
    change (C g,C h) ∈ R₀
    exact heR ▸ hr

end Bugeaud

end

/- BugeaudBowenCover -/
section

/- A small orbit neighborhood in the arithmetic quotient admits a
bounded number of arbitrarily finer orbit neighborhoods, uniformly in time. -/

namespace Bugeaud

open Set Filter Topology
open BugeaudStrongApproximation BugeaudCompactTrapping BugeaudEntropyCovers
open scoped Matrix.Norms.Elementwise

theorem finite_cover_inside_close_orbit_neighborhood (p : ℕ) [Fact p.Prime]
    (K : Set (SliceQuotient p)) (hK : IsCompact K) :
    ∃ V : Set (Ambient p), IsOpen V ∧ 1 ∈ V ∧
      ∀ U : Set (Ambient p), IsOpen U → (1 : Ambient p) ∈ U →
        ∃ N : ℕ, ∀ (x : SliceQuotient p) (S : Set (SliceQuotient p)) (n : ℕ),
          (∀ j ≤ n, realTime p j • x ∈ K) →
          (∀ y ∈ S, ∀ j ≤ n, ∃ v ∈ V, v • (realTime p j • x) = realTime p j • y) →
          ∃ T : Finset (SliceQuotient p), T.card ≤ N ∧ (↑T : Set (SliceQuotient p)) ⊆ S ∧
            ∀ y ∈ S, ∃ z ∈ T, ∀ j ≤ n,
              ∃ u ∈ U, u • (realTime p j • z) = realTime p j • y := by
  classical
  obtain ⟨O,A,hO,hA,hends,hstability⟩ := compact_conjugation_parameters p
  obtain ⟨W,hW,hWone,hΓ⟩ := diagonal_identity_neighborhood p
  obtain ⟨V,hV,hVone,hVO,hlift⟩ := close_orbit_pairs_lift_to_conjugates
    (diagonal p).range hK hW hWone hΓ (realTime p 1) O hO
  refine ⟨V,hV,hVone,fun U hU hUone => ?_⟩
  obtain ⟨δ,hδ,hδstable⟩ := hstability U hU hUone
  obtain ⟨B,_,hBfinite,hBcover⟩ := hA.finite_cover_balls (half_pos hδ)
  let centers := hBfinite.toFinset
  refine ⟨centers.card,fun x S n hKx hclose => ?_⟩
  have lifts (y : S) : ∃ v : Ambient p, ∀ j ≤ n,
      realTime p j * v * (realTime p j)⁻¹ ∈ V ∧
        (realTime p j * v * (realTime p j)⁻¹) • (realTime p j • x) = realTime p j • (y : SliceQuotient p) := by
    simpa only [realTime_one_pow] using hlift x y n
      (by simpa only [realTime_one_pow] using hKx)
      (by simpa only [realTime_one_pow] using hclose y y.property)
  choose g hg using lifts
  let φ (y : S) := conjugationParameter p n (g y)
  have hφ (y : S) : φ y ∈ A := hends n (g y) (hVO (by
    simpa only [realTime_zero,one_mul,inv_one,mul_one] using (hg y 0 (Nat.zero_le n)).1))
    (hVO (hg y n le_rfl).1)
  let good := centers.filter fun b => ∃ y : S, dist (φ y) b < δ/2
  have hcGood (b : good) : ∃ y : S, dist (φ y) b.val < δ/2 := (Finset.mem_filter.mp b.property).2
  choose select hselect using hcGood
  let T := good.attach.image fun b => (select b : SliceQuotient p)
  have hT : T.card ≤ centers.card := Finset.card_image_le.trans
    ((show good.attach.card = good.card from Finset.card_attach).le.trans (Finset.card_filter_le _ _))
  refine ⟨T,hT,?_,?_⟩
  · intro y hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (select b).property
  · intro y hy
    let a : S := ⟨y,hy⟩
    obtain ⟨b,hb,hball⟩ := mem_iUnion₂.mp (hBcover (hφ a))
    have hbdist : dist (φ a) b < δ/2 := hball
    let index : good := ⟨b,Finset.mem_filter.mpr ⟨hBfinite.mem_toFinset.mpr hb,a,hbdist⟩⟩
    let c := select index
    refine ⟨c,Finset.mem_image_of_mem _ (Finset.mem_attach _ index),fun j hj => ?_⟩
    have hdist : dist (φ c) (φ a) < δ :=
      (dist_triangle_right _ _ b).trans_lt (by linarith [hselect index])
    let h₁ := realTime p j * g c * (realTime p j)⁻¹
    let h₂ := realTime p j * g a * (realTime p j)⁻¹
    have hu : h₂ * h₁⁻¹ ∈ U := hδstable hj (g c) (g a) (hφ c) hdist
    refine ⟨h₂ * h₁⁻¹,hu,?_⟩
    rw [mul_smul, ← (hg c j hj).2, inv_smul_smul, (hg a j hj).2]

theorem small_smul_moves_close {G Z : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    {Y : Set Z} (hY : IsCompact Y) (D : MetricSpace Y)
    (hD : D.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Y))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ g ∈ U, ∀ x y : Y,
      g • x.val = y.val → @dist Y D.toDist x y < δ := by
  let R : Set (Y × Y) := {w | @dist Y D.toDist w.1 w.2 < δ}
  have hR : IsOpen R := by
    have hProd := congrArg (fun t : TopologicalSpace Y => @instTopologicalSpaceProd Y Y t t) hD
    have hMetric : @IsOpen (Y × Y) (@instTopologicalSpaceProd Y Y
        D.toUniformSpace.toTopologicalSpace D.toUniformSpace.toTopologicalSpace) R := by
      let : MetricSpace Y := D
      let : TopologicalSpace Y := D.toUniformSpace.toTopologicalSpace
      exact isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
    exact hProd ▸ hMetric
  let j : Y → Z := Subtype.val
  have hj : Topology.IsInducing j := Topology.IsInducing.subtypeVal
  obtain ⟨O,hO,hRO⟩ := (hj.prodMap hj).isOpen_iff.mp hR
  let T : Set (G × Y) := (fun z : G × Y => (z.2.val,z.1 • z.2.val)) ⁻¹' O
  have hT : IsOpen T :=
    hO.preimage ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have hcover : {(1 : G)} ×ˢ (univ : Set Y) ⊆ T := by
    rintro ⟨g,x⟩ ⟨hg,_⟩
    have hg' : g = 1 := Set.mem_singleton_iff.mp hg
    subst g
    change (x.val, (1 : G) • x.val) ∈ O
    rw [one_smul]
    change (x,x) ∈ (Prod.map j j) ⁻¹' O
    rw [hRO]
    change @dist Y D.toDist x x < δ
    have hz : @dist Y D.toDist x x = 0 := @dist_self Y D.toPseudoMetricSpace x
    rwa [hz]
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  obtain ⟨U,W,hU,_,hOne,hW,hUW⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hT hcover
  refine ⟨U,hU,hOne (mem_singleton _),fun g hg x y hxy => ?_⟩
  have hxyO : (x.val,g • x.val) ∈ O := hUW (show (g,x) ∈ U ×ˢ W from ⟨hg,hW (mem_univ _)⟩)
  rw [hxy] at hxyO
  change (x,y) ∈ R
  exact hRO ▸ hxyO

private theorem realTranslation_iterate_eq (p : ℕ) [Fact p.Prime] (Y : Set (SliceQuotient p))
    (hInv : MapsTo (fun x => realTime p 1 • x) Y Y) (j : ℕ) (x : Y) :
    (((realTranslation p Y hInv)^[j]) x : SliceQuotient p) = realTime p j • x.val := by
  induction j with
  | zero => simp [realTime_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change realTime p 1 • (((realTranslation p Y hInv)^[j]) x : SliceQuotient p) = _
    rw [ih,← mul_smul,realTime_succ p j]

/-- Compact systems obtained from real diagonal translation have a scale
below which every orbit ball is coverable at any finer scale with a number
of sets independent of the duration of the orbit segment. -/
theorem finite_metric_covers_inside_realTranslation_orbit_balls (p : ℕ) [Fact p.Prime]
    (Y : Set (SliceQuotient p)) (hY : IsCompact Y) (D : MetricSpace Y)
    (hD : D.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Y))
    (hInv : MapsTo (fun x => realTime p 1 • x) Y Y) :
    letI : MetricSpace Y := D
    let f := realTranslation p Y hInv
    ∃ ε > 0, ∀ δ > 0, ∃ N : ℕ, ∀ (x : Y) (S : Set Y) (n : ℕ),
      (∀ y ∈ S, ∀ j ≤ n, dist ((f^[j]) x) ((f^[j]) y) < ε) →
      ∃ T : Finset Y, T.card ≤ N ∧ (↑T : Set Y) ⊆ S ∧
        ∀ y ∈ S, ∃ z ∈ T, ∀ j ≤ n, dist ((f^[j]) z) ((f^[j]) y) < δ := by
  classical
  let : T2Space (SliceQuotient p) := sliceQuotient_t2Space p
  obtain ⟨V,hV,hVone,hCover⟩ := finite_cover_inside_close_orbit_neighborhood p Y hY
  let R : SetRel Y Y := {z | ∃ v ∈ V, v • (z.1 : SliceQuotient p) = (z.2 : SliceQuotient p)}
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let G : UniformSpace Y := uniformSpaceOfCompactR1
  have hR : R ∈ @uniformity Y G :=
    compact_action_relation_mem_uniformity (diagonal p).range hY (hV.mem_nhds hVone)
  have hU : G = D.toUniformSpace := unique_uniformity_of_compact rfl hD
  rw [hU] at hR
  let : MetricSpace Y := D
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_uniformity_dist.mp hR
  refine ⟨ε,hε,fun δ hδ => ?_⟩
  obtain ⟨U,hUopen,hUone,hδU⟩ := small_smul_moves_close (G := Ambient p) hY D hD hδ
  obtain ⟨N,hN⟩ := hCover U hUopen hUone
  refine ⟨N,fun x S n hS => ?_⟩
  let f := realTranslation p Y hInv
  let j : Y → SliceQuotient p := Subtype.val
  obtain ⟨A,hA,hAS,hAcover⟩ := hN x (j '' S) n
    (fun t _ => realTranslation_iterate_eq p Y hInv t x ▸ ((f^[t]) x).property) (by
      rintro _ ⟨y,hy,rfl⟩ t ht
      have h := hεV (hS y hy t ht)
      change ∃ v ∈ V, v • j ((f^[t]) x) = j ((f^[t]) y) at h
      simpa only [j,f,realTranslation_iterate_eq] using h)
  have hLift (z : A) : ∃ w ∈ S, j w = z.val := hAS z.property
  choose lift hliftS hliftEq using hLift
  let T := A.attach.image lift
  have hT : T.card ≤ N := Finset.card_image_le.trans (Finset.card_attach.le.trans hA)
  refine ⟨T,hT,?_,?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hliftS z
  · intro y hy
    obtain ⟨z,hz,hclose⟩ := hAcover (j y) ⟨y,hy,rfl⟩
    let zA : A := ⟨z,hz⟩
    refine ⟨lift zA,Finset.mem_image_of_mem _ (Finset.mem_attach _ zA),fun t ht => ?_⟩
    obtain ⟨u,hu,heq⟩ := hclose t ht
    apply hδU u hu
    rw [realTranslation_iterate_eq,realTranslation_iterate_eq]
    change u • (realTime p t • j (lift zA)) = realTime p t • j y
    rw [show j (lift zA) = z from hliftEq zA]
    exact heq

end Bugeaud

end

/- BugeaudEntropyCoding -/
section

/- Finite partition coding for an entropy bound from uniformly bounded
refinements of short-scale orbit neighborhoods. -/

namespace Bugeaud

open Set Finset Filter Function MeasureTheory
open scoped ENNReal Topology

variable {X α β : Type*}

private def fiberCells (a : X → α) (i : α) : Set X := a ⁻¹' {i}

private theorem fiberCells_partition (a : X → α) (x : X) : ∃! i, x ∈ fiberCells a i :=
  ⟨a x,rfl,fun _ h => h.symm⟩

private noncomputable def partitionLabel (P : α → Set X) (hP : ∀ x : X, ∃! i, x ∈ P i) : X → α :=
  fun x => Classical.choose (hP x)

private theorem fiberCells_partitionLabel (P : α → Set X) (hP : ∀ x : X, ∃! i, x ∈ P i) :
    fiberCells (partitionLabel P hP) = P := by
  ext i x
  have h := Classical.choose_spec (hP x)
  change Classical.choose (hP x) = i ↔ x ∈ P i
  exact ⟨fun he => he ▸ h.1,fun hx => (h.2 _ hx).symm⟩

private theorem fiberCells_pair (a : X → α) (b : X → β) (i : α × β) :
    fiberCells (fun x => (a x,b x)) i = fiberCells a i.1 ∩ fiberCells b i.2 := by
  ext x
  simp [fiberCells, Prod.ext_iff]

private theorem fiberCells_word (a : X → α) (f : X → X) (n : ℕ) :
    fiberCells (fun x (t : Fin n) => a ((f^[t.val]) x)) =
      itineraryCell f (fiberCells a) (n := n) := by
  ext w x
  simp [fiberCells,itineraryCell,funext_iff]

variable [MeasurableSpace X]

private theorem entropy_pair_le [Fintype α] [Fintype β]
    (μ : ProbabilityMeasure X) (a : X → α) (b : X → β)
    (ha : ∀ i, MeasurableSet (fiberCells a i)) (hb : ∀ i, MeasurableSet (fiberCells b i)) :
    finiteCellEntropy (fiberCells (fun x => (a x,b x))) μ ≤
      finiteCellEntropy (fiberCells a) μ + finiteCellEntropy (fiberCells b) μ := by
  rw [funext (fiberCells_pair a b)]
  exact finiteCellEntropy_joint_le μ _ _ (fiberCells_partition a) (fiberCells_partition b) ha hb

private theorem entropy_le_of_coding [Fintype α] [Fintype β] [Nonempty α]
    (μ : ProbabilityMeasure X) (a : X → α) (b : X → β)
    (hb : ∀ i, MeasurableSet (fiberCells b i))
    (hcode : ∀ x y, b x = b y → a x = a y) :
    finiteCellEntropy (fiberCells a) μ ≤ finiteCellEntropy (fiberCells b) μ := by
  classical
  let decode (i : β) : α := if h : ∃ x, b x = i then a (Classical.choose h) else Classical.arbitrary α
  refine finiteCellEntropy_le_of_refinement μ _ _ decode
    (fiberCells_partition a) (fiberCells_partition b) hb fun i x hx => ?_
  change b x = i at hx
  change a x = decode i
  have hi : ∃ z, b z = i := ⟨x,hx⟩
  simp only [decode,dif_pos hi]
  exact hcode x (Classical.choose hi) (hx.trans (Classical.choose_spec hi).symm)

private theorem itineraryEntropy_le_mul_entropy [Fintype α] (μ : ProbabilityMeasure X)
    (f : X → X) (hf : MeasurePreserving f (μ : Measure X) μ) (P : α → Set X)
    (hP : ∀ x : X, ∃! i, x ∈ P i) (hm : ∀ i, MeasurableSet (P i)) :
    ∀ n : ℕ, finiteCellEntropy (itineraryCell f P (n := n)) μ ≤ (n : ℝ) * finiteCellEntropy P μ := by
  classical
  intro n
  induction n with
  | zero =>
    have hne : Nonempty (Fin 0 → α) := ⟨Fin.elim0⟩
    have h := finiteCellEntropy_le_log_card μ (itineraryCell f P (n := 0))
      (itineraryCell_partition f P hP _) (itineraryCell_measurable f hf.measurable P hm)
    simpa [Fintype.card_fun] using h
  | succ n ih =>
    have h := itineraryEntropy_append_le μ f hf.measurable P hP hm n 1
    have he : μ.map (hf.measurable.iterate n).aemeasurable = μ := by
      apply Subtype.ext
      exact (hf.iterate n).map_eq
    rw [he] at h
    have hone : finiteCellEntropy (itineraryCell f P (n := 1)) μ = finiteCellEntropy P μ := by
      unfold finiteCellEntropy
      have heq (w : Fin 1 → α) : itineraryCell f P w = P (w 0) := by
        ext x
        simp only [itineraryCell,mem_iInter,Set.mem_preimage]
        refine ⟨fun h => h 0,fun h t => ?_⟩
        rw [Subsingleton.elim t 0]
        exact h
      simp_rw [heq]
      exact Equiv.sum_comp (Equiv.funUnique (Fin 1) α) (fun i =>
        Real.negMulLog (((μ : Measure X) (P i)).toReal))
    rw [hone] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h.trans (add_le_add ih le_rfl)

private theorem bounded_orbit_cover_code {Y W : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Fintype W]
    (f : C(Y,Y)) (w : Y → W) (hw : ∀ i, MeasurableSet (fiberCells w i))
    (n N : ℕ) (δ : ℝ) (T : W → Finset Y) (hT : ∀ i, (T i).card ≤ N)
    (hcover : ∀ x : Y, ∃ z ∈ T (w x), ∀ j ≤ n, dist ((f^[j]) z) ((f^[j]) x) < δ) :
    ∃ c : Y → Fin (N+1), (∀ i, MeasurableSet (fiberCells c i)) ∧
      ∀ x y, w x = w y → c x = c y → ∀ j ≤ n, dist ((f^[j]) x) ((f^[j]) y) < 2*δ := by
  classical
  let e (i : W) : T i → Fin (N+1) := fun z =>
    Fin.castLE (by simpa using (hT i).trans (Nat.le_succ N)) (Fintype.equivFin (T i) z)
  have he (i : W) : Injective (e i) := (Fin.castLE_injective _).comp (Fintype.equivFin (T i)).injective
  let near (z : Y) : Set Y := ⋂ t : Fin (n+1), {x | dist ((f^[t.val]) z) ((f^[t.val]) x) < δ}
  have hnmeas (z : Y) : MeasurableSet (near z) := by
    apply MeasurableSet.iInter
    intro t
    exact (isOpen_lt (continuous_const.dist (f.continuous.iterate t.val)) continuous_const).measurableSet
  let fit (k : ℕ) := ⋃ i : W, ⋃ z : T i,
    if (e i z).val = k then fiberCells w i ∩ near z else ∅
  have hfitMeas (k : ℕ) : MeasurableSet (fit k) := by
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro z
    split_ifs
    · exact (hw i).inter (hnmeas z)
    · exact MeasurableSet.empty
  have hfit_iff (x : Y) (k : ℕ) : x ∈ fit k ↔
      ∃ z : T (w x), (e (w x) z).val = k ∧ x ∈ near z := by
    constructor
    · intro hx
      obtain ⟨i,z,hz⟩ := Set.mem_iUnion.mp hx |>.imp fun _ h => Set.mem_iUnion.mp h
      split_ifs at hz with hez
      · have hi : w x = i := hz.1
        subst i
        exact ⟨z,hez,hz.2⟩
      · exact hz.elim
    · rintro ⟨z,hz,hclose⟩
      exact Set.mem_iUnion.mpr ⟨w x,Set.mem_iUnion.mpr ⟨z,by simp [hz,hclose,fiberCells]⟩⟩
  have hex (x : Y) : ∃ k : ℕ, x ∈ fit k := by
    obtain ⟨z,hz,hnear⟩ := hcover x
    refine ⟨(e (w x) ⟨z,hz⟩).val,(hfit_iff x _).mpr ⟨⟨z,hz⟩,rfl,?_⟩⟩
    exact Set.mem_iInter.mpr fun t => hnear t.val (Nat.le_of_lt_succ t.isLt)
  let c (x : Y) : Fin (N+1) := ⟨Nat.find (hex x), by
    obtain ⟨z,hz,_⟩ := (hfit_iff x _).mp (Nat.find_spec (hex x))
    rw [← hz]
    exact (e _ z).isLt⟩
  have hc : Measurable fun x => Nat.find (hex x) := measurable_find hex hfitMeas
  refine ⟨c,fun i => ?_,fun x y hxy hix j hj => ?_⟩
  · have hset : fiberCells c i = (fun x => Nat.find (hex x)) ⁻¹' {i.val} := by
      ext x
      simp [fiberCells,c,Fin.ext_iff]
    rw [hset]
    exact hc (measurableSet_singleton i.val)
  · have hx : ∃ z : T (w x), (e (w x) z).val = (c x).val ∧ x ∈ near z :=
      (hfit_iff x _).mp (Nat.find_spec (hex x))
    have hy : ∃ z : T (w y), (e (w y) z).val = (c y).val ∧ y ∈ near z :=
      (hfit_iff y _).mp (Nat.find_spec (hex y))
    rw [← hxy,← hix] at hy
    obtain ⟨z,hz,hzx⟩ := hx
    obtain ⟨z',hz',hzy⟩ := hy
    have hzz' := he _ (Fin.ext (hz.trans hz'.symm))
    subst z'
    have hxj := Set.mem_iInter.mp hzx (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1))
    have hyj := Set.mem_iInter.mp hzy (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1))
    change dist ((f^[j]) z.val) ((f^[j]) x) < δ at hxj
    change dist ((f^[j]) z.val) ((f^[j]) y) < δ at hyj
    have hdist := dist_triangle_left ((f^[j]) x) ((f^[j]) y) ((f^[j]) z.val)
    linarith

private def errorCells {k : ℕ} (Q C : Fin k → Set X) (i : Option (Fin k)) : Set X :=
  i.elim (⋃ j, C j) (fun j => Q j \ (⋃ a, C a))

omit [MeasurableSpace X] in
private theorem errorCells_partition {k : ℕ} (Q C : Fin k → Set X)
    (hQ : ∀ x : X, ∃! i : Fin k, x ∈ Q i) (x : X) :
    ∃! i, x ∈ errorCells Q C i := by
  by_cases hx : x ∈ ⋃ j, C j
  · refine ⟨none,hx,?_⟩
    rintro (_|i) hi
    · rfl
    · exact (hi.2 hx).elim
  · obtain ⟨i,hi,hu⟩ := hQ x
    refine ⟨some i,⟨hi,hx⟩,?_⟩
    rintro (_|j) hj
    · exact (hx hj).elim
    · exact congrArg some (hu j hj.1)

private theorem errorCells_measurable {k : ℕ} (Q C : Fin k → Set X)
    (hQ : ∀ i, MeasurableSet (Q i)) (hC : ∀ i, MeasurableSet (C i))
    (i : Option (Fin k)) : MeasurableSet (errorCells Q C i) := by
  cases i with
  | none => exact MeasurableSet.iUnion hC
  | some i => exact (hQ i).diff (MeasurableSet.iUnion hC)

private theorem compact_cores_with_small_error_entropy {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : ProbabilityMeasure Y) {k : ℕ} (Q : Fin k → Set Y)
    (hQ : ∀ x : Y, ∃! i : Fin k, x ∈ Q i) (hm : ∀ i, MeasurableSet (Q i))
    (η : ℝ) (hη : 0 < η) :
    ∃ C : Fin k → Set Y, (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ Q i) ∧
      finiteCellEntropy (errorCells Q C) μ < η := by
  let t := η / ((k+1 : ℕ) : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall (a : ℝ) (ha : Real.negMulLog a = 0) :
      ∃ δ > 0, ∀ b : ℝ, dist b a < δ → Real.negMulLog b < t := by
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp Real.continuous_negMulLog.continuousAt t ht
    exact ⟨δ,hδ,fun b hb => by simpa [ha,Real.dist_eq,abs_of_nonneg] using
      (lt_of_le_of_lt (le_abs_self (Real.negMulLog b)) (by simpa [Real.dist_eq,ha] using h hb))⟩
  obtain ⟨δ₀,hδ₀,hsmall₀⟩ := hsmall 0 Real.negMulLog_zero
  obtain ⟨δ₁,hδ₁,hsmall₁⟩ := hsmall 1 Real.negMulLog_one
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  let s := δ / ((k+1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hcore (i : Fin k) := (hm i).exists_isCompact_sdiff_lt
    (μ := (μ : Measure Y)) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hs).ne'
  choose C hsub hC hmeasure using hcore
  refine ⟨C,hC,hsub,?_⟩
  let G := ⋃ i, C i
  have hG : MeasurableSet G := MeasurableSet.iUnion fun i => (hC i).isClosed.measurableSet
  have huncov : Gᶜ = ⋃ i, Q i \ C i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,_⟩ := hQ x
      exact Set.mem_iUnion.mpr ⟨i,hi,fun hr => hx (Set.mem_iUnion.mpr ⟨i,hr⟩)⟩
    · intro hx
      obtain ⟨i,hi,hn⟩ := Set.mem_iUnion.mp hx
      intro hgood
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hgood
      have he := (hQ x).unique (hsub j hj) hi
      subst j
      exact hn hj
  let ν : Measure Y := μ
  have hmeas : ν Gᶜ ≤ (k : ℝ≥0∞) * ENNReal.ofReal s := by
    rw [huncov]
    refine (measure_iUnion_fintype_le ν _).trans ?_
    calc
      (∑ i : Fin k, ν (Q i \ C i)) ≤ ∑ _i : Fin k, ENNReal.ofReal s :=
        Finset.sum_le_sum fun i _ => (hmeasure i).le
      _ = _ := by simp [nsmul_eq_mul]
  have hbad₀ : (ν Gᶜ).toReal ≤ (k : ℝ) * s := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hmeas
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le] using h
  have hbad : (ν Gᶜ).toReal < δ := hbad₀.trans_lt (by
    unfold s
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    push_cast
    nlinarith)
  have hmass : (ν G).toReal + (ν Gᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hG,measure_univ,ENNReal.toReal_one]
  have hgood : Real.negMulLog ((ν G).toReal) < t := by
    apply hsmall₁
    rw [Real.dist_eq,show (ν G).toReal - 1 = -(ν Gᶜ).toReal by linarith,
      abs_neg,abs_of_nonneg ENNReal.toReal_nonneg]
    exact hbad.trans_le (min_le_right _ _)
  have hterm (i : Option (Fin k)) : Real.negMulLog ((ν (errorCells Q C i)).toReal) < t := by
    cases i with
    | none => exact hgood
    | some i =>
      apply hsmall₀
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
      have h := ENNReal.toReal_mono (measure_ne_top ν Gᶜ) (measure_mono (μ := ν)
        (show errorCells Q C (some i) ⊆ Gᶜ from fun _ hx => hx.2))
      exact h.trans_lt (hbad.trans_le (min_le_left _ _))
  change ∑ i : Option (Fin k), Real.negMulLog ((ν (errorCells Q C i)).toReal) < η
  calc
    _ < ∑ _i : Option (Fin k), t := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,t]
      field_simp

def HasUniformOrbitCoversAt {Y : Type*} [MetricSpace Y] (f : Y → Y) (ε : ℝ) : Prop :=
  ∀ δ > 0, ∃ N : ℕ, ∀ (x : Y) (S : Set Y) (n : ℕ),
    (∀ y ∈ S, ∀ j ≤ n, dist ((f^[j]) x) ((f^[j]) y) < ε) →
    ∃ T : Finset Y, T.card ≤ N ∧ (↑T : Set Y) ⊆ S ∧
      ∀ y ∈ S, ∃ z ∈ T, ∀ j ≤ n, dist ((f^[j]) z) ((f^[j]) y) < δ

private theorem separated_compact_partition_cores {Y : Type*} [MetricSpace Y] {k : ℕ}
    (Q C : Fin k → Set Y) (hQ : ∀ x : Y, ∃! i : Fin k, x ∈ Q i)
    (hC : ∀ i, IsCompact (C i)) (hsub : ∀ i, C i ⊆ Q i) :
    ∃ δ > 0, ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, 2*δ ≤ dist x y := by
  classical
  let D := ⋃ i, ⋃ j, if i = j then ∅ else C i ×ˢ C j
  have hD : IsCompact D := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro j
    split_ifs
    · exact isCompact_empty
    · exact (hC i).prod (hC j)
  by_cases hd : D.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hD.exists_isMinOn hd (continuous_fst.dist continuous_snd).continuousOn
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    have hne : i ≠ j := by
      intro he
      simp [he] at hj
    simp only [if_neg hne] at hj
    have hzdist : 0 < dist z.1 z.2 := dist_pos.mpr fun he =>
      hne ((hQ z.1).unique (hsub i hj.1) (he ▸ hsub j hj.2))
    refine ⟨dist z.1 z.2 / 2,half_pos hzdist,fun i j hij x hx y hy => ?_⟩
    have hxy : (x,y) ∈ D := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,by simp [hij,hx,hy]⟩⟩
    linarith [show dist z.1 z.2 ≤ dist x y from hmin hxy]
  · refine ⟨1,zero_lt_one,fun i j hij x hx y hy => ?_⟩
    exact (hd ⟨(x,y),Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,by simp [hij,hx,hy]⟩⟩⟩).elim

private theorem finite_block_entropy_le_of_compact_cores {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (f : C(Y,Y)) (μ : ProbabilityMeasure Y)
    (hμ : MeasurePreserving f (μ : Measure Y) μ) {ε : ℝ} (hcover : HasUniformOrbitCoversAt f ε)
    {k l : ℕ} (P : Fin k → Set Y) (Q C : Fin l → Set Y)
    (hP : ∀ x : Y, ∃! i : Fin k, x ∈ P i) (hQ : ∀ x : Y, ∃! i : Fin l, x ∈ Q i)
    (hmP : ∀ i, MeasurableSet (P i)) (hmQ : ∀ i, MeasurableSet (Q i))
    (hdiam : ∀ i x y, x ∈ P i → y ∈ P i → dist x y < ε)
    (hC : ∀ i, IsCompact (C i)) (hsub : ∀ i, C i ⊆ Q i) :
    ∃ N : ℕ, ∀ n : ℕ,
      finiteCellEntropy (itineraryCell f Q (n := n+1)) μ ≤
        finiteCellEntropy (itineraryCell f P (n := n+1)) μ + Real.log ((N+1 : ℕ) : ℝ) +
          ((n+1 : ℕ) : ℝ) * finiteCellEntropy (errorCells Q C) μ := by
  classical
  obtain ⟨δ,hδ,hsep⟩ := separated_compact_partition_cores Q C hQ hC hsub
  obtain ⟨N,hN⟩ := hcover δ hδ
  refine ⟨N,fun n => ?_⟩
  let p := partitionLabel P hP
  let q := partitionLabel Q hQ
  let A := errorCells Q C
  let G := ⋃ i, C i
  let e := partitionLabel A (errorCells_partition Q C hQ)
  have heA : fiberCells e = A := fiberCells_partitionLabel _ _
  have hqQ : fiberCells q = Q := fiberCells_partitionLabel _ _
  have hpP : fiberCells p = P := fiberCells_partitionLabel _ _
  have hmA : ∀ i, MeasurableSet (A i) := errorCells_measurable Q C hmQ
    (fun i => (hC i).isClosed.measurableSet)
  let w (x : Y) (t : Fin (n+1)) := p ((f^[t.val]) x)
  let v (x : Y) (t : Fin (n+1)) := q ((f^[t.val]) x)
  let r (x : Y) (t : Fin (n+1)) := e ((f^[t.val]) x)
  have hwP : fiberCells w = itineraryCell f P (n := n+1) := by
    dsimp only [w]
    rw [fiberCells_word,hpP]
  have hvQ : fiberCells v = itineraryCell f Q (n := n+1) := by
    dsimp only [v]
    rw [fiberCells_word,hqQ]
  have hrA : fiberCells r = itineraryCell f A (n := n+1) := by
    dsimp only [r]
    rw [fiberCells_word,heA]
  have hmw : ∀ i, MeasurableSet (fiberCells w i) := hwP ▸ itineraryCell_measurable f hμ.measurable P hmP
  have hmr : ∀ i, MeasurableSet (fiberCells r i) := hrA ▸ itineraryCell_measurable f hμ.measurable A hmA
  have hex (a : Fin (n+1) → Fin k) : ∃ T : Finset Y, T.card ≤ N ∧
      ∀ x ∈ fiberCells w a, ∃ z ∈ T, ∀ j ≤ n, dist ((f^[j]) z) ((f^[j]) x) < δ := by
    by_cases h : (fiberCells w a).Nonempty
    · obtain ⟨z,hz⟩ := h
      have H (x : Y) (hx : x ∈ fiberCells w a) (j : ℕ) (hj : j ≤ n) :
          dist ((f^[j]) z) ((f^[j]) x) < ε := by
        rw [hwP] at hz hx
        let t : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
        exact hdiam (a t) _ _ (Set.mem_iInter.mp hz t) (Set.mem_iInter.mp hx t)
      obtain ⟨T,hT,_,hc⟩ := hN z (fiberCells w a) n H
      exact ⟨T,hT,hc⟩
    · exact ⟨∅,by simp,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose T hT hTc using hex
  obtain ⟨c,hmc,hc⟩ := bounded_orbit_cover_code f w hmw n N δ T hT (fun x => hTc (w x) x rfl)
  have hcodec (x y : Y) (heq : (w x,c x,r x) = (w y,c y,r y)) : v x = v y := by
    have hw := congrArg Prod.fst heq
    have hcc := congrArg (fun z => z.2.1) heq
    have hr := congrArg (fun z => z.2.2) heq
    funext t
    let b := (f^[t.val]) x
    let d := (f^[t.val]) y
    have he : e b = e d := congrFun hr t
    have hqmem (a : Y) : a ∈ Q (q a) := Classical.choose_spec (hQ a) |>.1
    have hGood (a : Y) (ha : a ∈ G) : e a = none :=
      (errorCells_partition Q C hQ a).unique (Classical.choose_spec (errorCells_partition Q C hQ a)).1 ha
    have hBad (a : Y) (ha : a ∉ G) : e a = some (q a) :=
      (errorCells_partition Q C hQ a).unique (Classical.choose_spec (errorCells_partition Q C hQ a)).1
        ⟨hqmem a,ha⟩
    change q b = q d
    by_cases hb : b ∈ G
    · have hd : d ∈ G := by
        by_contra hd
        rw [hGood _ hb,hBad _ hd] at he
        cases he
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hb
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hd
      have hij : i = j := by
        by_contra hne
        exact (not_lt_of_ge (hsep i j hne b hi d hj)) (hc x y hw hcc t.val (Nat.le_of_lt_succ t.isLt))
      calc
        q b = i := (hQ b).unique (hqmem b) (hsub i hi)
        _ = j := hij
        _ = q d := (hQ d).unique (hsub j hj) (hqmem d)
    · have hd : d ∉ G := by
        intro hd
        rw [hBad _ hb,hGood _ hd] at he
        cases he
      rw [hBad _ hb,hBad _ hd] at he
      exact Option.some.inj he
  have hnonempty : Nonempty Y := nonempty_of_isProbabilityMeasure (μ : Measure Y)
  have hlabel : Nonempty (Fin (n+1) → Fin l) := ⟨v (Classical.choice hnonempty)⟩
  have hmrpair (i : Fin (N+1) × (Fin (n+1) → Option (Fin l))) :
      MeasurableSet (fiberCells (fun x => (c x,r x)) i) := by
    rw [fiberCells_pair]
    exact (hmc _).inter (hmr _)
  have hmpair (i : (Fin (n+1) → Fin k) × Fin (N+1) × (Fin (n+1) → Option (Fin l))) :
      MeasurableSet (fiberCells (fun x => (w x,c x,r x)) i) := by
    rw [fiberCells_pair]
    exact (hmw _).inter (hmrpair _)
  have hcodeBound := (entropy_le_of_coding μ v (fun x => (w x,c x,r x)) hmpair hcodec).trans
    (entropy_pair_le μ w (fun x => (c x,r x)) hmw hmrpair)
  have hcBound := finiteCellEntropy_le_log_card μ (fiberCells c) (fiberCells_partition c) hmc
  rw [Fintype.card_fin] at hcBound
  rw [← hvQ,← hwP]
  calc
    _ ≤ finiteCellEntropy (fiberCells w) μ +
        (finiteCellEntropy (fiberCells c) μ + finiteCellEntropy (fiberCells r) μ) :=
      hcodeBound.trans (add_le_add le_rfl (entropy_pair_le μ c r hmc hmr))
    _ ≤ _ := by
      rw [hrA,add_assoc]
      exact add_le_add le_rfl (add_le_add hcBound (itineraryEntropy_le_mul_entropy μ f hμ A
        (errorCells_partition Q C hQ) hmA (n+1)))

/-- A partition at the uniform orbit-cover scale computes full entropy. -/
theorem measureEntropy_eq_itineraryEntropyRate_of_small_partition {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : C(Y,Y)) (μ : ProbabilityMeasure Y) (hμ : MeasurePreserving f (μ : Measure Y) μ)
    {ε : ℝ} (hcover : HasUniformOrbitCoversAt f ε) {k : ℕ} (P : Fin k → Set Y)
    (hP : ∀ x : Y, ∃! i : Fin k, x ∈ P i) (hmP : ∀ i, MeasurableSet (P i))
    (hdiam : ∀ i x y, x ∈ P i → y ∈ P i → dist x y < ε) :
    measureEntropy f μ = itineraryEntropyRate f P μ := by
  refine le_antisymm ?_ (itineraryEntropyRate_le_measureEntropy f μ k P hP hmP)
  unfold measureEntropy
  refine iSup_le fun l => iSup_le fun Q => iSup_le fun hQ => iSup_le fun hmQ => ?_
  obtain ⟨p,_,hp,hplim⟩ := itineraryEntropy_real_limit f P μ hμ hP hmP
  obtain ⟨q,_,hq,hqlim⟩ := itineraryEntropy_real_limit f Q μ hμ hQ hmQ
  rw [hp,hq]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨C,hC,hsub,herror⟩ := compact_cores_with_small_error_entropy μ Q hQ hmQ η hη
  obtain ⟨N,hN⟩ := finite_block_entropy_le_of_compact_cores f μ hμ hcover P Q C
    hP hQ hmP hmQ hdiam hC hsub
  let c := Real.log ((N+1 : ℕ) : ℝ)
  let e := finiteCellEntropy (errorCells Q C) μ
  have hNat : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hTail : Tendsto (fun n : ℕ => c / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNat
  have hlimRight : Tendsto (fun n : ℕ =>
      finiteCellEntropy (itineraryCell f P (n := n+1)) μ / ((n+1 : ℕ) : ℝ) +
        c / ((n+1 : ℕ) : ℝ) + e) atTop (𝓝 (p+e)) := by
    simpa only [add_zero] using (hplim.add hTail).add tendsto_const_nhds
  have hqe : q ≤ p + e := by
    refine le_of_tendsto_of_tendsto' hqlim hlimRight fun n => ?_
    have h := div_le_div_of_nonneg_right (hN n) (show (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) by positivity)
    have hdiv : ((n+1 : ℕ) : ℝ) * e / ((n+1 : ℕ) : ℝ) = e := by
      field_simp [show ((n+1 : ℕ) : ℝ) ≠ 0 by positivity]
    simpa only [add_div,show ((n+1 : ℕ) : ℝ) * finiteCellEntropy (errorCells Q C) μ /
        ((n+1 : ℕ) : ℝ) = e from hdiv,c] using h
  exact hqe.trans (add_le_add le_rfl herror.le)

/-- Label points outside a large measurable set by a fixed partition. The
label entropy goes to zero as the measure of the exceptional set goes to zero. -/
theorem exists_sparse_partition_label {Y : Type*} [MeasurableSpace Y]
    (μ : ProbabilityMeasure Y) {k : ℕ} (Q : Fin k → Set Y)
    (hQ : ∀ x : Y, ∃! i, x ∈ Q i) (hmQ : ∀ i, MeasurableSet (Q i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ τ > 0, ∀ {G : Set Y}, MeasurableSet G →
      (μ : Measure Y) Gᶜ < ENNReal.ofReal τ →
      ∃ b : Y → Fin (k+1), (∀ i, MeasurableSet (b ⁻¹' {i})) ∧
        finiteCellEntropy (fun i => b ⁻¹' {i}) μ < ε ∧
        ∀ x y, b x = b y → (x ∈ G ∧ y ∈ G) ∨ ∃ i, x ∈ Q i ∧ y ∈ Q i := by
  let t := ε/((k+1 : ℕ) : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall (a : ℝ) (ha : Real.negMulLog a = 0) :
      ∃ δ > 0, ∀ b : ℝ, dist b a < δ → Real.negMulLog b < t := by
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp Real.continuous_negMulLog.continuousAt t ht
    exact ⟨δ,hδ,fun b hb => (le_abs_self _).trans_lt (by simpa [Real.dist_eq,ha] using h hb)⟩
  obtain ⟨δ₀,hδ₀,hsmall₀⟩ := hsmall 0 Real.negMulLog_zero
  obtain ⟨δ₁,hδ₁,hsmall₁⟩ := hsmall 1 Real.negMulLog_one
  refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,fun {G} hG hmass => ?_⟩
  let ν : Measure Y := μ
  let C (i : Fin k) := G ∩ Q i
  have hCover : (⋃ i, C i) = G := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact hi.1
    · intro hx
      obtain ⟨i,hi,_⟩ := hQ x
      exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  let a := partitionLabel (errorCells Q C) (errorCells_partition Q C hQ)
  have ha := fiberCells_partitionLabel (errorCells Q C) (errorCells_partition Q C hQ)
  let e : Option (Fin k) ≃ Fin (k+1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_option])
  let b := e ∘ a
  have hb (i : Fin (k+1)) : fiberCells b i = errorCells Q C (e.symm i) := by
    rw [← ha]
    ext x
    change e (a x) = i ↔ a x = e.symm i
    exact ⟨fun h => by rw [← h,e.symm_apply_apply],
      fun h => (congrArg e h).trans (e.apply_symm_apply i)⟩
  refine ⟨b,?_,?_,?_⟩
  · intro i
    change MeasurableSet (fiberCells b i)
    rw [hb]
    exact errorCells_measurable Q C hmQ (fun i => hG.inter (hmQ i)) _
  · have hδ₀' : (ν Gᶜ).toReal < δ₀ := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmass
      rw [ENNReal.toReal_ofReal (lt_min hδ₀ hδ₁).le] at h
      exact h.trans_le (min_le_left _ _)
    have hδ₁' : (ν Gᶜ).toReal < δ₁ := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmass
      rw [ENNReal.toReal_ofReal (lt_min hδ₀ hδ₁).le] at h
      exact h.trans_le (min_le_right _ _)
    have hSum : (ν G).toReal + (ν Gᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hG,measure_univ,ENNReal.toReal_one]
    have hterm (i : Option (Fin k)) : Real.negMulLog ((ν (errorCells Q C i)).toReal) < t := by
      cases i with
      | none =>
        apply hsmall₁
        change dist ((ν (⋃ i, C i)).toReal) 1 < δ₁
        rw [hCover,Real.dist_eq,show (ν G).toReal - 1 = -(ν Gᶜ).toReal by linarith,
          abs_neg,abs_of_nonneg ENNReal.toReal_nonneg]
        exact hδ₁'
      | some i =>
        apply hsmall₀
        rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
        have hSub : errorCells Q C (some i) ⊆ Gᶜ := fun x hx => by
          rw [← hCover]
          exact hx.2
        exact (ENNReal.toReal_mono (measure_ne_top ν Gᶜ) (measure_mono hSub)).trans_lt hδ₀'
    change (∑ i : Fin (k+1), Real.negMulLog ((ν (fiberCells b i)).toReal)) < ε
    simp_rw [hb]
    calc
      _ < ∑ _i : Fin (k+1), t :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm (e.symm i))
      _ = ε := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,t]
        field_simp
  · intro x y heq
    have h := e.injective heq
    have hx : x ∈ errorCells Q C (a x) := by rw [← ha]; rfl
    have hy : y ∈ errorCells Q C (a x) := by rw [h,← ha]; rfl
    cases he : a x with
    | none =>
      rw [he] at hx hy
      change x ∈ ⋃ i, C i at hx
      change y ∈ ⋃ i, C i at hy
      rw [hCover] at hx hy
      exact Or.inl ⟨hx,hy⟩
    | some i =>
      rw [he] at hx hy
      exact Or.inr ⟨i,hx.1,hy.1⟩

/-- Initial finite data and orbit labels of arbitrarily small entropy give
zero measure entropy if their joint equality controls orbit distances. -/
theorem measureEntropy_eq_zero_of_finite_orbit_codes {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : C(Y,Y)) (μ : ProbabilityMeasure Y) (hμ : MeasurePreserving f (μ : Measure Y) μ)
    (hcode : ∀ δ > 0, ∀ η > 0, ∃ (k m : ℕ) (a : Y → Fin k) (b : Y → Fin m),
      (∀ i, MeasurableSet (a ⁻¹' {i})) ∧ (∀ j, MeasurableSet (b ⁻¹' {j})) ∧
      finiteCellEntropy (fun j => b ⁻¹' {j}) μ < η ∧
      ∀ (n : ℕ) (x y : Y), a x = a y →
        (∀ j ≤ n, b ((f^[j]) x) = b ((f^[j]) y)) →
        ∀ j ≤ n, dist ((f^[j]) x) ((f^[j]) y) < δ) :
    measureEntropy f μ = 0 := by
  classical
  refine le_antisymm ?_ bot_le
  unfold measureEntropy
  refine iSup_le fun l => iSup_le fun Q => iSup_le fun hQ => iSup_le fun hmQ => ?_
  obtain ⟨q,hq₀,hq,hqlim⟩ := itineraryEntropy_real_limit f Q μ hμ hQ hmQ
  rw [hq]
  suffices q ≤ 0 by simp [ENNReal.ofReal_eq_zero.mpr this]
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε/2
  have hη : 0 < η := half_pos hε
  obtain ⟨C,hC,hsub,herror⟩ := compact_cores_with_small_error_entropy μ Q hQ hmQ η hη
  obtain ⟨δ,hδ,hsep⟩ := separated_compact_partition_cores Q C hQ hC hsub
  obtain ⟨k,m,a,b,ha,hb,hbsmall,htrack⟩ := hcode δ hδ η hη
  let A := errorCells Q C
  let G := ⋃ i, C i
  let lab := partitionLabel Q hQ
  let e := partitionLabel A (errorCells_partition Q C hQ)
  have heA : fiberCells e = A := fiberCells_partitionLabel _ _
  have hlabQ : fiberCells lab = Q := fiberCells_partitionLabel _ _
  have hmA : ∀ i, MeasurableSet (A i) := errorCells_measurable Q C hmQ
    (fun i => (hC i).isClosed.measurableSet)
  let M := finiteCellEntropy (fiberCells a) μ
  let c := finiteCellEntropy (fiberCells b) μ + finiteCellEntropy A μ
  have hBound (n : ℕ) : finiteCellEntropy (itineraryCell f Q (n := n+1)) μ ≤
      M + ((n+1 : ℕ) : ℝ) * c := by
    let w (x : Y) (t : Fin (n+1)) := b ((f^[t.val]) x)
    let v (x : Y) (t : Fin (n+1)) := lab ((f^[t.val]) x)
    let r (x : Y) (t : Fin (n+1)) := e ((f^[t.val]) x)
    have hw : fiberCells w = itineraryCell f (fiberCells b) (n := n+1) :=
      fiberCells_word b f (n+1)
    have hv : fiberCells v = itineraryCell f Q (n := n+1) := by
      rw [show v = fun x t => lab ((f^[t.val]) x) from rfl,fiberCells_word,hlabQ]
    have hr : fiberCells r = itineraryCell f A (n := n+1) := by
      rw [show r = fun x t => e ((f^[t.val]) x) from rfl,fiberCells_word,heA]
    have hmw : ∀ i, MeasurableSet (fiberCells w i) :=
      hw ▸ itineraryCell_measurable f hμ.measurable (fiberCells b) hb
    have hmr : ∀ i, MeasurableSet (fiberCells r i) :=
      hr ▸ itineraryCell_measurable f hμ.measurable A hmA
    have hcode' (x y : Y) (heq : (a x,w x,r x) = (a y,w y,r y)) : v x = v y := by
      have ha' := congrArg Prod.fst heq
      have hw' := congrArg (fun z => z.2.1) heq
      have hr' := congrArg (fun z => z.2.2) heq
      have hnear := htrack n x y ha' fun j hj => congrFun hw' ⟨j,Nat.lt_succ_of_le hj⟩
      funext t
      let x₀ := (f^[t.val]) x
      let y₀ := (f^[t.val]) y
      change lab x₀ = lab y₀
      have he : e x₀ = e y₀ := congrFun hr' t
      have hl (z : Y) : z ∈ Q (lab z) := (Classical.choose_spec (hQ z)).1
      have hGood (z : Y) (hz : z ∈ G) : e z = none :=
        (errorCells_partition Q C hQ z).unique
          (Classical.choose_spec (errorCells_partition Q C hQ z)).1 hz
      have hBad (z : Y) (hz : z ∉ G) : e z = some (lab z) :=
        (errorCells_partition Q C hQ z).unique
          (Classical.choose_spec (errorCells_partition Q C hQ z)).1 ⟨hl z,hz⟩
      by_cases hx : x₀ ∈ G
      · have hy : y₀ ∈ G := by
          by_contra hy
          rw [hGood _ hx,hBad _ hy] at he
          cases he
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
        have heq : i = j := by
          by_contra hn
          exact (not_le_of_gt (hnear t.val (Nat.le_of_lt_succ t.isLt))).elim
            ((le_of_lt (by linarith : δ < 2*δ)).trans (hsep i j hn _ hi _ hj))
        exact ((hQ x₀).unique (hl x₀) (hsub i hi)).trans
          (heq.trans ((hQ y₀).unique (hl y₀) (hsub j hj)).symm)
      · have hy : y₀ ∉ G := by
          intro hy
          rw [hBad _ hx,hGood _ hy] at he
          cases he
        rw [hBad _ hx,hBad _ hy] at he
        exact Option.some.inj he
    have hmPair (i : (Fin (n+1) → Fin m) × (Fin (n+1) → Option (Fin l))) :
        MeasurableSet (fiberCells (fun x => (w x,r x)) i) := by
      rw [fiberCells_pair]
      exact (hmw _).inter (hmr _)
    have hmAll (i : Fin k × (Fin (n+1) → Fin m) × (Fin (n+1) → Option (Fin l))) :
        MeasurableSet (fiberCells (fun x => (a x,w x,r x)) i) := by
      rw [fiberCells_pair]
      exact (ha _).inter (hmPair _)
    let : Nonempty (Fin (n+1) → Fin l) := ⟨v (Classical.choice
      (nonempty_of_isProbabilityMeasure (μ : Measure Y)))⟩
    have H := (entropy_le_of_coding μ v (fun x => (a x,w x,r x)) hmAll hcode').trans
      (entropy_pair_le μ a (fun x => (w x,r x)) ha hmPair)
    calc
      _ ≤ M + (finiteCellEntropy (fiberCells w) μ + finiteCellEntropy (fiberCells r) μ) :=
        hv ▸ H.trans (add_le_add le_rfl (entropy_pair_le μ w r hmw hmr))
      _ ≤ _ := by
        change _ ≤ M + ((n+1 : ℕ) : ℝ) *
          (finiteCellEntropy (fiberCells b) μ + finiteCellEntropy A μ)
        rw [hw,hr,mul_add]
        exact add_le_add le_rfl (add_le_add
          (itineraryEntropy_le_mul_entropy μ f hμ (fiberCells b) (fiberCells_partition b) hb _)
          (itineraryEntropy_le_mul_entropy μ f hμ A (errorCells_partition Q C hQ) hmA _))
  have hNat : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hTail : Tendsto (fun n : ℕ => M/((n+1 : ℕ) : ℝ) + c) atTop (𝓝 c) := by
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop hNat).add tendsto_const_nhds
  have hqc : q ≤ c := by
    refine le_of_tendsto_of_tendsto' hqlim hTail fun n => ?_
    have h := div_le_div_of_nonneg_right (hBound n) (show (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) by positivity)
    have hdiv : ((n+1 : ℕ) : ℝ)*c/((n+1 : ℕ) : ℝ) = c := by
      field_simp [show ((n+1 : ℕ) : ℝ) ≠ 0 by positivity]
    simpa only [add_div,hdiv] using h
  have hsmall : c ≤ 0 + ε := by
    change finiteCellEntropy (fiberCells b) μ < η at hbsmall
    dsimp [c,η] at *
    linarith only [hbsmall,herror]
  exact hqc.trans hsmall

/-- A uniform bound on small dynamical covers gives finite upper
semicontinuous entropy on the invariant probabilities. -/
theorem entropy_regular_of_uniform_orbit_covers {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (f : C(Y,Y)) {ε : ℝ} (hε : 0 < ε)
    (hcover : HasUniformOrbitCoversAt f ε) :
    let I := {ν : ProbabilityMeasure Y | MeasurePreserving f (ν : Measure Y) ν}
    UpperSemicontinuousOn (measureEntropy f) I ∧ ∀ ν ∈ I, measureEntropy f ν ≠ ∞ := by
  intro I
  have H (μ : ProbabilityMeasure Y) (hμ : μ ∈ I) : ∃ (k : ℕ) (P : Fin k → Set Y),
      UpperSemicontinuousAt (itineraryEntropyRate f P) μ ∧
      itineraryEntropyRate f P μ ≠ ∞ ∧ ∀ ν ∈ I, measureEntropy f ν = itineraryEntropyRate f P ν := by
    obtain ⟨k,P,hP,hm,hnull,hdiam⟩ := exists_small_null_frontier_partition μ ε hε
    exact ⟨k,P,upperSemicontinuousAt_itineraryEntropyRate f f.continuous P μ hμ hnull,
      itineraryEntropyRate_ne_top f P μ hμ hP hm,fun ν hν =>
        measureEntropy_eq_itineraryEntropyRate_of_small_partition f ν hν hcover P hP hm hdiam⟩
  constructor
  · intro μ hμ b hb
    obtain ⟨_,P,husc,_,hEq⟩ := H μ hμ
    rw [hEq μ hμ] at hb
    filter_upwards [(husc b hb).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ν hν hI
    rwa [hEq ν hI]
  · intro μ hμ
    obtain ⟨_,_,_,hne,hEq⟩ := H μ hμ
    rwa [hEq μ hμ]

end Bugeaud

end

/- BugeaudCompactEntropyRegular -/
section

/- Upper semicontinuity and finiteness of entropy on the compact
arithmetic trapped cores, and the resulting exact two-input reduction. -/

namespace Bugeaud

open Set MeasureTheory TopologicalSpace
open BugeaudStrongApproximation BugeaudCompactTrapping BugeaudEntropyCovers

theorem compactCoreEntropyRegular (p : ℕ) [Fact p.Prime] : CompactCoreEntropyRegular p := by
  intro K hK _ _
  let Y := ConeTrappingCore p K
  have hC : IsCompact (ConeTrappingCore p K) := isCompact_coneTrappingCore p K hK
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hC
  let : MetrizableSpace Y := coneCoreMetrizable p K hK
  let D : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let : MetricSpace Y := D
  obtain ⟨ε,hε,hcover⟩ := finite_metric_covers_inside_realTranslation_orbit_balls p Y hC D rfl
    (coneTrappingCore_real_invariant p K)
  let f := compactConeAction p K realTimeOneParameter
  have hf : (f : Y → Y) = realTranslation p Y (coneTrappingCore_real_invariant p K) :=
    compactConeAction_timeOne p K
  have h : HasUniformOrbitCoversAt f ε := hf.symm ▸ hcover
  exact entropy_regular_of_uniform_orbit_covers f hε h

end Bugeaud

end

open MeasureTheory Set
open Bugeaud BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open scoped ENNReal

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R3.H1 := by
  intro p hp K hK m b hDim
  let : MeasurableSpace (SliceQuotient p) := m
  let : BorelSpace (SliceQuotient p) := b
  let : MeasurableSpace (ConeTrappingCore p K) := borel (ConeTrappingCore p K)
  let : BorelSpace (ConeTrappingCore p K) := ⟨rfl⟩
  by_contra hAbsent
  apply hDim.ne'
  change dimH (ConeTrappedSlice p K) = 0
  apply cone_trapped_dimH_zero_of_entropy_obstruction p K hK (compactCoreEntropyRegular p)
  intro ν hCone hJoint hMass
  apply le_antisymm ?_ zero_le
  apply le_of_not_gt
  intro hEnt
  have hSubset : ConeTrappingCore p K ⊆ K := by
    intro x hx
    have H := hx 0 1 le_rfl
    have hOne : coneTime p 0 1 le_rfl = 1 := by
      simpa only [Nat.cast_zero, Real.exp_zero, realTime_zero] using (coneTime_realTime p 0)
    simpa only [hOne, one_smul] using H
  have hKmass : (ν : Measure (SliceQuotient p)) K = 1 :=
    le_antisymm ((measure_mono (subset_univ K)).trans_eq measure_univ)
      (by rw [← hMass]; exact measure_mono hSubset)
  let step (x : SliceQuotient p) : SliceQuotient p :=
    ((Matrix.SpecialLinearGroup.diag2 (Real.exp 1)⁻¹
        (inv_ne_zero (Real.exp_ne_zero _)), 1) : Ambient p) • x
  have hStep : step = realTimeOneAction p := by
    funext x
    simp only [step, realTimeOneAction, realTime, Nat.cast_one]
  have hPositive : 0 < measureEntropy step ν := by rwa [hStep]
  exact hAbsent ⟨ν, ⟨hCone, hJoint⟩, hKmass, hPositive⟩
